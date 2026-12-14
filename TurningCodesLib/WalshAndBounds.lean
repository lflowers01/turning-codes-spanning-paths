/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import TurningCodesLib.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TurningCodes

/-! ### Section 1: Frequency Definition & 5-Point Orientation Algebra -/

lemma wb_ite_true {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  simp only [hp, ↓reduceIte]

lemma wb_ite_false {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  simp only [hp, ↓reduceIte]

lemma wb_dite_true {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} (hp : p) :
    (if h : p then a h else b h) = a hp := by
  simp only [hp, ↓reduceDIte]

lemma wb_dite_false {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} (hp : ¬p) :
    (if h : p then a h else b h) = b hp := by
  simp only [hp, ↓reduceDIte]

lemma wb_sum_le_sum {α : Type*} (s : Finset α) (f g : α → ℕ) (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Five-point Grassmann-Plücker / Cramer orientation identity in `ℝ × ℝ`:
`[s₂, b, c][p, s₂, a] + [s₂, c, a][p, s₂, b] + [s₂, a, b][p, s₂, c] = 0`. -/
theorem orient2D_five_point_id (p s₂ a b c : ℝ × ℝ) :
    orient2D s₂ b c * orient2D p s₂ a +
    orient2D s₂ c a * orient2D p s₂ b +
    orient2D s₂ a b * orient2D p s₂ c = 0 := by
  unfold orient2D
  ring

lemma wb_orient2D_swap23 (p q r : ℝ × ℝ) : orient2D p r q = -orient2D p q r := by
  unfold orient2D; ring

lemma wb_orient2D_swap12 (p q r : ℝ × ℝ) : orient2D q p r = -orient2D p q r := by
  unfold orient2D; ring

lemma wb_orient2D_rev (p q r : ℝ × ℝ) : orient2D r q p = -orient2D p q r := by
  unfold orient2D; ring

lemma wb_orient2D_cyclic (p q r : ℝ × ℝ) : orient2D p q r = orient2D q r p := by
  unfold orient2D; ring

lemma wb_orient2D_cyclic2 (p q r : ℝ × ℝ) : orient2D r p q = orient2D p q r := by
  unfold orient2D; ring

def turnSign : Turn → ℝ
  | Turn.L => 1
  | Turn.R => -1

lemma planarTurn_eq_iff_pos {p q r : ℝ × ℝ} (hne : orient2D p q r ≠ 0) (t : Turn) :
    planarTurn p q r = t ↔ 0 < turnSign t * orient2D p q r := by
  unfold planarTurn turnSign
  rcases lt_trichotomy 0 (orient2D p q r) with hpos | hzero | hneg
  · rw [wb_ite_true hpos]
    cases t
    · simp [hpos]
    · exact ⟨fun h => Turn.noConfusion h, fun h => by dsimp at h; linarith⟩
  · exact False.elim (hne hzero.symm)
  · have hnot : ¬ (0 < orient2D p q r) := by linarith
    rw [wb_ite_false hnot]
    cases t
    · exact ⟨fun h => Turn.noConfusion h, fun h => by dsimp at h; linarith⟩
    · exact ⟨fun _ => by dsimp; linarith, fun _ => rfl⟩

lemma planarTurn_of_neg_orient {p q r p' q' r' : ℝ × ℝ}
    (hne : orient2D p q r ≠ 0) (hneg_eq : orient2D p' q' r' = -orient2D p q r) :
    planarTurn p' q' r' = flipTurn (planarTurn p q r) := by
  unfold planarTurn flipTurn
  rw [hneg_eq]
  rcases lt_trichotomy 0 (orient2D p q r) with hpos | hzero | hneg
  · have hn : ¬ (0 < -orient2D p q r) := by linarith
    rw [wb_ite_true hpos, wb_ite_false hn]
  · exact False.elim (hne hzero.symm)
  · have hp : 0 < -orient2D p q r := by linarith
    have hn : ¬ (0 < orient2D p q r) := by linarith
    rw [wb_ite_true hp, wb_ite_false hn]

lemma flipTurn_ne_self (t : Turn) : flipTurn t ≠ t := by
  cases t <;> decide

@[simp]
lemma flipTurn_flipTurn (t : Turn) : flipTurn (flipTurn t) = t := by
  cases t <;> rfl

lemma no_cyclic_three_cycle {p s₂ a b c : ℝ × ℝ} {w₁ w₂ : ℝ}
    (ha : 0 < w₁ * orient2D p s₂ a) (hb : 0 < w₁ * orient2D p s₂ b)
    (hc : 0 < w₁ * orient2D p s₂ c) (hab : 0 < w₂ * orient2D s₂ a b)
    (hbc : 0 < w₂ * orient2D s₂ b c) (hca : 0 < w₂ * orient2D s₂ c a) : False := by
  have h1 : 0 < (w₂ * orient2D s₂ b c) * (w₁ * orient2D p s₂ a) := mul_pos hbc ha
  have h2 : 0 < (w₂ * orient2D s₂ c a) * (w₁ * orient2D p s₂ b) := mul_pos hca hb
  have h3 : 0 < (w₂ * orient2D s₂ a b) * (w₁ * orient2D p s₂ c) := mul_pos hab hc
  have hid := orient2D_five_point_id p s₂ a b c
  have hzero :
      (w₂ * orient2D s₂ b c) * (w₁ * orient2D p s₂ a) +
      (w₂ * orient2D s₂ c a) * (w₁ * orient2D p s₂ b) +
      (w₂ * orient2D s₂ a b) * (w₁ * orient2D p s₂ c) = 0 := by
    calc
      _ = (w₁ * w₂) * (orient2D s₂ b c * orient2D p s₂ a +
            orient2D s₂ c a * orient2D p s₂ b +
            orient2D s₂ a b * orient2D p s₂ c) := by ring
      _ = 0 := by rw [hid, mul_zero]
  linarith

lemma turningCode_apply {n : ℕ} (S : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin (n - 2)) (h0 : i.1 < n) (h1 : i.1 + 1 < n) (h2 : i.1 + 2 < n) :
    turningCode S π i =
      planarTurn (S (π ⟨i.1, h0⟩)) (S (π ⟨i.1 + 1, h1⟩)) (S (π ⟨i.1 + 2, h2⟩)) := rfl

/-! ### Section 2: Continuation Lemmas (m = 4, m = 5 Lemma 3.1, m = 6 Lemma 3.2) -/

def shift2 {b : ℕ} (x : Fin b) : Fin (b + 2) :=
  ⟨2 + x.1, by have := x.2; omega⟩

lemma shift2_inj {b : ℕ} : Function.Injective (@shift2 b) := by
  intro x y h
  have hv := congrArg Fin.val h
  change 2 + x.1 = 2 + y.1 at hv
  exact Fin.ext (by omega)

lemma zero_ne_shift2 {b : ℕ} (x : Fin b) : (⟨0, by omega⟩ : Fin (b + 2)) ≠ shift2 x := by
  intro h; have hv := congrArg Fin.val h; change 0 = 2 + x.1 at hv; omega

lemma one_ne_shift2 {b : ℕ} (x : Fin b) : (⟨1, by omega⟩ : Fin (b + 2)) ≠ shift2 x := by
  intro h; have hv := congrArg Fin.val h; change 1 = 2 + x.1 at hv; omega

def blockExtIdx {b : ℕ} (σ : Equiv.Perm (Fin b)) (k : Fin (b + 2)) : Fin (b + 2) :=
  if hk : 2 ≤ k.1 then shift2 (σ ⟨k.1 - 2, by have := k.2; have := hk; omega⟩) else k

lemma blockExtIdx_injective {b : ℕ} (σ : Equiv.Perm (Fin b)) :
    Function.Injective (blockExtIdx σ) := by
  intro x y hxy
  have := x.2; have := y.2
  unfold blockExtIdx at hxy
  by_cases hx : 2 ≤ x.1 <;> by_cases hy : 2 ≤ y.1
  · rw [wb_dite_true hx, wb_dite_true hy] at hxy
    have harg := σ.injective (shift2_inj hxy)
    have hv := congrArg Fin.val harg; dsimp at hv
    exact Fin.ext (by omega)
  · rw [wb_dite_true hx, wb_dite_false hy] at hxy
    have hv := congrArg Fin.val hxy
    change 2 + (σ ⟨x.1 - 2, _⟩).1 = y.1 at hv; omega
  · rw [wb_dite_false hx, wb_dite_true hy] at hxy
    have hv := congrArg Fin.val hxy
    change x.1 = 2 + (σ ⟨y.1 - 2, _⟩).1 at hv; omega
  · rw [wb_dite_false hx, wb_dite_false hy] at hxy; exact hxy

def ValidBlockCont {b : ℕ} (Q : Fin (b + 2) → ℝ × ℝ) (t : Fin b → Turn)
    (σ : Equiv.Perm (Fin b)) : Prop :=
  ∀ i : Fin b,
    planarTurn (Q (blockExtIdx σ ⟨i.1, by have := i.2; omega⟩))
      (Q (blockExtIdx σ ⟨i.1 + 1, by have := i.2; omega⟩))
      (Q (blockExtIdx σ ⟨i.1 + 2, by have := i.2; omega⟩)) = t i

open Classical in
/-- 2-point continuation bound (`m = 4`): at most `1` of `2` orderings matches `t : Fin 2 → Turn`. -/
theorem block2_cont_card_le_one (Q : Fin 4 → ℝ × ℝ) (hQ : InGeneralPosition Q)
    (t : Fin 2 → Turn) :
    (Finset.univ.filter (ValidBlockCont Q t)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun σ₁ hσ₁ σ₂ hσ₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
  by_contra hne
  have hdiff : (σ₁ 0).1 ≠ (σ₂ 0).1 ∨ (σ₁ 1).1 ≠ (σ₂ 1).1 := by
    by_contra hall; apply hne; ext j
    rcases (show j.1 = 0 ∨ j.1 = 1 by have := j.2; omega) with hj0 | hj1
    · have : j = 0 := Fin.ext hj0; subst this; omega
    · have : j = 1 := Fin.ext hj1; subst this; omega
  have ha01 : (σ₁ 0).1 ≠ (σ₁ 1).1 := fun h => by
    have := σ₁.injective (Fin.ext h); simp at this
  have hb01 : (σ₂ 0).1 ≠ (σ₂ 1).1 := fun h => by
    have := σ₂.injective (Fin.ext h); simp at this
  have hswap : σ₂ 0 = σ₁ 1 ∧ σ₂ 1 = σ₁ 0 := by
    have := (σ₁ 0).2; have := (σ₁ 1).2; have := (σ₂ 0).2; have := (σ₂ 1).2
    constructor <;> apply Fin.ext <;> omega
  have ht1 := hσ₁ 1; have ht2 := hσ₂ 1
  change planarTurn (Q 1) (Q (shift2 (σ₁ 0))) (Q (shift2 (σ₁ 1))) = t 1 at ht1
  change planarTurn (Q 1) (Q (shift2 (σ₂ 0))) (Q (shift2 (σ₂ 1))) = t 1 at ht2
  rw [hswap.1, hswap.2] at ht2
  have huv : shift2 (σ₁ 0) ≠ shift2 (σ₁ 1) := fun h => ha01 (congrArg Fin.val (shift2_inj h))
  have hor := hQ.2 1 (shift2 (σ₁ 0)) (shift2 (σ₁ 1)) (one_ne_shift2 _) huv (one_ne_shift2 _)
  rw [planarTurn_of_neg_orient hor (wb_orient2D_swap23 _ _ _), ht1] at ht2
  exact flipTurn_ne_self _ ht2

lemma perm3_swap_of_eq0_ne {σ₁ σ₂ : Equiv.Perm (Fin 3)}
    (h0 : σ₁ 0 = σ₂ 0) (hne : σ₁ ≠ σ₂) : σ₂ 1 = σ₁ 2 ∧ σ₂ 2 = σ₁ 1 := by
  have h0v : (σ₁ 0).1 = (σ₂ 0).1 := congrArg Fin.val h0
  have hdiff : (σ₁ 1).1 ≠ (σ₂ 1).1 ∨ (σ₁ 2).1 ≠ (σ₂ 2).1 := by
    by_contra hall; apply hne; ext j
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by have := j.2; omega) with hj0 | hj1 | hj2
    · have : j = 0 := Fin.ext hj0; subst this; exact h0v
    · have : j = 1 := Fin.ext hj1; subst this; omega
    · have : j = 2 := Fin.ext hj2; subst this; omega
  have ha01 : (σ₁ 0).1 ≠ (σ₁ 1).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha02 : (σ₁ 0).1 ≠ (σ₁ 2).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha12 : (σ₁ 1).1 ≠ (σ₁ 2).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have hb01 : (σ₂ 0).1 ≠ (σ₂ 1).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb02 : (σ₂ 0).1 ≠ (σ₂ 2).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb12 : (σ₂ 1).1 ≠ (σ₂ 2).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have := (σ₁ 0).2; have := (σ₁ 1).2; have := (σ₁ 2).2
  have := (σ₂ 0).2; have := (σ₂ 1).2; have := (σ₂ 2).2
  constructor <;> apply Fin.ext <;> omega

lemma perm3_cases_of_zero {σ : Equiv.Perm (Fin 3)} {x y z : Fin 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h0 : σ 0 = x) :
    (σ 1 = y ∧ σ 2 = z) ∨ (σ 1 = z ∧ σ 2 = y) := by
  have ha01 : (σ 0).1 ≠ (σ 1).1 := fun h => by have := σ.injective (Fin.ext h); simp at this
  have ha02 : (σ 0).1 ≠ (σ 2).1 := fun h => by have := σ.injective (Fin.ext h); simp at this
  have ha12 : (σ 1).1 ≠ (σ 2).1 := fun h => by have := σ.injective (Fin.ext h); simp at this
  have hxy' := Fin.val_ne_of_ne hxy; have hxz' := Fin.val_ne_of_ne hxz; have hyz' := Fin.val_ne_of_ne hyz
  have h0' : (σ 0).1 = x.1 := congrArg Fin.val h0
  have := (σ 1).2; have := (σ 2).2; have := x.2; have := y.2; have := z.2
  rcases (show ((σ 1).1 = y.1 ∧ (σ 2).1 = z.1) ∨ ((σ 1).1 = z.1 ∧ (σ 2).1 = y.1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

open Classical in
/-- **Lemma 3.1** (`m = 5` 3-point continuation bound): for any 5 points in general position
and any target 3-turn word `t`, at most `2` of the `6` continuations realize `t`. -/
theorem lemma_3_1_three_point_cont_le_two (Q : Fin 5 → ℝ × ℝ) (hQ : InGeneralPosition Q)
    (t : Fin 3 → Turn) :
    (Finset.univ.filter (ValidBlockCont Q t)).card ≤ 2 := by
  set F := Finset.univ.filter (ValidBlockCont Q t)
  have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin 3) => σ 0) (F : Set (Equiv.Perm (Fin 3))) := by
    intro σ₁ hσ₁ σ₂ hσ₂ h0
    dsimp only at h0
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
    by_contra hne
    rcases perm3_swap_of_eq0_ne h0 hne with ⟨hs1, hs2⟩
    have ht1 := hσ₁ 2; have ht2 := hσ₂ 2
    change planarTurn (Q (shift2 (σ₁ 0))) (Q (shift2 (σ₁ 1))) (Q (shift2 (σ₁ 2))) = t 2 at ht1
    change planarTurn (Q (shift2 (σ₂ 0))) (Q (shift2 (σ₂ 1))) (Q (shift2 (σ₂ 2))) = t 2 at ht2
    rw [← h0, hs1, hs2] at ht2
    have hab : shift2 (σ₁ 0) ≠ shift2 (σ₁ 1) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
    have hbc : shift2 (σ₁ 1) ≠ shift2 (σ₁ 2) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
    have hac : shift2 (σ₁ 0) ≠ shift2 (σ₁ 2) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
    rw [planarTurn_of_neg_orient (hQ.2 _ _ _ hab hbc hac) (wb_orient2D_swap23 _ _ _), ht1] at ht2
    exact flipTurn_ne_self _ ht2
  have hcard_img : (F.image (fun σ => σ 0)).card = F.card := Finset.card_image_of_injOn hinj
  by_contra hgt
  have hle3 : (F.image (fun σ => σ 0)).card ≤ 3 := by
    calc (F.image (fun σ => σ 0)).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := by simp
  have himg_univ : F.image (fun σ => σ 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp; omega)
  have hex (x : Fin 3) : ∃ σ : Equiv.Perm (Fin 3), ValidBlockCont Q t σ ∧ σ 0 = x := by
    have hx : x ∈ F.image (fun σ => σ 0) := by rw [himg_univ]; exact Finset.mem_univ x
    rcases Finset.mem_image.mp hx with ⟨σ, hσ, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ; exact ⟨σ, hσ, rfl⟩
  rcases hex 0 with ⟨σ₀, hσ₀, h00⟩
  rcases hex 1 with ⟨σ₁, hσ₁, h10⟩
  rcases hex 2 with ⟨σ₂, hσ₂, h20⟩
  have hor234 : orient2D (Q 2) (Q 3) (Q 4) ≠ 0 := hQ.2 2 3 4 (by decide) (by decide) (by decide)
  have hp2 : 0 < turnSign (t 0) * orient2D (Q 0) (Q 1) (Q 2) := by
    have h := hσ₀ 0; change planarTurn (Q 0) (Q 1) (Q (shift2 (σ₀ 0))) = t 0 at h; rw [h00] at h
    exact (planarTurn_eq_iff_pos (hQ.2 0 1 2 (by decide) (by decide) (by decide)) (t 0)).mp h
  have hp3 : 0 < turnSign (t 0) * orient2D (Q 0) (Q 1) (Q 3) := by
    have h := hσ₁ 0; change planarTurn (Q 0) (Q 1) (Q (shift2 (σ₁ 0))) = t 0 at h; rw [h10] at h
    exact (planarTurn_eq_iff_pos (hQ.2 0 1 3 (by decide) (by decide) (by decide)) (t 0)).mp h
  have hp4 : 0 < turnSign (t 0) * orient2D (Q 0) (Q 1) (Q 4) := by
    have h := hσ₂ 0; change planarTurn (Q 0) (Q 1) (Q (shift2 (σ₂ 0))) = t 0 at h; rw [h20] at h
    exact (planarTurn_eq_iff_pos (hQ.2 0 1 4 (by decide) (by decide) (by decide)) (t 0)).mp h
  have hturn12 (σ : Equiv.Perm (Fin 3)) (hσ : ValidBlockCont Q t σ)
      (a b c : Fin 3) (ha : σ 0 = a) (hb : σ 1 = b) (hc : σ 2 = c)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      0 < turnSign (t 1) * orient2D (Q 1) (Q (shift2 a)) (Q (shift2 b)) ∧
      0 < turnSign (t 2) * orient2D (Q (shift2 a)) (Q (shift2 b)) (Q (shift2 c)) := by
    have h1 := hσ 1; change planarTurn (Q 1) (Q (shift2 (σ 0))) (Q (shift2 (σ 1))) = t 1 at h1; rw [ha, hb] at h1
    have h2 := hσ 2; change planarTurn (Q (shift2 (σ 0))) (Q (shift2 (σ 1))) (Q (shift2 (σ 2))) = t 2 at h2
    rw [ha, hb, hc] at h2
    have hab' : shift2 a ≠ shift2 b := fun h => hab (shift2_inj h)
    have hbc' : shift2 b ≠ shift2 c := fun h => hbc (shift2_inj h)
    have hac' : shift2 a ≠ shift2 c := fun h => hac (shift2_inj h)
    exact ⟨(planarTurn_eq_iff_pos (hQ.2 1 _ _ (one_ne_shift2 a) hab' (one_ne_shift2 b)) (t 1)).mp h1,
           (planarTurn_eq_iff_pos (hQ.2 _ _ _ hab' hbc' hac') (t 2)).mp h2⟩
  have hts_ne : turnSign (t 2) ≠ 0 := by unfold turnSign; cases t 2 <;> norm_num
  rcases lt_trichotomy 0 (turnSign (t 2) * orient2D (Q 2) (Q 3) (Q 4)) with hs_pos | hs_zero | hs_neg
  · have h0_12 : σ₀ 1 = 1 ∧ σ₀ 2 = 2 := by
      rcases perm3_cases_of_zero (y := 1) (z := 2) (by decide) (by decide) (by decide) h00 with h | h
      · exact h
      · rcases hturn12 σ₀ hσ₀ 0 2 1 h00 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 2) (Q 4) (Q 3) at ht2'; rw [wb_orient2D_swap23] at ht2'; linarith
    have h1_20 : σ₁ 1 = 2 ∧ σ₁ 2 = 0 := by
      rcases perm3_cases_of_zero (y := 2) (z := 0) (by decide) (by decide) (by decide) h10 with h | h
      · exact h
      · rcases hturn12 σ₁ hσ₁ 1 0 2 h10 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 3) (Q 2) (Q 4) at ht2'; rw [wb_orient2D_swap12] at ht2'; linarith
    have h2_01 : σ₂ 1 = 0 ∧ σ₂ 2 = 1 := by
      rcases perm3_cases_of_zero (y := 0) (z := 1) (by decide) (by decide) (by decide) h20 with h | h
      · exact h
      · rcases hturn12 σ₂ hσ₂ 2 1 0 h20 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 4) (Q 3) (Q 2) at ht2'; rw [wb_orient2D_rev] at ht2'; linarith
    exact no_cyclic_three_cycle hp2 hp3 hp4
      (hturn12 σ₀ hσ₀ 0 1 2 h00 h0_12.1 h0_12.2 (by decide) (by decide) (by decide)).1
      (hturn12 σ₁ hσ₁ 1 2 0 h10 h1_20.1 h1_20.2 (by decide) (by decide) (by decide)).1
      (hturn12 σ₂ hσ₂ 2 0 1 h20 h2_01.1 h2_01.2 (by decide) (by decide) (by decide)).1
  · exact mul_ne_zero hts_ne hor234 hs_zero.symm
  · have h0_21 : σ₀ 1 = 2 ∧ σ₀ 2 = 1 := by
      rcases perm3_cases_of_zero (y := 2) (z := 1) (by decide) (by decide) (by decide) h00 with h | h
      · exact h
      · rcases hturn12 σ₀ hσ₀ 0 1 2 h00 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 2) (Q 3) (Q 4) at ht2'; linarith
    have h2_10 : σ₂ 1 = 1 ∧ σ₂ 2 = 0 := by
      rcases perm3_cases_of_zero (y := 1) (z := 0) (by decide) (by decide) (by decide) h20 with h | h
      · exact h
      · rcases hturn12 σ₂ hσ₂ 2 0 1 h20 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 4) (Q 2) (Q 3) at ht2'; rw [wb_orient2D_cyclic2] at ht2'; linarith
    have h1_02 : σ₁ 1 = 0 ∧ σ₁ 2 = 2 := by
      rcases perm3_cases_of_zero (y := 0) (z := 2) (by decide) (by decide) (by decide) h10 with h | h
      · exact h
      · rcases hturn12 σ₁ hσ₁ 1 2 0 h10 h.1 h.2 (by decide) (by decide) (by decide) with ⟨_, ht2'⟩
        change 0 < turnSign (t 2) * orient2D (Q 3) (Q 4) (Q 2) at ht2'
        rw [← wb_orient2D_cyclic (Q 2) (Q 3) (Q 4)] at ht2'; linarith
    exact no_cyclic_three_cycle hp2 hp4 hp3
      (hturn12 σ₀ hσ₀ 0 2 1 h00 h0_21.1 h0_21.2 (by decide) (by decide) (by decide)).1
      (hturn12 σ₂ hσ₂ 2 1 0 h20 h2_10.1 h2_10.2 (by decide) (by decide) (by decide)).1
      (hturn12 σ₁ hσ₁ 1 0 2 h10 h1_02.1 h1_02.2 (by decide) (by decide) (by decide)).1

/-! #### `Fin 4` Tournament `decide` Lemmas for Lemma 3.2 -/

/-- Tournament on `Fin 4` encoded by its 6 upper-triangle edge bits `e : Fin 64`. -/
def fin4TournAdj (e : Fin 64) (u v : Fin 4) : Bool :=
  if u.1 = 0 ∧ v.1 = 1 then e.1.testBit 0
  else if u.1 = 1 ∧ v.1 = 0 then !e.1.testBit 0
  else if u.1 = 0 ∧ v.1 = 2 then e.1.testBit 1
  else if u.1 = 2 ∧ v.1 = 0 then !e.1.testBit 1
  else if u.1 = 0 ∧ v.1 = 3 then e.1.testBit 2
  else if u.1 = 3 ∧ v.1 = 0 then !e.1.testBit 2
  else if u.1 = 1 ∧ v.1 = 2 then e.1.testBit 3
  else if u.1 = 2 ∧ v.1 = 1 then !e.1.testBit 3
  else if u.1 = 1 ∧ v.1 = 3 then e.1.testBit 4
  else if u.1 = 3 ∧ v.1 = 1 then !e.1.testBit 4
  else if u.1 = 2 ∧ v.1 = 3 then e.1.testBit 5
  else if u.1 = 3 ∧ v.1 = 2 then !e.1.testBit 5
  else false

/-- Out-degree of vertex `u : Fin 4` in the tournament `e : Fin 64`. -/
def fin4TournOutDeg (e : Fin 64) (u : Fin 4) : ℕ :=
  (if fin4TournAdj e u 0 then 1 else 0) +
  (if fin4TournAdj e u 1 then 1 else 0) +
  (if fin4TournAdj e u 2 then 1 else 0) +
  (if fin4TournAdj e u 3 then 1 else 0)

/-- Exhaustive `Fin 4` tournament theorem (`64` tournaments): every 3-cycle-free tournament
on `Fin 4` has a vertex of out-degree `3`. -/
theorem fin4_acyclic_tournament_has_outDeg_three :
    ∀ e : Fin 64,
      (∀ a b c : Fin 4, !(fin4TournAdj e a b && fin4TournAdj e b c && fin4TournAdj e c a)) →
      ∃ x : Fin 4, fin4TournOutDeg e x = 3 := by
  decide

lemma fin4TournAdj_irrefl : ∀ (e : Fin 64) (u : Fin 4), fin4TournAdj e u u = false := by
  decide

lemma fin4_min2_sum_le_five_of_outDeg_three :
    ∀ (e : Fin 64) (x : Fin 4), fin4TournOutDeg e x = 3 →
      min 2 (fin4TournOutDeg e 0) + min 2 (fin4TournOutDeg e 1) +
      min 2 (fin4TournOutDeg e 2) + min 2 (fin4TournOutDeg e 3) ≤ 5 := by
  decide

lemma fin4_erase_sum_le_five_of_no_dominated_three_cycle :
    ∀ (e : Fin 64) (d : Fin 4),
      (∀ a b c : Fin 4,
        !(fin4TournAdj e a b && fin4TournAdj e b c && fin4TournAdj e c a &&
          fin4TournAdj e a d && fin4TournAdj e b d && fin4TournAdj e c d)) →
      (if (0 : Fin 4) = d then 0 else min 2 (fin4TournOutDeg e 0)) +
      (if (1 : Fin 4) = d then 0 else min 2 (fin4TournOutDeg e 1)) +
      (if (2 : Fin 4) = d then 0 else min 2 (fin4TournOutDeg e 2)) +
      (if (3 : Fin 4) = d then 0 else min 2 (fin4TournOutDeg e 3)) ≤ 5 := by
  decide

def packTourn6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0),
   by split_ifs <;> omega⟩

lemma packTourn6_bits :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let e := packTourn6 b0 b1 b2 b3 b4 b5
      fin4TournAdj e 0 1 = b0 ∧ fin4TournAdj e 1 0 = !b0 ∧
      fin4TournAdj e 0 2 = b1 ∧ fin4TournAdj e 2 0 = !b1 ∧
      fin4TournAdj e 0 3 = b2 ∧ fin4TournAdj e 3 0 = !b2 ∧
      fin4TournAdj e 1 2 = b3 ∧ fin4TournAdj e 2 1 = !b3 ∧
      fin4TournAdj e 1 3 = b4 ∧ fin4TournAdj e 3 1 = !b4 ∧
      fin4TournAdj e 2 3 = b5 ∧ fin4TournAdj e 3 2 = !b5 := by
  decide

lemma perm4_swap_of_eq01_ne {σ₁ σ₂ : Equiv.Perm (Fin 4)}
    (h0 : σ₁ 0 = σ₂ 0) (h1 : σ₁ 1 = σ₂ 1) (hne : σ₁ ≠ σ₂) :
    σ₂ 2 = σ₁ 3 ∧ σ₂ 3 = σ₁ 2 := by
  have h0v : (σ₁ 0).1 = (σ₂ 0).1 := congrArg Fin.val h0
  have h1v : (σ₁ 1).1 = (σ₂ 1).1 := congrArg Fin.val h1
  have hdiff : (σ₁ 2).1 ≠ (σ₂ 2).1 ∨ (σ₁ 3).1 ≠ (σ₂ 3).1 := by
    by_contra hall; apply hne; ext j
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 by have := j.2; omega) with hj0 | hj1 | hj2 | hj3
    · have : j = 0 := Fin.ext hj0; subst this; exact h0v
    · have : j = 1 := Fin.ext hj1; subst this; exact h1v
    · have : j = 2 := Fin.ext hj2; subst this; omega
    · have : j = 3 := Fin.ext hj3; subst this; omega
  have ha01 : (σ₁ 0).1 ≠ (σ₁ 1).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha02 : (σ₁ 0).1 ≠ (σ₁ 2).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha03 : (σ₁ 0).1 ≠ (σ₁ 3).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha12 : (σ₁ 1).1 ≠ (σ₁ 2).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha13 : (σ₁ 1).1 ≠ (σ₁ 3).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have ha23 : (σ₁ 2).1 ≠ (σ₁ 3).1 := fun h => by have := σ₁.injective (Fin.ext h); simp at this
  have hb01 : (σ₂ 0).1 ≠ (σ₂ 1).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb02 : (σ₂ 0).1 ≠ (σ₂ 2).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb03 : (σ₂ 0).1 ≠ (σ₂ 3).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb12 : (σ₂ 1).1 ≠ (σ₂ 2).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb13 : (σ₂ 1).1 ≠ (σ₂ 3).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have hb23 : (σ₂ 2).1 ≠ (σ₂ 3).1 := fun h => by have := σ₂.injective (Fin.ext h); simp at this
  have := (σ₁ 0).2; have := (σ₁ 1).2; have := (σ₁ 2).2; have := (σ₁ 3).2
  have := (σ₂ 0).2; have := (σ₂ 1).2; have := (σ₂ 2).2; have := (σ₂ 3).2
  constructor <;> apply Fin.ext <;> omega

def expand4 (x : Fin 4) (j : Fin 3) : Fin 4 :=
  ⟨if j.1 < x.1 then j.1 else j.1 + 1, by have := x.2; have := j.2; split_ifs <;> omega⟩

def shrink4 (x y : Fin 4) : Fin 3 :=
  ⟨if y.1 < x.1 then y.1 else y.1 - 1, by have := x.2; have := y.2; split_ifs <;> omega⟩

lemma expand4_ne (x : Fin 4) (j : Fin 3) : expand4 x j ≠ x := by
  intro h; have hv := congrArg Fin.val h; dsimp [expand4] at hv
  have := x.2; have := j.2; split_ifs at hv <;> omega

lemma shrink4_expand4 (x : Fin 4) (j : Fin 3) : shrink4 x (expand4 x j) = j := by
  ext; dsimp [shrink4, expand4]; have := x.2; have := j.2; split_ifs <;> omega

lemma expand4_shrink4 (x y : Fin 4) (hy : y ≠ x) : expand4 x (shrink4 x y) = y := by
  ext; dsimp [shrink4, expand4]; have := x.2; have := y.2; have := Fin.val_ne_of_ne hy; split_ifs <;> omega

def idx5 (x : Fin 4) (k : Fin 5) : Fin 6 :=
  if k.1 = 0 then ⟨1, by omega⟩
  else if k.1 = 1 then shift2 x
  else shift2 (expand4 x ⟨k.1 - 2, by have := k.2; omega⟩)

lemma idx5_injective (x : Fin 4) : Function.Injective (idx5 x) := by
  intro a b hab
  have := a.2; have := b.2
  unfold idx5 at hab
  by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
  · exact Fin.ext (by omega)
  · rw [wb_ite_true ha0, wb_ite_false hb0] at hab
    by_cases hb1 : b.1 = 1
    · rw [wb_ite_true hb1] at hab; exact False.elim (one_ne_shift2 x hab)
    · rw [wb_ite_false hb1] at hab; exact False.elim (one_ne_shift2 _ hab)
  · rw [wb_ite_false ha0, wb_ite_true hb0] at hab
    by_cases ha1 : a.1 = 1
    · rw [wb_ite_true ha1] at hab; exact False.elim (one_ne_shift2 x hab.symm)
    · rw [wb_ite_false ha1] at hab; exact False.elim (one_ne_shift2 _ hab.symm)
  · rw [wb_ite_false ha0, wb_ite_false hb0] at hab
    by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
    · exact Fin.ext (by omega)
    · rw [wb_ite_true ha1, wb_ite_false hb1] at hab
      exact False.elim (expand4_ne x _ (shift2_inj hab.symm))
    · rw [wb_ite_false ha1, wb_ite_true hb1] at hab
      exact False.elim (expand4_ne x _ (shift2_inj hab))
    · rw [wb_ite_false ha1, wb_ite_false hb1] at hab
      have hexp := congrArg (shrink4 x) (shift2_inj hab)
      rw [shrink4_expand4, shrink4_expand4] at hexp
      have hv := congrArg Fin.val hexp; dsimp at hv
      exact Fin.ext (by omega)

def shrinkPerm4 {x : Fin 4} (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = x) : Equiv.Perm (Fin 3) where
  toFun j := shrink4 x (σ ⟨j.1 + 1, by have := j.2; omega⟩)
  invFun j := ⟨(σ.symm (expand4 x j)).1 - 1, by have := (σ.symm (expand4 x j)).2; omega⟩
  left_inv j := by
    have hne : σ ⟨j.1 + 1, by have := j.2; omega⟩ ≠ x := fun h => by
      have := σ.injective (h.trans hσ0.symm)
      have hv := congrArg Fin.val this; dsimp at hv; omega
    apply Fin.ext; dsimp only
    rw [expand4_shrink4 x _ hne, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv j := by
    have hne0 : σ.symm (expand4 x j) ≠ 0 := fun h => by
      have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ0] at this; exact expand4_ne x j this
    have h0v := Fin.val_ne_of_ne hne0
    have hlt := (σ.symm (expand4 x j)).2
    apply Fin.ext; dsimp only
    have hidx : (⟨(σ.symm (expand4 x j)).1 - 1 + 1, by omega⟩ : Fin 4) = σ.symm (expand4 x j) := by
      ext; dsimp; omega
    rw [hidx, Equiv.apply_symm_apply, shrink4_expand4]

lemma idx5_blockExtIdx_shrinkPerm4 {x : Fin 4} (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = x)
    (k : ℕ) (hk : k < 5) :
    idx5 x (blockExtIdx (shrinkPerm4 σ hσ0) ⟨k, hk⟩) = blockExtIdx σ ⟨k + 1, by omega⟩ := by
  by_cases hk2 : 2 ≤ k
  · unfold blockExtIdx
    rw [wb_dite_true hk2, wb_dite_true (by omega : 2 ≤ k + 1)]
    unfold idx5
    have hne0 : ¬ ((shift2 ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩)).1 = 0) := by
      change ¬ (2 + ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩).1 = 0); omega
    have hne1 : ¬ ((shift2 ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩)).1 = 1) := by
      change ¬ (2 + ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩).1 = 1); omega
    rw [wb_ite_false hne0, wb_ite_false hne1]
    congr 1
    have hsub : (⟨(shift2 ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩)).1 - 2, by
        have := (shift2 ((shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩)).2; omega⟩ : Fin 3) =
        (shrinkPerm4 σ hσ0) ⟨k - 2, by omega⟩ := by
      ext; dsimp [shift2]; omega
    rw [hsub]; dsimp [shrinkPerm4]
    have hne : σ ⟨k - 2 + 1, by omega⟩ ≠ x := fun h => by
      have := σ.injective (h.trans hσ0.symm)
      have hv := congrArg Fin.val this; dsimp at hv; omega
    rw [expand4_shrink4 x _ hne]; congr 1; ext; dsimp; omega
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · apply Fin.ext; unfold blockExtIdx idx5; simp
    · apply Fin.ext; unfold blockExtIdx idx5; simp [hσ0, shift2]

lemma univ_fin4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

open Classical in
/-- **Lemma 3.2** (`m = 6` 4-point continuation bound): for any 6 points in general position
and any target 4-turn word `t`, at most `5` of the `24` continuations realize `t`. -/
theorem lemma_3_2_four_point_cont_le_five (Q : Fin 6 → ℝ × ℝ) (hQ : InGeneralPosition Q)
    (t : Fin 4 → Turn) :
    (Finset.univ.filter (ValidBlockCont Q t)).card ≤ 5 := by
  set F := Finset.univ.filter (ValidBlockCont Q t)
  let b0 := decide (planarTurn (Q 1) (Q (shift2 (0 : Fin 4))) (Q (shift2 (1 : Fin 4))) = t 1)
  let b1 := decide (planarTurn (Q 1) (Q (shift2 (0 : Fin 4))) (Q (shift2 (2 : Fin 4))) = t 1)
  let b2 := decide (planarTurn (Q 1) (Q (shift2 (0 : Fin 4))) (Q (shift2 (3 : Fin 4))) = t 1)
  let b3 := decide (planarTurn (Q 1) (Q (shift2 (1 : Fin 4))) (Q (shift2 (2 : Fin 4))) = t 1)
  let b4 := decide (planarTurn (Q 1) (Q (shift2 (1 : Fin 4))) (Q (shift2 (3 : Fin 4))) = t 1)
  let b5 := decide (planarTurn (Q 1) (Q (shift2 (2 : Fin 4))) (Q (shift2 (3 : Fin 4))) = t 1)
  let e := packTourn6 b0 b1 b2 b3 b4 b5
  have hbits := packTourn6_bits b0 b1 b2 b3 b4 b5
  have hadj_iff (u v : Fin 4) (huv : u ≠ v) :
      fin4TournAdj e u v = true ↔ planarTurn (Q 1) (Q (shift2 u)) (Q (shift2 v)) = t 1 := by
    have hor_vu (x y : Fin 4) (hxy : x ≠ y) :
        ¬ (planarTurn (Q 1) (Q (shift2 x)) (Q (shift2 y)) = t 1) ↔
        planarTurn (Q 1) (Q (shift2 y)) (Q (shift2 x)) = t 1 := by
      have hxy6 : shift2 y ≠ shift2 x := fun h => hxy.symm (shift2_inj h)
      have hor := hQ.2 1 (shift2 y) (shift2 x) (one_ne_shift2 y) hxy6 (one_ne_shift2 x)
      rw [planarTurn_of_neg_orient hor (wb_orient2D_swap23 (Q 1) (Q (shift2 y)) (Q (shift2 x)))]
      cases planarTurn (Q 1) (Q (shift2 y)) (Q (shift2 x)) <;> cases t 1 <;> decide
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by have := u.2; simp only [Fin.ext_iff]; omega
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by have := v.2; simp only [Fin.ext_iff]; omega
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · rw [hbits.1]; exact decide_eq_true_iff
    · rw [hbits.2.2.1]; exact decide_eq_true_iff
    · rw [hbits.2.2.2.2.1]; exact decide_eq_true_iff
    · rw [hbits.2.1, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 0 1 (by decide)
    · exact False.elim (huv rfl)
    · rw [hbits.2.2.2.2.2.2.1]; exact decide_eq_true_iff
    · rw [hbits.2.2.2.2.2.2.2.2.1]; exact decide_eq_true_iff
    · rw [hbits.2.2.2.1, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 0 2 (by decide)
    · rw [hbits.2.2.2.2.2.2.2.1, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 1 2 (by decide)
    · exact False.elim (huv rfl)
    · rw [hbits.2.2.2.2.2.2.2.2.2.2.1]; exact decide_eq_true_iff
    · rw [hbits.2.2.2.2.2.1, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 0 3 (by decide)
    · rw [hbits.2.2.2.2.2.2.2.2.2.1, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 1 3 (by decide)
    · rw [hbits.2.2.2.2.2.2.2.2.2.2.2, Bool.not_eq_true', decide_eq_false_iff_not]; exact hor_vu 2 3 (by decide)
    · exact False.elim (huv rfl)
  let Fx : Fin 4 → Finset (Equiv.Perm (Fin 4)) := fun x => F.filter (fun σ => σ 0 = x)
  have hF_sum : F.card = (Fx 0).card + (Fx 1).card + (Fx 2).card + (Fx 3).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin 4) => σ 0) (s := F) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [univ_fin4] at hfib
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton] at hfib
    change F.card = (Fx 0).card + ((Fx 1).card + ((Fx 2).card + (Fx 3).card)) at hfib; omega
  let mask : Fin 4 → Bool := fun x => decide (planarTurn (Q 0) (Q 1) (Q (shift2 x)) = t 0)
  have hFx_bound (x : Fin 4) : (Fx x).card ≤ if mask x then min 2 (fin4TournOutDeg e x) else 0 := by
    by_cases hmx : mask x = true
    · rw [wb_ite_true hmx, le_min_iff]; constructor
      · let Qx : Fin 5 → ℝ × ℝ := fun k => Q (idx5 x k)
        have hQx : InGeneralPosition Qx := ⟨fun a b h => idx5_injective x (hQ.1 h),
          fun a b c hab hbc hac => hQ.2 _ _ _ (fun h => hab (idx5_injective x h))
            (fun h => hbc (idx5_injective x h)) (fun h => hac (idx5_injective x h))⟩
        let tx : Fin 3 → Turn := fun j => t ⟨j.1 + 1, by have := j.2; omega⟩
        let mapFx : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 3) := fun σ =>
          if h0 : σ 0 = x then shrinkPerm4 σ h0 else 1
        have hmap_mem : ∀ σ ∈ Fx x,
            mapFx σ ∈ (Finset.univ.filter (ValidBlockCont Qx tx) : Set (Equiv.Perm (Fin 3))) := by
          intro σ hσ
          have hσF : ValidBlockCont Q t σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσ0 : σ 0 = x := (Finset.mem_filter.mp hσ).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmap_eq : mapFx σ = shrinkPerm4 σ hσ0 := wb_dite_true hσ0
          intro j; have := j.2; dsimp only [Qx, tx]
          change planarTurn (Q (idx5 x (blockExtIdx (mapFx σ) ⟨j.1, by omega⟩)))
              (Q (idx5 x (blockExtIdx (mapFx σ) ⟨j.1 + 1, by omega⟩)))
              (Q (idx5 x (blockExtIdx (mapFx σ) ⟨j.1 + 2, by omega⟩))) = t ⟨j.1 + 1, by omega⟩
          rw [hmap_eq, idx5_blockExtIdx_shrinkPerm4 σ hσ0 j.1 (by omega),
              idx5_blockExtIdx_shrinkPerm4 σ hσ0 (j.1 + 1) (by omega),
              idx5_blockExtIdx_shrinkPerm4 σ hσ0 (j.1 + 2) (by omega)]
          exact hσF ⟨j.1 + 1, by omega⟩
        have hmap_inj : Set.InjOn mapFx (Fx x : Set (Equiv.Perm (Fin 4))) := by
          intro σ₁ hσ₁ σ₂ hσ₂ heq
          simp only [Finset.mem_coe] at hσ₁ hσ₂
          have h10 : σ₁ 0 = x := (Finset.mem_filter.mp hσ₁).2
          have h20 : σ₂ 0 = x := (Finset.mem_filter.mp hσ₂).2
          rw [show mapFx σ₁ = shrinkPerm4 σ₁ h10 from wb_dite_true h10,
              show mapFx σ₂ = shrinkPerm4 σ₂ h20 from wb_dite_true h20] at heq
          ext k; have := k.2
          by_cases hk0 : k.1 = 0
          · have : k = 0 := Fin.ext hk0; subst this; rw [h10, h20]
          · let j : Fin 3 := ⟨k.1 - 1, by omega⟩
            have hj_eq := congrArg (fun τ : Equiv.Perm (Fin 3) => expand4 x (τ j)) heq
            dsimp [shrinkPerm4] at hj_eq
            have hne1 : σ₁ ⟨j.1 + 1, by omega⟩ ≠ x := fun h => by
              have hv := congrArg Fin.val (σ₁.injective (h.trans h10.symm)); dsimp [j] at hv; omega
            have hne2 : σ₂ ⟨j.1 + 1, by omega⟩ ≠ x := fun h => by
              have hv := congrArg Fin.val (σ₂.injective (h.trans h20.symm)); dsimp [j] at hv; omega
            rw [expand4_shrink4 x _ hne1, expand4_shrink4 x _ hne2] at hj_eq
            rw [show (⟨j.1 + 1, by omega⟩ : Fin 4) = k by ext; dsimp [j]; omega] at hj_eq
            exact congrArg Fin.val hj_eq
        exact le_trans (Finset.card_le_card_of_injOn mapFx hmap_mem hmap_inj)
          (lemma_3_1_three_point_cont_le_two Qx hQx tx)
      · let outSet := (Finset.univ : Finset (Fin 4)).filter (fun y => fin4TournAdj e x y)
        have hout_card : outSet.card = fin4TournOutDeg e x := by
          rw [Finset.card_filter, univ_fin4]
          simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
            Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
            Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
          unfold fin4TournOutDeg; omega
        rw [← hout_card]
        refine Finset.card_le_card_of_injOn (fun σ => σ 1) ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_coe, outSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hσF : ValidBlockCont Q t σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσ0 : σ 0 = x := (Finset.mem_filter.mp hσ).2
          rw [hadj_iff x (σ 1) (fun h => by have := σ.injective (hσ0.trans h); simp at this)]
          have ht1 := hσF 1
          change planarTurn (Q 1) (Q (shift2 (σ 0))) (Q (shift2 (σ 1))) = t 1 at ht1; rwa [hσ0] at ht1
        · intro σ₁ hσ₁ σ₂ hσ₂ h1_eq
          dsimp only at h1_eq
          simp only [Finset.mem_coe] at hσ₁ hσ₂
          have h10 : σ₁ 0 = x := (Finset.mem_filter.mp hσ₁).2
          have h20 : σ₂ 0 = x := (Finset.mem_filter.mp hσ₂).2
          have hσ1F : ValidBlockCont Q t σ₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₁).1).2
          have hσ2F : ValidBlockCont Q t σ₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₂).1).2
          by_contra hne
          rcases perm4_swap_of_eq01_ne (h10.trans h20.symm) h1_eq hne with ⟨hs2, hs3⟩
          have ht1 := hσ1F 3; have ht2 := hσ2F 3
          change planarTurn (Q (shift2 (σ₁ 1))) (Q (shift2 (σ₁ 2))) (Q (shift2 (σ₁ 3))) = t 3 at ht1
          change planarTurn (Q (shift2 (σ₂ 1))) (Q (shift2 (σ₂ 2))) (Q (shift2 (σ₂ 3))) = t 3 at ht2
          rw [← h1_eq, hs2, hs3] at ht2
          have hab : shift2 (σ₁ 1) ≠ shift2 (σ₁ 2) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
          have hbc : shift2 (σ₁ 2) ≠ shift2 (σ₁ 3) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
          have hac : shift2 (σ₁ 1) ≠ shift2 (σ₁ 3) := fun h => by have := σ₁.injective (shift2_inj h); simp at this
          rw [planarTurn_of_neg_orient (hQ.2 _ _ _ hab hbc hac) (wb_orient2D_swap23 _ _ _), ht1] at ht2
          exact flipTurn_ne_self _ ht2
    · rw [wb_ite_false hmx, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ hσ0
      have ht0 := (Finset.mem_filter.mp hσ).2 0
      change planarTurn (Q 0) (Q 1) (Q (shift2 (σ 0))) = t 0 at ht0; rw [hσ0] at ht0
      exact hmx (decide_eq_true ht0)
  have hadj_pos (u v : Fin 4) (h : fin4TournAdj e u v = true) :
      0 < turnSign (t 1) * orient2D (Q 1) (Q (shift2 u)) (Q (shift2 v)) := by
    have huv : u ≠ v := fun heq => by subst heq; rw [fin4TournAdj_irrefl] at h; cases h
    exact (planarTurn_eq_iff_pos (hQ.2 1 _ _ (one_ne_shift2 u) (fun h0 => huv (shift2_inj h0))
      (one_ne_shift2 v)) (t 1)).mp ((hadj_iff u v huv).mp h)
  by_cases hall_mask : mask 0 = true ∧ mask 1 = true ∧ mask 2 = true ∧ mask 3 = true
  · have hmask_pos (u : Fin 4) (hm : mask u = true) :
        0 < turnSign (t 0) * orient2D (Q 0) (Q 1) (Q (shift2 u)) :=
      (planarTurn_eq_iff_pos (hQ.2 0 1 (shift2 u) (by decide) (one_ne_shift2 u) (zero_ne_shift2 u)) (t 0)).mp
        (of_decide_eq_true hm)
    have hmask_all (u : Fin 4) : mask u = true := by
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by have := u.2; simp only [Fin.ext_iff]; omega) with
        rfl | rfl | rfl | rfl
      · exact hall_mask.1
      · exact hall_mask.2.1
      · exact hall_mask.2.2.1
      · exact hall_mask.2.2.2
    have hno3 : ∀ a b c : Fin 4, !(fin4TournAdj e a b && fin4TournAdj e b c && fin4TournAdj e c a) := by
      intro a b c
      cases hab : fin4TournAdj e a b
      · rfl
      · cases hbc : fin4TournAdj e b c
        · rfl
        · cases hca : fin4TournAdj e c a
          · rfl
          · exact False.elim (no_cyclic_three_cycle
              (hmask_pos a (hmask_all a)) (hmask_pos b (hmask_all b)) (hmask_pos c (hmask_all c))
              (hadj_pos a b hab) (hadj_pos b c hbc) (hadj_pos c a hca))
    rcases fin4_acyclic_tournament_has_outDeg_three e hno3 with ⟨xstar, hxstar⟩
    have hsum5 := fin4_min2_sum_le_five_of_outDeg_three e xstar hxstar
    have hb0 := hFx_bound 0; rw [wb_ite_true hall_mask.1] at hb0
    have hb1 := hFx_bound 1; rw [wb_ite_true hall_mask.2.1] at hb1
    have hb2 := hFx_bound 2; rw [wb_ite_true hall_mask.2.2.1] at hb2
    have hb3 := hFx_bound 3; rw [wb_ite_true hall_mask.2.2.2] at hb3
    omega
  · have hex_d : ∃ d : Fin 4, mask d ≠ true := by
      by_contra hnone; apply hall_mask
      exact ⟨by by_contra h; exact hnone ⟨0, h⟩, by by_contra h; exact hnone ⟨1, h⟩,
             by by_contra h; exact hnone ⟨2, h⟩, by by_contra h; exact hnone ⟨3, h⟩⟩
    rcases hex_d with ⟨d, hd_false⟩
    have hno_dom3 : ∀ a b c : Fin 4,
        !(fin4TournAdj e a b && fin4TournAdj e b c && fin4TournAdj e c a &&
          fin4TournAdj e a d && fin4TournAdj e b d && fin4TournAdj e c d) := by
      intro a b c
      cases hab : fin4TournAdj e a b
      · rfl
      · cases hbc : fin4TournAdj e b c
        · rfl
        · cases hca : fin4TournAdj e c a
          · rfl
          · cases had : fin4TournAdj e a d
            · rfl
            · cases hbd : fin4TournAdj e b d
              · rfl
              · cases hcd : fin4TournAdj e c d
                · rfl
                · have pad := hadj_pos a d had; have pbd := hadj_pos b d hbd; have pcd := hadj_pos c d hcd
                  rw [← wb_orient2D_cyclic (Q (shift2 d)) (Q 1) (Q (shift2 a))] at pad
                  rw [← wb_orient2D_cyclic (Q (shift2 d)) (Q 1) (Q (shift2 b))] at pbd
                  rw [← wb_orient2D_cyclic (Q (shift2 d)) (Q 1) (Q (shift2 c))] at pcd
                  exact False.elim (no_cyclic_three_cycle pad pbd pcd
                    (hadj_pos a b hab) (hadj_pos b c hbc) (hadj_pos c a hca))
    have hsum5 := fin4_erase_sum_le_five_of_no_dominated_three_cycle e d hno_dom3
    have hle_d (u : Fin 4) : (Fx u).card ≤ if u = d then 0 else min 2 (fin4TournOutDeg e u) := by
      by_cases hud : u = d
      · subst hud; rw [wb_ite_true rfl]; have hb := hFx_bound u; rwa [wb_ite_false hd_false] at hb
      · rw [wb_ite_false hud]; have hb := hFx_bound u
        by_cases hmu : mask u = true
        · rwa [wb_ite_true hmu] at hb
        · rw [wb_ite_false hmu] at hb; omega
    have l0 := hle_d 0; have l1 := hle_d 1; have l2 := hle_d 2; have l3 := hle_d 3
    omega

/-! ### Section 3: Double-Counting Block Induction & Universal Frequency Upper Bounds -/

/-- Prefix turning-code match of length `m ≤ n - 2`. -/
def MatchesPrefix {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn)
    (m : ℕ) (hm : m ≤ n - 2) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i < m),
    planarTurn (S (π ⟨i, by omega⟩)) (S (π ⟨i + 1, by omega⟩)) (S (π ⟨i + 2, by omega⟩)) =
      w ⟨i, by omega⟩

open Classical in
noncomputable def prefixFreq {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn)
    (m : ℕ) (hm : m ≤ n - 2) : ℕ :=
  (Finset.univ.filter (MatchesPrefix S w m hm)).card

open Classical in
lemma prefixFreq_zero {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn)
    (h0 : 0 ≤ n - 2) : prefixFreq S w 0 h0 = n.factorial := by
  unfold prefixFreq
  have huniv : Finset.univ.filter (MatchesPrefix S w 0 h0) = Finset.univ := by
    ext π; simp [MatchesPrefix]
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma prefixFreq_full {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) :
    prefixFreq S w (n - 2) le_rfl = gpFreq S w := by
  unfold prefixFreq gpFreq
  congr 1; ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩

lemma prefixFreq_anti {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ n - 2) :
    prefixFreq S w m₂ hm₂ ≤ prefixFreq S w m₁ (le_trans h12 hm₂) := by
  unfold prefixFreq
  refine Finset.card_le_card fun π hπ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
  exact fun i hi => hπ i (lt_of_lt_of_le hi h12)

def embedBlockFun (m b n : ℕ) (hmb : m + 2 + b ≤ n) (σ : Equiv.Perm (Fin b))
    (x : Fin n) : Fin n :=
  if hx : m + 2 ≤ x.1 ∧ x.1 < m + 2 + b then
    ⟨m + 2 + (σ ⟨x.1 - (m + 2), by have := hx; omega⟩).1, by
      have := (σ ⟨x.1 - (m + 2), by have := hx; omega⟩).2; omega⟩
  else x

lemma embedBlockFun_symm_cancel (m b n : ℕ) (hmb : m + 2 + b ≤ n)
    (σ : Equiv.Perm (Fin b)) (x : Fin n) :
    embedBlockFun m b n hmb σ.symm (embedBlockFun m b n hmb σ x) = x := by
  unfold embedBlockFun
  by_cases hx : m + 2 ≤ x.1 ∧ x.1 < m + 2 + b
  · rw [wb_dite_true hx]
    have hx' : m + 2 ≤ m + 2 + (σ ⟨x.1 - (m + 2), by omega⟩).1 ∧
        m + 2 + (σ ⟨x.1 - (m + 2), by omega⟩).1 < m + 2 + b := by
      have := (σ ⟨x.1 - (m + 2), by omega⟩).2; omega
    dsimp only
    rw [wb_dite_true hx']
    have hsub : (⟨m + 2 + (σ ⟨x.1 - (m + 2), by omega⟩).1 - (m + 2), by omega⟩ : Fin b) =
        σ ⟨x.1 - (m + 2), by omega⟩ := by ext; dsimp; omega
    apply Fin.ext; dsimp only
    rw [hsub, Equiv.symm_apply_apply]; dsimp only; omega
  · rw [wb_dite_false hx, wb_dite_false hx]

def embedBlockPerm (m b n : ℕ) (hmb : m + 2 + b ≤ n)
    (σ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin n) where
  toFun := embedBlockFun m b n hmb σ
  invFun := embedBlockFun m b n hmb σ.symm
  left_inv := embedBlockFun_symm_cancel m b n hmb σ
  right_inv x := by simpa using embedBlockFun_symm_cancel m b n hmb σ.symm x

open Classical in
lemma prefixFreq_step_block {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) {m b c : ℕ} (hb : 1 ≤ b) (hm : m + b ≤ n - 2)
    (hbound : ∀ (Q : Fin (b + 2) → ℝ × ℝ), InGeneralPosition Q → ∀ t : Fin b → Turn,
      (Finset.univ.filter (ValidBlockCont Q t)).card ≤ c) :
    prefixFreq S w (m + b) hm * b.factorial ≤ prefixFreq S w m (by omega) * c := by
  have hmb : m + 2 + b ≤ n := by omega
  have hiff (π₀ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin b)) :
      MatchesPrefix S w (m + b) hm (π₀ * embedBlockPerm m b n hmb σ) ↔
      MatchesPrefix S w m (by omega) π₀ ∧
      ValidBlockCont (fun k : Fin (b + 2) => S (π₀ ⟨m + k.1, by have := k.2; omega⟩))
        (fun j : Fin b => w ⟨m + j.1, by have := j.2; omega⟩) σ := by
    have hval_lt (x : ℕ) (hx : x < m + 2) (hxn : x < n) :
        (π₀ * embedBlockPerm m b n hmb σ) ⟨x, hxn⟩ = π₀ ⟨x, hxn⟩ := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, embedBlockPerm, Equiv.coe_fn_mk,
        embedBlockFun]
      rw [wb_dite_false (show ¬ (m + 2 ≤ x ∧ x < m + 2 + b) by omega)]
    have hval_at (x k : ℕ) (hxk : x = m + k) (hk : k < b + 2) (hxn : x < n) :
        (π₀ * embedBlockPerm m b n hmb σ) ⟨x, hxn⟩ =
        π₀ ⟨m + (blockExtIdx σ ⟨k, hk⟩).1, by
          have := (blockExtIdx σ ⟨k, hk⟩).2; omega⟩ := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, embedBlockPerm, Equiv.coe_fn_mk]
      congr 1
      apply Fin.ext
      dsimp only
      unfold embedBlockFun blockExtIdx
      by_cases hk2 : 2 ≤ k
      · have hin : m + 2 ≤ (⟨x, hxn⟩ : Fin n).1 ∧ (⟨x, hxn⟩ : Fin n).1 < m + 2 + b := by
          dsimp; omega
        have hk2' : 2 ≤ (⟨k, hk⟩ : Fin (b + 2)).1 := hk2
        rw [wb_dite_true hin, wb_dite_true hk2']
        dsimp only [shift2]
        have hsub : (⟨x - (m + 2), by omega⟩ : Fin b) = ⟨k - 2, by omega⟩ := by
          ext; dsimp; omega
        rw [hsub]; omega
      · have hnot : ¬ (m + 2 ≤ (⟨x, hxn⟩ : Fin n).1 ∧ (⟨x, hxn⟩ : Fin n).1 < m + 2 + b) := by
          dsimp; omega
        have hk2' : ¬ (2 ≤ (⟨k, hk⟩ : Fin (b + 2)).1) := hk2
        rw [wb_dite_false hnot, wb_dite_false hk2']
        dsimp only
        omega
    constructor
    · intro hfull
      refine ⟨fun i hi => ?_, fun j => ?_⟩
      · have h := hfull i (by omega)
        rwa [hval_lt i (by omega), hval_lt (i + 1) (by omega), hval_lt (i + 2) (by omega)] at h
      · have := j.2
        have h := hfull (m + j.1) (by omega)
        rw [hval_at (m + j.1) j.1 rfl (by omega),
            hval_at (m + j.1 + 1) (j.1 + 1) (by omega) (by omega),
            hval_at (m + j.1 + 2) (j.1 + 2) (by omega) (by omega)] at h
        exact h
    · rintro ⟨hpre, hcont⟩ i hi
      by_cases him : i < m
      · rw [hval_lt i (by omega), hval_lt (i + 1) (by omega), hval_lt (i + 2) (by omega)]
        exact hpre i him
      · let j : Fin b := ⟨i - m, by omega⟩
        have := j.2
        rw [hval_at i j.1 (by dsimp [j]; omega) (by omega),
            hval_at (i + 1) (j.1 + 1) (by dsimp [j]; omega) (by omega),
            hval_at (i + 2) (j.1 + 2) (by dsimp [j]; omega) (by omega),
            show w ⟨i, by omega⟩ = w ⟨m + j.1, by omega⟩ by congr 1; ext; dsimp [j]; omega]
        exact hcont j
  let indicator (π₀ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin b)) : ℕ :=
    if MatchesPrefix S w (m + b) hm (π₀ * embedBlockPerm m b n hmb σ) then 1 else 0
  have hsum_sigma :
      (∑ σ : Equiv.Perm (Fin b), ∑ π₀ : Equiv.Perm (Fin n), indicator π₀ σ) =
      prefixFreq S w (m + b) hm * b.factorial := by
    have dinner (σ : Equiv.Perm (Fin b)) :
        (∑ π₀ : Equiv.Perm (Fin n), indicator π₀ σ) = prefixFreq S w (m + b) hm := by
      have heq := Fintype.sum_equiv (Equiv.mulRight (embedBlockPerm m b n hmb σ))
        (fun π₀ => indicator π₀ σ) (fun π => if MatchesPrefix S w (m + b) hm π then 1 else 0)
        (fun _ => rfl)
      rw [heq]; unfold prefixFreq; rw [Finset.card_filter]
    simp only [dinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm]
  have hsum_pi :
      (∑ π₀ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin b), indicator π₀ σ) ≤
      prefixFreq S w m (by omega) * c := by
    have hinner_le (π₀ : Equiv.Perm (Fin n)) :
        (∑ σ : Equiv.Perm (Fin b), indicator π₀ σ) ≤
        if MatchesPrefix S w m (by omega) π₀ then c else 0 := by
      by_cases hpre : MatchesPrefix S w m (by omega) π₀
      · rw [wb_ite_true hpre]
        let Q : Fin (b + 2) → ℝ × ℝ := fun k => S (π₀ ⟨m + k.1, by have := k.2; omega⟩)
        let t : Fin b → Turn := fun j => w ⟨m + j.1, by have := j.2; omega⟩
        have hQ : InGeneralPosition Q := by
          have hinj_idx : Function.Injective
              (fun k : Fin (b + 2) => π₀ ⟨m + k.1, by have := k.2; omega⟩) := by
            intro u v huv; have hv := congrArg Fin.val (π₀.injective huv); dsimp at hv
            exact Fin.ext (by omega)
          exact ⟨fun u v h => hinj_idx (hS.1 h), fun u v z huv hvz huz =>
            hS.2 _ _ _ (fun h => huv (hinj_idx h)) (fun h => hvz (hinj_idx h))
              (fun h => huz (hinj_idx h))⟩
        have hrew : (∑ σ : Equiv.Perm (Fin b), indicator π₀ σ) =
            (Finset.univ.filter (ValidBlockCont Q t)).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp only [indicator]; rw [if_congr (hiff π₀ σ) rfl rfl]; simp [hpre, Q, t]
        rw [hrew]; exact hbound Q hQ t
      · rw [wb_ite_false hpre]
        have hzero : (∑ σ : Equiv.Perm (Fin b), indicator π₀ σ) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          dsimp only [indicator]
          exact wb_ite_false (fun hfull => hpre ((hiff π₀ σ).mp hfull).1)
        omega
    calc (∑ π₀ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin b), indicator π₀ σ)
        ≤ ∑ π₀ : Equiv.Perm (Fin n),
            if MatchesPrefix S w m (by omega) π₀ then c else 0 :=
          wb_sum_le_sum Finset.univ _ _ fun π₀ _ => hinner_le π₀
      _ = (∑ π₀ : Equiv.Perm (Fin n),
            if MatchesPrefix S w m (by omega) π₀ then 1 else 0) * c := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun π₀ _ => ?_; split_ifs <;> simp
      _ = prefixFreq S w m (by omega) * c := by unfold prefixFreq; rw [Finset.card_filter]
  rw [← hsum_sigma, Finset.sum_comm]; exact hsum_pi

lemma prefixFreq_step2 {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) {m : ℕ} (hm : m + 2 ≤ n - 2) :
    prefixFreq S w (m + 2) hm * 2 ≤ prefixFreq S w m (by omega) := by
  have h := prefixFreq_step_block S hS w (b := 2) (c := 1) (by omega) hm block2_cont_card_le_one
  rwa [show (2 : ℕ).factorial = 2 from rfl, mul_one] at h

lemma prefixFreq_step3 {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) {m : ℕ} (hm : m + 3 ≤ n - 2) :
    prefixFreq S w (m + 3) hm * 3 ≤ prefixFreq S w m (by omega) := by
  have h := prefixFreq_step_block S hS w (b := 3) (c := 2) (by omega) hm
    lemma_3_1_three_point_cont_le_two
  rw [show (3 : ℕ).factorial = 6 from rfl] at h; omega

lemma prefixFreq_step4 {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) {m : ℕ} (hm : m + 4 ≤ n - 2) :
    prefixFreq S w (m + 4) hm * 24 ≤ prefixFreq S w m (by omega) * 5 := by
  have h := prefixFreq_step_block S hS w (b := 4) (c := 5) (by omega) hm
    lemma_3_2_four_point_cont_le_five
  rwa [show (4 : ℕ).factorial = 24 from rfl] at h

lemma prefixFreq_three_blocks {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) : ∀ k : ℕ, (hk : 3 * k ≤ n - 2) →
      prefixFreq S w (3 * k) hk * 3 ^ k ≤ n.factorial
  | 0, hk => by simp [prefixFreq_zero]
  | k + 1, hk => by
      have ih := prefixFreq_three_blocks S hS w k (by omega)
      have hstep := prefixFreq_step3 S hS w (m := 3 * k) (by omega)
      have hpf : prefixFreq S w (3 * (k + 1)) hk = prefixFreq S w (3 * k + 3) (by omega) := by
        congr 1
      calc prefixFreq S w (3 * (k + 1)) hk * 3 ^ (k + 1)
          = (prefixFreq S w (3 * k + 3) (by omega) * 3) * 3 ^ k := by rw [hpf, pow_succ]; ring
        _ ≤ prefixFreq S w (3 * k) (by omega) * 3 ^ k := Nat.mul_le_mul_right _ hstep
        _ ≤ n.factorial := ih

lemma prefixFreq_four_blocks {n : ℕ} (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S)
    (w : Fin (n - 2) → Turn) : ∀ q : ℕ, (hq : 4 * q ≤ n - 2) →
      prefixFreq S w (4 * q) hq * 24 ^ q ≤ n.factorial * 5 ^ q
  | 0, hq => by simp [prefixFreq_zero]
  | q + 1, hq => by
      have ih := prefixFreq_four_blocks S hS w q (by omega)
      have hstep := prefixFreq_step4 S hS w (m := 4 * q) (by omega)
      have hpf : prefixFreq S w (4 * (q + 1)) hq = prefixFreq S w (4 * q + 4) (by omega) := by
        congr 1
      calc prefixFreq S w (4 * (q + 1)) hq * 24 ^ (q + 1)
          = (prefixFreq S w (4 * q + 4) (by omega) * 24) * 24 ^ q := by rw [hpf, pow_succ]; ring
        _ ≤ (prefixFreq S w (4 * q) (by omega) * 5) * 24 ^ q := Nat.mul_le_mul_right _ hstep
        _ = (prefixFreq S w (4 * q) (by omega) * 24 ^ q) * 5 := by ring
        _ ≤ (n.factorial * 5 ^ q) * 5 := Nat.mul_le_mul_right _ ih
        _ = n.factorial * 5 ^ (q + 1) := by rw [pow_succ]; ring

/-- **Universal 3-Block Frequency Upper Bound** (exponential base `3^(1/3) ≈ 1.442250`):
`gpFreq S w * 3 ^ ((n - 2) / 3) ≤ n!` for all `n ≥ 4` and `InGeneralPosition S`. -/
theorem universal_three_block_freq_le {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w * 3 ^ ((n - 2) / 3) ≤ n.factorial := by
  let _ := hn
  set k := (n - 2) / 3
  have hk : 3 * k ≤ n - 2 := Nat.mul_div_le (n - 2) 3
  have hmono : gpFreq S w ≤ prefixFreq S w (3 * k) hk := by
    rw [← prefixFreq_full S w]; exact prefixFreq_anti S w hk le_rfl
  exact le_trans (Nat.mul_le_mul_right _ hmono) (prefixFreq_three_blocks S hS w k hk)

/-- **Universal 4-Block Frequency Upper Bound** (exponential base `(24/5)^(1/4) ≈ 1.480166`):
`gpFreq S w * 24 ^ ((n - 2) / 4) ≤ n! * 5 ^ ((n - 2) / 4)` for all `n ≥ 4` and `InGeneralPosition S`. -/
theorem universal_four_block_freq_le {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w * 24 ^ ((n - 2) / 4) ≤ n.factorial * 5 ^ ((n - 2) / 4) := by
  let _ := hn
  set q := (n - 2) / 4
  have hq : 4 * q ≤ n - 2 := Nat.mul_div_le (n - 2) 4
  have hmono : gpFreq S w ≤ prefixFreq S w (4 * q) hq := by
    rw [← prefixFreq_full S w]; exact prefixFreq_anti S w hq le_rfl
  exact le_trans (Nat.mul_le_mul_right _ hmono) (prefixFreq_four_blocks S hS w q hq)

/-- **Refined Universal 4-Block Remainder Bound**:
for `4 ≤ n`, `q = (n - 2) / 4`, and `r = (n - 2) % 4`, bounds `gpFreq S w` by `n!` times
`(5 / 24) ^ q` (`r = 0`), `(5 / 24) ^ (q - 1) / 6` (`r = 1`, where `4 ≤ n` implies `1 ≤ q`),
`(5 / 24) ^ q / 2` (`r = 2`), and `(5 / 24) ^ q / 3` (`r = 3`). -/
theorem universal_four_block_freq_refined {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    let q := (n - 2) / 4
    let r := (n - 2) % 4
    (r = 0 → gpFreq S w * 24 ^ q ≤ n.factorial * 5 ^ q) ∧
    (r = 1 → gpFreq S w * (6 * 24 ^ (q - 1)) ≤ n.factorial * 5 ^ (q - 1) ∧
             gpFreq S w * 24 ^ (q - 1) ≤ n.factorial * 5 ^ (q - 1) / 6) ∧
    (r = 2 → gpFreq S w * (2 * 24 ^ q) ≤ n.factorial * 5 ^ q ∧
             gpFreq S w * 24 ^ q ≤ n.factorial * 5 ^ q / 2) ∧
    (r = 3 → gpFreq S w * (3 * 24 ^ q) ≤ n.factorial * 5 ^ q ∧
             gpFreq S w * 24 ^ q ≤ n.factorial * 5 ^ q / 3) := by
  dsimp only
  set q := (n - 2) / 4; set r := (n - 2) % 4
  have hdiv : 4 * q + r = n - 2 := Nat.div_add_mod (n - 2) 4
  refine ⟨fun _ => universal_four_block_freq_le hn S hS w, ?_, ?_, ?_⟩
  · intro hr1
    have hbase := prefixFreq_four_blocks S hS w (q - 1) (by omega)
    have hs3 := prefixFreq_step3 S hS w (m := 4 * (q - 1)) (by omega)
    have hs2 := prefixFreq_step2 S hS w (m := 4 * (q - 1) + 3) (by omega)
    have hpf : gpFreq S w = prefixFreq S w (4 * (q - 1) + 3 + 2) (by omega) := by
      rw [← prefixFreq_full S w]; congr 1; omega
    have hmain : gpFreq S w * (6 * 24 ^ (q - 1)) ≤ n.factorial * 5 ^ (q - 1) := by
      calc gpFreq S w * (6 * 24 ^ (q - 1))
          = ((prefixFreq S w (4 * (q - 1) + 3 + 2) (by omega) * 2) * 3) * 24 ^ (q - 1) := by
            rw [hpf]; ring
        _ ≤ (prefixFreq S w (4 * (q - 1) + 3) (by omega) * 3) * 24 ^ (q - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs2)
        _ ≤ prefixFreq S w (4 * (q - 1)) (by omega) * 24 ^ (q - 1) :=
            Nat.mul_le_mul_right _ hs3
        _ ≤ n.factorial * 5 ^ (q - 1) := hbase
    exact ⟨hmain, Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)⟩
  · intro hr2
    have hbase := prefixFreq_four_blocks S hS w q (by omega)
    have hs2 := prefixFreq_step2 S hS w (m := 4 * q) (by omega)
    have hpf : gpFreq S w = prefixFreq S w (4 * q + 2) (by omega) := by
      rw [← prefixFreq_full S w]; congr 1; omega
    have hmain : gpFreq S w * (2 * 24 ^ q) ≤ n.factorial * 5 ^ q := by
      calc gpFreq S w * (2 * 24 ^ q)
          = (prefixFreq S w (4 * q + 2) (by omega) * 2) * 24 ^ q := by rw [hpf]; ring
        _ ≤ prefixFreq S w (4 * q) (by omega) * 24 ^ q := Nat.mul_le_mul_right _ hs2
        _ ≤ n.factorial * 5 ^ q := hbase
    exact ⟨hmain, Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)⟩
  · intro hr3
    have hbase := prefixFreq_four_blocks S hS w q (by omega)
    have hs3 := prefixFreq_step3 S hS w (m := 4 * q) (by omega)
    have hpf : gpFreq S w = prefixFreq S w (4 * q + 3) (by omega) := by
      rw [← prefixFreq_full S w]; congr 1; omega
    have hmain : gpFreq S w * (3 * 24 ^ q) ≤ n.factorial * 5 ^ q := by
      calc gpFreq S w * (3 * 24 ^ q)
          = (prefixFreq S w (4 * q + 3) (by omega) * 3) * 24 ^ q := by rw [hpf]; ring
        _ ≤ prefixFreq S w (4 * q) (by omega) * 24 ^ q := Nat.mul_le_mul_right _ hs3
        _ ≤ n.factorial * 5 ^ q := hbase
    exact ⟨hmain, Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)⟩

/-! ### Section 4: Path Reversal, Odd-`n` Zigzag, and Walsh-Fourier Symmetry (`3 ≤ n ≤ 7`) -/

def revPermFun (n : ℕ) (x : Fin n) : Fin n :=
  ⟨n - 1 - x.1, by have := x.2; omega⟩

lemma revPermFun_involutive (n : ℕ) (x : Fin n) :
    revPermFun n (revPermFun n x) = x := by
  ext; dsimp [revPermFun]; have := x.2; omega

/-- Order-reversing permutation `i ↦ n - 1 - i` on `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := revPermFun n
  invFun := revPermFun n
  left_inv := revPermFun_involutive n
  right_inv := revPermFun_involutive n

lemma turningCode_mul_revPerm {n : ℕ} (hn : 3 ≤ n)
    {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S) (π : Equiv.Perm (Fin n)) :
    turningCode S (π * revPerm n) = revCompCode (turningCode S π) := by
  let _ := hn
  funext i; have hi := i.2
  rw [turningCode_apply S (π * revPerm n) i (by omega) (by omega) (by omega)]
  unfold revCompCode
  let j : Fin (n - 2) := ⟨n - 2 - 1 - i.1, Nat.lt_of_le_of_lt
    (Nat.sub_le (n - 2 - 1) i.1) (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩
  change planarTurn (S ((π * revPerm n) ⟨i.1, by omega⟩))
      (S ((π * revPerm n) ⟨i.1 + 1, by omega⟩)) (S ((π * revPerm n) ⟨i.1 + 2, by omega⟩)) =
    flipTurn (turningCode S π j)
  rw [turningCode_apply S π j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, revPerm, Equiv.coe_fn_mk, revPermFun]
  have hj2 : (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨j.1 + 2, by dsimp [j]; omega⟩ := by
    ext; dsimp [j]; omega
  have hj1 : (⟨n - 1 - (i.1 + 1), by omega⟩ : Fin n) = ⟨j.1 + 1, by dsimp [j]; omega⟩ := by
    ext; dsimp [j]; omega
  have hj0 : (⟨n - 1 - (i.1 + 2), by omega⟩ : Fin n) = ⟨j.1, by dsimp [j]; omega⟩ := by
    ext; dsimp [j]; omega
  rw [hj2, hj1, hj0]
  have hne01 : π ⟨j.1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 1, by dsimp [j]; omega⟩ := fun h => by
    have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
  have hne12 : π ⟨j.1 + 1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 2, by dsimp [j]; omega⟩ := fun h => by
    have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
  have hne02 : π ⟨j.1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 2, by dsimp [j]; omega⟩ := fun h => by
    have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
  exact planarTurn_of_neg_orient (hS.2 _ _ _ hne01 hne12 hne02) (wb_orient2D_rev _ _ _)

lemma revCompCode_involutive {k : ℕ} (w : Fin k → Turn) : revCompCode (revCompCode w) = w := by
  funext i; have := i.2; unfold revCompCode; rw [flipTurn_flipTurn]; congr 1; ext; dsimp; omega

open Classical in
/-- **Path-Reversal Identity**: reversing every directed spanning path bijects realizations of `w`
onto realizations of `revCompCode w` on any general-position point set (`n ≥ 3`). -/
theorem gpFreq_revCompCode {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (revCompCode w) := by
  unfold gpFreq
  refine Finset.card_bij (fun π _ => π * revPerm n) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [turningCode_mul_revPerm hn hS π, hπ]
  · exact fun _ _ _ _ heq => mul_right_cancel heq
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨π * revPerm n, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [turningCode_mul_revPerm hn hS, hπ, revCompCode_involutive]
    · ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply, revPerm, Equiv.coe_fn_mk,
        revPermFun_involutive]

/-- **Odd-`n` Zigzag Symmetry**: on every odd general-position point set (`n = 2m + 1 ≥ 3`),
`LRLR...L` and `RLRL...R` have identical spanning-path frequencies. -/
theorem gpFreq_zigzag_odd_eq_comp (m : ℕ) (hm : 1 ≤ m)
    (S : Fin (2 * m + 1) → ℝ × ℝ) (hS : InGeneralPosition S) :
    gpFreq S (zigzagCode (2 * m + 1)) = gpFreq S (compCode (zigzagCode (2 * m + 1))) := by
  have hrc : revCompCode (zigzagCode (2 * m + 1)) = compCode (zigzagCode (2 * m + 1)) := by
    funext i; have := i.2; unfold revCompCode compCode zigzagCode; dsimp only
    rw [show (2 * m + 1 - 2 - 1 - i.1) % 2 = i.1 % 2 by omega]
  rw [← hrc]; exact gpFreq_revCompCode (by omega) S hS _

/-! #### Walsh-Fourier Sign-Flip Involutions on `Equiv.Perm (Fin n)` -/

@[simp]
lemma turnZ_flipTurn (t : Turn) : turnZ (flipTurn t) = -turnZ t := by
  cases t <;> rfl

lemma one_add_turnZ_mul (a b : Turn) :
    1 + turnZ a * turnZ b = if a = b then (2 : ℤ) else 0 := by
  cases a <;> cases b <;> rfl

lemma walshCoeff_eq_zero_of_neg_perm {n : ℕ} {S : Fin n → ℝ × ℝ}
    {I : Finset (Fin (n - 2))} (τ : Equiv.Perm (Fin n))
    (hneg : ∀ π : Equiv.Perm (Fin n),
      (∏ i ∈ I, turnZ (turningCode S (π * τ) i)) =
        -(∏ i ∈ I, turnZ (turningCode S π i))) :
    walshCoeff S I = 0 := by
  have hsum : walshCoeff S I =
      ∑ π : Equiv.Perm (Fin n), ∏ i ∈ I, turnZ (turningCode S (π * τ) i) := by
    unfold walshCoeff
    exact (Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)).symm
  simp only [hneg, Finset.sum_neg_distrib] at hsum
  change walshCoeff S I = -walshCoeff S I at hsum; omega

/-- Left-boundary isolation involution: if `i₀ ∈ I` and every other `j ∈ I` satisfies
`i₀ + 2 ≤ j`, then the transposition `(i₀, i₀ + 1)` negates the `i₀` factor and fixes all
others, forcing `walshCoeff S I = 0`. -/
theorem walshCoeff_eq_zero_of_left_isolated {n : ℕ} {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} {i₀ : Fin (n - 2)} (hi₀ : i₀ ∈ I)
    (hiso : ∀ j ∈ I, j ≠ i₀ → i₀.1 + 2 ≤ j.1) :
    walshCoeff S I = 0 := by
  have hi0_lt := i₀.2
  let u0 : Fin n := ⟨i₀.1, by omega⟩
  let u1 : Fin n := ⟨i₀.1 + 1, by omega⟩
  let u2 : Fin n := ⟨i₀.1 + 2, by omega⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap u0 u1
  refine walshCoeff_eq_zero_of_neg_perm τ fun π => ?_
  rw [← Finset.mul_prod_erase I _ hi₀, ← Finset.mul_prod_erase I _ hi₀]
  have hflip0 : turnZ (turningCode S (π * τ) i₀) = -turnZ (turningCode S π i₀) := by
    rw [turningCode_apply S (π * τ) i₀ (by omega) (by omega) (by omega),
        turningCode_apply S π i₀ (by omega) (by omega) (by omega)]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hs0 : τ u0 = u1 := Equiv.swap_apply_left u0 u1
    have hs1 : τ u1 = u0 := Equiv.swap_apply_right u0 u1
    have hs2 : τ u2 = u2 := Equiv.swap_apply_of_ne_of_ne
      (fun h => by have hv := congrArg Fin.val h; dsimp [u0, u2] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp [u1, u2] at hv; omega)
    change turnZ (planarTurn (S (π (τ u0))) (S (π (τ u1))) (S (π (τ u2)))) =
      -turnZ (planarTurn (S (π u0)) (S (π u1)) (S (π u2)))
    rw [hs0, hs1, hs2]
    have h01 : π u0 ≠ π u1 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [u0, u1] at hv; omega
    have h12 : π u1 ≠ π u2 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [u1, u2] at hv; omega
    have h02 : π u0 ≠ π u2 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [u0, u2] at hv; omega
    rw [planarTurn_of_neg_orient (hS.2 _ _ _ h01 h12 h02) (wb_orient2D_swap12 _ _ _), turnZ_flipTurn]
  have hrest :
      (∏ j ∈ I.erase i₀, turnZ (turningCode S (π * τ) j)) =
      (∏ j ∈ I.erase i₀, turnZ (turningCode S π j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt := j.2
    rcases Finset.mem_erase.mp hj with ⟨hjne, hjI⟩
    have hge := hiso j hjI hjne
    have hfix (d : ℕ) (hd : j.1 + d < n) : τ ⟨j.1 + d, hd⟩ = ⟨j.1 + d, hd⟩ := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
        (intro h; have hv := congrArg Fin.val h; dsimp [u0, u1] at hv; omega)
    congr 1
    rw [turningCode_apply S (π * τ) j (by omega) (by omega) (by omega),
        turningCode_apply S π j (by omega) (by omega) (by omega)]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show (⟨j.1, by omega⟩ : Fin n) = ⟨j.1 + 0, by omega⟩ from rfl,
        hfix 0 (by omega), hfix 1 (by omega), hfix 2 (by omega)]
  rw [hflip0, hrest, neg_mul]

/-- Right-boundary isolation involution: if `i₁ ∈ I` and every other `j ∈ I` satisfies
`j + 2 ≤ i₁`, then the transposition `(i₁ + 1, i₁ + 2)` negates the `i₁` factor and fixes
all others, forcing `walshCoeff S I = 0`. -/
theorem walshCoeff_eq_zero_of_right_isolated {n : ℕ} {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} {i₁ : Fin (n - 2)} (hi₁ : i₁ ∈ I)
    (hiso : ∀ j ∈ I, j ≠ i₁ → j.1 + 2 ≤ i₁.1) :
    walshCoeff S I = 0 := by
  have hi1_lt := i₁.2
  let v0 : Fin n := ⟨i₁.1, by omega⟩
  let v1 : Fin n := ⟨i₁.1 + 1, by omega⟩
  let v2 : Fin n := ⟨i₁.1 + 2, by omega⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap v1 v2
  refine walshCoeff_eq_zero_of_neg_perm τ fun π => ?_
  rw [← Finset.mul_prod_erase I _ hi₁, ← Finset.mul_prod_erase I _ hi₁]
  have hflip1 : turnZ (turningCode S (π * τ) i₁) = -turnZ (turningCode S π i₁) := by
    rw [turningCode_apply S (π * τ) i₁ (by omega) (by omega) (by omega),
        turningCode_apply S π i₁ (by omega) (by omega) (by omega)]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hs0 : τ v0 = v0 := Equiv.swap_apply_of_ne_of_ne
      (fun h => by have hv := congrArg Fin.val h; dsimp [v0, v1] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp [v0, v2] at hv; omega)
    have hs1 : τ v1 = v2 := Equiv.swap_apply_left v1 v2
    have hs2 : τ v2 = v1 := Equiv.swap_apply_right v1 v2
    change turnZ (planarTurn (S (π (τ v0))) (S (π (τ v1))) (S (π (τ v2)))) =
      -turnZ (planarTurn (S (π v0)) (S (π v1)) (S (π v2)))
    rw [hs0, hs1, hs2]
    have h01 : π v0 ≠ π v1 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [v0, v1] at hv; omega
    have h12 : π v1 ≠ π v2 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [v1, v2] at hv; omega
    have h02 : π v0 ≠ π v2 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp [v0, v2] at hv; omega
    rw [planarTurn_of_neg_orient (hS.2 _ _ _ h01 h12 h02) (wb_orient2D_swap23 _ _ _), turnZ_flipTurn]
  have hrest :
      (∏ j ∈ I.erase i₁, turnZ (turningCode S (π * τ) j)) =
      (∏ j ∈ I.erase i₁, turnZ (turningCode S π j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt := j.2
    rcases Finset.mem_erase.mp hj with ⟨hjne, hjI⟩
    have hle := hiso j hjI hjne
    have hfix (d : ℕ) (hd : d ≤ 2) : τ ⟨j.1 + d, by omega⟩ = ⟨j.1 + d, by omega⟩ := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
        (intro h; have hv := congrArg Fin.val h; dsimp [v1, v2] at hv; omega)
    congr 1
    rw [turningCode_apply S (π * τ) j (by omega) (by omega) (by omega),
        turningCode_apply S π j (by omega) (by omega) (by omega)]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show (⟨j.1, by omega⟩ : Fin n) = ⟨j.1 + 0, by omega⟩ from rfl,
        hfix 0 (by omega), hfix 1 (by omega), hfix 2 (by omega)]
  rw [hflip1, hrest, neg_mul]

def subRevFun (n a c : ℕ) (hc : c < n) (x : Fin n) : Fin n :=
  if hx : a ≤ x.1 ∧ x.1 ≤ c then ⟨a + c - x.1, by have := hc; have := hx; omega⟩ else x

lemma subRevFun_involutive (n a c : ℕ) (hc : c < n) (x : Fin n) :
    subRevFun n a c hc (subRevFun n a c hc x) = x := by
  unfold subRevFun
  by_cases hx : a ≤ x.1 ∧ x.1 ≤ c
  · rw [wb_dite_true hx]; dsimp only
    rw [wb_dite_true (show a ≤ a + c - x.1 ∧ a + c - x.1 ≤ c by omega)]; ext; dsimp; omega
  · rw [wb_dite_false hx, wb_dite_false hx]

def subRevPerm (n a c : ℕ) (hc : c < n) : Equiv.Perm (Fin n) where
  toFun := subRevFun n a c hc
  invFun := subRevFun n a c hc
  left_inv := subRevFun_involutive n a c hc
  right_inv := subRevFun_involutive n a c hc

lemma prod_neg_eq_pow {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ x ∈ s, -f x) = (-1 : ℤ) ^ s.card * ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, pow_succ]
    ring

lemma neg_one_pow_odd {k : ℕ} (hk : Odd k) : (-1 : ℤ) ^ k = -1 := by
  rcases hk with ⟨m, rfl⟩
  rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 from rfl, one_pow, one_mul, pow_one]

lemma neg_one_pow_even {k : ℕ} (hk : Even k) : (-1 : ℤ) ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 from rfl, one_pow]

/-- Palindromic odd-block reversal involution: if `Odd I.card` and `I ⊆ [a, b]` is invariant
under `i ↦ a + b - i`, then reversing `[a, b + 2]` negates the product by `(-1)^|I| = -1`,
forcing `walshCoeff S I = 0`. -/
theorem walshCoeff_eq_zero_of_palindromic_odd {n : ℕ} {S : Fin n → ℝ × ℝ}
    (hS : InGeneralPosition S) {I : Finset (Fin (n - 2))} (hodd : Odd I.card)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n - 2)
    (hrange : ∀ i ∈ I, a ≤ i.1 ∧ i.1 ≤ b)
    (hpal : ∀ i : Fin (n - 2), (hi : i ∈ I) →
      (⟨a + b - i.1, by have := hrange i hi; omega⟩ : Fin (n - 2)) ∈ I) :
    walshCoeff S I = 0 := by
  let _ := hab
  have hc : b + 2 < n := by omega
  let τ := subRevPerm n a (b + 2) hc
  refine walshCoeff_eq_zero_of_neg_perm τ fun π => ?_
  have hterm (i : Fin (n - 2)) (hi : i ∈ I) :
      turnZ (turningCode S (π * τ) i) =
      -turnZ (turningCode S π ⟨a + b - i.1, by have := hrange i hi; omega⟩) := by
    have hri := hrange i hi
    let j : Fin (n - 2) := ⟨a + b - i.1, by omega⟩
    rw [turningCode_apply S (π * τ) i (by omega) (by omega) (by omega),
        turningCode_apply S π j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, subRevPerm, Equiv.coe_fn_mk, subRevFun]
    rw [wb_dite_true (by omega : a ≤ i.1 ∧ i.1 ≤ b + 2),
        wb_dite_true (by omega : a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b + 2),
        wb_dite_true (by omega : a ≤ i.1 + 2 ∧ i.1 + 2 ≤ b + 2)]
    have hj2 : (⟨a + (b + 2) - i.1, by omega⟩ : Fin n) = ⟨j.1 + 2, by dsimp [j]; omega⟩ := by
      ext; dsimp [j]; omega
    have hj1 : (⟨a + (b + 2) - (i.1 + 1), by omega⟩ : Fin n) = ⟨j.1 + 1, by dsimp [j]; omega⟩ := by
      ext; dsimp [j]; omega
    have hj0 : (⟨a + (b + 2) - (i.1 + 2), by omega⟩ : Fin n) = ⟨j.1, by dsimp [j]; omega⟩ := by
      ext; dsimp [j]; omega
    rw [hj2, hj1, hj0]
    have h01 : π ⟨j.1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 1, by dsimp [j]; omega⟩ := fun h => by
      have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
    have h12 : π ⟨j.1 + 1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 2, by dsimp [j]; omega⟩ := fun h => by
      have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
    have h02 : π ⟨j.1, by dsimp [j]; omega⟩ ≠ π ⟨j.1 + 2, by dsimp [j]; omega⟩ := fun h => by
      have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
    rw [planarTurn_of_neg_orient (hS.2 _ _ _ h01 h12 h02) (wb_orient2D_rev _ _ _), turnZ_flipTurn]
  have hprod1 :
      (∏ i ∈ I, turnZ (turningCode S (π * τ) i)) =
      ∏ i ∈ I.attach, -turnZ (turningCode S π ⟨a + b - i.1.1, by have := hrange i.1 i.2; omega⟩) := by
    rw [← Finset.prod_attach]; exact Finset.prod_congr rfl fun i _ => hterm i.1 i.2
  rw [hprod1, prod_neg_eq_pow, Finset.card_attach, neg_one_pow_odd hodd, neg_one_mul, neg_inj]
  refine Finset.prod_bij
    (fun (i : {x // x ∈ I}) _ => (⟨a + b - i.1.1, by have := hrange i.1 i.2; omega⟩ : Fin (n - 2)))
    (fun i _ => hpal i.1 i.2)
    (fun i₁ _ i₂ _ heq => by
      have hr1 := hrange i₁.1 i₁.2; have hr2 := hrange i₂.1 i₂.2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Subtype.ext (Fin.ext (by omega)))
    (fun j hj => by
      have hrj := hrange j hj
      let i' : Fin (n - 2) := ⟨a + b - j.1, by omega⟩
      refine ⟨⟨i', hpal j hj⟩, Finset.mem_attach _ _, ?_⟩; ext; dsimp [i']; omega)
    (fun _ _ => rfl)

/-- Universal degree-1 Walsh-Fourier vanishing (`|I| = 1`, all `n ≥ 3`). -/
theorem walshCoeff_card_one_eq_zero {n : ℕ} {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} (hcard : I.card = 1) :
    walshCoeff S I = 0 := by
  rcases Finset.card_eq_one.mp hcard with ⟨i₀, rfl⟩
  refine walshCoeff_eq_zero_of_palindromic_odd hS ⟨0, by simp⟩
    le_rfl i₀.2 (fun i hi => ?_) (fun i hi => ?_)
  · rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl, le_rfl⟩
  · have hi0 : i = i₀ := Finset.mem_singleton.mp hi
    subst hi0; have := i.2
    rw [show (⟨i.1 + i.1 - i.1, by omega⟩ : Fin (n - 2)) = i by ext; dsimp; omega]
    exact Finset.mem_singleton_self i

lemma sort_finset_three {m : ℕ} {I : Finset (Fin m)} (hcard : I.card = 3) :
    ∃ a b c : Fin m, a < b ∧ b < c ∧ I = {a, b, c} := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne hxy with lxy | lxy <;>
    rcases lt_or_gt_of_ne hxz with lxz | lxz <;>
    rcases lt_or_gt_of_ne hyz with lyz | lyz
  · exact ⟨x, y, z, lxy, lyz, rfl⟩
  · exact ⟨x, z, y, lxz, lyz, by rw [Finset.pair_comm y z]⟩
  · exact False.elim (lt_asymm lxz (lt_trans lxy lyz))
  · exact ⟨z, x, y, lxz, lxy, by rw [Finset.pair_comm y z, Finset.insert_comm x z]⟩
  · exact ⟨y, x, z, lxy, lxz, by rw [Finset.insert_comm x y]⟩
  · exact False.elim (lt_asymm lxz (lt_trans lyz lxy))
  · exact ⟨y, z, x, lyz, lxz, by rw [Finset.insert_comm x y, Finset.pair_comm x z]⟩
  · exact ⟨z, y, x, lyz, lxy, by rw [Finset.insert_comm x y, Finset.pair_comm x z, Finset.insert_comm y z]⟩

/-- Universal degree-3 Walsh-Fourier vanishing (`|I| = 3`, all `n ≥ 3`). -/
theorem walshCoeff_card_three_eq_zero {n : ℕ} {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} (hcard : I.card = 3) :
    walshCoeff S I = 0 := by
  rcases sort_finset_three hcard with ⟨a, b, c, hab, hbc, rfl⟩
  have hab' : a.1 < b.1 := hab; have hbc' : b.1 < c.1 := hbc; have hc_lt := c.2
  by_cases hisoL : a.1 + 2 ≤ b.1
  · refine walshCoeff_eq_zero_of_left_isolated hS (i₀ := a) (by simp) fun j hj hjne => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact False.elim (hjne rfl)
    · exact hisoL
    · omega
  · by_cases hisoR : b.1 + 2 ≤ c.1
    · refine walshCoeff_eq_zero_of_right_isolated hS (i₁ := c) (by simp) fun j hj hjne => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · omega
      · exact hisoR
      · exact False.elim (hjne rfl)
    · refine walshCoeff_eq_zero_of_palindromic_odd hS ⟨1, by omega⟩ (by omega : a.1 ≤ c.1) c.2
        (fun j hj => ?_) (fun j hj => ?_)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        rcases hj with rfl | rfl | rfl
        · right; right; ext; dsimp; omega
        · right; left; ext; dsimp; omega
        · left; ext; dsimp; omega

/-- Every odd-degree Walsh-Fourier coefficient vanishes on all general-position sets for `3 ≤ n ≤ 7`. -/
theorem walshCoeff_odd_eq_zero_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} (hodd : Odd I.card) :
    walshCoeff S I = 0 := by
  let _ := hn3
  have hle : I.card ≤ n - 2 := by
    calc I.card ≤ (Finset.univ : Finset (Fin (n - 2))).card := Finset.card_le_univ I
      _ = n - 2 := by simp
  rcases hodd with ⟨t, ht⟩
  rcases (show I.card = 1 ∨ I.card = 3 ∨ I.card = 5 by omega) with h1 | h3 | h5
  · exact walshCoeff_card_one_eq_zero hS h1
  · exact walshCoeff_card_three_eq_zero hS h3
  · have hn_eq : n - 2 = 5 := by omega
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hn_eq, h5])
    rw [hI_univ]
    have hcard_univ : (Finset.univ : Finset (Fin (n - 2))).card = 5 := by simp [hn_eq]
    refine walshCoeff_eq_zero_of_palindromic_odd hS
      ⟨2, by omega⟩ (a := 0) (b := 4) (by omega) (by omega)
      (fun i _ => ⟨Nat.zero_le _, by have := i.2; omega⟩) (fun _ _ => Finset.mem_univ _)

lemma prod_one_add_eq_sum_powerset {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ x ∈ s, (1 + f x)) = ∑ I ∈ s.powerset, ∏ x ∈ I, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hmul : (∑ x ∈ s.powerset, ∏ x_1 ∈ insert a x, f x_1) =
          f a * ∑ x ∈ s.powerset, ∏ x_1 ∈ x, f x_1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        exact Finset.prod_insert fun hmem => ha (Finset.mem_powerset.mp ht hmem)
      rw [hmul]; ring
    · intro t₁ ht₁ t₂ ht₂ heq
      have ha₁ : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
      have ha₂ : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
      have her := congrArg (fun u : Finset α => u.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using her
    · rw [Finset.disjoint_left]; intro t ht_in ht_img
      rcases Finset.mem_image.mp ht_img with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht_in (Finset.mem_insert_self a u))

lemma two_pow_gpFreq_eq_walsh_sum {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) :
    (2 : ℤ) ^ (n - 2) * (gpFreq S w : ℤ) =
      ∑ I : Finset (Fin (n - 2)), (∏ i ∈ I, turnZ (w i)) * walshCoeff S I := by
  classical
  have hpoint (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin (n - 2), (1 + turnZ (turningCode S π i) * turnZ (w i))) =
      if turningCode S π = w then (2 : ℤ) ^ (n - 2) else 0 := by
    by_cases heq : turningCode S π = w
    · rw [wb_ite_true heq]
      have h2 : ∀ i : Fin (n - 2), 1 + turnZ (turningCode S π i) * turnZ (w i) = 2 := by
        intro i; rw [heq, one_add_turnZ_mul, wb_ite_true rfl]
      simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [wb_ite_false heq]
      have hex : ∃ i : Fin (n - 2), turningCode S π i ≠ w i := by
        by_contra hall; exact heq (funext fun i => by by_contra hne; exact hall ⟨i, hne⟩)
      rcases hex with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [one_add_turnZ_mul, wb_ite_false hi₀]
  have hlhs :
      (∑ π : Equiv.Perm (Fin n), ∏ i : Fin (n - 2), (1 + turnZ (turningCode S π i) * turnZ (w i))) =
      (2 : ℤ) ^ (n - 2) * (gpFreq S w : ℤ) := by
    simp only [hpoint]; unfold gpFreq; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_; split_ifs <;> simp
  rw [← hlhs]
  have hexpand (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin (n - 2), (1 + turnZ (turningCode S π i) * turnZ (w i))) =
      ∑ I : Finset (Fin (n - 2)), (∏ i ∈ I, turnZ (w i)) * (∏ i ∈ I, turnZ (turningCode S π i)) := by
    rw [prod_one_add_eq_sum_powerset Finset.univ, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  simp only [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_; unfold walshCoeff; rw [Finset.mul_sum]

/-- **Exact Complement Symmetry for `3 ≤ n ≤ 7`**: on every general-position point set of size
`3 ≤ n ≤ 7`, every turning code `w` has the exact same frequency as its `L ↔ R` complement `compCode w`. -/
theorem gpFreq_compCode_eq_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (compCode w) := by
  have hw1 := two_pow_gpFreq_eq_walsh_sum S w
  have hw2 := two_pow_gpFreq_eq_walsh_sum S (compCode w)
  have hsum_eq :
      (∑ I : Finset (Fin (n - 2)), (∏ i ∈ I, turnZ (w i)) * walshCoeff S I) =
      (∑ I : Finset (Fin (n - 2)), (∏ i ∈ I, turnZ (compCode w i)) * walshCoeff S I) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rcases Nat.even_or_odd I.card with heven | hodd
    · have hcomp : (∏ i ∈ I, turnZ (compCode w i)) = ∏ i ∈ I, turnZ (w i) := by
        unfold compCode; simp only [turnZ_flipTurn]; rw [prod_neg_eq_pow, neg_one_pow_even heven, one_mul]
      rw [hcomp]
    · rw [walshCoeff_odd_eq_zero_of_le_seven hn3 hn7 hS hodd, mul_zero, mul_zero]
  have hmul_eq : (2 : ℤ) ^ (n - 2) * (gpFreq S w : ℤ) = (2 : ℤ) ^ (n - 2) * (gpFreq S (compCode w) : ℤ) := by
    rw [hw1, hw2, hsum_eq]
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (n - 2) := pow_pos (by omega) (n - 2)
  exact Int.ofNat.inj (mul_left_cancel₀ (ne_of_gt hpow_pos) hmul_eq)

/-- **Exact Reversal Symmetry for `3 ≤ n ≤ 7`**: on every general-position point set of size
`3 ≤ n ≤ 7`, every turning code `w` has the exact same frequency as its pure reversal `revCode w`. -/
theorem gpFreq_revCode_eq_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (revCode w) := by
  have hrc : revCompCode (compCode w) = revCode w := by
    funext i; unfold revCompCode compCode revCode; rw [flipTurn_flipTurn]
  rw [gpFreq_compCode_eq_of_le_seven hn3 hn7 S hS w, gpFreq_revCompCode hn3 S hS (compCode w), hrc]

/-! ### Section 5: Sharp `n = 8` Asymmetry Witness (Pruned Kernel Evaluation, Zero `native_decide`) -/

/-- Explicit single-digit integer 8-point set `witnessS8Z : Fin 8 → ℤ × ℤ` realizing
`gpFreq witnessS8 (zigzagCode 8) = 72 ≠ 68 = gpFreq witnessS8 (compCode (zigzagCode 8))`. -/
def witnessS8Z (i : Fin 8) : ℤ × ℤ :=
  if i.1 = 0 then (9, 2)
  else if i.1 = 1 then (3, 0)
  else if i.1 = 2 then (4, 6)
  else if i.1 = 3 then (6, 0)
  else if i.1 = 4 then (0, 1)
  else if i.1 = 5 then (2, 8)
  else if i.1 = 6 then (3, 8)
  else (2, 7)

/-- Real embedding of `witnessS8Z` in `ℝ × ℝ`. -/
def witnessS8 (i : Fin 8) : ℝ × ℝ :=
  ((witnessS8Z i).1, (witnessS8Z i).2)

/-- Exact integer 2D orientation determinant `det(q - p, r - p)`. -/
def orient2DZ (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma orient2D_witnessS8 (i j k : Fin 8) :
    orient2D (witnessS8 i) (witnessS8 j) (witnessS8 k) =
      (orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k) : ℝ) := by
  unfold orient2D witnessS8 orient2DZ; push_cast; ring

lemma witnessS8Z_inj : ∀ i j : Fin 8, i ≠ j → witnessS8Z i ≠ witnessS8Z j := by decide

lemma witnessS8Z_noncollinear :
    ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k →
      orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k) ≠ 0 := by decide

theorem witnessS8_inGeneralPosition : InGeneralPosition witnessS8 := by
  refine ⟨?_, ?_⟩
  · intro i j hij; by_contra hne
    have h1 : ((witnessS8Z i).1 : ℝ) = ((witnessS8Z j).1 : ℝ) := congrArg Prod.fst hij
    have h2 : ((witnessS8Z i).2 : ℝ) = ((witnessS8Z j).2 : ℝ) := congrArg Prod.snd hij
    exact witnessS8Z_inj i j hne (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2))
  · intro i j k hij hjk hik hzero
    rw [orient2D_witnessS8, Int.cast_eq_zero] at hzero
    exact witnessS8Z_noncollinear i j k hij hjk hik hzero

def turnS8Z (i j k : Fin 8) : Turn :=
  if 0 < orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k) then Turn.L else Turn.R

lemma planarTurn_witnessS8_eq (i j k : Fin 8) :
    planarTurn (witnessS8 i) (witnessS8 j) (witnessS8 k) = turnS8Z i j k := by
  unfold planarTurn turnS8Z; rw [orient2D_witnessS8]
  by_cases h : 0 < orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k)
  · rw [wb_ite_true (Int.cast_pos.mpr h), wb_ite_true h]
  · rw [wb_ite_false (fun hc => h (Int.cast_pos.mp hc)), wb_ite_false h]

structure Tuple8 where
  v0 : Fin 8
  v1 : Fin 8
  v2 : Fin 8
  v3 : Fin 8
  v4 : Fin 8
  v5 : Fin 8
  v6 : Fin 8
  v7 : Fin 8
  deriving DecidableEq

def funOfTuple8 (t : Tuple8) (i : Fin 8) : Fin 8 :=
  if i.1 = 0 then t.v0
  else if i.1 = 1 then t.v1
  else if i.1 = 2 then t.v2
  else if i.1 = 3 then t.v3
  else if i.1 = 4 then t.v4
  else if i.1 = 5 then t.v5
  else if i.1 = 6 then t.v6
  else t.v7

def tuple8OfPerm (π : Equiv.Perm (Fin 8)) : Tuple8 :=
  ⟨π 0, π 1, π 2, π 3, π 4, π 5, π 6, π 7⟩

lemma funOfTuple8_tuple8OfPerm (π : Equiv.Perm (Fin 8)) (i : Fin 8) :
    funOfTuple8 (tuple8OfPerm π) i = π i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by
    have := i.2; simp only [Fin.ext_iff]; omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma tuple8OfPerm_injective : Function.Injective tuple8OfPerm := by
  intro π₁ π₂ heq; ext i
  have h := congrArg (fun t => funOfTuple8 t i) heq
  rw [funOfTuple8_tuple8OfPerm, funOfTuple8_tuple8OfPerm] at h
  exact congrArg Fin.val h

def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

lemma mem_fin8List : ∀ x : Fin 8, x ∈ fin8List := by decide

def turnS8Left (i j k : Fin 8) : Bool :=
  decide (0 < orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k))

def isLeftTurn : Turn → Bool
  | Turn.L => true
  | Turn.R => false

lemma turnS8Left_eq_iff (i j k : Fin 8) (t : Turn) :
    (turnS8Left i j k == isLeftTurn t) = true ↔ turnS8Z i j k = t := by
  unfold turnS8Left turnS8Z isLeftTurn
  by_cases h : 0 < orient2DZ (witnessS8Z i) (witnessS8Z j) (witnessS8Z k)
  · rw [wb_ite_true h]; cases t <;> simp [h]
  · rw [wb_ite_false h]; cases t <;> simp [h]

/-- Pruned depth-first generator of all 8-tuples on `witnessS8Z` matching turning code `w`. -/
def genT8 (w : Fin 6 → Turn) : List Tuple8 :=
  fin8List.flatMap fun v0 =>
  (fin8List.filter fun v1 => v1 != v0).flatMap fun v1 =>
  (fin8List.filter fun v2 => (v2 != v0 && v2 != v1) &&
    (turnS8Left v0 v1 v2 == isLeftTurn (w 0))).flatMap fun v2 =>
  (fin8List.filter fun v3 => (v3 != v0 && v3 != v1 && v3 != v2) &&
    (turnS8Left v1 v2 v3 == isLeftTurn (w 1))).flatMap fun v3 =>
  (fin8List.filter fun v4 => (v4 != v0 && v4 != v1 && v4 != v2 && v4 != v3) &&
    (turnS8Left v2 v3 v4 == isLeftTurn (w 2))).flatMap fun v4 =>
  (fin8List.filter fun v5 => (v5 != v0 && v5 != v1 && v5 != v2 && v5 != v3 && v5 != v4) &&
    (turnS8Left v3 v4 v5 == isLeftTurn (w 3))).flatMap fun v5 =>
  (fin8List.filter fun v6 =>
    (v6 != v0 && v6 != v1 && v6 != v2 && v6 != v3 && v6 != v4 && v6 != v5) &&
    (turnS8Left v4 v5 v6 == isLeftTurn (w 4))).flatMap fun v6 =>
  (fin8List.filter fun v7 =>
    (v7 != v0 && v7 != v1 && v7 != v2 && v7 != v3 && v7 != v4 && v7 != v5 && v7 != v6) &&
    (turnS8Left v5 v6 v7 == isLeftTurn (w 5))).map fun v7 =>
  ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩

lemma tuple8OfPerm_mem_genT8 (w : Fin 6 → Turn) (π : Equiv.Perm (Fin 8))
    (hw : turningCode witnessS8 π = w) : tuple8OfPerm π ∈ genT8 w := by
  have hne (i j : Fin 8) (hij : i ≠ j) : (π i != π j) = true :=
    bne_iff_ne.mpr fun h => hij (π.injective h)
  have hturn (r : Fin 6) :
      (turnS8Left (π ⟨r.1, by have := r.2; omega⟩)
        (π ⟨r.1 + 1, by have := r.2; omega⟩)
        (π ⟨r.1 + 2, by have := r.2; omega⟩) == isLeftTurn (w r)) = true := by
    rw [turnS8Left_eq_iff, ← planarTurn_witnessS8_eq]; exact congrFun hw r
  unfold genT8 tuple8OfPerm
  refine List.mem_flatMap.mpr ⟨π 0, mem_fin8List _, ?_⟩
  refine List.mem_flatMap.mpr ⟨π 1, List.mem_filter.mpr ⟨mem_fin8List _, hne 1 0 (by decide)⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨π 2, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true]; exact ⟨⟨hne 2 0 (by decide), hne 2 1 (by decide)⟩, hturn 0⟩
  refine List.mem_flatMap.mpr ⟨π 3, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hne 3 0 (by decide), hne 3 1 (by decide)⟩, hne 3 2 (by decide)⟩, hturn 1⟩
  refine List.mem_flatMap.mpr ⟨π 4, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hne 4 0 (by decide), hne 4 1 (by decide)⟩, hne 4 2 (by decide)⟩, hne 4 3 (by decide)⟩, hturn 2⟩
  refine List.mem_flatMap.mpr ⟨π 5, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hne 5 0 (by decide), hne 5 1 (by decide)⟩, hne 5 2 (by decide)⟩, hne 5 3 (by decide)⟩,
      hne 5 4 (by decide)⟩, hturn 3⟩
  refine List.mem_flatMap.mpr ⟨π 6, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨hne 6 0 (by decide), hne 6 1 (by decide)⟩, hne 6 2 (by decide)⟩, hne 6 3 (by decide)⟩,
      hne 6 4 (by decide)⟩, hne 6 5 (by decide)⟩, hturn 4⟩
  refine List.mem_map.mpr ⟨π 7, List.mem_filter.mpr ⟨mem_fin8List _, ?_⟩, rfl⟩
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hne 7 0 (by decide), hne 7 1 (by decide)⟩, hne 7 2 (by decide)⟩, hne 7 3 (by decide)⟩,
    hne 7 4 (by decide)⟩, hne 7 5 (by decide)⟩, hne 7 6 (by decide)⟩, hturn 5⟩

lemma gpFreq_witnessS8_le_genT8 (w : Fin 6 → Turn) :
    gpFreq witnessS8 w ≤ (genT8 w).length := by
  unfold gpFreq
  calc (Finset.univ.filter (fun π : Equiv.Perm (Fin 8) => turningCode witnessS8 π = w)).card
      ≤ (genT8 w).toFinset.card := by
        refine Finset.card_le_card_of_injOn tuple8OfPerm ?_ (fun _ _ _ _ h => tuple8OfPerm_injective h)
        intro π hπ
        simp only [Finset.mem_coe, List.mem_toFinset]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        exact tuple8OfPerm_mem_genT8 w π hπ
    _ ≤ (genT8 w).length := List.toFinset_card_le (genT8 w)

def validTuple8 (w : Fin 6 → Turn) (t : Tuple8) : Bool :=
  decide (∀ i j : Fin 8, i ≠ j → funOfTuple8 t i ≠ funOfTuple8 t j) &&
  decide (∀ r : Fin 6,
    turnS8Z (funOfTuple8 t ⟨r.1, Nat.lt_trans r.2 (by decide)⟩)
      (funOfTuple8 t ⟨r.1 + 1, Nat.lt_trans (Nat.add_lt_add_right r.2 1) (by decide)⟩)
      (funOfTuple8 t ⟨r.1 + 2, Nat.add_lt_add_right r.2 2⟩) = w r)

lemma genT8_le_gpFreq_witnessS8 (w : Fin 6 → Turn)
    (hnodup : (genT8 w).Nodup) (hall : (genT8 w).all (validTuple8 w) = true) :
    (genT8 w).length ≤ gpFreq witnessS8 w := by
  classical
  have hvalid : ∀ t ∈ genT8 w, validTuple8 w t = true := List.all_eq_true.mp hall
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold gpFreq
  let toPerm (t : Tuple8) : Equiv.Perm (Fin 8) :=
    if hinj : Function.Injective (funOfTuple8 t) then
      Equiv.ofBijective (funOfTuple8 t)
        ((Fintype.bijective_iff_injective_and_card (funOfTuple8 t)).mpr ⟨hinj, rfl⟩)
    else 1
  refine Finset.card_le_card_of_injOn toPerm ?_ ?_
  · intro t ht
    have hv := hvalid t (List.mem_toFinset.mp (Finset.mem_coe.mp ht))
    unfold validTuple8 at hv
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hv
    have hinj : Function.Injective (funOfTuple8 t) := fun i j hij => by
      by_contra hne; exact hv.1 i j hne hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show toPerm t = Equiv.ofBijective (funOfTuple8 t)
      ((Fintype.bijective_iff_injective_and_card (funOfTuple8 t)).mpr ⟨hinj, rfl⟩) from wb_dite_true hinj]
    funext r; have hr := r.2
    rw [turningCode_apply witnessS8 _ r (by omega) (by omega) (by omega)]
    simp only [Equiv.ofBijective_apply, planarTurn_witnessS8_eq]
    exact hv.2 r
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : Function.Injective (funOfTuple8 t₁) := by
      have hv := hvalid t₁ (List.mem_toFinset.mp (Finset.mem_coe.mp ht₁))
      unfold validTuple8 at hv; rw [Bool.and_eq_true, decide_eq_true_iff] at hv
      exact fun i j hij => by by_contra hne; exact hv.1 i j hne hij
    have h2 : Function.Injective (funOfTuple8 t₂) := by
      have hv := hvalid t₂ (List.mem_toFinset.mp (Finset.mem_coe.mp ht₂))
      unfold validTuple8 at hv; rw [Bool.and_eq_true, decide_eq_true_iff] at hv
      exact fun i j hij => by by_contra hne; exact hv.1 i j hne hij
    have hfun (i : Fin 8) : funOfTuple8 t₁ i = funOfTuple8 t₂ i := by
      have p1 : toPerm t₁ i = funOfTuple8 t₁ i := by dsimp [toPerm]; rw [wb_dite_true h1]; rfl
      have p2 : toPerm t₂ i = funOfTuple8 t₂ i := by dsimp [toPerm]; rw [wb_dite_true h2]; rfl
      rw [← p1, ← p2, heq]
    rcases t₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases t₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    have e0 := hfun 0; have e1 := hfun 1; have e2 := hfun 2; have e3 := hfun 3
    have e4 := hfun 4; have e5 := hfun 5; have e6 := hfun 6; have e7 := hfun 7
    dsimp [funOfTuple8] at e0 e1 e2 e3 e4 e5 e6 e7
    subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; rfl

def isNodup8 : List Tuple8 → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≠ y)) && isNodup8 xs

lemma nodup_of_isNodup8 : ∀ {l : List Tuple8}, isNodup8 l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold isNodup8 at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons
      (fun y hy => of_decide_eq_true (h.1 y hy))
      (nodup_of_isNodup8 h.2)

def checkZigzag8 : Bool :=
  let L := genT8 (zigzagCode 8)
  decide (L.length = 72) && isNodup8 L && L.all (validTuple8 (zigzagCode 8))

def checkCompZigzag8 : Bool :=
  let L := genT8 (compCode (zigzagCode 8))
  decide (L.length = 68) && isNodup8 L && L.all (validTuple8 (compCode (zigzagCode 8)))

lemma checkZigzag8_true : checkZigzag8 = true := by decide

lemma checkCompZigzag8_true : checkCompZigzag8 = true := by decide

theorem gpFreq_witnessS8_zigzag : gpFreq witnessS8 (zigzagCode 8) = 72 := by
  have hc := checkZigzag8_true
  unfold checkZigzag8 at hc; dsimp only at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hc
  have hle := gpFreq_witnessS8_le_genT8 (zigzagCode 8)
  have hge := genT8_le_gpFreq_witnessS8 (zigzagCode 8) (nodup_of_isNodup8 hc.1.2) hc.2
  omega

theorem gpFreq_witnessS8_comp_zigzag : gpFreq witnessS8 (compCode (zigzagCode 8)) = 68 := by
  have hc := checkCompZigzag8_true
  unfold checkCompZigzag8 at hc; dsimp only at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hc
  have hle := gpFreq_witnessS8_le_genT8 (compCode (zigzagCode 8))
  have hge := genT8_le_gpFreq_witnessS8 (compCode (zigzagCode 8)) (nodup_of_isNodup8 hc.1.2) hc.2
  omega

/-- **`n = 8` Complement-Asymmetry Witness Theorem**: there exists an 8-point set in general
position in `ℝ × ℝ` (proved internally via `witnessS8` with counts `72 ≠ 68`) on which `LRLRLR`
and `RLRLRL` occur with distinct spanning-path frequencies. -/
theorem exists_gp_eight_zigzag_freq_ne_comp :
    ∃ S : Fin 8 → ℝ × ℝ,
      InGeneralPosition S ∧ gpFreq S (zigzagCode 8) ≠ gpFreq S (compCode (zigzagCode 8)) := by
  refine ⟨witnessS8, witnessS8_inGeneralPosition, ?_⟩
  rw [gpFreq_witnessS8_zigzag, gpFreq_witnessS8_comp_zigzag]
  decide

end TurningCodes
