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
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TurningCodes

/-! ### Section 1: Cyclic Arithmetic, Shift Invariance & Convex-to-Planar Lifting -/

lemma ccIteTrue {α : Type*} {p : Prop} [inst : Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

lemma ccIteFalse {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

lemma ccDiteTrue {α : Type*} {p : Prop} [inst : Decidable p] (hp : p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = a hp := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

lemma ccDiteFalse {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = b hp := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

lemma ccMod_eq_if {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  by_cases h : x < n
  · rw [ccIteTrue h]; exact Nat.mod_eq_of_lt h
  · rw [ccIteFalse h, Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

lemma ccCycSub_lt {n b a : ℕ} (ha : a < n) : ccCycSub n b a < n := Nat.mod_lt _ (by omega)

lemma ccCycSub_eq_if {n b a : ℕ} (hb : b < n) (ha : a < n) :
    ccCycSub n b a = if a ≤ b then b - a else b + n - a := by
  unfold ccCycSub; rw [ccMod_eq_if (by omega)]
  by_cases h : a ≤ b
  · rw [ccIteTrue h, ccIteFalse (by omega)]; omega
  · rw [ccIteFalse h, ccIteTrue (by omega)]

lemma ccCycSub_pos {n b a : ℕ} (hb : b < n) (ha : a < n) (hne : a ≠ b) :
    0 < ccCycSub n b a := by
  rw [ccCycSub_eq_if hb ha]
  by_cases h : a ≤ b
  · rw [ccIteTrue h]; omega
  · rw [ccIteFalse h]; omega

lemma ccCycSub_swap {n b a : ℕ} (hb : b < n) (ha : a < n) (hne : a ≠ b) :
    ccCycSub n a b = n - ccCycSub n b a := by
  rw [ccCycSub_eq_if ha hb, ccCycSub_eq_if hb ha]
  by_cases h1 : b ≤ a <;> by_cases h2 : a ≤ b
  · exact False.elim (hne (le_antisymm h2 h1))
  · rw [ccIteTrue h1, ccIteFalse h2]; omega
  · rw [ccIteFalse h1, ccIteTrue h2]; omega
  · omega

lemma ccCycSub_shift {n b a s : ℕ} (hb : b < n) (ha : a < n) :
    ccCycSub n ((b + s) % n) ((a + s) % n) = ccCycSub n b a := by
  have hn : 0 < n := by omega
  set s' := s % n
  have _ : s' < n := Nat.mod_lt _ hn
  have hbs : (b + s) % n = (b + s') % n := (Nat.add_mod_mod b s n).symm
  have has : (a + s) % n = (a + s') % n := (Nat.add_mod_mod a s n).symm
  rw [hbs, has, ccCycSub_eq_if (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), ccCycSub_eq_if hb ha,
    ccMod_eq_if (show b + s' < 2 * n by omega), ccMod_eq_if (show a + s' < 2 * n by omega)]
  by_cases h1 : b + s' < n <;> by_cases h2 : a + s' < n <;> by_cases h3 : a ≤ b
  · rw [ccIteTrue h1, ccIteTrue h2, ccIteTrue h3, ccIteTrue (by omega)]; omega
  · rw [ccIteTrue h1, ccIteTrue h2, ccIteFalse h3, ccIteFalse (by omega)]; omega
  · omega
  · rw [ccIteTrue h1, ccIteFalse h2, ccIteFalse h3, ccIteTrue (by omega)]; omega
  · rw [ccIteFalse h1, ccIteTrue h2, ccIteTrue h3, ccIteFalse (by omega)]; omega
  · omega
  · rw [ccIteFalse h1, ccIteFalse h2, ccIteTrue h3, ccIteTrue (by omega)]; omega
  · rw [ccIteFalse h1, ccIteFalse h2, ccIteFalse h3, ccIteFalse (by omega)]; omega

lemma ccAdd_cycSub_mod {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + ccCycSub n b a) % n = b := by
  rw [ccCycSub_eq_if hb ha]
  by_cases h : a ≤ b
  · rw [ccIteTrue h, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [ccIteFalse h, show a + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma ccAdd_mod_eq_iff_cycSub {n a s b : ℕ} (ha : a < n) (hs : s < n) (hb : b < n) :
    (a + s) % n = b ↔ s = ccCycSub n b a := by
  refine ⟨fun h => ?_, fun h => h ▸ ccAdd_cycSub_mod ha hb⟩
  rw [ccMod_eq_if (by omega)] at h; rw [ccCycSub_eq_if hb ha]
  by_cases h1 : a + s < n <;> by_cases h2 : a ≤ b
  · rw [ccIteTrue h1] at h; rw [ccIteTrue h2]; omega
  · rw [ccIteTrue h1] at h; omega
  · rw [ccIteFalse h1] at h; omega
  · rw [ccIteFalse h1] at h; rw [ccIteFalse h2]; omega

lemma ccConvex_ccw_triple_iff {n : ℕ} {a b : Fin n} (c : Fin n) (hab : a ≠ b) :
    (ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1) ↔
      ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) := by
  have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
  dsimp only at hne
  simp only [Fin.lt_def]
  change (ccCycSub n b a < ccCycSub n c a) ↔ ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b))
  rw [ccCycSub_eq_if hb ha, ccCycSub_eq_if hc ha]
  split_ifs <;> omega

lemma ccConvexTurn_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (a b c : Fin m) : convexTurn (f a) (f b) (f c) = convexTurn a b c := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; unfold convexTurn; rw [ccIteFalse (lt_irrefl _), ccIteFalse (lt_irrefl _)]
    · unfold convexTurn
      have hfa : (f a).1 ≠ (f c).1 := Fin.val_ne_of_ne (fun h => hac (hf.injective h))
      have ha : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
      change (if ccCycSub n (f a).1 (f a).1 < ccCycSub n (f c).1 (f a).1 then Turn.L else Turn.R) =
        (if ccCycSub m a.1 a.1 < ccCycSub m c.1 a.1 then Turn.L else Turn.R)
      have z1 : ccCycSub n (f a).1 (f a).1 = 0 := by
        rw [ccCycSub_eq_if (f a).2 (f a).2, ccIteTrue le_rfl]; omega
      have z2 : ccCycSub m a.1 a.1 = 0 := by
        rw [ccCycSub_eq_if a.2 a.2, ccIteTrue le_rfl]; omega
      rw [z1, z2, ccIteTrue (ccCycSub_pos (f c).2 (f a).2 hfa),
          ccIteTrue (ccCycSub_pos c.2 a.2 ha)]
  · unfold convexTurn
    change (if ccCycSub n (f b).1 (f a).1 < ccCycSub n (f c).1 (f a).1 then Turn.L else Turn.R) =
      (if ccCycSub m b.1 a.1 < ccCycSub m c.1 a.1 then Turn.L else Turn.R)
    have hfab : f a ≠ f b := fun h => hab (hf.injective h)
    have hiff : (ccCycSub n (f b).1 (f a).1 < ccCycSub n (f c).1 (f a).1) ↔
        (ccCycSub m b.1 a.1 < ccCycSub m c.1 a.1) := by
      rw [ccConvex_ccw_triple_iff (f c) hfab, ccConvex_ccw_triple_iff c hab]
      simp only [hf.lt_iff_lt]
    by_cases h : ccCycSub m b.1 a.1 < ccCycSub m c.1 a.1
    · rw [ccIteTrue (hiff.mpr h), ccIteTrue h]
    · rw [ccIteFalse (mt hiff.mp h), ccIteFalse h]

lemma ccOrient2D_cyclic (p q r : ℝ × ℝ) : orient2D p q r = orient2D q r p := by
  unfold orient2D; ring

lemma ccOrient2D_swap23 (p q r : ℝ × ℝ) : orient2D p r q = -orient2D p q r := by
  unfold orient2D; ring

/-- Self-contained proof (zero `sorryAx`) that planar `turningCode S π` equals `convexTurningCode π`
for any strictly convex CCW configuration `InConvexCCWPosition S`. -/
theorem convexCCW_turningCode_eq {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (π : Equiv.Perm (Fin n)) :
    turningCode S π = convexTurningCode π := by
  let _ := hn
  have hccw : ∀ x y z : Fin n, ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)) →
      0 < orient2D (S x) (S y) (S z) := by
    rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hS.2 x y z h1 h2
    · rw [ccOrient2D_cyclic]; exact hS.2 y z x h1 h2
    · rw [ccOrient2D_cyclic, ccOrient2D_cyclic]; exact hS.2 z x y h1 h2
  funext i
  unfold turningCode convexTurningCode planarTurn convexTurn
  set a := π ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩
  set b := π ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩
  set c := π ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩
  have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne fun h => by
    have := π.injective h; simp [Fin.ext_iff] at this
  have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
    have := π.injective h; simp [Fin.ext_iff] at this
  have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
    have := π.injective h; simp [Fin.ext_iff] at this
  change (if 0 < orient2D (S a) (S b) (S c) then Turn.L else Turn.R) =
    (if ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1 then Turn.L else Turn.R)
  have hab_f : a ≠ b := Fin.ne_of_val_ne hab
  by_cases hcyc : ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1
  · rw [ccIteTrue (hccw a b c ((ccConvex_ccw_triple_iff c hab_f).mp hcyc)), ccIteTrue hcyc]
  · have hnot : ¬ ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :=
      fun h => hcyc ((ccConvex_ccw_triple_iff c hab_f).mpr h)
    have hrev : (a < c ∧ c < b) ∨ (c < b ∧ b < a) ∨ (b < a ∧ a < c) := by
      have := a.2; have := b.2; have := c.2
      simp only [Fin.lt_def] at hnot ⊢; omega
    have hpos_rev := hccw a c b hrev
    rw [ccOrient2D_swap23] at hpos_rev
    rw [ccIteFalse (by linarith), ccIteFalse hcyc]

/-- Cyclic vertex rotation `x ↦ (x + s) % n` on `Fin n`. -/
def cycShiftPerm (n s : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.1 + s) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  invFun x := ⟨ccCycSub n x.1 (s % n), ccCycSub_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt x.2))⟩
  left_inv x := by
    have hx := x.2; have hs : s % n < n := Nat.mod_lt _ (by omega); ext; dsimp
    rw [show (x.1 + s) % n = (s % n + x.1) % n by rw [add_comm, Nat.mod_add_mod]]
    exact ((ccAdd_mod_eq_iff_cycSub hs hx (Nat.mod_lt _ (by omega))).mp rfl).symm
  right_inv x := by
    have hx := x.2; have hs : s % n < n := Nat.mod_lt _ (by omega); ext; dsimp
    rw [← Nat.add_mod_mod, add_comm, ccAdd_cycSub_mod hs hx]

/-- Cyclic shift `shiftPerm n s π` of a spanning path `π` by `s` steps around `Fin n`. -/
def shiftPerm (n s : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  cycShiftPerm n s * π

@[simp]
lemma shiftPerm_apply_val {n s : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (shiftPerm n s π k).1 = ((π k).1 + s) % n := rfl

/-- Cyclic shifts on `Fin n` preserve combinatorial convex turning codes. -/
theorem convexTurningCode_shiftPerm (n s : ℕ) (π : Equiv.Perm (Fin n)) :
    convexTurningCode (shiftPerm n s π) = convexTurningCode π := by
  funext i; unfold shiftPerm convexTurningCode convexTurn
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, cycShiftPerm, Equiv.coe_fn_mk]
  change (if ccCycSub n _ _ < ccCycSub n _ _ then Turn.L else Turn.R) =
    (if ccCycSub n _ _ < ccCycSub n _ _ then Turn.L else Turn.R)
  rw [ccCycSub_shift (π _).2 (π _).2, ccCycSub_shift (π _).2 (π _).2]

lemma chordLen_symm {n : ℕ} (u v : Fin n) : chordLen u v = chordLen v u := by
  unfold chordLen; exact Nat.min_comm _ _

theorem chordLen_bounds {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    1 ≤ chordLen u v ∧ chordLen u v ≤ n / 2 := by
  have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  have _ : 0 < ccCycSub n v.1 u.1 := ccCycSub_pos v.2 u.2 hne
  have _ : ccCycSub n v.1 u.1 < n := ccCycSub_lt u.2
  have hsw : ccCycSub n u.1 v.1 = n - ccCycSub n v.1 u.1 := ccCycSub_swap v.2 u.2 hne
  unfold chordLen; rw [hsw]; simp only [Nat.min_def]
  by_cases h : ccCycSub n v.1 u.1 ≤ n - ccCycSub n v.1 u.1
  · rw [ccIteTrue h]; omega
  · rw [ccIteFalse h]; omega

/-- Any chord length realized by `π` covers every edge of `K_n` of that chord length under
some cyclic shift `shiftPerm n s.1 π`. -/
theorem exists_shift_mem_pathEdges_of_hasChord {n : ℕ} {π : Equiv.Perm (Fin n)} {u v : Fin n}
    (huv : u ≠ v) (hch : HasChord π (chordLen u v)) :
    ∃ s : Fin n, s(u, v) ∈ pathEdges (shiftPerm n s.1 π) := by
  rcases hch with ⟨i, hi⟩
  have hi0 : i.1 < n := Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2)
  have hi1 : i.1 + 1 < n := Nat.add_lt_of_lt_sub i.2
  set a := π ⟨i.1, hi0⟩
  set b := π ⟨i.1 + 1, hi1⟩
  have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne fun h => by
    have := π.injective h; simp [Fin.ext_iff] at this
  have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  set δ₁ := ccCycSub n b.1 a.1
  set δ₂ := ccCycSub n v.1 u.1
  have _ : 0 < δ₁ := ccCycSub_pos b.2 a.2 hab
  have _ : δ₁ < n := ccCycSub_lt a.2
  have _ : 0 < δ₂ := ccCycSub_pos v.2 u.2 huv_val
  have _ : δ₂ < n := ccCycSub_lt u.2
  have hmin : min δ₁ (n - δ₁) = min δ₂ (n - δ₂) := by
    unfold chordLen at hi
    rwa [ccCycSub_swap b.2 a.2 hab, ccCycSub_swap v.2 u.2 huv_val] at hi
  have hcases : δ₁ = δ₂ ∨ δ₁ = n - δ₂ := by
    simp only [Nat.min_def] at hmin
    by_cases h1 : δ₁ ≤ n - δ₁ <;> by_cases h2 : δ₂ ≤ n - δ₂ <;>
      simp only [h1, h2, ↓reduceIte] at hmin <;> omega
  rcases hcases with heq | hcomp
  · let s : Fin n := ⟨ccCycSub n u.1 a.1, ccCycSub_lt a.2⟩
    refine ⟨s, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩⟩
    have ha_s : (a.1 + s.1) % n = u.1 := ccAdd_cycSub_mod a.2 u.2
    have hb_eq : b.1 = (a.1 + δ₁) % n := (ccAdd_cycSub_mod a.2 b.2).symm
    have hb_s : (b.1 + s.1) % n = v.1 := by
      rw [hb_eq, Nat.mod_add_mod, show a.1 + δ₁ + s.1 = a.1 + s.1 + δ₂ by omega,
          ← Nat.mod_add_mod, ha_s, ccAdd_cycSub_mod u.2 v.2]
    have h1 : shiftPerm n s.1 π ⟨i.1, hi0⟩ = u := by
      ext; rw [shiftPerm_apply_val]; exact ha_s
    have h2 : shiftPerm n s.1 π ⟨i.1 + 1, hi1⟩ = v := by
      ext; rw [shiftPerm_apply_val]; exact hb_s
    rw [h1, h2]
  · let s : Fin n := ⟨ccCycSub n v.1 a.1, ccCycSub_lt a.2⟩
    refine ⟨s, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩⟩
    have ha_s : (a.1 + s.1) % n = v.1 := ccAdd_cycSub_mod a.2 v.2
    have hb_eq : b.1 = (a.1 + δ₁) % n := (ccAdd_cycSub_mod a.2 b.2).symm
    have hvu : ccCycSub n u.1 v.1 = n - δ₂ := ccCycSub_swap v.2 u.2 huv_val
    have hb_s : (b.1 + s.1) % n = u.1 := by
      rw [hb_eq, Nat.mod_add_mod, show a.1 + δ₁ + s.1 = a.1 + s.1 + ccCycSub n u.1 v.1 by omega,
          ← Nat.mod_add_mod, ha_s, ccAdd_cycSub_mod v.2 u.2]
    have h1 : shiftPerm n s.1 π ⟨i.1, hi0⟩ = v := by
      ext; rw [shiftPerm_apply_val]; exact ha_s
    have h2 : shiftPerm n s.1 π ⟨i.1 + 1, hi1⟩ = u := by
      ext; rw [shiftPerm_apply_val]; exact hb_s
    rw [h1, h2, Sym2.eq_swap]

theorem gpCoveredBy_imp_coversCompleteGraph {n : ℕ} {S : Fin n → ℝ × ℝ}
    {w : Fin (n - 2) → Turn} {M : ℕ} (h : GPCoveredBy S w M) : CoversCompleteGraph S w := by
  rcases h with ⟨hgp, _, _, P, hcode, hcov⟩
  refine ⟨hgp, fun u v huv => ?_⟩
  rcases hcov u v huv with ⟨j, hj⟩
  exact ⟨P j, hcode j, hj⟩

/-- **Cyclic Orbit-to-Edge Reduction:** `≤ K` seed paths covering all chord lengths
`{1, ..., n / 2}` expand via `shiftPerm` into `≤ K * n` paths covering all edges of `K_n`. -/
theorem convexOrbitCover_imp_convexCoveredBy {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (n - 2) → Turn} {K : ℕ} (horb : ConvexOrbitCover n w K) :
    ConvexCoveredBy n w (K * n) := by
  rcases horb with ⟨m, hmK, Seed, hcode, hch⟩
  have hn0 : 0 < n := by omega
  let P : Fin (m * n) → Equiv.Perm (Fin n) := fun j =>
    shiftPerm n (j.1 % n) (Seed ⟨j.1 / n, (Nat.div_lt_iff_lt_mul hn0).mpr j.2⟩)
  refine ⟨m * n, Nat.mul_le_mul_right n hmK, P, fun j => ?_, fun u v huv => ?_⟩
  · dsimp [P]; rw [convexTurningCode_shiftPerm, hcode]
  · rcases chordLen_bounds huv with ⟨hd1, hd2⟩
    rcases hch (chordLen u v) hd1 hd2 with ⟨r, hr⟩
    rcases exists_shift_mem_pathEdges_of_hasChord huv hr with ⟨s, hs⟩
    have hj_lt : s.1 + n * r.1 < m * n := by
      calc s.1 + n * r.1 < n + n * r.1 := Nat.add_lt_add_right s.2 _
        _ = n * (r.1 + 1) := by ring
        _ ≤ n * m := Nat.mul_le_mul_left n (by omega)
        _ = m * n := Nat.mul_comm n m
    let j : Fin (m * n) := ⟨s.1 + n * r.1, hj_lt⟩
    refine ⟨j, ?_⟩
    dsimp [P, j]
    have hdiv : (s.1 + n * r.1) / n = r.1 := by
      rw [Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt s.2, Nat.zero_add]
    have hmod : (s.1 + n * r.1) % n = s.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have hr_eq : (⟨(s.1 + n * r.1) / n, (Nat.div_lt_iff_lt_mul hn0).mpr hj_lt⟩ : Fin m) = r :=
      Fin.ext hdiv
    rw [hmod, hr_eq]
    exact hs

/-- Self-contained lifting of `ConvexCoveredBy` to any `InConvexCCWPosition S` (zero `sorryAx`). -/
theorem convexCoveredBy_imp_gpCoveredBy {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S)
    {w : Fin (n - 2) → Turn} {M : ℕ} (hcov : ConvexCoveredBy n w M) :
    GPCoveredBy S w M := by
  rcases hcov with ⟨m, hm, P, hcode, hed⟩
  exact ⟨hS.1, m, hm, P, fun j => (convexCCW_turningCode_eq hn S hS (P j)).trans (hcode j), hed⟩

/-- Lifting `ConvexOrbitCover` directly to `GPCoveredBy S w (K * n)` on any convex CCW `S`. -/
theorem convexOrbitCover_imp_gpCoveredBy {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S)
    {w : Fin (n - 2) → Turn} {K : ℕ} (horb : ConvexOrbitCover n w K) :
    GPCoveredBy S w (K * n) :=
  convexCoveredBy_imp_gpCoveredBy hn S hS (convexOrbitCover_imp_convexCoveredBy (by omega) horb)

def reflFunCC (n x : ℕ) : ℕ := if x = 0 then 0 else n - x

lemma reflFunCC_lt {n x : ℕ} (hx : x < n) : reflFunCC n x < n := by
  unfold reflFunCC; split_ifs <;> omega

lemma reflFunCC_invol {n x : ℕ} (hx : x < n) : reflFunCC n (reflFunCC n x) = x := by
  unfold reflFunCC; split_ifs <;> omega

def reflPermCC (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨reflFunCC n x.1, reflFunCC_lt x.2⟩
  invFun x := ⟨reflFunCC n x.1, reflFunCC_lt x.2⟩
  left_inv x := Fin.ext (reflFunCC_invol x.2)
  right_inv x := Fin.ext (reflFunCC_invol x.2)

lemma convexTurningCode_reflPermCC {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (reflPermCC n * π) = compCode (convexTurningCode π) := by
  funext i; unfold convexTurningCode compCode convexTurn
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  set a := π ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩
  set b := π ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩
  set c := π ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩
  have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  change (if ccCycSub n (reflPermCC n b).1 (reflPermCC n a).1 <
      ccCycSub n (reflPermCC n c).1 (reflPermCC n a).1 then Turn.L else Turn.R) =
    flipTurn (if ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (ccCycSub n (reflPermCC n b).1 (reflPermCC n a).1 <
      ccCycSub n (reflPermCC n c).1 (reflPermCC n a).1) ↔ ¬ (ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1) := by
    have hab_f : a ≠ b := Fin.ne_of_val_ne hab
    have hrab : reflPermCC n a ≠ reflPermCC n b := fun h => hab_f ((reflPermCC n).injective h)
    rw [ccConvex_ccw_triple_iff (reflPermCC n c) hrab, ccConvex_ccw_triple_iff c hab_f]
    have := a.2; have := b.2; have := c.2
    simp only [Fin.lt_def, reflPermCC, reflFunCC, Equiv.coe_fn_mk]
    split_ifs <;> omega
  by_cases h : ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1
  · rw [ccIteTrue h, ccIteFalse (by simpa [h] using hiff)]; rfl
  · rw [ccIteFalse h, ccIteTrue (hiff.mpr h)]; rfl

lemma chordLen_reflPermCC {n : ℕ} (u v : Fin n) :
    chordLen (reflPermCC n u) (reflPermCC n v) = chordLen u v := by
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  have hru : reflFunCC n u < n := reflFunCC_lt hu
  have hrv : reflFunCC n v < n := reflFunCC_lt hv
  unfold chordLen
  change min (ccCycSub n (reflFunCC n v) (reflFunCC n u)) (ccCycSub n (reflFunCC n u) (reflFunCC n v)) =
    min (ccCycSub n v u) (ccCycSub n u v)
  rw [ccCycSub_eq_if hrv hru, ccCycSub_eq_if hru hrv,
      ccCycSub_eq_if hv hu, ccCycSub_eq_if hu hv]
  unfold reflFunCC; simp only [Nat.min_def]; split_ifs <;> omega

lemma hasChord_reflPermCC {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    HasChord (reflPermCC n * π) d ↔ HasChord π d := by
  unfold HasChord
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, chordLen_reflPermCC]

def revOrderPermCC (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨n - 1 - x.1, by have := x.2; omega⟩
  invFun x := ⟨n - 1 - x.1, by have := x.2; omega⟩
  left_inv x := by have := x.2; ext; dsimp; omega
  right_inv x := by have := x.2; ext; dsimp; omega

lemma convexTurningCode_revOrderPermCC {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (π * revOrderPermCC n) = revCompCode (convexTurningCode π) := by
  funext i; have _ := i.2
  let k : Fin (n - 2) := 
    ⟨n - 2 - 1 - i.1,
     Nat.lt_of_le_of_lt (Nat.sub_le (n - 2 - 1) i.1) (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩
  have _ := k.2
  let i0 : Fin n := ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩
  let i1 : Fin n := ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩
  let i2 : Fin n := ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩
  let k0 : Fin n := ⟨k.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2 : k.1 + 2 < n))⟩
  let k1 : Fin n := ⟨k.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2 : k.1 + 2 < n)⟩
  let k2 : Fin n := ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩
  have r0 : revOrderPermCC n i0 = k2 := Fin.ext (by dsimp [revOrderPermCC, i0, k2, k]; omega)
  have r1 : revOrderPermCC n i1 = k1 := Fin.ext (by dsimp [revOrderPermCC, i1, k1, k]; omega)
  have r2 : revOrderPermCC n i2 = k0 := Fin.ext (by dsimp [revOrderPermCC, i2, k0, k]; omega)
  change convexTurn (π (revOrderPermCC n i0)) (π (revOrderPermCC n i1)) (π (revOrderPermCC n i2)) =
    flipTurn (convexTurn (π k0) (π k1) (π k2))
  rw [r0, r1, r2]
  set a := π k0; set b := π k1; set c := π k2
  have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne fun h => by
    have := congrArg Fin.val (π.injective h); dsimp [k0, k1] at this; omega
  have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
    have := congrArg Fin.val (π.injective h); dsimp [k1, k2] at this; omega
  have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
    have := congrArg Fin.val (π.injective h); dsimp [k0, k2] at this; omega
  unfold convexTurn
  change (if ccCycSub n b.1 c.1 < ccCycSub n a.1 c.1 then Turn.L else Turn.R) =
    flipTurn (if ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (ccCycSub n b.1 c.1 < ccCycSub n a.1 c.1) ↔ ¬ (ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1) := by
    have hcb_f : c ≠ b := Fin.ne_of_val_ne hbc.symm
    have hab_f : a ≠ b := Fin.ne_of_val_ne hab
    rw [ccConvex_ccw_triple_iff a hcb_f, ccConvex_ccw_triple_iff c hab_f]
    have := a.2; have := b.2; have := c.2
    simp only [Fin.lt_def]; omega
  by_cases h : ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1
  · rw [ccIteTrue h, ccIteFalse (by simpa [h] using hiff)]; rfl
  · rw [ccIteFalse h, ccIteTrue (hiff.mpr h)]; rfl

lemma ccCompCode_invol {k : ℕ} (u : Fin k → Turn) : compCode (compCode u) = u := by
  funext i; unfold compCode; cases u i <;> rfl

lemma ccRevCompCode_invol {k : ℕ} (u : Fin k → Turn) : revCompCode (revCompCode u) = u := by
  funext i; have _ := i.2
  let j : Fin k := ⟨k - 1 - i.1,
    Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) i.1) (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩
  let i' : Fin k := ⟨k - 1 - j.1,
    Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) j.1) (Nat.sub_lt (Nat.zero_lt_of_lt j.2) Nat.one_pos)⟩
  change flipTurn (flipTurn (u i')) = u i
  have hi_eq : i' = i := Fin.ext (by dsimp [i', j]; omega)
  rw [hi_eq]; cases u i <;> rfl

/-! ### Section 2: Full-Circle Peeling Path & Missed-Chord Localization Theorem -/

lemma peelFun_turn_triple {n : ℕ} (w : Fin (n - 2) → Turn) {i : ℕ} (hi : i + 2 < n) :
    convexTurn (peelFun n w ⟨i, by omega⟩) (peelFun n w ⟨i + 1, by omega⟩)
      (peelFun n w ⟨i + 2, hi⟩) = w ⟨i, by omega⟩ := by
  have ht : i < n - 2 := by omega
  set x := peelVal n w i
  set y := peelVal n w (i + 1)
  set z := peelVal n w (i + 2)
  have hx_out : x < peelLo w i ∨ peelLo w i + (n - 2 - i) < x := by
    by_cases hi0 : i = 0
    · subst hi0; left; change 0 < 1; omega
    · have ht0 : i - 1 < n - 2 := by omega
      have hlo : peelLo w i =
          peelLo w (i - 1) + (if w ⟨i - 1, ht0⟩ = Turn.L then 1 else 0) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [peelLo_succ, ccDiteTrue ht0]
      have hx_eq : x = if w ⟨i - 1, ht0⟩ = Turn.L then peelLo w (i - 1)
          else peelLo w (i - 1) + (n - 2 - (i - 1)) := by
        dsimp [x]; unfold peelVal; rw [ccIteFalse hi0, ccDiteTrue ht0]
      split_ifs at hlo hx_eq <;> omega
  have hy_eq : y = if w ⟨i, ht⟩ = Turn.L then peelLo w i else peelLo w i + (n - 2 - i) := by
    dsimp [y]; unfold peelVal; rw [ccIteFalse (by omega)]
    change (if hk : i < n - 2 then
      if w ⟨i, hk⟩ = Turn.L then peelLo w i else peelLo w i + (n - 2 - i)
    else peelLo w (n - 2)) = _
    rw [ccDiteTrue ht]
  have _ := peelVal_mem_subinterval w ht (show i + 1 < i + 2 by omega) hi
  have hlo_next : peelLo w (i + 1) = peelLo w i + (if w ⟨i, ht⟩ = Turn.L then 1 else 0) := by
    rw [peelLo_succ, ccDiteTrue ht]
  unfold convexTurn
  change (if ccCycSub n y x < ccCycSub n z x then Turn.L else Turn.R) = w ⟨i, ht⟩
  have hp_ne : peelFun n w ⟨i, by omega⟩ ≠ peelFun n w ⟨i + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (peelFun_injective n w h); dsimp at this; omega
  have hccw_iff := ccConvex_ccw_triple_iff (peelFun n w ⟨i + 2, hi⟩) hp_ne
  simp only [peelFun, Fin.lt_def] at hccw_iff
  change (ccCycSub n y x < ccCycSub n z x) ↔ ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y))
    at hccw_iff
  cases hw : w ⟨i, ht⟩
  · rw [hw, ccIteTrue rfl] at hy_eq hlo_next
    rw [ccIteTrue (hccw_iff.mpr (by omega))]
  · rw [hw, ccIteFalse (by decide)] at hy_eq hlo_next
    rw [ccIteFalse (fun h => by have := hccw_iff.mp h; omega)]

/-- Full-circle peeling realizes `convexTurningCode (peelPerm n w) = w` for every `w`. -/
theorem convexTurningCode_peelPerm (n : ℕ) (w : Fin (n - 2) → Turn) :
    convexTurningCode (peelPerm n w) = w := by
  funext i; exact peelFun_turn_triple w (Nat.add_lt_of_lt_sub i.2)

/-- Full-circle peeling realizes unit chord length `1` on its initial edge `0 → 1` (when
`w 0 = Turn.L`) or `0 → n - 1` (when `w 0 = Turn.R`). -/
theorem peelPerm_hasChord_one {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn) :
    HasChord (peelPerm n w) 1 := by
  let idx : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨idx, ?_⟩
  have hlt0 : 0 < n - 2 := by omega
  have hx : ∀ h, (peelPerm n w ⟨idx.1, h⟩).1 = 0 := fun _ => rfl
  have hy : ∀ h, (peelPerm n w ⟨idx.1 + 1, h⟩).1 =
      if w ⟨0, hlt0⟩ = Turn.L then 1 else n - 1 := by
    intro _
    change peelVal n w 1 = _
    unfold peelVal; rw [ccIteFalse (by omega)]
    change (if hk : 0 < n - 2 then
      if w ⟨0, hk⟩ = Turn.L then peelLo w 0 else peelLo w 0 + (n - 2 - 0)
    else peelLo w (n - 2)) = _
    rw [ccDiteTrue hlt0, peelLo_zero]; split_ifs <;> omega
  unfold chordLen; rw [hx, hy]
  by_cases hw : w ⟨0, hlt0⟩ = Turn.L
  · rw [ccIteTrue hw, ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega
  · rw [ccIteFalse hw, ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega

/-- Every turn switch `w (j - 2) ≠ w (j - 1)` (`2 ≤ j ≤ n - 2`) forces step `(j - 1) → j` of
`peelPerm n w` to jump across the active interval with circular chord length `min j (n - j)`. -/
theorem peelPerm_hasChord_of_switch {n : ℕ} (w : Fin (n - 2) → Turn) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hsw : w ⟨j - 2, by omega⟩ ≠ w ⟨j - 1, by omega⟩) :
    HasChord (peelPerm n w) (min j (n - j)) := by
  let idx : Fin (n - 1) := ⟨j - 1, by omega⟩
  refine ⟨idx, ?_⟩
  have hb0 : j - 2 < n - 2 := by omega
  have hb1 : j - 1 < n - 2 := by omega
  set lo := peelLo w (j - 2)
  have _ := peelLo_bounds w (j - 2)
  have hx : ∀ h, (peelPerm n w ⟨idx.1, h⟩).1 =
      if w ⟨j - 2, hb0⟩ = Turn.L then lo else lo + (n - j) := by
    intro _
    change peelVal n w (j - 1) = _
    unfold peelVal; rw [ccIteFalse (by omega)]
    have heq0 : j - 1 - 1 = j - 2 := by omega
    have hlt' : j - 1 - 1 < n - 2 := by omega
    rw [ccDiteTrue hlt']
    have hfin : (⟨j - 1 - 1, hlt'⟩ : Fin (n - 2)) = ⟨j - 2, hb0⟩ := Fin.ext heq0
    rw [hfin, heq0]; split_ifs <;> omega
  have hlo1 : peelLo w (j - 1) = lo + (if w ⟨j - 2, hb0⟩ = Turn.L then 1 else 0) := by
    conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega]
    rw [peelLo_succ, ccDiteTrue hb0]
  have hy : ∀ h, (peelPerm n w ⟨idx.1 + 1, h⟩).1 =
      if w ⟨j - 1, hb1⟩ = Turn.L then peelLo w (j - 1) else peelLo w (j - 1) + (n - 1 - j) := by
    intro _
    change peelVal n w (j - 1 + 1) = _
    rw [show j - 1 + 1 = j by omega]
    unfold peelVal; rw [ccIteFalse (by omega), ccDiteTrue hb1]; split_ifs <;> omega
  unfold chordLen; rw [hx, hy, hlo1]
  cases hw0 : w ⟨j - 2, hb0⟩ <;> cases hw1 : w ⟨j - 1, hb1⟩
  · exact False.elim (hsw (hw0.trans hw1.symm))
  · have hR : (Turn.R = Turn.L) ↔ False := by decide
    simp only [↓reduceIte, hR]
    rw [ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega
  · have hR : (Turn.R = Turn.L) ↔ False := by decide
    simp only [↓reduceIte, hR]
    rw [ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega
  · exact False.elim (hsw (hw0.trans hw1.symm))

/-- **Missed-Chord Localization Theorem (`peeling_covers_switch_chords`):**
For every `n ≥ 3`, `w : Fin (n - 2) → Turn`, and chord length `1 ≤ d ≤ n / 2`, the single
full-circle peeling seed `peelPerm n w` already realizes chord length `d` whenever `d = 1`,
`w` switches at `(d - 2, d - 1)`, or `w` switches at `(n - d - 2, n - d - 1)`. -/
theorem peeling_covers_switch_chords {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2)
    (hcond : d = 1 ∨
      (∃ hd : 2 ≤ d, w ⟨d - 2, peel_sw_lt₁ hn hd2 hd⟩ ≠ w ⟨d - 1, peel_sw_lt₂ hn hd2 hd⟩) ∨
      (∃ hd : 2 ≤ d, w ⟨n - d - 2, peel_sw_lt₃ hn hd2 hd⟩ ≠ w ⟨n - d - 1, peel_sw_lt₄ hn hd2 hd⟩)) :
    HasChord (peelPerm n w) d := by
  rcases hcond with rfl | ⟨hd, hsw⟩ | ⟨hnd, hsw_sym⟩
  · exact peelPerm_hasChord_one hn w
  · have hch := peelPerm_hasChord_of_switch w hd (by omega) hsw
    rwa [Nat.min_eq_left (by omega)] at hch
  · have hch := peelPerm_hasChord_of_switch w (j := n - d) (by omega) (by omega) hsw_sym
    have hmin : min (n - d) (n - (n - d)) = d := by
      rw [show n - (n - d) = d by omega]; exact Nat.min_eq_right (by omega)
    rwa [hmin] at hch

theorem zigzag_convexOrbitCover_one {n : ℕ} (hn : 3 ≤ n) :
    ConvexOrbitCover n (zigzagCode n) 1 := by
  refine ⟨1, le_rfl, fun _ => peelPerm n (zigzagCode n),
    fun _ => convexTurningCode_peelPerm n (zigzagCode n), fun d hd1 hd2 => ⟨⟨0, by omega⟩, ?_⟩⟩
  apply peeling_covers_switch_chords hn (zigzagCode n) hd1 hd2
  by_cases hd : d = 1
  · exact Or.inl hd
  · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
    unfold zigzagCode; dsimp
    by_cases hpar : (d - 2) % 2 = 0
    · rw [ccIteTrue hpar, ccIteFalse (by omega)]; decide
    · rw [ccIteFalse hpar, ccIteTrue (by omega)]; decide

theorem zigzag_convexCoveredBy_n {n : ℕ} (hn : 3 ≤ n) :
    ConvexCoveredBy n (zigzagCode n) n := by
  simpa using convexOrbitCover_imp_convexCoveredBy (by omega) (zigzag_convexOrbitCover_one hn)

theorem zigzag_gpCoveredBy_n {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPCoveredBy S (zigzagCode n) n :=
  convexCoveredBy_imp_gpCoveredBy hn S hS (zigzag_convexCoveredBy_n hn)

/-! ### Section 3: Reversed Peeling, Universal Single-Chord Cover & Equal-Bigram Bound -/

lemma convexTurn_eq_L_of_ccw {n : ℕ} {a b c : Fin n}
    (h : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
    convexTurn a b c = Turn.L := by
  have hab : a ≠ b := by
    intro heq; subst heq; simp only [Fin.lt_def] at h; omega
  unfold convexTurn
  change (if ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1 then Turn.L else Turn.R) = Turn.L
  rw [ccIteTrue ((ccConvex_ccw_triple_iff c hab).mpr h)]

lemma convexTurn_eq_R_of_cw {n : ℕ} {a b c : Fin n} (hab : a ≠ b)
    (h : ¬ ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b))) :
    convexTurn a b c = Turn.R := by
  unfold convexTurn
  change (if ccCycSub n b.1 a.1 < ccCycSub n c.1 a.1 then Turn.L else Turn.R) = Turn.R
  rw [ccIteFalse (mt (ccConvex_ccw_triple_iff c hab).mp h)]

/-- Spanning path on `Fin m` realizing turning code `u` and ending at vertex `t % m`. -/
noncomputable def endPerm (m t : ℕ) (u : Fin (m - 2) → Turn) : Equiv.Perm (Fin m) :=
  shiftPerm m t (peelPerm m (revCompCode u)) * revOrderPermCC m

lemma convexTurningCode_endPerm (m t : ℕ) (u : Fin (m - 2) → Turn) :
    convexTurningCode (endPerm m t u) = u := by
  unfold endPerm
  rw [convexTurningCode_revOrderPermCC, convexTurningCode_shiftPerm,
      convexTurningCode_peelPerm, ccRevCompCode_invol]

lemma endPerm_last {m t : ℕ} (hm : 1 ≤ m) (ht : t < m) (u : Fin (m - 2) → Turn) :
    endPerm m t u ⟨m - 1, by omega⟩ = ⟨t, ht⟩ := by
  ext
  unfold endPerm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm_apply_val]
  have hrev : revOrderPermCC m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; dsimp [revOrderPermCC]; omega
  rw [hrev]
  have hp0 : (peelPerm m (revCompCode u) ⟨0, by omega⟩).1 = 0 := rfl
  rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt ht]

/-- Single-chord `(L, L)` splice helper: places `d`, `0`, and `1` at path indices `d - 2`, `d - 1`,
and `d` (followed by a vertex `> 1`), realizing chord `d` on `d → 0` and matching the equal pair
`(w (d - 2), w (d - 1)) = (L, L)` via the consecutive turns at vertices `0` and `1`, while for
`3 ≤ d` the turn at `d` from its `emb₁` predecessor matches the preceding letter `w (d - 3)`. -/
lemma single_chord_left_splice {n d : ℕ} (hd2 : 2 ≤ d) (hd_half : d ≤ n / 2)
    (w : Fin (n - 2) → Turn)
    (hwL1 : w ⟨d - 2, by omega⟩ = Turn.L) (hwL2 : w ⟨d - 1, by omega⟩ = Turn.L)
    (emb₁ : Fin (d - 1) → Fin n) (hemb₁_mono : StrictMono emb₁)
    (t₁ : ℕ) (ht₁ : t₁ < d - 1) (hemb₁_end : emb₁ ⟨t₁, ht₁⟩ = ⟨d, by omega⟩)
    (hemb₁_gt1 : ∀ j : Fin (d - 1), 1 < (emb₁ j).1)
    (emb₂ : Fin (n - d) → Fin n) (hemb₂_mono : StrictMono emb₂)
    (hemb₂_zero : emb₂ ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (hemb₂_gt1 : ∀ j : Fin (n - d), 0 < j.1 → 1 < (emb₂ j).1)
    (hdisj : ∀ j₁ j₂, emb₁ j₁ ≠ emb₂ j₂)
    (hjunc : ∀ (hd3 : 3 ≤ d) (j : Fin (d - 1)), j ≠ ⟨t₁, ht₁⟩ →
      convexTurn (emb₁ j) ⟨d, by omega⟩ ⟨0, by omega⟩ = w ⟨d - 3, by omega⟩) :
    ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧ HasChord π d := by
  have hdn : 2 * d ≤ n := by omega
  let u₁ : Fin (d - 1 - 2) → Turn := fun i => w ⟨i.1, by omega⟩
  let u₂ : Fin (n - d - 2) → Turn := fun i => w ⟨d + i.1, by omega⟩
  let π₁ := endPerm (d - 1) t₁ u₁
  let π₂ := peelPerm (n - d) u₂
  let F : Fin n → Fin n := fun k =>
    if hk1 : k.1 < d - 1 then emb₁ (π₁ ⟨k.1, hk1⟩)
    else if k.1 = d - 1 then ⟨0, by omega⟩
    else emb₂ (π₂ ⟨k.1 - d, by omega⟩)
  have hF_inj : Function.Injective F := by
    intro a b hab
    dsimp only [F] at hab
    by_cases ha1 : a.1 < d - 1 <;> by_cases hb1 : b.1 < d - 1
    · rw [ccDiteTrue ha1, ccDiteTrue hb1] at hab
      have := π₁.injective (hemb₁_mono.injective hab)
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · rw [ccDiteTrue ha1, ccDiteFalse hb1] at hab
      by_cases hb2 : b.1 = d - 1
      · rw [ccIteTrue hb2] at hab
        have := hemb₁_gt1 (π₁ ⟨a.1, ha1⟩); rw [hab] at this; dsimp at this; omega
      · rw [ccIteFalse hb2] at hab; exact False.elim (hdisj _ _ hab)
    · rw [ccDiteFalse ha1, ccDiteTrue hb1] at hab
      by_cases ha2 : a.1 = d - 1
      · rw [ccIteTrue ha2] at hab
        have := hemb₁_gt1 (π₁ ⟨b.1, hb1⟩); rw [← hab] at this; dsimp at this; omega
      · rw [ccIteFalse ha2] at hab; exact False.elim (hdisj _ _ hab.symm)
    · rw [ccDiteFalse ha1, ccDiteFalse hb1] at hab
      by_cases ha2 : a.1 = d - 1 <;> by_cases hb2 : b.1 = d - 1
      · exact Fin.ext (by omega)
      · rw [ccIteTrue ha2, ccIteFalse hb2] at hab
        set j := π₂ ⟨b.1 - d, by omega⟩
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq, hemb₂_zero] at hab; simp [Fin.ext_iff] at hab
        · have := hemb₂_gt1 j (by omega); rw [← hab] at this; dsimp at this; omega
      · rw [ccIteFalse ha2, ccIteTrue hb2] at hab
        set j := π₂ ⟨a.1 - d, by omega⟩
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq, hemb₂_zero] at hab; simp [Fin.ext_iff] at hab
        · have := hemb₂_gt1 j (by omega); rw [hab] at this; dsimp at this; omega
      · rw [ccIteFalse ha2, ccIteFalse hb2] at hab
        have := π₂.injective (hemb₂_mono.injective hab)
        have hval : a.1 - d = b.1 - d := by simpa [Fin.ext_iff] using this
        exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj, rfl⟩)
  have hπ_apply : ∀ k : Fin n, π k = F k := fun _ => rfl
  have hF_dm2 : F ⟨d - 2, by omega⟩ = ⟨d, by omega⟩ := by
    dsimp only [F]; rw [ccDiteTrue (by omega)]
    have hlast : π₁ ⟨d - 2, by omega⟩ = ⟨t₁, ht₁⟩ := by
      have heq : (⟨d - 2, by omega⟩ : Fin (d - 1)) = ⟨d - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact endPerm_last (by omega) ht₁ u₁
    rw [hlast, hemb₁_end]
  have hF_dm1 : F ⟨d - 1, by omega⟩ = ⟨0, by omega⟩ := by
    dsimp only [F]; rw [ccDiteFalse (by omega), ccIteTrue rfl]
  have hF_d : F ⟨d, by omega⟩ = ⟨1, by omega⟩ := by
    dsimp only [F]; rw [ccDiteFalse (by omega), ccIteFalse (by omega)]
    have h0 : (⟨d - d, by omega⟩ : Fin (n - d)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self d)
    have hp0 : π₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; rfl
    rw [h0, hp0, hemb₂_zero]
  refine ⟨π, ?_, ?_⟩
  · funext i
    have hi_lt := i.2
    let i0 : Fin n := ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩
    let i1 : Fin n := ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩
    let i2 : Fin n := ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩
    change convexTurn (F i0) (F i1) (F i2) = w i
    by_cases h1 : i.1 + 2 < d - 1
    · dsimp only [F, i0, i1, i2]
      rw [ccDiteTrue (by omega), ccDiteTrue (by omega), ccDiteTrue h1, ccConvexTurn_strictMono hemb₁_mono]
      exact congrFun (convexTurningCode_endPerm (d - 1) t₁ u₁) ⟨i.1, by omega⟩
    · by_cases h2 : i.1 + 2 = d - 1
      · have hd3 : 3 ≤ d := by omega
        have e1 : i1 = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp [i1]; omega)
        have e2 : i2 = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp [i2]; omega)
        rw [e1, e2, hF_dm2, hF_dm1]
        have hF0 : F i0 = emb₁ (π₁ ⟨i.1, by omega⟩) := by
          dsimp only [F, i0]; rw [ccDiteTrue (by omega)]
        rw [hF0]
        have hne : π₁ ⟨i.1, by omega⟩ ≠ ⟨t₁, ht₁⟩ := fun heq => by
          have hlast : π₁ ⟨d - 1 - 1, by omega⟩ = ⟨t₁, ht₁⟩ := endPerm_last (by omega) ht₁ u₁
          have := π₁.injective (heq.trans hlast.symm)
          simp [Fin.ext_iff] at this; omega
        rw [hjunc hd3 _ hne]
        congr 1; ext; dsimp; omega
      · by_cases h3 : i.1 = d - 2
        · have e0 : i0 = ⟨d - 2, by omega⟩ := Fin.ext h3
          have e1 : i1 = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp [i1]; omega)
          have e2 : i2 = ⟨d, by omega⟩ := Fin.ext (by dsimp [i2]; omega)
          have hi_eq : i = ⟨d - 2, by omega⟩ := Fin.ext h3
          rw [e0, e1, e2, hF_dm2, hF_dm1, hF_d, hi_eq, hwL1]
          apply convexTurn_eq_L_of_ccw
          right; left; simp only [Fin.lt_def]; omega
        · by_cases h4 : i.1 = d - 1
          · have e0 : i0 = ⟨d - 1, by omega⟩ := Fin.ext h4
            have e1 : i1 = ⟨d, by omega⟩ := Fin.ext (by dsimp [i1]; omega)
            have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext h4
            rw [e0, e1, hF_dm1, hF_d, hi_eq, hwL2]
            have hF2 : F i2 = emb₂ (π₂ ⟨i.1 + 2 - d, by omega⟩) := by
              dsimp only [F, i2]; rw [ccDiteFalse (by omega), ccIteFalse (by omega)]
            rw [hF2]
            have hne0 : (π₂ ⟨i.1 + 2 - d, by omega⟩).1 ≠ 0 := fun hz => by
              have hp0 : π₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; rfl
              have := π₂.injective ((Fin.ext hz).trans hp0.symm)
              simp [Fin.ext_iff] at this; omega
            have hgt1 : 1 < (emb₂ (π₂ ⟨i.1 + 2 - d, by omega⟩)).1 := hemb₂_gt1 _ (by omega)
            apply convexTurn_eq_L_of_ccw
            left; rw [Fin.lt_def, Fin.lt_def]; exact ⟨by dsimp; omega, hgt1⟩
          · have hd_le : d ≤ i.1 := by omega
            dsimp only [F, i0, i1, i2]
            rw [ccDiteFalse (by omega), ccIteFalse (by omega),
                ccDiteFalse (by omega), ccIteFalse (by omega),
                ccDiteFalse (by omega), ccIteFalse (by omega),
                ccConvexTurn_strictMono hemb₂_mono]
            let j : Fin (n - d - 2) := ⟨i.1 - d, by omega⟩
            have s0 : (⟨i.1 - d, by omega⟩ : Fin (n - d)) =
                ⟨j.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j.2 : j.1 + 2 < n - d))⟩ := rfl
            have s1 : (⟨i.1 + 1 - d, by omega⟩ : Fin (n - d)) =
                ⟨j.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j.2 : j.1 + 2 < n - d)⟩ :=
              Fin.ext (by dsimp [j]; omega)
            have s2 : (⟨i.1 + 2 - d, by omega⟩ : Fin (n - d)) =
                ⟨j.1 + 2, Nat.add_lt_of_lt_sub j.2⟩ :=
              Fin.ext (by dsimp [j]; omega)
            rw [s0, s1, s2]
            have hc := congrFun (convexTurningCode_peelPerm (n - d) u₂) j
            unfold convexTurningCode at hc
            rw [hc]; dsimp [u₂, j]; congr 1; ext; dsimp; omega
  · let idx : Fin (n - 1) := ⟨d - 2, by omega⟩
    refine ⟨idx, ?_⟩
    simp only [hπ_apply]
    have e1 : ∀ h, (⟨idx.1, h⟩ : Fin n) = ⟨d - 2, by omega⟩ := fun _ => rfl
    have e2 : ∀ h, (⟨idx.1 + 1, h⟩ : Fin n) = ⟨d - 1, by omega⟩ :=
      fun _ => Fin.ext (by dsimp [idx]; omega)
    rw [e1, e2, hF_dm2, hF_dm1]
    unfold chordLen; dsimp
    rw [ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega

/-- **Universal Single-Chord Realizability (`single_edge_cover_zn`):**
For every `n ≥ 3`, every `w : Fin (n - 2) → Turn`, and every `1 ≤ d ≤ n / 2`, there exists a
spanning path `π` on `Fin n` with `convexTurningCode π = w` realizing chord length `d`. -/
theorem exists_path_with_chord {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2) :
    ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧ HasChord π d := by
  have hdn : 2 * d ≤ n := by omega
  by_cases hd_one : d = 1
  · subst hd_one; exact ⟨peelPerm n w, convexTurningCode_peelPerm n w, peelPerm_hasChord_one hn w⟩
  · have hd_ge2 : 2 ≤ d := by omega
    by_cases hsw : w ⟨d - 2, by omega⟩ = w ⟨d - 1, by omega⟩
    · have hleft_case : ∀ u : Fin (n - 2) → Turn,
          u ⟨d - 2, by omega⟩ = Turn.L → u ⟨d - 1, by omega⟩ = Turn.L →
          ∃ π : Equiv.Perm (Fin n), convexTurningCode π = u ∧ HasChord π d := by
        intro u hu1 hu2
        by_cases hsubA : d = 2 ∨ (∃ _ : 3 ≤ d, u ⟨d - 3, by omega⟩ = Turn.L)
        · let emb₁ : Fin (d - 1) → Fin n := fun j => ⟨j.1 + 2, by omega⟩
          let emb₂ : Fin (n - d) → Fin n := fun j =>
            ⟨if j.1 = 0 then 1 else j.1 + d, by split_ifs <;> omega⟩
          apply single_chord_left_splice hd_ge2 hd2 u hu1 hu2 emb₁
            (fun x y hxy => by simp only [Fin.lt_def, emb₁] at hxy ⊢; omega)
            (d - 2) (by omega) (by ext; dsimp [emb₁]; omega) (fun j => by dsimp [emb₁]; omega)
            emb₂ (fun x y hxy => by simp only [Fin.lt_def, emb₂] at hxy ⊢; split_ifs <;> omega)
            (by ext; dsimp [emb₂]) (fun j hj => by dsimp [emb₂]; rw [ccIteFalse (by omega)]; omega)
            (fun j₁ j₂ h => by
              have := congrArg Fin.val h; dsimp [emb₁, emb₂] at this; split_ifs at this <;> omega)
          intro hd3 j hj_ne
          rcases hsubA with rfl | ⟨_, hu3⟩
          · omega
          · rw [hu3]
            have _ : j.1 ≠ d - 2 := Fin.val_ne_of_ne hj_ne
            apply convexTurn_eq_L_of_ccw
            right; right; simp only [Fin.lt_def, emb₁]; omega
        · have hd3 : 3 ≤ d := by
            by_contra hc; exact hsubA (Or.inl (by omega))
          have hu3 : u ⟨d - 3, by omega⟩ = Turn.R := by
            cases hval : u ⟨d - 3, by omega⟩
            · exact False.elim (hsubA (Or.inr ⟨hd3, hval⟩))
            · rfl
          let emb₁ : Fin (d - 1) → Fin n := fun j => ⟨j.1 + d, by omega⟩
          let emb₂ : Fin (n - d) → Fin n := fun j =>
            ⟨if j.1 + 1 < d then j.1 + 1 else j.1 + d, by split_ifs <;> omega⟩
          apply single_chord_left_splice hd_ge2 hd2 u hu1 hu2 emb₁
            (fun x y hxy => by simp only [Fin.lt_def, emb₁] at hxy ⊢; omega)
            0 (by omega) (by ext; dsimp [emb₁]; omega) (fun j => by dsimp [emb₁]; omega)
            emb₂ (fun x y hxy => by simp only [Fin.lt_def, emb₂] at hxy ⊢; split_ifs <;> omega)
            (by ext; dsimp [emb₂]; rw [ccIteTrue (by omega)])
            (fun j hj => by dsimp [emb₂]; split_ifs <;> omega)
            (fun j₁ j₂ h => by
              have := congrArg Fin.val h; dsimp [emb₁, emb₂] at this; split_ifs at this <;> omega)
          intro _ j hj_ne
          rw [hu3]
          have hj_pos : 0 < j.1 := by
            have := Fin.val_ne_of_ne hj_ne; dsimp at this; omega
          apply convexTurn_eq_R_of_cw (fun h => by
            have := congrArg Fin.val h; dsimp [emb₁] at this; omega)
          simp only [Fin.lt_def, emb₁]; omega
      cases hw_val : w ⟨d - 2, by omega⟩
      · exact hleft_case w hw_val (hsw.symm.trans hw_val)
      · have hc1 : compCode w ⟨d - 2, by omega⟩ = Turn.L := by unfold compCode; rw [hw_val]; rfl
        have hc2 : compCode w ⟨d - 1, by omega⟩ = Turn.L := by
          unfold compCode; rw [← hsw, hw_val]; rfl
        rcases hleft_case (compCode w) hc1 hc2 with ⟨π, hπ_code, hπ_ch⟩
        refine ⟨reflPermCC n * π, ?_, (hasChord_reflPermCC π d).mpr hπ_ch⟩
        rw [convexTurningCode_reflPermCC, hπ_code, ccCompCode_invol]
    · exact ⟨peelPerm n w, convexTurningCode_peelPerm n w,
        peeling_covers_switch_chords hn w hd1 hd2 (Or.inr (Or.inl ⟨hd_ge2, hsw⟩))⟩

/-- **Unconditional Equal-Bigram Covering Theorem:**
Every turning code `w : Fin (n - 2) → Turn` with at most `c` equal-bigram positions covers
convex `K_n` with at most `(c + 1) * n` spanning paths. -/
theorem convexCoveredBy_of_equalBigrams_le {n c : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 2) → Turn) (hc : (equalBigramFinset w).card ≤ c) :
    ConvexCoveredBy n w ((c + 1) * n) := by
  apply convexOrbitCover_imp_convexCoveredBy (by omega)
  let E := equalBigramFinset w
  let k := E.card
  let eEmb := E.orderEmbOfFin (rfl : E.card = k)
  have hchoice : ∀ r : Fin k,
      ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧
        HasChord π (min ((eEmb r).1 + 2) (n - ((eEmb r).1 + 2))) := by
    intro r
    have _ := (eEmb r).2
    set d₀ := min ((eEmb r).1 + 2) (n - ((eEmb r).1 + 2))
    exact exists_path_with_chord hn w
      (by dsimp [d₀]; simp only [Nat.min_def]; split_ifs <;> omega)
      (by dsimp [d₀]; simp only [Nat.min_def]; split_ifs <;> omega)
  let Seed : Fin (k + 1) → Equiv.Perm (Fin n) := fun r =>
    if hr : r.1 < k then Classical.choose (hchoice ⟨r.1, hr⟩) else peelPerm n w
  refine ⟨k + 1, Nat.add_le_add_right hc 1, Seed, fun r => ?_, fun d hd1 hd2 => ?_⟩
  · dsimp only [Seed]
    by_cases hr : r.1 < k
    · rw [ccDiteTrue hr]; exact (Classical.choose_spec (hchoice ⟨r.1, hr⟩)).1
    · rw [ccDiteFalse hr]; exact convexTurningCode_peelPerm n w
  · by_cases hd_one : d = 1
    · refine ⟨⟨k, by omega⟩, ?_⟩
      dsimp only [Seed]; rw [ccDiteFalse (by omega), hd_one]
      exact peelPerm_hasChord_one hn w
    · have hd_ge2 : 2 ≤ d := by omega
      by_cases hsw : w ⟨d - 2, by omega⟩ = w ⟨d - 1, by omega⟩
      · let b : Fin (n - 3) := ⟨d - 2, by omega⟩
        have hb_eq : w ⟨b.1, by omega⟩ = w ⟨b.1 + 1, by omega⟩ := by
          have hidx : (⟨b.1 + 1, by omega⟩ : Fin (n - 2)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by dsimp [b]; omega)
          rw [hidx]; exact hsw
        have hb_mem : b ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_eq⟩
        have hb_range : b ∈ Set.range eEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hb_mem
        rcases hb_range with ⟨r, hr_eq⟩
        refine ⟨⟨r.1, by omega⟩, ?_⟩
        dsimp only [Seed]; rw [ccDiteTrue r.2]
        have hmin : min ((eEmb r).1 + 2) (n - ((eEmb r).1 + 2)) = d := by
          rw [hr_eq]; dsimp [b]; rw [show d - 2 + 2 = d by omega]
          exact Nat.min_eq_left (by omega)
        have hspec := (Classical.choose_spec (hchoice ⟨r.1, r.2⟩)).2
        exact Eq.mp (congrArg (HasChord _) hmin) hspec
      · refine ⟨⟨k, by omega⟩, ?_⟩
        dsimp only [Seed]; rw [ccDiteFalse (by omega)]
        exact peeling_covers_switch_chords hn w hd1 hd2 (Or.inr (Or.inl ⟨hd_ge2, hsw⟩))

/-- **Two-Arc Bipartite Turn-Decoupling Lemma**:
under the three order comparisons `a₁ < b₁`, `a₂ < b₁`, `a₂ < b₂` and two distinctness hypotheses
`a₁ ≠ a₂`, `b₁ ≠ b₂` in `Fin n`, alternating steps decouple cyclic turns into coordinate
monotonicity: `convexTurn a₁ b₁ a₂ = L ↔ a₂ < a₁` and `convexTurn b₁ a₂ b₂ = L ↔ b₂ < b₁`
(used by the internal batch theorem `bipartite_ll_batch_exists`). -/
theorem twoArc_turn_decoupling {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha1b1 : a₁ < b₁) (ha2b1 : a₂ < b₁) (ha2b2 : a₂ < b₂)
    (hne_a : a₁ ≠ a₂) (hne_b : b₁ ≠ b₂) :
    (convexTurn a₁ b₁ a₂ = Turn.L ↔ a₂ < a₁) ∧
    (convexTurn b₁ a₂ b₂ = Turn.L ↔ b₂ < b₁) := by
  have _ := Fin.val_ne_of_ne hne_a
  have _ := Fin.val_ne_of_ne hne_b
  constructor
  · unfold convexTurn
    change (if ccCycSub n b₁.1 a₁.1 < ccCycSub n a₂.1 a₁.1 then Turn.L else Turn.R) = Turn.L ↔ a₂ < a₁
    have hiff : ccCycSub n b₁.1 a₁.1 < ccCycSub n a₂.1 a₁.1 ↔ a₂ < a₁ := by
      rw [ccConvex_ccw_triple_iff a₂ (ne_of_lt ha1b1)]; simp only [Fin.lt_def] at ha1b1 ha2b1 ⊢; omega
    by_cases h : a₂ < a₁
    · rw [ccIteTrue (hiff.mpr h)]; simp [h]
    · rw [ccIteFalse (mt hiff.mp h)]; simp [h]
  · unfold convexTurn
    change (if ccCycSub n a₂.1 b₁.1 < ccCycSub n b₂.1 b₁.1 then Turn.L else Turn.R) = Turn.L ↔ b₂ < b₁
    have hiff : ccCycSub n a₂.1 b₁.1 < ccCycSub n b₂.1 b₁.1 ↔ b₂ < b₁ := by
      rw [ccConvex_ccw_triple_iff b₂ (ne_of_lt ha2b1).symm]; simp only [Fin.lt_def] at ha2b1 ha2b2 ⊢; omega
    by_cases h : b₂ < b₁
    · rw [ccIteTrue (hiff.mpr h)]; simp [h]
    · rw [ccIteFalse (mt hiff.mp h)]; simp [h]

/-! ### Section 4A: Band Orbit Combinators & Forward-Interval Bipartite State Machine -/

/-- Orbit cover of a finite set `S : Finset ℕ` of candidate chord lengths using `≤ K` seed paths. -/
def BandOrbitCover (n : ℕ) (w : Fin (n - 2) → Turn) (S : Finset ℕ) (K : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ K) (Seed : Fin m → Equiv.Perm (Fin n)),
    (∀ r, convexTurningCode (Seed r) = w) ∧
    (∀ d ∈ S, 1 ≤ d → d ≤ n / 2 → ∃ r, HasChord (Seed r) d)

lemma bandOrbitCover_empty (n : ℕ) (w : Fin (n - 2) → Turn) :
    BandOrbitCover n w ∅ 0 :=
  ⟨0, le_rfl, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun _ hd => by simp at hd⟩

lemma bandOrbitCover_mono {n : ℕ} {w : Fin (n - 2) → Turn} {S' S : Finset ℕ} {K K' : ℕ}
    (hsub : S' ⊆ S) (hK : K ≤ K') (h : BandOrbitCover n w S K) :
    BandOrbitCover n w S' K' := by
  rcases h with ⟨m, hm, Seed, hcode, hcov⟩
  exact ⟨m, le_trans hm hK, Seed, hcode, fun d hd => hcov d (hsub hd)⟩

lemma bandOrbitCover_union {n : ℕ} {w : Fin (n - 2) → Turn} {S₁ S₂ : Finset ℕ} {K₁ K₂ : ℕ}
    (h₁ : BandOrbitCover n w S₁ K₁) (h₂ : BandOrbitCover n w S₂ K₂) :
    BandOrbitCover n w (S₁ ∪ S₂) (K₁ + K₂) := by
  classical
  rcases h₁ with ⟨m₁, hm₁, Seed₁, hc₁, hv₁⟩
  rcases h₂ with ⟨m₂, hm₂, Seed₂, hc₂, hv₂⟩
  let Seed : Fin (m₁ + m₂) → Equiv.Perm (Fin n) := fun r =>
    if hr : r.1 < m₁ then Seed₁ ⟨r.1, hr⟩ else Seed₂ ⟨r.1 - m₁, by omega⟩
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Seed, fun r => ?_, fun d hd hd1 hd2 => ?_⟩
  · dsimp only [Seed]
    by_cases hr : r.1 < m₁
    · rw [ccDiteTrue hr]; exact hc₁ _
    · rw [ccDiteFalse hr]; exact hc₂ _
  · rcases Finset.mem_union.mp hd with hdS1 | hdS2
    · rcases hv₁ d hdS1 hd1 hd2 with ⟨r, hr⟩
      refine ⟨⟨r.1, by omega⟩, ?_⟩
      dsimp only [Seed]; rw [ccDiteTrue r.2]; exact hr
    · rcases hv₂ d hdS2 hd1 hd2 with ⟨r, hr⟩
      refine ⟨⟨m₁ + r.1, by omega⟩, ?_⟩
      dsimp only [Seed]; rw [ccDiteFalse (by omega)]
      have hsub : (⟨m₁ + r.1 - m₁, by omega⟩ : Fin m₂) = r := Fin.ext (by dsimp; omega)
      rwa [hsub]

def unionUpTo (F : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | b + 1 => unionUpTo F b ∪ F b

lemma mem_unionUpTo_iff (F : ℕ → Finset ℕ) (B x : ℕ) :
    x ∈ unionUpTo F B ↔ ∃ i < B, x ∈ F i := by
  induction B with
  | zero => simp [unionUpTo]
  | succ b ih =>
    simp only [unionUpTo, Finset.mem_union, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨b, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases hib : i < b
      · exact Or.inl ⟨i, hib, hx⟩
      · have heq : i = b := by omega
        exact Or.inr (heq ▸ hx)

lemma bandOrbitCover_unionUpTo {n : ℕ} {w : Fin (n - 2) → Turn} (F : ℕ → Finset ℕ) (B K : ℕ)
    (hF : ∀ i < B, BandOrbitCover n w (F i) K) :
    BandOrbitCover n w (unionUpTo F B) (B * K) := by
  induction B with
  | zero => simpa [unionUpTo] using bandOrbitCover_empty n w
  | succ b ih =>
    have h1 := ih (fun i hi => hF i (by omega))
    have h2 := hF b (by omega)
    have hu := bandOrbitCover_union h1 h2
    have hmul : b * K + K = (b + 1) * K := by ring
    rwa [hmul] at hu

def natIntervalSet (L W : ℕ) : Finset ℕ :=
  unionUpTo (fun k => {L + k}) W

lemma mem_natIntervalSet_iff {L W x : ℕ} :
    x ∈ natIntervalSet L W ↔ L ≤ x ∧ x < L + W := by
  unfold natIntervalSet
  rw [mem_unionUpTo_iff]
  constructor
  · rintro ⟨k, hk, hxk⟩
    have := Finset.mem_singleton.mp hxk; omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - L, by omega, Finset.mem_singleton.mpr (by omega)⟩

lemma bandOrbitCover_card_le {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn) (S : Finset ℕ) :
    BandOrbitCover n w S S.card := by
  let k := S.card
  let emb := S.orderEmbOfFin (rfl : S.card = k)
  have hch : ∀ r : Fin k, ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧
      (1 ≤ emb r ∧ emb r ≤ n / 2 → HasChord π (emb r)) := by
    intro r
    by_cases hb : 1 ≤ emb r ∧ emb r ≤ n / 2
    · rcases exists_path_with_chord hn w hb.1 hb.2 with ⟨π, hc, hcd⟩
      exact ⟨π, hc, fun _ => hcd⟩
    · exact ⟨peelPerm n w, convexTurningCode_peelPerm n w, fun h => False.elim (hb h)⟩
  let Seed : Fin k → Equiv.Perm (Fin n) := fun r => Classical.choose (hch r)
  refine ⟨k, le_rfl, Seed, fun r => (Classical.choose_spec (hch r)).1, fun d hdS hd1 hd2 => ?_⟩
  have hd_range : d ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hdS
  rcases hd_range with ⟨r, hr_eq⟩
  refine ⟨r, ?_⟩
  have hspec := (Classical.choose_spec (hch r)).2 ⟨by omega, by omega⟩
  exact Eq.mp (congrArg (HasChord (Seed r)) hr_eq) hspec

lemma bandOrbitCover_compCode {n : ℕ} {w : Fin (n - 2) → Turn} {S : Finset ℕ} {K : ℕ}
    (h : BandOrbitCover n (compCode w) S K) : BandOrbitCover n w S K := by
  rcases h with ⟨m, hm, Seed, hc, hv⟩
  refine ⟨m, hm, fun r => reflPermCC n * Seed r, fun r => ?_, fun d hd hd1 hd2 => ?_⟩
  · rw [convexTurningCode_reflPermCC, hc r, ccCompCode_invol]
  · rcases hv d hd hd1 hd2 with ⟨r, hr⟩
    exact ⟨r, (hasChord_reflPermCC (Seed r) d).mpr hr⟩

lemma bandOrbitCover_imp_convexOrbitCover {n : ℕ} {w : Fin (n - 2) → Turn} {S : Finset ℕ} {K : ℕ}
    (hcov_all : ∀ d, 1 ≤ d → d ≤ n / 2 → d ∈ S) (h : BandOrbitCover n w S K) :
    ConvexOrbitCover n w K := by
  rcases h with ⟨m, hm, Seed, hc, hv⟩
  exact ⟨m, hm, Seed, hc, fun d hd1 hd2 => hv d (hcov_all d hd1 hd2) hd1 hd2⟩

/-- Four-pointer interval state `(loA, hiA, loB, hiB)` for the two-arc bipartite gadget. -/
structure BipSt where
  loA : ℕ
  hiA : ℕ
  loB : ℕ
  hiB : ℕ

def bipNext {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ)
    (t : ℕ) (st : BipSt) : BipSt :=
  if ht1 : t < K - 1 then
    if isSlot ⟨t, ht1⟩ = true then
      let d := targetAt ⟨t, ht1⟩
      let av := min st.hiA (st.hiB - d)
      ⟨st.loA, av - 1, st.loB, av + d - 1⟩
    else
      let loA' := if wa ⟨t, by omega⟩ = Turn.L then st.loA else st.loA + 1
      let hiA' := if wa ⟨t, by omega⟩ = Turn.L then st.hiA - 1 else st.hiA
      let loB' := if wb ⟨t, ht1⟩ = Turn.L then st.loB else st.loB + 1
      let hiB' := if wb ⟨t, ht1⟩ = Turn.L then st.hiB - 1 else st.hiB
      ⟨loA', hiA', loB', hiB'⟩
  else if htK : t < K then
    let loA' := if wa ⟨t, htK⟩ = Turn.L then st.loA else st.loA + 1
    let hiA' := if wa ⟨t, htK⟩ = Turn.L then st.hiA - 1 else st.hiA
    ⟨loA', hiA', st.loB, st.hiB⟩
  else st

def bipState {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax : ℕ) : ℕ → BipSt
  | 0 => ⟨1, 3 * K + 2, 3 * K + 6, 3 * K + 2 + dMax⟩
  | t + 1 => bipNext wa wb isSlot targetAt t (bipState wa wb isSlot targetAt dMax t)

@[simp] lemma bipState_zero {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax : ℕ) :
    bipState wa wb isSlot targetAt dMax 0 = ⟨1, 3 * K + 2, 3 * K + 6, 3 * K + 2 + dMax⟩ := rfl

lemma bipState_succ {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax t : ℕ) :
    bipState wa wb isSlot targetAt dMax (t + 1) =
      bipNext wa wb isSlot targetAt t (bipState wa wb isSlot targetAt dMax t) := rfl

def bipA {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax t : ℕ) : ℕ :=
  let st := bipState wa wb isSlot targetAt dMax t
  if ht1 : t < K - 1 then
    if isSlot ⟨t, ht1⟩ = true then min st.hiA (st.hiB - targetAt ⟨t, ht1⟩)
    else if wa ⟨t, by omega⟩ = Turn.L then st.hiA else st.loA
  else if htK : t < K then
    if wa ⟨t, htK⟩ = Turn.L then st.hiA else st.loA
  else st.loA

def bipB {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax t : ℕ) : ℕ :=
  let st := bipState wa wb isSlot targetAt dMax t
  if ht1 : t < K - 1 then
    if isSlot ⟨t, ht1⟩ = true then min st.hiA (st.hiB - targetAt ⟨t, ht1⟩) + targetAt ⟨t, ht1⟩
    else if wb ⟨t, ht1⟩ = Turn.L then st.hiB else st.loB
  else st.loB

def bipLastD {K : ℕ} (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax : ℕ) : ℕ → ℕ
  | 0 => dMax
  | t + 1 =>
    if ht1 : t < K - 1 then
      if isSlot ⟨t, ht1⟩ = true then targetAt ⟨t, ht1⟩
      else bipLastD isSlot targetAt dMax t
    else bipLastD isSlot targetAt dMax t

@[simp] lemma bipLastD_zero {K : ℕ} (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax : ℕ) :
    bipLastD isSlot targetAt dMax 0 = dMax := rfl

lemma bipLastD_succ {K : ℕ} (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax t : ℕ) :
    bipLastD isSlot targetAt dMax (t + 1) =
      if ht1 : t < K - 1 then
        if isSlot ⟨t, ht1⟩ = true then targetAt ⟨t, ht1⟩
        else bipLastD isSlot targetAt dMax t
      else bipLastD isSlot targetAt dMax t := rfl

lemma bipLastD_spec {K : ℕ} (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ)
    (dMin dMax : ℕ) (hmin_max : dMin ≤ dMax)
    (hmin : ∀ u : Fin (K - 1), isSlot u = true → dMin ≤ targetAt u)
    (t : ℕ) :
    dMin ≤ bipLastD isSlot targetAt dMax t ∧
    (bipLastD isSlot targetAt dMax t = dMax ∨
      ∃ s : Fin (K - 1), s.1 < t ∧ isSlot s = true ∧ bipLastD isSlot targetAt dMax t = targetAt s) := by
  induction t with
  | zero => exact ⟨hmin_max, Or.inl rfl⟩
  | succ t ih =>
    rw [bipLastD_succ]
    by_cases ht1 : t < K - 1
    · rw [ccDiteTrue ht1]
      by_cases hsl : isSlot ⟨t, ht1⟩ = true
      · rw [ccIteTrue hsl]
        exact ⟨hmin ⟨t, ht1⟩ hsl, Or.inr ⟨⟨t, ht1⟩, by dsimp; omega, hsl, rfl⟩⟩
      · rw [ccIteFalse hsl]
        refine ⟨ih.1, ?_⟩
        rcases ih.2 with h0 | ⟨s, hs_lt, hs_sl, hs_eq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨s, by omega, hs_sl, hs_eq⟩
    · rw [ccDiteFalse ht1]
      refine ⟨ih.1, ?_⟩
      rcases ih.2 with h0 | ⟨s, hs_lt, hs_sl, hs_eq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, by omega, hs_sl, hs_eq⟩

lemma bipState_inv {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ)
    (dMin dMax : ℕ) (hdMin_pos : 1 ≤ dMin) (hmin_max : dMin ≤ dMax)
    (hmin : ∀ u : Fin (K - 1), isSlot u = true → dMin ≤ targetAt u)
    (hmax : ∀ u : Fin (K - 1), isSlot u = true → targetAt u ≤ dMax)
    (hanti : ∀ u v : Fin (K - 1), u < v → isSlot u = true → isSlot v = true → targetAt v ≤ targetAt u)
    {t : ℕ} (ht : t ≤ K) :
    let st := bipState wa wb isSlot targetAt dMax t
    1 ≤ st.loA ∧ st.loA ≤ 1 + t ∧
    3 * K + 2 ≤ st.hiA + t ∧ st.hiA ≤ 3 * K + 2 ∧
    3 * K + 6 ≤ st.loB ∧ st.loB ≤ 3 * K + 6 + t ∧
    3 * K + 2 + bipLastD isSlot targetAt dMax t ≤ st.hiB + t ∧ st.hiB ≤ 3 * K + 2 + dMax := by
  induction t with
  | zero => dsimp; omega
  | succ t ih =>
    have htK : t < K := by omega
    rcases ih (by omega) with ⟨hloA1, hloA2, hhiA1, hhiA2, hloB1, hloB2, hhiB1, hhiB2⟩
    have hspec := bipLastD_spec isSlot targetAt dMin dMax hmin_max hmin t
    dsimp only
    rw [bipState_succ, bipLastD_succ]
    unfold bipNext
    by_cases ht1 : t < K - 1
    · rw [ccDiteTrue ht1, ccDiteTrue ht1]
      by_cases hsl : isSlot ⟨t, ht1⟩ = true
      · rw [ccIteTrue hsl, ccIteTrue hsl]
        have hd_ge : dMin ≤ targetAt ⟨t, ht1⟩ := hmin ⟨t, ht1⟩ hsl
        have hd_le_last : targetAt ⟨t, ht1⟩ ≤ bipLastD isSlot targetAt dMax t := by
          rcases hspec.2 with h0 | ⟨s, hs_lt, hs_sl, hs_eq⟩
          · rw [h0]; exact hmax ⟨t, ht1⟩ hsl
          · rw [hs_eq]; exact hanti s ⟨t, ht1⟩ (by rw [Fin.lt_def]; exact hs_lt) hs_sl hsl
        dsimp only [Nat.min_def]; split_ifs <;> omega
      · rw [ccIteFalse hsl, ccIteFalse hsl]
        dsimp only; split_ifs <;> omega
    · rw [ccDiteFalse ht1, ccDiteFalse ht1, ccDiteTrue htK]
      dsimp only; split_ifs <;> omega

/-! ### Section 4B1: Bipartite Coordinate Bounds, Injectivity & Turn Monotonicity -/

structure BipValidParams {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMin dMax : ℕ) : Prop where
  dMin_ge : 2 * K + 4 ≤ dMin
  min_le_max : dMin ≤ dMax
  slot_ge_min : ∀ u : Fin (K - 1), isSlot u = true → dMin ≤ targetAt u
  slot_le_max : ∀ u : Fin (K - 1), isSlot u = true → targetAt u ≤ dMax
  slot_anti : ∀ u v : Fin (K - 1), u < v → isSlot u = true → isSlot v = true → targetAt v ≤ targetAt u
  slot_turns : ∀ u : Fin (K - 1), isSlot u = true → wa ⟨u.1, by omega⟩ = Turn.L ∧ wb u = Turn.L

lemma bipTarget_le_lastD {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax)
    {t : ℕ} (ht1 : t < K - 1) (hsl : isSlot ⟨t, ht1⟩ = true) :
    targetAt ⟨t, ht1⟩ ≤ bipLastD isSlot targetAt dMax t := by
  have hspec := bipLastD_spec isSlot targetAt dMin dMax hp.min_le_max hp.slot_ge_min t
  rcases hspec.2 with h0 | ⟨s, hs_lt, hs_sl, hs_eq⟩
  · rw [h0]; exact hp.slot_le_max ⟨t, ht1⟩ hsl
  · rw [hs_eq]; exact hp.slot_anti s ⟨t, ht1⟩ (by rw [Fin.lt_def]; exact hs_lt) hs_sl hsl

lemma bipState_step_mono {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {t : ℕ} (ht : t < K) :
    let st := bipState wa wb isSlot targetAt dMax t
    let st' := bipState wa wb isSlot targetAt dMax (t + 1)
    st.loA ≤ st'.loA ∧ st'.hiA ≤ st.hiA ∧ st.loB ≤ st'.loB ∧ st'.hiB ≤ st.hiB := by
  have _ := hp.dMin_ge
  have hinv := bipState_inv wa wb isSlot targetAt dMin dMax (by omega) hp.min_le_max
    hp.slot_ge_min hp.slot_le_max hp.slot_anti (show t ≤ K by omega)
  dsimp only at hinv ⊢
  rw [bipState_succ]; unfold bipNext
  by_cases ht1 : t < K - 1
  · rw [ccDiteTrue ht1]
    by_cases hsl : isSlot ⟨t, ht1⟩ = true
    · rw [ccIteTrue hsl]
      have _ := bipTarget_le_lastD hp ht1 hsl
      have _ := hp.slot_ge_min ⟨t, ht1⟩ hsl
      dsimp only [Nat.min_def]; split_ifs <;> omega
    · rw [ccIteFalse hsl]; dsimp only; split_ifs <;> omega
  · rw [ccDiteFalse ht1, ccDiteTrue ht]; dsimp only; split_ifs <;> omega

lemma bipState_mono {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {t s : ℕ} (hts : t ≤ s) (hs : s ≤ K) :
    let st := bipState wa wb isSlot targetAt dMax t
    let ss := bipState wa wb isSlot targetAt dMax s
    st.loA ≤ ss.loA ∧ ss.hiA ≤ st.hiA ∧ st.loB ≤ ss.loB ∧ ss.hiB ≤ st.hiB := by
  induction s, hts using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ s _ ih =>
    rcases ih (by omega) with ⟨a1, a2, b1, b2⟩
    rcases bipState_step_mono hp (show s < K by omega) with ⟨c1, c2, d1, d2⟩
    exact ⟨le_trans a1 c1, le_trans c2 a2, le_trans b1 d1, le_trans d2 b2⟩

lemma bipA_mem {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {s : ℕ} (hs : s ≤ K) :
    let st := bipState wa wb isSlot targetAt dMax s
    st.loA ≤ bipA wa wb isSlot targetAt dMax s ∧ bipA wa wb isSlot targetAt dMax s ≤ st.hiA := by
  have _ := hp.dMin_ge
  have hinv := bipState_inv wa wb isSlot targetAt dMin dMax (by omega) hp.min_le_max
    hp.slot_ge_min hp.slot_le_max hp.slot_anti hs
  dsimp only at hinv ⊢
  unfold bipA; dsimp only
  by_cases hs1 : s < K - 1
  · rw [ccDiteTrue hs1]
    by_cases hsl : isSlot ⟨s, hs1⟩ = true
    · rw [ccIteTrue hsl]
      have _ := bipTarget_le_lastD hp hs1 hsl
      dsimp only [Nat.min_def]; split_ifs <;> omega
    · rw [ccIteFalse hsl]; split_ifs <;> omega
  · rw [ccDiteFalse hs1]
    by_cases hsK : s < K
    · rw [ccDiteTrue hsK]; split_ifs <;> omega
    · rw [ccDiteFalse hsK]; omega

lemma bipB_mem {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {s : ℕ} (hs : s < K) :
    let st := bipState wa wb isSlot targetAt dMax s
    st.loB ≤ bipB wa wb isSlot targetAt dMax s ∧ bipB wa wb isSlot targetAt dMax s ≤ st.hiB := by
  have _ := hp.dMin_ge
  have hinv := bipState_inv wa wb isSlot targetAt dMin dMax (by omega) hp.min_le_max
    hp.slot_ge_min hp.slot_le_max hp.slot_anti (show s ≤ K by omega)
  have hspec := bipLastD_spec isSlot targetAt dMin dMax hp.min_le_max hp.slot_ge_min s
  dsimp only at hinv ⊢
  unfold bipB; dsimp only
  by_cases hs1 : s < K - 1
  · rw [ccDiteTrue hs1]
    by_cases hsl : isSlot ⟨s, hs1⟩ = true
    · rw [ccIteTrue hsl]
      have _ := bipTarget_le_lastD hp hs1 hsl
      have _ := hp.slot_ge_min ⟨s, hs1⟩ hsl
      dsimp only [Nat.min_def]; split_ifs <;> omega
    · rw [ccIteFalse hsl]; split_ifs <;> omega
  · rw [ccDiteFalse hs1]; omega

lemma bipA_vs_future {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {t s : ℕ} (hts : t < s) (hs : s ≤ K) :
    if wa ⟨t, by omega⟩ = Turn.L then
      bipA wa wb isSlot targetAt dMax s < bipA wa wb isSlot targetAt dMax t
    else
      bipA wa wb isSlot targetAt dMax t < bipA wa wb isSlot targetAt dMax s := by
  have _ := hp.dMin_ge
  have hmem := bipA_mem hp hs
  have hmono := bipState_mono hp (show t + 1 ≤ s by omega) hs
  have hinv := bipState_inv wa wb isSlot targetAt dMin dMax (by omega) hp.min_le_max
    hp.slot_ge_min hp.slot_le_max hp.slot_anti (show t ≤ K by omega)
  dsimp only at hmem hmono hinv
  rw [bipState_succ] at hmono
  have hat : bipA wa wb isSlot targetAt dMax t =
      let st := bipState wa wb isSlot targetAt dMax t
      if ht1 : t < K - 1 then
        if isSlot ⟨t, ht1⟩ = true then min st.hiA (st.hiB - targetAt ⟨t, ht1⟩)
        else if wa ⟨t, by omega⟩ = Turn.L then st.hiA else st.loA
      else if htK : t < K then
        if wa ⟨t, htK⟩ = Turn.L then st.hiA else st.loA
      else st.loA := rfl
  unfold bipNext at hmono
  by_cases ht1 : t < K - 1
  · rw [ccDiteTrue ht1] at hmono
    dsimp only at hat; rw [ccDiteTrue ht1] at hat
    by_cases hsl : isSlot ⟨t, ht1⟩ = true
    · have hwL : wa ⟨t, by omega⟩ = Turn.L := (hp.slot_turns ⟨t, ht1⟩ hsl).1
      rw [ccIteTrue hsl] at hmono hat
      rw [ccIteTrue hwL, hat]
      have _ := bipTarget_le_lastD hp ht1 hsl
      dsimp only [Nat.min_def] at hmono ⊢; split_ifs at hmono ⊢ <;> omega
    · rw [ccIteFalse hsl] at hmono hat
      dsimp only at hmono
      cases hwa : wa ⟨t, by omega⟩
      · simp only [hwa, ↓reduceIte] at hmono hat ⊢; rw [hat]; omega
      · have hR : (Turn.R = Turn.L) ↔ False := by decide
        simp only [hwa, hR, ↓reduceIte] at hmono hat ⊢; rw [hat]; omega
  · have htK : t < K := by omega
    rw [ccDiteFalse ht1, ccDiteTrue htK] at hmono
    dsimp only at hmono hat; rw [ccDiteFalse ht1, ccDiteTrue htK] at hat
    cases hwa : wa ⟨t, htK⟩
    · simp only [hwa, ↓reduceIte] at hmono hat ⊢; rw [hat]; omega
    · have hR : (Turn.R = Turn.L) ↔ False := by decide
      simp only [hwa, hR, ↓reduceIte] at hmono hat ⊢; rw [hat]; omega

lemma bipB_vs_future {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {t s : ℕ} (hts : t < s) (hs : s < K) :
    if wb ⟨t, by omega⟩ = Turn.L then
      bipB wa wb isSlot targetAt dMax s < bipB wa wb isSlot targetAt dMax t
    else
      bipB wa wb isSlot targetAt dMax t < bipB wa wb isSlot targetAt dMax s := by
  have _ := hp.dMin_ge
  have ht1 : t < K - 1 := by omega
  have hmem := bipB_mem hp hs
  have hmono := bipState_mono hp (show t + 1 ≤ s by omega) (show s ≤ K by omega)
  have hinv := bipState_inv wa wb isSlot targetAt dMin dMax (by omega) hp.min_le_max
    hp.slot_ge_min hp.slot_le_max hp.slot_anti (show t ≤ K by omega)
  dsimp only at hmem hmono hinv
  rw [bipState_succ] at hmono
  have hbt : bipB wa wb isSlot targetAt dMax t =
      let st := bipState wa wb isSlot targetAt dMax t
      if h : t < K - 1 then
        if isSlot ⟨t, h⟩ = true then min st.hiA (st.hiB - targetAt ⟨t, h⟩) + targetAt ⟨t, h⟩
        else if wb ⟨t, h⟩ = Turn.L then st.hiB else st.loB
      else st.loB := rfl
  dsimp only at hbt; rw [ccDiteTrue ht1] at hbt
  unfold bipNext at hmono; rw [ccDiteTrue ht1] at hmono
  by_cases hsl : isSlot ⟨t, ht1⟩ = true
  · have hwL : wb ⟨t, ht1⟩ = Turn.L := (hp.slot_turns ⟨t, ht1⟩ hsl).2
    rw [ccIteTrue hsl] at hmono hbt
    rw [ccIteTrue hwL, hbt]
    have _ := bipTarget_le_lastD hp ht1 hsl
    have _ := hp.slot_ge_min ⟨t, ht1⟩ hsl
    dsimp only [Nat.min_def] at hmono ⊢; split_ifs at hmono ⊢ <;> omega
  · rw [ccIteFalse hsl] at hmono hbt
    dsimp only at hmono
    have hspec := bipLastD_spec isSlot targetAt dMin dMax hp.min_le_max hp.slot_ge_min t
    cases hwb : wb ⟨t, ht1⟩
    · simp only [hwb, ↓reduceIte] at hmono hbt ⊢; rw [hbt]; omega
    · have hR : (Turn.R = Turn.L) ↔ False := by decide
      simp only [hwb, hR, ↓reduceIte] at hmono hbt ⊢; rw [hbt]; omega

lemma bipA_bounds {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {s : ℕ} (hs : s ≤ K) :
    1 ≤ bipA wa wb isSlot targetAt dMax s ∧ bipA wa wb isSlot targetAt dMax s ≤ 3 * K + 2 := by
  have hmem := bipA_mem hp hs
  have hmono := bipState_mono hp (Nat.zero_le s) hs
  dsimp only [bipState_zero] at hmem hmono; omega

lemma bipB_bounds {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {s : ℕ} (hs : s < K) :
    3 * K + 6 ≤ bipB wa wb isSlot targetAt dMax s ∧
    bipB wa wb isSlot targetAt dMax s ≤ 3 * K + 2 + dMax := by
  have hmem := bipB_mem hp hs
  have hmono := bipState_mono hp (Nat.zero_le s) (show s ≤ K by omega)
  dsimp only [bipState_zero] at hmem hmono; omega

lemma bipA_inj {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    (heq : bipA wa wb isSlot targetAt dMax i = bipA wa wb isSlot targetAt dMax j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h := bipA_vs_future hp hlt hj; split_ifs at h <;> omega
  · rfl
  · have h := bipA_vs_future hp hgt hi; split_ifs at h <;> omega

lemma bipB_inj {K : ℕ} {wa : Fin K → Turn} {wb : Fin (K - 1) → Turn}
    {isSlot : Fin (K - 1) → Bool} {targetAt : Fin (K - 1) → ℕ} {dMin dMax : ℕ}
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) {i j : ℕ} (hi : i < K) (hj : j < K)
    (heq : bipB wa wb isSlot targetAt dMax i = bipB wa wb isSlot targetAt dMax j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h := bipB_vs_future hp hlt hj; split_ifs at h <;> omega
  · rfl
  · have h := bipB_vs_future hp hgt hi; split_ifs at h <;> omega

lemma bip_slot_diff {K : ℕ} (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ) (dMax : ℕ)
    (u : Fin (K - 1)) (hsl : isSlot u = true) :
    bipB wa wb isSlot targetAt dMax u.1 = bipA wa wb isSlot targetAt dMax u.1 + targetAt u := by
  have hb : bipB wa wb isSlot targetAt dMax u.1 =
      min (bipState wa wb isSlot targetAt dMax u.1).hiA
        ((bipState wa wb isSlot targetAt dMax u.1).hiB - targetAt u) + targetAt u := by
    unfold bipB; dsimp only; rw [ccDiteTrue u.2, ccIteTrue hsl]
  have ha : bipA wa wb isSlot targetAt dMax u.1 =
      min (bipState wa wb isSlot targetAt dMax u.1).hiA
        ((bipState wa wb isSlot targetAt dMax u.1).hiB - targetAt u) := by
    unfold bipA; dsimp only; rw [ccDiteTrue u.2, ccIteTrue hsl]
  rw [hb, ha]


/-! ### Section 4B2: Full Two-Arc Bipartite Gadget Splice (`bipartite_ll_batch_exists`) -/

lemma twoArc_turn_A {n : ℕ} {a₁ b₁ a₂ : Fin n}
    (ha1 : a₁.1 < b₁.1) (ha2 : a₂.1 < b₁.1) (tr : Turn)
    (hord : if tr = Turn.L then a₂.1 < a₁.1 else a₁.1 < a₂.1) :
    convexTurn a₁ b₁ a₂ = tr := by
  cases tr
  · simp only [↓reduceIte] at hord
    apply convexTurn_eq_L_of_ccw
    right; right; simp only [Fin.lt_def]; omega
  · have hR : (Turn.R = Turn.L) ↔ False := by decide
    simp only [hR, ↓reduceIte] at hord
    apply convexTurn_eq_R_of_cw (Fin.ne_of_val_ne (by omega))
    simp only [Fin.lt_def]; omega

lemma twoArc_turn_B {n : ℕ} {b₁ a₂ b₂ : Fin n}
    (hb1 : a₂.1 < b₁.1) (hb2 : a₂.1 < b₂.1) (tr : Turn)
    (hord : if tr = Turn.L then b₂.1 < b₁.1 else b₁.1 < b₂.1) :
    convexTurn b₁ a₂ b₂ = tr := by
  cases tr
  · simp only [↓reduceIte] at hord
    apply convexTurn_eq_L_of_ccw
    right; left; simp only [Fin.lt_def]; omega
  · have hR : (Turn.R = Turn.L) ↔ False := by decide
    simp only [hR, ↓reduceIte] at hord
    apply convexTurn_eq_R_of_cw (Fin.ne_of_val_ne (by omega))
    simp only [Fin.lt_def]; omega

lemma endPerm_penult_zero_of_last_L {M : ℕ} (hM : 3 ≤ M) (u : Fin (M - 2) → Turn)
    (hu_last : u ⟨M - 3, by omega⟩ = Turn.L) :
    endPerm M 1 u ⟨M - 2, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  unfold endPerm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm_apply_val]
  have hrev : revOrderPermCC M ⟨M - 2, by omega⟩ = ⟨1, by omega⟩ := by
    ext; dsimp [revOrderPermCC]; omega
  rw [hrev]
  have hrc0 : revCompCode u ⟨0, by omega⟩ = Turn.R := by
    unfold revCompCode
    have hidx : (⟨M - 2 - 1 - 0, by omega⟩ : Fin (M - 2)) = ⟨M - 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hu_last]; rfl
  have hp1 : (peelPerm M (revCompCode u) ⟨1, by omega⟩).1 = M - 1 := by
    change peelVal M (revCompCode u) 1 = M - 1
    unfold peelVal; rw [ccIteFalse (by omega)]
    have hlt0 : 0 < M - 2 := by omega
    change (if hk : 0 < M - 2 then
      if revCompCode u ⟨0, hk⟩ = Turn.L then peelLo (revCompCode u) 0
      else peelLo (revCompCode u) 0 + (M - 2 - 0)
    else peelLo (revCompCode u) (M - 2)) = M - 1
    rw [ccDiteTrue hlt0, hrc0, ccIteFalse (by decide), peelLo_zero]; omega
  rw [hp1, show M - 1 + 1 = M by omega, Nat.mod_self]

set_option maxHeartbeats 800000 in
/-- **Bipartite `(L, L)` Chord-Batch Realization Theorem:**
For `128 ≤ n`, `4 ≤ m_start`, `2 ≤ K`, `8 * K + 16 ≤ n / 2`, `m_start + 2 * K + 2 ≤ n / 2`, and
`2 * K + 4 ≤ dMin ≤ dMax ≤ n / 2`, given a `(2 * K + 1)`-vertex alternating window at path indices
`[m_start, m_start + 2 * K]` beginning and ending on arc `A`, framed by `(L, L)` bigrams at
`(m_start - 2, m_start - 1)` and `(m_start + 2 * K, m_start + 2 * K + 1)`, any non-increasing
target assignment `targetAt : Fin (K - 1) → ℕ` in `[dMin, dMax]` on designated slots `isSlot u = true`
with `(wa u, wb u) = (L, L)` is simultaneously realized by a single spanning path
`π : Equiv.Perm (Fin n)` with `convexTurningCode π = w` (using bridge `c = 3 * K + 3` when
`w (m_start + 2 * K - 1) = L` and `c = n - 2` when `R`). -/
theorem bipartite_ll_batch_exists {n m_start K dMin dMax : ℕ}
    (hn : 128 ≤ n) (hm_ge : 4 ≤ m_start) (hK_ge : 2 ≤ K)
    (hK_ub : 8 * K + 16 ≤ n / 2) (hend_ub : m_start + 2 * K + 2 ≤ n / 2)
    (hdMax_ub : dMax ≤ n / 2)
    (w : Fin (n - 2) → Turn)
    (wa : Fin K → Turn) (wb : Fin (K - 1) → Turn)
    (hwa_eq : ∀ t : Fin K, wa t = w ⟨m_start + 2 * t.1, by omega⟩)
    (hwb_eq : ∀ t : Fin (K - 1), wb t = w ⟨m_start + 2 * t.1 + 1, by omega⟩)
    (h_in1 : w ⟨m_start - 2, by omega⟩ = Turn.L)
    (h_in2 : w ⟨m_start - 1, by omega⟩ = Turn.L)
    (h_out1 : w ⟨m_start + 2 * K, by omega⟩ = Turn.L)
    (h_out2 : w ⟨m_start + 2 * K + 1, by omega⟩ = Turn.L)
    (isSlot : Fin (K - 1) → Bool) (targetAt : Fin (K - 1) → ℕ)
    (hp : BipValidParams wa wb isSlot targetAt dMin dMax) :
    ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧
      ∀ u : Fin (K - 1), isSlot u = true → HasChord π (targetAt u) := by
  classical
  let gVal : ℕ → ℕ := fun j =>
    if j % 2 = 0 then bipA wa wb isSlot targetAt dMax (j / 2)
    else bipB wa wb isSlot targetAt dMax (j / 2)
  have hgVal_lt : ∀ j < 2 * K + 1, gVal j < n - 3 := by
    intro j hj; dsimp only [gVal]
    by_cases hp2 : j % 2 = 0
    · rw [ccIteTrue hp2]; have := bipA_bounds hp (s := j / 2) (by omega); omega
    · rw [ccIteFalse hp2]; have := bipB_bounds hp (s := j / 2) (by omega); omega
  let G : Fin (2 * K + 1) → Fin n := fun j =>
    ⟨gVal j.1, Nat.lt_trans (hgVal_lt j.1 j.2) (by omega)⟩
  have hG_inj : Function.Injective G := by
    intro j₁ j₂ heq
    have hv : gVal j₁.1 = gVal j₂.1 := congrArg Fin.val heq
    dsimp only [gVal] at hv
    by_cases h1 : j₁.1 % 2 = 0 <;> by_cases h2 : j₂.1 % 2 = 0
    · rw [ccIteTrue h1, ccIteTrue h2] at hv
      have := bipA_inj hp (by omega) (by omega) hv; exact Fin.ext (by omega)
    · rw [ccIteTrue h1, ccIteFalse h2] at hv
      have := bipA_bounds hp (s := j₁.1 / 2) (by omega)
      have := bipB_bounds hp (s := j₂.1 / 2) (by omega); omega
    · rw [ccIteFalse h1, ccIteTrue h2] at hv
      have := bipB_bounds hp (s := j₁.1 / 2) (by omega)
      have := bipA_bounds hp (s := j₂.1 / 2) (by omega); omega
    · rw [ccIteFalse h1, ccIteFalse h2] at hv
      have := bipB_inj hp (by omega) (by omega) hv; exact Fin.ext (by omega)
  let midMap : Fin ((n - 2) - (3 * K + 6)) → Fin n := fun j => ⟨3 * K + 6 + j.1, by omega⟩
  have hmid_inj : Function.Injective midMap := fun x y h => by
    have := congrArg Fin.val h; dsimp only [midMap] at this; exact Fin.ext (by omega)
  let MidSet : Finset (Fin n) := Finset.univ.image midMap
  have hMid_card : MidSet.card = (n - 2) - (3 * K + 6) := by
    rw [Finset.card_image_of_injective _ hmid_inj, Finset.card_univ, Fintype.card_fin]
  let bElem : Fin K → Fin n := fun t =>
    ⟨bipB wa wb isSlot targetAt dMax t.1, by have := bipB_bounds hp t.2; omega⟩
  let BSet : Finset (Fin n) := Finset.univ.image bElem
  have hB_card : BSet.card ≤ K := by
    calc BSet.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by rw [Finset.card_univ, Fintype.card_fin]
  have hpool : m_start - 1 ≤ (MidSet \ BSet).card := by
    have hle := Finset.le_card_sdiff BSet MidSet
    rw [hMid_card] at hle; omega
  let poolEmb : Fin (m_start - 1) ↪o Fin n := (MidSet \ BSet).orderEmbOfCardLe hpool
  have hpool_spec : ∀ r : Fin (m_start - 1),
      3 * K + 6 ≤ (poolEmb r).1 ∧ (poolEmb r).1 ≤ n - 3 ∧ poolEmb r ∉ BSet := by
    intro r
    have hmem := Finset.orderEmbOfCardLe_mem (MidSet \ BSet) hpool r
    rcases Finset.mem_sdiff.mp hmem with ⟨hmM, hnB⟩
    rcases Finset.mem_image.mp hmM with ⟨j, _, hj_eq⟩
    have hv : (poolEmb r).1 = 3 * K + 6 + j.1 := by rw [← hj_eq]
    have hj_lt := j.2
    exact ⟨by omega, by omega, hnB⟩
  let G0 : Fin n := G ⟨0, by omega⟩
  have hG0_bd : 1 ≤ G0.1 ∧ G0.1 ≤ 3 * K + 2 := by
    have hv : G0.1 = bipA wa wb isSlot targetAt dMax 0 := by
      change gVal 0 = _; dsimp only [gVal]; rw [ccIteTrue rfl]
    rw [hv]
    exact bipA_bounds hp (Nat.zero_le K)
  let embX : Fin (m_start + 1) → Fin n := fun k =>
    if hk0 : k.1 = 0 then ⟨0, by omega⟩
    else if hk1 : k.1 = 1 then G0
    else poolEmb ⟨k.1 - 2, by omega⟩
  have hembX_mono : StrictMono embX := by
    intro x y hxy
    rw [Fin.lt_def] at hxy ⊢; dsimp only [embX]
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · omega
    · rw [ccDiteTrue hx0, ccDiteFalse hy0]
      by_cases hy1 : y.1 = 1
      · rw [ccDiteTrue hy1]; dsimp only; omega
      · rw [ccDiteFalse hy1]; have := (hpool_spec ⟨y.1 - 2, by omega⟩).1; dsimp only; omega
    · omega
    · rw [ccDiteFalse hx0, ccDiteFalse hy0]
      by_cases hx1 : x.1 = 1 <;> by_cases hy1 : y.1 = 1
      · omega
      · rw [ccDiteTrue hx1, ccDiteFalse hy1]
        have := (hpool_spec ⟨y.1 - 2, by omega⟩).1; omega
      · omega
      · rw [ccDiteFalse hx1, ccDiteFalse hy1]
        exact poolEmb.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
  let u_pref : Fin ((m_start + 1) - 2) → Turn := fun i => w ⟨i.1, by omega⟩
  let π_pref : Equiv.Perm (Fin (m_start + 1)) := endPerm (m_start + 1) 1 u_pref
  have hpref_end : π_pref ⟨m_start, by omega⟩ = ⟨1, by omega⟩ := by
    have heq : (⟨m_start, by omega⟩ : Fin (m_start + 1)) = ⟨(m_start + 1) - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq]; exact endPerm_last (by omega) (by omega) u_pref
  have hpref_penult : π_pref ⟨m_start - 1, by omega⟩ = ⟨0, by omega⟩ := by
    have heq : (⟨m_start - 1, by omega⟩ : Fin (m_start + 1)) = ⟨(m_start + 1) - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq]; apply endPerm_penult_zero_of_last_L (by omega)
    change w ⟨(m_start + 1) - 3, _⟩ = Turn.L
    have hidx : (⟨(m_start + 1) - 3, by omega⟩ : Fin (n - 2)) = ⟨m_start - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; exact h_in1
  let xMap : Fin m_start → Fin n := fun k => embX (π_pref ⟨k.1, by omega⟩)
  have hxMap_inj : Function.Injective xMap := fun a b h => by
    have := π_pref.injective (hembX_mono.injective h)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  have hxMap_spec : ∀ k : Fin m_start,
      (xMap k).1 = 0 ∨ (3 * K + 6 ≤ (xMap k).1 ∧ (xMap k).1 ≤ n - 3 ∧ xMap k ∉ BSet) := by
    intro k
    set q := π_pref ⟨k.1, by omega⟩
    have hq_ne1 : q.1 ≠ 1 := fun h1 => by
      have hq1 : q = ⟨1, by omega⟩ := Fin.ext h1
      have := π_pref.injective (hq1.trans hpref_end.symm)
      simp [Fin.ext_iff] at this; omega
    dsimp only [xMap, embX]
    by_cases hq0 : q.1 = 0
    · rw [ccDiteTrue hq0]; exact Or.inl rfl
    · rw [ccDiteFalse hq0, ccDiteFalse hq_ne1]
      exact Or.inr (hpool_spec ⟨q.1 - 2, by omega⟩)
  let XSet : Finset (Fin n) := Finset.univ.image xMap
  let GSet : Finset (Fin n) := Finset.univ.image G
  have hXG_disj : Disjoint XSet GSet := by
    refine Finset.disjoint_left.mpr fun v hvX hvG => ?_
    rcases Finset.mem_image.mp hvX with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hvG with ⟨j, _, hj_eq⟩
    have hv : gVal j.1 = (xMap k).1 := congrArg Fin.val hj_eq
    dsimp only [gVal] at hv
    by_cases hj : j.1 % 2 = 0
    · rw [ccIteTrue hj] at hv
      have := bipA_bounds hp (s := j.1 / 2) (by omega)
      rcases hxMap_spec k with h0 | ⟨hge, _, _⟩ <;> omega
    · rw [ccIteFalse hj] at hv
      have := bipB_bounds hp (s := j.1 / 2) (by omega)
      have hb_mem : bElem ⟨j.1 / 2, by omega⟩ ∈ BSet :=
        Finset.mem_image.mpr ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, rfl⟩
      rcases hxMap_spec k with h0 | ⟨_, _, hnB⟩
      · omega
      · have heqB : xMap k = bElem ⟨j.1 / 2, by omega⟩ := Fin.ext hv.symm
        exact hnB (heqB ▸ hb_mem)
  let cVal : ℕ := if w ⟨m_start + 2 * K - 1, by omega⟩ = Turn.L then 3 * K + 3 else n - 2
  let c_v : Fin n := ⟨cVal, by dsimp only [cVal]; split_ifs <;> omega⟩
  let d_v : Fin n := ⟨cVal + 1, by dsimp only [cVal]; split_ifs <;> omega⟩
  have hcd_not_XG : ∀ z : Fin n, (z = c_v ∨ z = d_v) → z ∉ XSet ∪ GSet := by
    intro z hz hmem
    have hz_val : (z.1 = 3 * K + 3 ∨ z.1 = 3 * K + 4) ∨ (z.1 = n - 2 ∨ z.1 = n - 1) := by
      rcases hz with rfl | rfl <;> (dsimp only [c_v, d_v, cVal]; split_ifs <;> omega)
    rcases Finset.mem_union.mp hmem with hzX | hzG
    · rcases Finset.mem_image.mp hzX with ⟨k, _, rfl⟩
      rcases hxMap_spec k with h0 | ⟨h1, h2, _⟩ <;> omega
    · rcases Finset.mem_image.mp hzG with ⟨j, _, rfl⟩
      have hz_g : (gVal j.1 = 3 * K + 3 ∨ gVal j.1 = 3 * K + 4) ∨
          (gVal j.1 = n - 2 ∨ gVal j.1 = n - 1) := hz_val
      dsimp only [gVal] at hz_g
      by_cases hj : j.1 % 2 = 0
      · rw [ccIteTrue hj] at hz_g
        have := bipA_bounds hp (s := j.1 / 2) (by omega); omega
      · rw [ccIteFalse hj] at hz_g
        have := bipB_bounds hp (s := j.1 / 2) (by omega); omega
  let UsedSet : Finset (Fin n) := insert c_v (XSet ∪ GSet)
  have hUsed_card : UsedSet.card = m_start + 2 * K + 2 := by
    have hX_c : XSet.card = m_start := by
      rw [Finset.card_image_of_injective _ hxMap_inj, Finset.card_univ, Fintype.card_fin]
    have hG_c : GSet.card = 2 * K + 1 := by
      rw [Finset.card_image_of_injective _ hG_inj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (hcd_not_XG c_v (Or.inl rfl)),
        Finset.card_union_of_disjoint hXG_disj, hX_c, hG_c]; omega
  let YSet : Finset (Fin n) := Finset.univ \ UsedSet
  let mY := n - (m_start + 2 * K + 2)
  have hY_card : YSet.card = mY := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ UsedSet), Finset.card_univ,
        Fintype.card_fin, hUsed_card]
  have hdv_mem : d_v ∈ YSet := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ d_v, fun h => ?_⟩
    rcases Finset.mem_insert.mp h with heq | hXG
    · have hv : cVal + 1 = cVal := congrArg Fin.val heq; omega
    · exact hcd_not_XG d_v (Or.inr rfl) hXG
  let embY : Fin mY ↪o Fin n := YSet.orderEmbOfFin hY_card
  have hdv_range : d_v ∈ Set.range embY := by rw [Finset.range_orderEmbOfFin]; exact hdv_mem
  rcases hdv_range with ⟨r_d, hrd_eq⟩
  let u_suf : Fin (mY - 2) → Turn := fun i => w ⟨m_start + 2 * K + 2 + i.1, by dsimp only [mY] at *; omega⟩
  let π_suf : Equiv.Perm (Fin mY) := shiftPerm mY r_d.1 (peelPerm mY u_suf)
  have hsuf_zero : embY (π_suf ⟨0, by dsimp only [mY]; omega⟩) = d_v := by
    have hp0 : π_suf ⟨0, by dsimp only [mY]; omega⟩ = r_d := by
      ext; rw [shiftPerm_apply_val]
      have hz : (peelPerm mY u_suf ⟨0, by dsimp only [mY]; omega⟩).1 = 0 := rfl
      rw [hz, Nat.zero_add, Nat.mod_eq_of_lt r_d.2]
    rw [hp0, hrd_eq]
  let F : Fin n → Fin n := fun k =>
    if hk1 : k.1 < m_start then xMap ⟨k.1, hk1⟩
    else if hk2 : k.1 < m_start + 2 * K + 1 then G ⟨k.1 - m_start, by omega⟩
    else if hk3 : k.1 = m_start + 2 * K + 1 then c_v
    else embY (π_suf ⟨k.1 - (m_start + 2 * K + 2), by dsimp only [mY]; omega⟩)
  have hF_mem_branch : ∀ k : Fin n,
      (k.1 < m_start → F k ∈ XSet) ∧
      (m_start ≤ k.1 ∧ k.1 < m_start + 2 * K + 1 → F k ∈ GSet) ∧
      (k.1 = m_start + 2 * K + 1 → F k = c_v) ∧
      (m_start + 2 * K + 2 ≤ k.1 → F k ∈ YSet) := by
    intro k; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · dsimp only [F]; rw [ccDiteTrue h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · dsimp only [F]; rw [ccDiteFalse (by omega), ccDiteTrue h.2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · dsimp only [F]; rw [ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteTrue h]
    · dsimp only [F]; rw [ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega)]
      exact Finset.orderEmbOfFin_mem YSet hY_card _
  have hF_inj : Function.Injective F := by
    intro a b hab
    by_cases ha1 : a.1 < m_start
    · have faX := (hF_mem_branch a).1 ha1
      by_cases hb1 : b.1 < m_start
      · dsimp only [F] at hab; rw [ccDiteTrue ha1, ccDiteTrue hb1] at hab
        exact Fin.ext (by simpa [Fin.ext_iff] using hxMap_inj hab)
      · by_cases hb2 : b.1 < m_start + 2 * K + 1
        · have fbG := (hF_mem_branch b).2.1 ⟨by omega, hb2⟩
          exact False.elim (Finset.disjoint_left.mp hXG_disj faX (hab ▸ fbG))
        · by_cases hb3 : b.1 = m_start + 2 * K + 1
          · have fbc := (hF_mem_branch b).2.2.1 hb3
            exact False.elim (hcd_not_XG (F a) (Or.inl (hab.trans fbc)) (Finset.mem_union_left _ faX))
          · have fbY := (hF_mem_branch b).2.2.2 (by omega)
            have hnot := (Finset.mem_sdiff.mp (hab ▸ fbY)).2
            exact False.elim (hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ faX)))
    · by_cases ha2 : a.1 < m_start + 2 * K + 1
      · have faG := (hF_mem_branch a).2.1 ⟨by omega, ha2⟩
        by_cases hb1 : b.1 < m_start
        · have fbX := (hF_mem_branch b).1 hb1
          exact False.elim (Finset.disjoint_left.mp hXG_disj fbX (hab.symm ▸ faG))
        · by_cases hb2 : b.1 < m_start + 2 * K + 1
          · dsimp only [F] at hab
            rw [ccDiteFalse ha1, ccDiteTrue ha2, ccDiteFalse hb1, ccDiteTrue hb2] at hab
            have := congrArg Fin.val (hG_inj hab); dsimp only at this; exact Fin.ext (by omega)
          · by_cases hb3 : b.1 = m_start + 2 * K + 1
            · have fbc := (hF_mem_branch b).2.2.1 hb3
              exact False.elim (hcd_not_XG (F a) (Or.inl (hab.trans fbc)) (Finset.mem_union_right _ faG))
            · have fbY := (hF_mem_branch b).2.2.2 (by omega)
              have hnot := (Finset.mem_sdiff.mp (hab ▸ fbY)).2
              exact False.elim (hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ faG)))
      · by_cases ha3 : a.1 = m_start + 2 * K + 1
        · have fac := (hF_mem_branch a).2.2.1 ha3
          by_cases hb1 : b.1 < m_start
          · have fbX := (hF_mem_branch b).1 hb1
            exact False.elim (hcd_not_XG (F b) (Or.inl (hab.symm.trans fac)) (Finset.mem_union_left _ fbX))
          · by_cases hb2 : b.1 < m_start + 2 * K + 1
            · have fbG := (hF_mem_branch b).2.1 ⟨by omega, hb2⟩
              exact False.elim (hcd_not_XG (F b) (Or.inl (hab.symm.trans fac)) (Finset.mem_union_right _ fbG))
            · by_cases hb3 : b.1 = m_start + 2 * K + 1
              · exact Fin.ext (by omega)
              · have fbY := (hF_mem_branch b).2.2.2 (by omega)
                have hnot := (Finset.mem_sdiff.mp (hab ▸ fbY)).2
                exact False.elim (hnot (fac ▸ Finset.mem_insert_self _ _))
        · have faY := (hF_mem_branch a).2.2.2 (by omega)
          have hnot := (Finset.mem_sdiff.mp faY).2
          by_cases hb1 : b.1 < m_start
          · exact False.elim (hnot (hab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hF_mem_branch b).1 hb1))))
          · by_cases hb2 : b.1 < m_start + 2 * K + 1
            · exact False.elim (hnot (hab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hF_mem_branch b).2.1 ⟨by omega, hb2⟩))))
            · by_cases hb3 : b.1 = m_start + 2 * K + 1
              · exact False.elim (hnot (hab.symm ▸ (hF_mem_branch b).2.2.1 hb3 ▸ Finset.mem_insert_self _ _))
              · dsimp only [F] at hab
                rw [ccDiteFalse ha1, ccDiteFalse ha2, ccDiteFalse ha3,
                    ccDiteFalse hb1, ccDiteFalse hb2, ccDiteFalse hb3] at hab
                have := congrArg Fin.val (π_suf.injective (embY.injective hab)); dsimp only at this
                exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj, rfl⟩)
  refine ⟨π, ?_, ?_⟩
  · funext i
    have hi_lt := i.2
    let i0 : Fin n := ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩
    let i1 : Fin n := ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩
    let i2 : Fin n := ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩
    change convexTurn (F i0) (F i1) (F i2) = w i
    by_cases hc1 : i.1 + 2 ≤ m_start
    · have hF0 : F i0 = embX (π_pref ⟨i.1, by omega⟩) := by dsimp only [F, i0]; rw [ccDiteTrue (by omega)]
      have hF1 : F i1 = embX (π_pref ⟨i.1 + 1, by omega⟩) := by dsimp only [F, i1]; rw [ccDiteTrue (by omega)]
      have hF2 : F i2 = embX (π_pref ⟨i.1 + 2, by omega⟩) := by
        by_cases hlt : i.1 + 2 < m_start
        · dsimp only [F, i2]; rw [ccDiteTrue hlt]
        · have heq : i.1 + 2 = m_start := by omega
          have h1 : F i2 = G0 := by
            dsimp only [F, i2]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          have h2 : embX (π_pref ⟨i.1 + 2, by omega⟩) = G0 := by
            have hidx : (⟨i.1 + 2, by omega⟩ : Fin (m_start + 1)) = ⟨m_start, by omega⟩ := Fin.ext heq
            rw [hidx, hpref_end]; rfl
          rw [h1, h2]
      rw [hF0, hF1, hF2, ccConvexTurn_strictMono hembX_mono]
      exact congrFun (convexTurningCode_endPerm (m_start + 1) 1 u_pref) ⟨i.1, by omega⟩
    · by_cases hc2 : i.1 = m_start - 1
      · have hF0 : F i0 = ⟨0, by omega⟩ := by
          dsimp only [F, i0]; rw [ccDiteTrue (by omega)]; dsimp only [xMap]
          have hidx : (⟨i.1, by omega⟩ : Fin (m_start + 1)) = ⟨m_start - 1, by omega⟩ := Fin.ext hc2
          rw [hidx, hpref_penult]; rfl
        have hF1 : F i1 = G0 := by
          dsimp only [F, i1]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hF2 : F i2 = G ⟨1, by omega⟩ := by
          dsimp only [F, i2]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hi_eq : i = ⟨m_start - 1, by omega⟩ := Fin.ext hc2
        rw [hF0, hF1, hF2, hi_eq, h_in2]
        have hb0 := bipB_bounds hp (show 0 < K by omega)
        have vG1 : (G ⟨1, by omega⟩).1 = bipB wa wb isSlot targetAt dMax 0 := by
          change gVal 1 = _; dsimp only [gVal]; rw [ccIteFalse (by omega)]
        have vz : (⟨0, by omega⟩ : Fin n).1 = 0 := rfl
        apply convexTurn_eq_L_of_ccw
        left; rw [Fin.lt_def, Fin.lt_def, vz, vG1]; omega
      · by_cases hc3 : i.1 < m_start + 2 * K - 1
        · set off := i.1 - m_start
          have hF0 : F i0 = G ⟨off, by omega⟩ := by
            dsimp only [F, i0]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
          have hF1 : F i1 = G ⟨off + 1, by omega⟩ := by
            dsimp only [F, i1]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
            congr 1; exact Fin.ext (by dsimp only [off]; omega)
          have hF2 : F i2 = G ⟨off + 2, by omega⟩ := by
            dsimp only [F, i2]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
            congr 1; exact Fin.ext (by dsimp only [off]; omega)
          rw [hF0, hF1, hF2]
          by_cases hpar : off % 2 = 0
          · set t := off / 2
            have htK : t < K := by omega
            have v0 : (G ⟨off, by omega⟩).1 = bipA wa wb isSlot targetAt dMax t := by
              change gVal off = _; dsimp only [gVal]; rw [ccIteTrue hpar]
            have v1 : (G ⟨off + 1, by omega⟩).1 = bipB wa wb isSlot targetAt dMax t := by
              change gVal (off + 1) = _; dsimp only [gVal]; rw [ccIteFalse (by omega)]
              rw [show (off + 1) / 2 = t by omega]
            have v2 : (G ⟨off + 2, by omega⟩).1 = bipA wa wb isSlot targetAt dMax (t + 1) := by
              change gVal (off + 2) = _; dsimp only [gVal]; rw [ccIteTrue (by omega)]
              rw [show (off + 2) / 2 = t + 1 by omega]
            have ha0 := bipA_bounds hp (show t ≤ K by omega)
            have hb0 := bipB_bounds hp htK
            have ha1 := bipA_bounds hp (show t + 1 ≤ K by omega)
            have hw_eq : w i = wa ⟨t, htK⟩ := by
              rw [hwa_eq ⟨t, htK⟩]; congr 1; exact Fin.ext (by dsimp only [t, off]; omega)
            rw [hw_eq]
            apply twoArc_turn_A (by omega) (by omega) (wa ⟨t, htK⟩)
            rw [v0, v2]
            exact bipA_vs_future hp (t := t) (s := t + 1) (by omega) (by omega)
          · set t := off / 2
            have ht1 : t < K - 1 := by omega
            have v0 : (G ⟨off, by omega⟩).1 = bipB wa wb isSlot targetAt dMax t := by
              change gVal off = _; dsimp only [gVal]; rw [ccIteFalse hpar]
            have v1 : (G ⟨off + 1, by omega⟩).1 = bipA wa wb isSlot targetAt dMax (t + 1) := by
              change gVal (off + 1) = _; dsimp only [gVal]; rw [ccIteTrue (by omega)]
              rw [show (off + 1) / 2 = t + 1 by omega]
            have v2 : (G ⟨off + 2, by omega⟩).1 = bipB wa wb isSlot targetAt dMax (t + 1) := by
              change gVal (off + 2) = _; dsimp only [gVal]; rw [ccIteFalse (by omega)]
              rw [show (off + 2) / 2 = t + 1 by omega]
            have hb0 := bipB_bounds hp (show t < K by omega)
            have ha1 := bipA_bounds hp (show t + 1 ≤ K by omega)
            have hb1 := bipB_bounds hp (show t + 1 < K by omega)
            have hw_eq : w i = wb ⟨t, ht1⟩ := by
              rw [hwb_eq ⟨t, ht1⟩]; congr 1; exact Fin.ext (by dsimp only [t, off]; omega)
            rw [hw_eq]
            apply twoArc_turn_B (by omega) (by omega) (wb ⟨t, ht1⟩)
            rw [v0, v2]
            exact bipB_vs_future hp (t := t) (s := t + 1) (by omega) (by omega)
        · by_cases hc4 : i.1 = m_start + 2 * K - 1
          · have hF0 : F i0 = G ⟨2 * K - 1, by omega⟩ := by
              dsimp only [F, i0]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
              congr 1; exact Fin.ext (by dsimp only [i0]; omega)
            have hF1 : F i1 = G ⟨2 * K, by omega⟩ := by
              dsimp only [F, i1]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
              congr 1; exact Fin.ext (by dsimp only [i1]; omega)
            have hF2 : F i2 = c_v := (hF_mem_branch i2).2.2.1 (by dsimp only [i2]; omega)
            have hi_eq : i = ⟨m_start + 2 * K - 1, by omega⟩ := Fin.ext hc4
            rw [hF0, hF1, hF2, hi_eq]
            have v0 : (G ⟨2 * K - 1, by omega⟩).1 = bipB wa wb isSlot targetAt dMax (K - 1) := by
              change gVal (2 * K - 1) = _; dsimp only [gVal]; rw [ccIteFalse (by omega)]
              rw [show (2 * K - 1) / 2 = K - 1 by omega]
            have v1 : (G ⟨2 * K, by omega⟩).1 = bipA wa wb isSlot targetAt dMax K := by
              change gVal (2 * K) = _; dsimp only [gVal]; rw [ccIteTrue (by omega)]
              rw [show (2 * K) / 2 = K by omega]
            have hbK := bipB_bounds hp (show K - 1 < K by omega)
            have haK := bipA_bounds hp (le_rfl : K ≤ K)
            cases hw_br : w ⟨m_start + 2 * K - 1, by omega⟩
            · have hc_eq : c_v.1 = 3 * K + 3 := by
                change cVal = _; dsimp only [cVal]; rw [ccIteTrue hw_br]
              apply convexTurn_eq_L_of_ccw
              right; left; simp only [Fin.lt_def]; rw [v0, v1, hc_eq]; omega
            · have hc_eq : c_v.1 = n - 2 := by
                change cVal = _; dsimp only [cVal]; rw [ccIteFalse (by rw [hw_br]; decide)]
              apply convexTurn_eq_R_of_cw (Fin.ne_of_val_ne (by rw [v0, v1]; omega))
              simp only [Fin.lt_def]; rw [v0, v1, hc_eq]; omega
          · by_cases hc5 : i.1 = m_start + 2 * K
            · have hF0 : F i0 = G ⟨2 * K, by omega⟩ := by
                dsimp only [F, i0]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
                congr 1; exact Fin.ext (by dsimp only [i0]; omega)
              have hF1 : F i1 = c_v := (hF_mem_branch i1).2.2.1 (by dsimp only [i1]; omega)
              have hF2 : F i2 = d_v := by
                dsimp only [F, i2]
                rw [ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega)]
                have h0 : ∀ h, (⟨i.1 + 2 - (m_start + 2 * K + 2), h⟩ : Fin mY) = ⟨0, by dsimp only [mY]; omega⟩ :=
                  fun _ => Fin.ext (by dsimp only; omega)
                rw [h0, hsuf_zero]
              have hi_eq : i = ⟨m_start + 2 * K, by omega⟩ := Fin.ext hc5
              rw [hF0, hF1, hF2, hi_eq, h_out1]
              have v0 : (G ⟨2 * K, by omega⟩).1 = bipA wa wb isSlot targetAt dMax K := by
                change gVal (2 * K) = _; dsimp only [gVal]; rw [ccIteTrue (by omega)]
                rw [show (2 * K) / 2 = K by omega]
              have haK := bipA_bounds hp (le_rfl : K ≤ K)
              have hc_bd : 3 * K + 3 ≤ c_v.1 ∧ d_v.1 = c_v.1 + 1 := by
                refine ⟨?_, rfl⟩; change 3 * K + 3 ≤ cVal; dsimp only [cVal]; split_ifs <;> omega
              apply convexTurn_eq_L_of_ccw
              left; simp only [Fin.lt_def]; rw [v0]; omega
            · by_cases hc6 : i.1 = m_start + 2 * K + 1
              · have hF0 : F i0 = c_v := (hF_mem_branch i0).2.2.1 hc6
                have hF1 : F i1 = d_v := by
                  dsimp only [F, i1]
                  rw [ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega)]
                  have h0 : ∀ h, (⟨i.1 + 1 - (m_start + 2 * K + 2), h⟩ : Fin mY) = ⟨0, by dsimp only [mY]; omega⟩ :=
                    fun _ => Fin.ext (by dsimp only; omega)
                  rw [h0, hsuf_zero]
                have hi_eq : i = ⟨m_start + 2 * K + 1, by omega⟩ := Fin.ext hc6
                rw [hF0, hF1, hi_eq, h_out2]
                have hyY : F i2 ∈ YSet := (hF_mem_branch i2).2.2.2 (by dsimp only [i2]; omega)
                have hy_ne_c : (F i2).1 ≠ c_v.1 := Fin.val_ne_of_ne fun heq =>
                  (Finset.mem_sdiff.mp hyY).2 (heq ▸ Finset.mem_insert_self _ _)
                have hy_ne_d : (F i2).1 ≠ d_v.1 := Fin.val_ne_of_ne fun heq => by
                  have hv := congrArg Fin.val (hF_inj (heq.trans hF1.symm))
                  dsimp only [i1, i2] at hv; omega
                have hcd_step : d_v.1 = c_v.1 + 1 := rfl
                apply convexTurn_eq_L_of_ccw
                simp only [Fin.lt_def]
                by_cases hlt : (F i2).1 < c_v.1
                · right; right; omega
                · left; omega
              · dsimp only [F, i0, i1, i2]
                rw [ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega),
                    ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega),
                    ccDiteFalse (by omega), ccDiteFalse (by omega), ccDiteFalse (by omega),
                    ccConvexTurn_strictMono embY.strictMono]
                let j : Fin (mY - 2) := ⟨i.1 - (m_start + 2 * K + 2), by dsimp only [mY]; omega⟩
                have s0 : ∀ h, (⟨i.1 - (m_start + 2 * K + 2), h⟩ : Fin mY) =
                    ⟨j.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j.2 : j.1 + 2 < mY))⟩ :=
                  fun _ => rfl
                have s1 : ∀ h, (⟨i.1 + 1 - (m_start + 2 * K + 2), h⟩ : Fin mY) =
                    ⟨j.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j.2 : j.1 + 2 < mY)⟩ :=
                  fun _ => Fin.ext (by dsimp only [j]; omega)
                have s2 : ∀ h, (⟨i.1 + 2 - (m_start + 2 * K + 2), h⟩ : Fin mY) =
                    ⟨j.1 + 2, Nat.add_lt_of_lt_sub j.2⟩ :=
                  fun _ => Fin.ext (by dsimp only [j]; omega)
                rw [s0, s1, s2]
                have hc_suf : convexTurningCode π_suf = u_suf := by
                  dsimp only [π_suf]; rw [convexTurningCode_shiftPerm, convexTurningCode_peelPerm]
                have hj := congrFun hc_suf j
                unfold convexTurningCode at hj
                rw [hj]; dsimp only [u_suf, j]; congr 1; exact Fin.ext (by dsimp only; omega)
  · intro u hsl
    let idx : Fin (n - 1) := ⟨m_start + 2 * u.1, by omega⟩
    refine ⟨idx, ?_⟩
    have h0 : ∀ h, (π ⟨idx.1, h⟩).1 = bipA wa wb isSlot targetAt dMax u.1 := fun h => by
      change (F ⟨m_start + 2 * u.1, h⟩).1 = _
      dsimp only [F]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
      change gVal (m_start + 2 * u.1 - m_start) = _
      rw [show m_start + 2 * u.1 - m_start = 2 * u.1 by omega]
      dsimp only [gVal]; rw [ccIteTrue (by omega), show (2 * u.1) / 2 = u.1 by omega]
    have h1 : ∀ h, (π ⟨idx.1 + 1, h⟩).1 = bipB wa wb isSlot targetAt dMax u.1 := fun h => by
      change (F ⟨m_start + 2 * u.1 + 1, h⟩).1 = _
      dsimp only [F]; rw [ccDiteFalse (by omega), ccDiteTrue (by omega)]
      change gVal (m_start + 2 * u.1 + 1 - m_start) = _
      rw [show m_start + 2 * u.1 + 1 - m_start = 2 * u.1 + 1 by omega]
      dsimp only [gVal]; rw [ccIteFalse (by omega), show (2 * u.1 + 1) / 2 = u.1 by omega]
    unfold chordLen; rw [h0, h1]
    have hdiff := bip_slot_diff wa wb isSlot targetAt dMax u hsl
    have _ := hp.slot_ge_min u hsl
    have _ := le_trans (hp.slot_le_max u hsl) hdMax_ub
    have _ := hp.dMin_ge
    have _ := bipA_bounds hp (show u.1 ≤ K by omega)
    have _ := bipB_bounds hp (show u.1 < K by omega)
    rw [ccCycSub_eq_if (by omega) (by omega), ccCycSub_eq_if (by omega) (by omega), hdiff]
    simp only [Nat.min_def]; split_ifs <;> omega

/-! ### Section 4C: Quarter-Octave Dyadic Decomposition & Universal `O(n log n)` Covering -/

lemma card_natIntervalSet_le (L W : ℕ) : (natIntervalSet L W).card ≤ W := by
  unfold natIntervalSet
  induction W with
  | zero => simp [unionUpTo]
  | succ m ih =>
    dsimp only [unionUpTo]
    calc (unionUpTo (fun k => {L + k}) m ∪ {L + m}).card
        ≤ (unionUpTo (fun k => {L + k}) m).card + ({L + m} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ ≤ m + 1 := by rw [Finset.card_singleton]; omega

def isEqBigramAt (n : ℕ) (w : Fin (n - 2) → Turn) (d : ℕ) : Bool :=
  if h : 2 ≤ d ∧ d ≤ n / 2 then decide (w ⟨d - 2, by omega⟩ = w ⟨d - 1, by omega⟩) else false

def isClassAt (n : ℕ) (w : Fin (n - 2) → Turn) (par : ℕ) (ch : Turn) (d : ℕ) : Bool :=
  if h : 2 ≤ d ∧ d ≤ n / 2 then
    decide ((d - 2) % 2 = par ∧ w ⟨d - 2, by omega⟩ = ch ∧ w ⟨d - 1, by omega⟩ = ch)
  else false

lemma strictMono_parity_step {s par : ℕ} (emb : Fin s ↪o ℕ)
    (hpar : ∀ i : Fin s, 2 ≤ emb i ∧ (emb i - 2) % 2 = par)
    {i j : ℕ} (hij : i ≤ j) (hj : j < s) :
    emb ⟨i, by omega⟩ + 2 * (j - i) ≤ emb ⟨j, hj⟩ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ d hdi ih =>
    have h1 := ih (by omega)
    have hlt : emb ⟨d, by omega⟩ < emb ⟨d + 1, hj⟩ := emb.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
    have hp0 := hpar ⟨d, by omega⟩
    have hp1 := hpar ⟨d + 1, hj⟩
    omega

set_option maxHeartbeats 400000 in
lemma quarter_band_class_L_cover {n L W par : ℕ}
    (hn : 128 ≤ n) (hW_ge : 16 ≤ W) (hW_even : W % 2 = 0) (hLW : 4 * W ≤ L)
    (w : Fin (n - 2) → Turn)
    (C : Finset ℕ)
    (hC_spec : ∀ d ∈ C, L ≤ d ∧ d < L + W ∧ d ≤ n / 2 ∧ isClassAt n w par Turn.L d = true) :
    BandOrbitCover n w C 5 := by
  classical
  by_cases hsmall : C.card ≤ 5
  · exact bandOrbitCover_mono Finset.Subset.rfl hsmall (bandOrbitCover_card_le (by omega) w C)
  · let s := C.card
    have hs_ge : 6 ≤ s := by dsimp only [s]; omega
    let cEmb : Fin s ↪o ℕ := C.orderEmbOfFin (rfl : C.card = s)
    have hc_mem : ∀ i : Fin s, cEmb i ∈ C := fun i => Finset.orderEmbOfFin_mem C rfl i
    have hc_prop : ∀ i : Fin s,
        L ≤ cEmb i ∧ cEmb i < L + W ∧ cEmb i ≤ n / 2 ∧ 64 ≤ cEmb i ∧
        (cEmb i - 2) % 2 = par ∧
        w ⟨cEmb i - 2, by have := (hC_spec _ (hc_mem i)).2.2.1; omega⟩ = Turn.L ∧
        w ⟨cEmb i - 1, by have := (hC_spec _ (hc_mem i)).2.2.1; omega⟩ = Turn.L := by
      intro i
      rcases hC_spec (cEmb i) (hc_mem i) with ⟨h1, h2, h3, hcls⟩
      have h2d : 2 ≤ cEmb i ∧ cEmb i ≤ n / 2 := ⟨by omega, h3⟩
      unfold isClassAt at hcls; rw [ccDiteTrue h2d] at hcls
      rcases of_decide_eq_true hcls with ⟨hp_eq, hw0, hw1⟩
      exact ⟨h1, h2, h3, by omega, hp_eq, hw0, hw1⟩
    have hstep : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < s),
        cEmb ⟨i, by omega⟩ + 2 * (j - i) ≤ cEmb ⟨j, hj⟩ :=
      fun hij hj => strictMono_parity_step cEmb
        (fun i => ⟨by have := (hc_prop i).2.2.2.1; omega, (hc_prop i).2.2.2.2.1⟩) hij hj
    let m_start := cEmb ⟨0, by omega⟩
    let K := (cEmb ⟨s - 1, by omega⟩ - 2 - m_start) / 2
    have hm_ge : 64 ≤ m_start := (hc_prop ⟨0, by omega⟩).2.2.2.1
    have h0_last : m_start + 10 ≤ cEmb ⟨s - 1, by omega⟩ := by
      have := hstep (i := 0) (j := s - 1) (by omega) (by omega)
      dsimp only [m_start]; omega
    have hpar0 := (hc_prop ⟨0, by omega⟩).2.2.2.2.1
    have hparS := (hc_prop ⟨s - 1, by omega⟩).2.2.2.2.1
    have h2K_eq : m_start + 2 * K = cEmb ⟨s - 1, by omega⟩ - 2 := by
      dsimp only [K, m_start] at *; omega
    have hK_ge : 4 ≤ K := by omega
    have h0_lo := (hc_prop ⟨0, by omega⟩).1
    have hS_hi := (hc_prop ⟨s - 1, by omega⟩).2.1
    have hS_ub := (hc_prop ⟨s - 1, by omega⟩).2.2.1
    have h2K_le : 2 * K ≤ W - 4 := by dsimp only [m_start] at *; omega
    have hK_ub : 8 * K + 16 ≤ n / 2 := by omega
    have hend_ub : m_start + 2 * K + 2 ≤ n / 2 := by omega
    let wa : Fin K → Turn := fun t => w ⟨m_start + 2 * t.1, by omega⟩
    let wb : Fin (K - 1) → Turn := fun t => w ⟨m_start + 2 * t.1 + 1, by omega⟩
    let slotIdx : Fin (s - 3) → Fin (K - 1) := fun r =>
      ⟨(cEmb ⟨r.1 + 1, by omega⟩ - 2 - m_start) / 2, by
        have h_up := hstep (i := r.1 + 1) (j := s - 1) (by omega) (by omega)
        omega⟩
    have hslot_eq : ∀ r : Fin (s - 3),
        m_start + 2 * (slotIdx r).1 = cEmb ⟨r.1 + 1, by omega⟩ - 2 := by
      intro r
      have h_lo := hstep (i := 0) (j := r.1 + 1) (by omega) (by omega)
      have hpr := (hc_prop ⟨r.1 + 1, by omega⟩).2.2.2.2.1
      dsimp only [slotIdx, m_start] at *; omega
    have hslot_mono : StrictMono slotIdx := by
      intro a b hab
      rw [Fin.lt_def] at hab ⊢
      have h_ab := hstep (i := a.1 + 1) (j := b.1 + 1) (by omega) (by omega)
      have eq_a := hslot_eq a; have eq_b := hslot_eq b
      have _ := (hc_prop ⟨a.1 + 1, by omega⟩).2.2.2.1
      omega
    have hbatch_gen : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqs : q ≤ s - 3) (T : Fin q → ℕ)
        (hT_in : ∀ r : Fin q, L ≤ T r ∧ T r ≤ n / 2)
        (hT_anti : ∀ a b : Fin q, a < b → T b ≤ T a),
        ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧ ∀ r : Fin q, HasChord π (T r) := by
      intro q hq1 hqs T hT_in hT_anti
      let slotQ : Fin q → Fin (K - 1) := fun r => slotIdx ⟨r.1, by omega⟩
      have hslotQ_mono : StrictMono slotQ := fun a b hab =>
        hslot_mono (by rw [Fin.lt_def] at hab ⊢; exact hab)
      let isSlot : Fin (K - 1) → Bool := fun u => decide (∃ r : Fin q, slotQ r = u)
      let dMin := T ⟨q - 1, by omega⟩
      let dMax := T ⟨0, by omega⟩
      let targetAt : Fin (K - 1) → ℕ := fun u =>
        if h : ∃ r : Fin q, slotQ r = u then T (Classical.choose h) else dMin
      have hdMin_le_T : ∀ r : Fin q, dMin ≤ T r := fun r => by
        by_cases hr : r.1 = q - 1
        · have heq : r = ⟨q - 1, by omega⟩ := Fin.ext hr; rw [heq]
        · exact hT_anti r ⟨q - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
      have hT_le_dMax : ∀ r : Fin q, T r ≤ dMax := fun r => by
        by_cases hr : r.1 = 0
        · have heq : r = ⟨0, by omega⟩ := Fin.ext hr; rw [heq]
        · exact hT_anti ⟨0, by omega⟩ r (by rw [Fin.lt_def]; dsimp only; omega)
      have hp : BipValidParams wa wb isSlot targetAt dMin dMax := {
        dMin_ge := by have := (hT_in ⟨q - 1, by omega⟩).1; dsimp only [dMin]; omega
        min_le_max := hdMin_le_T ⟨0, by omega⟩
        slot_ge_min := fun u hsl => by
          have hex : ∃ r : Fin q, slotQ r = u := of_decide_eq_true hsl
          dsimp only [targetAt]; rw [ccDiteTrue hex]; exact hdMin_le_T _
        slot_le_max := fun u hsl => by
          have hex : ∃ r : Fin q, slotQ r = u := of_decide_eq_true hsl
          dsimp only [targetAt]; rw [ccDiteTrue hex]; exact hT_le_dMax _
        slot_anti := fun u v huv hu hv => by
          have hex_u : ∃ r : Fin q, slotQ r = u := of_decide_eq_true hu
          have hex_v : ∃ r : Fin q, slotQ r = v := of_decide_eq_true hv
          dsimp only [targetAt]; rw [ccDiteTrue hex_u, ccDiteTrue hex_v]
          have hru := Classical.choose_spec hex_u
          have hrv := Classical.choose_spec hex_v
          have hlt_q : Classical.choose hex_u < Classical.choose hex_v := by
            rw [← hslotQ_mono.lt_iff_lt, hru, hrv]; exact huv
          exact hT_anti _ _ hlt_q
        slot_turns := fun u hsl => by
          rcases of_decide_eq_true hsl with ⟨r, rfl⟩
          have heq := hslot_eq ⟨r.1, by omega⟩
          have hp_r := hc_prop ⟨r.1 + 1, by omega⟩
          have _ := hp_r.2.2.2.1
          dsimp only [wa, wb, slotQ]
          refine ⟨?_, ?_⟩
          · have hidx : (⟨m_start + 2 * (slotIdx ⟨r.1, by omega⟩).1, by omega⟩ : Fin (n - 2)) =
                ⟨cEmb ⟨r.1 + 1, by omega⟩ - 2, by omega⟩ := Fin.ext heq
            rw [hidx]; exact hp_r.2.2.2.2.2.1
          · have hidx : (⟨m_start + 2 * (slotIdx ⟨r.1, by omega⟩).1 + 1, by omega⟩ : Fin (n - 2)) =
                ⟨cEmb ⟨r.1 + 1, by omega⟩ - 1, by omega⟩ := Fin.ext (by
                  have heq' : m_start + 2 * (slotIdx ⟨r.1, by omega⟩).1 = cEmb ⟨r.1 + 1, by omega⟩ - 2 := heq
                  have := hp_r.1; dsimp only; omega)
            rw [hidx]; exact hp_r.2.2.2.2.2.2
      }
      have h_in1 : w ⟨m_start - 2, by omega⟩ = Turn.L := (hc_prop ⟨0, by omega⟩).2.2.2.2.2.1
      have h_in2 : w ⟨m_start - 1, by omega⟩ = Turn.L := (hc_prop ⟨0, by omega⟩).2.2.2.2.2.2
      have h_out1 : w ⟨m_start + 2 * K, by omega⟩ = Turn.L := by
        have hidx : (⟨m_start + 2 * K, by omega⟩ : Fin (n - 2)) =
            ⟨cEmb ⟨s - 1, by omega⟩ - 2, by omega⟩ := Fin.ext h2K_eq
        rw [hidx]; exact (hc_prop ⟨s - 1, by omega⟩).2.2.2.2.2.1
      have h_out2 : w ⟨m_start + 2 * K + 1, by omega⟩ = Turn.L := by
        have hidx : (⟨m_start + 2 * K + 1, by omega⟩ : Fin (n - 2)) =
            ⟨cEmb ⟨s - 1, by omega⟩ - 1, by omega⟩ := Fin.ext (by
              have heq' : m_start + 2 * K = cEmb ⟨s - 1, by omega⟩ - 2 := h2K_eq
              have := (hc_prop ⟨s - 1, by omega⟩).1; dsimp only; omega)
        rw [hidx]; exact (hc_prop ⟨s - 1, by omega⟩).2.2.2.2.2.2
      rcases bipartite_ll_batch_exists hn (by omega) (by omega) hK_ub hend_ub
          (hT_in ⟨0, by omega⟩).2 w wa wb (fun _ => rfl) (fun _ => rfl)
          h_in1 h_in2 h_out1 h_out2 isSlot targetAt hp with ⟨π, hπ_code, hπ_ch⟩
      refine ⟨π, hπ_code, fun r => ?_⟩
      have hex_r : ∃ r' : Fin q, slotQ r' = slotQ r := ⟨r, rfl⟩
      have hsl_r : isSlot (slotQ r) = true := decide_eq_true hex_r
      have hch_r := hπ_ch (slotQ r) hsl_r
      have ht_eq : targetAt (slotQ r) = T r := by
        dsimp only [targetAt]; rw [ccDiteTrue hex_r]
        have hr_eq : Classical.choose hex_r = r := hslotQ_mono.injective (Classical.choose_spec hex_r)
        rw [hr_eq]
      rwa [ht_eq] at hch_r
    let T1 : Fin (s - 3) → ℕ := fun r => cEmb ⟨s - 1 - r.1, by omega⟩
    rcases hbatch_gen (s - 3) (by omega) le_rfl T1
      (fun r => ⟨(hc_prop _).1, (hc_prop _).2.2.1⟩)
      (fun a b hab => le_of_lt (cEmb.strictMono (by rw [Fin.lt_def] at hab ⊢; dsimp only; omega)))
      with ⟨π₁, hc₁, hv₁⟩
    let T2 : Fin 3 → ℕ := fun r => cEmb ⟨2 - r.1, by omega⟩
    rcases hbatch_gen 3 (by omega) (by omega) T2
      (fun r => ⟨(hc_prop _).1, (hc_prop _).2.2.1⟩)
      (fun a b hab => le_of_lt (cEmb.strictMono (by rw [Fin.lt_def] at hab ⊢; dsimp only; omega)))
      with ⟨π₂, hc₂, hv₂⟩
    let Seed : Fin 2 → Equiv.Perm (Fin n) := fun i => if i.1 = 0 then π₁ else π₂
    refine ⟨2, by omega, Seed, fun i => ?_, fun d hdC _ _ => ?_⟩
    · dsimp only [Seed]; split_ifs <;> assumption
    · have hd_rng : d ∈ Set.range cEmb := by rw [Finset.range_orderEmbOfFin]; exact hdC
      rcases hd_rng with ⟨idx, rfl⟩
      by_cases hlo : idx.1 < 3
      · refine ⟨⟨1, by omega⟩, ?_⟩
        dsimp only [Seed]; rw [ccIteFalse (by omega)]
        have h2 : T2 ⟨2 - idx.1, by omega⟩ = cEmb idx := by
          dsimp only [T2]; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [← h2]; exact hv₂ _
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [Seed]; rw [ccIteTrue rfl]
        have h1 : T1 ⟨s - 1 - idx.1, by omega⟩ = cEmb idx := by
          dsimp only [T1]; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [← h1]; exact hv₁ _

lemma isClassAt_R_iff_comp_L {n par d : ℕ} (w : Fin (n - 2) → Turn) :
    isClassAt n w par Turn.R d = isClassAt n (compCode w) par Turn.L d := by
  unfold isClassAt
  by_cases h : 2 ≤ d ∧ d ≤ n / 2
  · rw [ccDiteTrue h, ccDiteTrue h]
    unfold compCode
    cases w ⟨d - 2, by omega⟩ <;> cases w ⟨d - 1, by omega⟩ <;> rfl
  · rw [ccDiteFalse h, ccDiteFalse h]

lemma quarter_band_cover {n L W : ℕ}
    (hn : 128 ≤ n) (hW_ge : 16 ≤ W) (hW_even : W % 2 = 0) (hLW : 4 * W ≤ L)
    (w : Fin (n - 2) → Turn) :
    BandOrbitCover n w ((natIntervalSet L W).filter (fun d => d ≤ n / 2)) 21 := by
  classical
  let B := (natIntervalSet L W).filter (fun d => d ≤ n / 2)
  have hB_mem : ∀ d ∈ B, L ≤ d ∧ d < L + W ∧ d ≤ n / 2 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hI, hle⟩
    rcases mem_natIntervalSet_iff.mp hI with ⟨h1, h2⟩
    exact ⟨h1, h2, hle⟩
  let B_sw := B.filter (fun d => !isEqBigramAt n w d)
  let B_0L := B.filter (fun d => isClassAt n w 0 Turn.L d)
  let B_0R := B.filter (fun d => isClassAt n w 0 Turn.R d)
  let B_1L := B.filter (fun d => isClassAt n w 1 Turn.L d)
  let B_1R := B.filter (fun d => isClassAt n w 1 Turn.R d)
  have h_sw : BandOrbitCover n w B_sw 1 := by
    refine ⟨1, le_rfl, fun _ => peelPerm n w, fun _ => convexTurningCode_peelPerm n w,
      fun d hd hd1 hd2 => ⟨⟨0, by omega⟩, ?_⟩⟩
    rcases Finset.mem_filter.mp hd with ⟨hdB, hneq_b⟩
    have hdb := hB_mem d hdB
    have hd2_ge : 2 ≤ d := by omega
    have h2 : 2 ≤ d ∧ d ≤ n / 2 := ⟨hd2_ge, hd2⟩
    unfold isEqBigramAt at hneq_b; rw [ccDiteTrue h2] at hneq_b
    have hsw : w ⟨d - 2, by omega⟩ ≠ w ⟨d - 1, by omega⟩ := by
      intro heq; rw [decide_eq_true heq] at hneq_b; cases hneq_b
    exact peeling_covers_switch_chords (by omega) w hd1 hd2 (Or.inr (Or.inl ⟨hd2_ge, hsw⟩))
  have h_0L : BandOrbitCover n w B_0L 5 :=
    quarter_band_class_L_cover hn hW_ge hW_even hLW w B_0L fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdB, hc⟩
      rcases hB_mem d hdB with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hc⟩
  have h_1L : BandOrbitCover n w B_1L 5 :=
    quarter_band_class_L_cover hn hW_ge hW_even hLW w B_1L fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdB, hc⟩
      rcases hB_mem d hdB with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hc⟩
  have h_0R : BandOrbitCover n w B_0R 5 :=
    bandOrbitCover_compCode (quarter_band_class_L_cover hn hW_ge hW_even hLW (compCode w) B_0R fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdB, hc⟩
      rw [isClassAt_R_iff_comp_L] at hc
      rcases hB_mem d hdB with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hc⟩)
  have h_1R : BandOrbitCover n w B_1R 5 :=
    bandOrbitCover_compCode (quarter_band_class_L_cover hn hW_ge hW_even hLW (compCode w) B_1R fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdB, hc⟩
      rw [isClassAt_R_iff_comp_L] at hc
      rcases hB_mem d hdB with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hc⟩)
  have hu := bandOrbitCover_union h_sw
    (bandOrbitCover_union (bandOrbitCover_union h_0L h_0R) (bandOrbitCover_union h_1L h_1R))
  refine bandOrbitCover_mono (fun d hdB => ?_) (by omega) hu
  rcases hB_mem d hdB with ⟨h1, _, h3⟩
  have h2 : 2 ≤ d ∧ d ≤ n / 2 := ⟨by omega, h3⟩
  by_cases heq : w ⟨d - 2, by omega⟩ = w ⟨d - 1, by omega⟩
  · apply Finset.mem_union_right
    by_cases hpar : (d - 2) % 2 = 0
    · apply Finset.mem_union_left
      cases hw0 : w ⟨d - 2, by omega⟩
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hdB, ?_⟩
        unfold isClassAt; rw [ccDiteTrue h2]; exact decide_eq_true ⟨hpar, hw0, heq.symm.trans hw0⟩
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hdB, ?_⟩
        unfold isClassAt; rw [ccDiteTrue h2]; exact decide_eq_true ⟨hpar, hw0, heq.symm.trans hw0⟩
    · have hpar1 : (d - 2) % 2 = 1 := by omega
      apply Finset.mem_union_right
      cases hw0 : w ⟨d - 2, by omega⟩
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hdB, ?_⟩
        unfold isClassAt; rw [ccDiteTrue h2]; exact decide_eq_true ⟨hpar1, hw0, heq.symm.trans hw0⟩
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hdB, ?_⟩
        unfold isClassAt; rw [ccDiteTrue h2]; exact decide_eq_true ⟨hpar1, hw0, heq.symm.trans hw0⟩
  · apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hdB, ?_⟩
    unfold isEqBigramAt; rw [ccDiteTrue h2, decide_eq_false heq]; rfl

def octaveBandSet (n r : ℕ) : Finset ℕ :=
  let W := 2 ^ (r + 4)
  unionUpTo (fun j => (natIntervalSet ((4 + j) * W) W).filter (fun d => d ≤ n / 2)) 4

lemma octaveBandSet_cover {n : ℕ} (hn : 128 ≤ n) (w : Fin (n - 2) → Turn) (r : ℕ) :
    BandOrbitCover n w (octaveBandSet n r) 84 := by
  unfold octaveBandSet
  set W := 2 ^ (r + 4)
  have hW_ge : 16 ≤ W := by
    have : 2 ^ 4 ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hW_even : W % 2 = 0 := by
    have : W = 2 ^ (r + 3) * 2 := by dsimp only [W]; rw [show r + 4 = (r + 3) + 1 by omega, Nat.pow_succ]
    omega
  have hcov := bandOrbitCover_unionUpTo
    (fun j => (natIntervalSet ((4 + j) * W) W).filter (fun d => d ≤ n / 2)) 4 21
    (fun j _ => quarter_band_cover hn hW_ge hW_even (Nat.mul_le_mul_right W (by omega)) w)
  exact hcov

/-- **Unconditional `O(log n)`-Orbit Convex Covering Theorem:**
For every `n ≥ 3` and every turning code `w : Fin (n - 2) → Turn`, `{1, ..., n / 2}` is covered by
at most `84 * (Nat.log2 n + 1)` spanning-path orbits of turning code `w`. -/
theorem convexOrbitCover_log (n : ℕ) (hn : 3 ≤ n) (w : Fin (n - 2) → Turn) :
    ConvexOrbitCover n w (84 * (Nat.log2 n + 1)) := by
  by_cases hn128 : n < 128
  · let S := natIntervalSet 1 (n / 2)
    have hcard : S.card ≤ 84 * (Nat.log2 n + 1) := by
      have := card_natIntervalSet_le 1 (n / 2); dsimp only [S]; omega
    apply bandOrbitCover_imp_convexOrbitCover (S := S)
    · intro d hd1 hd2; exact mem_natIntervalSet_iff.mpr ⟨hd1, by omega⟩
    · exact bandOrbitCover_mono Finset.Subset.rfl hcard (bandOrbitCover_card_le hn w S)
  · have hn_ge : 128 ≤ n := by omega
    let E := Nat.log2 n
    have hE_eq : E = Nat.log 2 n := Nat.log2_eq_log_two
    have hE_ge7 : 7 ≤ E := by
      rw [hE_eq]; exact Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num; omega)
    have hn_lt : n < 2 ^ (E + 1) := by
      rw [hE_eq]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hhalf_lt : n / 2 < 2 ^ E := by
      rw [Nat.pow_succ] at hn_lt; omega
    let S_small := natIntervalSet 1 63
    have h_small : BandOrbitCover n w S_small 63 :=
      bandOrbitCover_mono Finset.Subset.rfl (card_natIntervalSet_le 1 63)
        (bandOrbitCover_card_le hn w S_small)
    let S_large := unionUpTo (octaveBandSet n) (E - 6)
    have h_large : BandOrbitCover n w S_large ((E - 6) * 84) :=
      bandOrbitCover_unionUpTo (octaveBandSet n) (E - 6) 84
        (fun r _ => octaveBandSet_cover hn_ge w r)
    have h_tot := bandOrbitCover_mono Finset.Subset.rfl
      (show 63 + (E - 6) * 84 ≤ 84 * (E + 1) by omega)
      (bandOrbitCover_union h_small h_large)
    refine bandOrbitCover_imp_convexOrbitCover (fun d hd1 hd2 => ?_) h_tot
    by_cases hd64 : d < 64
    · exact Finset.mem_union_left _ (mem_natIntervalSet_iff.mpr ⟨hd1, by omega⟩)
    · apply Finset.mem_union_right
      let e := Nat.log 2 d
      have he_ge6 : 6 ≤ e := Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num; omega)
      have he_ltE : e < E := Nat.log_lt_of_lt_pow (by omega) (Nat.lt_of_le_of_lt hd2 hhalf_lt)
      have hd_lo : 2 ^ e ≤ d := Nat.pow_log_le_self 2 (by omega)
      have hd_hi : d < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two d
      let r := e - 6
      let W := 2 ^ (r + 4)
      have h4W : 4 * W = 2 ^ e := by
        dsimp only [W, r]
        rw [show e - 6 + 4 = e - 2 by omega, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add,
            show 2 + (e - 2) = e by omega]
      have h8W : 8 * W = 2 ^ (e + 1) := by
        calc 8 * W = 2 * (4 * W) := by ring
          _ = 2 * 2 ^ e := by rw [h4W]
          _ = 2 ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hW_pos : 0 < W := by
        have : 2 ^ 4 ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [W]; omega
      let j := d / W - 4
      have hj_div := Nat.div_add_mod d W
      have hj_mod := Nat.mod_lt d hW_pos
      have hj_ge4 : 4 ≤ d / W := (Nat.le_div_iff_mul_le hW_pos).mpr (by omega)
      have hj_lt8 : d / W < 8 := (Nat.div_lt_iff_lt_mul hW_pos).mpr (by omega)
      rw [mem_unionUpTo_iff]
      refine ⟨r, by omega, ?_⟩
      unfold octaveBandSet
      rw [mem_unionUpTo_iff]
      refine ⟨j, by omega, Finset.mem_filter.mpr ⟨mem_natIntervalSet_iff.mpr ⟨?_, ?_⟩, hd2⟩⟩
      · have h4j : 4 + j = d / W := by omega
        dsimp only [W] at hj_div hj_mod h4j ⊢; rw [h4j, Nat.mul_comm]; omega
      · have h4j : 4 + j = d / W := by omega
        dsimp only [W] at hj_div hj_mod h4j ⊢; rw [h4j, Nat.mul_comm]; omega

/-- **Unconditional `O(n log n)` Combinatorial Convex Covering Theorem (Conjecture 4.3 on convex sets):**
For every `n ≥ 3` and every `w : Fin (n - 2) → Turn`, `K_n` on `Fin n` is covered by at most
`84 * n * (Nat.log2 n + 1)` spanning paths realizing `convexTurningCode π = w`. -/
theorem convexCoveredBy_n_log_n (n : ℕ) (hn : 3 ≤ n) (w : Fin (n - 2) → Turn) :
    ConvexCoveredBy n w (84 * n * (Nat.log2 n + 1)) := by
  rcases convexOrbitCover_imp_convexCoveredBy (by omega) (convexOrbitCover_log n hn w) with
    ⟨m, hm, P, hc, hv⟩
  exact ⟨m, le_trans hm (by ring_nf; exact le_rfl), P, hc, hv⟩

/-- **Unconditional `O(n log n)` Geometric Convex Covering Theorem (`conj:covering` on convex `S`):**
For every `n ≥ 3`, every point configuration `S : Fin n → ℝ × ℝ` in strictly convex CCW position,
and every `w : Fin (n - 2) → Turn`, `K_n[S]` is covered by `≤ 84 * n * (Nat.log2 n + 1)` spanning
paths on `S` with `turningCode S π = w`. -/
theorem gpCoveredBy_convex_n_log_n {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (w : Fin (n - 2) → Turn) :
    GPCoveredBy S w (84 * n * (Nat.log2 n + 1)) :=
  convexCoveredBy_imp_gpCoveredBy hn S hS (convexCoveredBy_n_log_n n hn w)

/-- Existential `C * n * (Nat.log2 n + 1)` form of Conjecture 4.3 on convex point sets. -/
theorem exists_const_convex_covering_n_log_n :
    ∃ C : ℕ, ∀ (n : ℕ) (_ : 3 ≤ n) (S : Fin n → ℝ × ℝ) (_ : InConvexCCWPosition S)
      (w : Fin (n - 2) → Turn), GPCoveredBy S w (C * n * (Nat.log2 n + 1)) :=
  ⟨84, fun _ hn S hS w => gpCoveredBy_convex_n_log_n hn S hS w⟩

end TurningCodes
