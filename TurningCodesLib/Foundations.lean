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

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TurningCodes

/-! ### Section 1: Conditional, Cyclic-Subtraction & Orientation Primitives -/

private lemma ite_true {α : Type*} {p : Prop} [inst : Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

private lemma ite_false {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

private lemma dite_true {α : Type*} {p : Prop} [inst : Decidable p] (hp : p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = a hp := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

private lemma dite_false {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = b hp := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

private lemma mod_eq_if {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  by_cases h : x < n
  · rw [ite_true h]; exact Nat.mod_eq_of_lt h
  · rw [ite_false h, Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

private lemma mod_eq_if3 {x n : ℕ} (hx : x < 3 * n) :
    x % n = if x < n then x else if x < 2 * n then x - n else x - 2 * n := by
  by_cases h1 : x < n
  · rw [ite_true h1]; exact Nat.mod_eq_of_lt h1
  · rw [ite_false h1]
    by_cases h2 : x < 2 * n
    · rw [ite_true h2, Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_false h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega

private lemma perm_step_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    π ⟨a, ha⟩ ≠ π ⟨b, hb⟩ :=
  fun h => hne (congrArg Fin.val (π.injective h))

private lemma turningCode_apply {n : ℕ} (S : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin (n - 2)) (h0 : i.1 < n) (h1 : i.1 + 1 < n) (h2 : i.1 + 2 < n) :
    turningCode S π i = planarTurn (S (π ⟨i.1, h0⟩)) (S (π ⟨i.1 + 1, h1⟩)) (S (π ⟨i.1 + 2, h2⟩)) :=
  rfl

private lemma convexTurningCode_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin (n - 2)) (h0 : i.1 < n) (h1 : i.1 + 1 < n) (h2 : i.1 + 2 < n) :
    convexTurningCode π i = convexTurn (π ⟨i.1, h0⟩) (π ⟨i.1 + 1, h1⟩) (π ⟨i.1 + 2, h2⟩) :=
  rfl

private def cycSub (n b a : ℕ) : ℕ := (b + n - a) % n

private lemma cycSub_lt {n b a : ℕ} (ha : a < n) : cycSub n b a < n := Nat.mod_lt _ (by omega)

private lemma cycSub_eq_if {n b a : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n b a = if a ≤ b then b - a else b + n - a := by
  unfold cycSub; rw [mod_eq_if (by omega)]
  by_cases h : a ≤ b
  · rw [ite_true h, ite_false (by omega)]; omega
  · rw [ite_false h, ite_true (by omega)]

private lemma cycSub_pos {n b a : ℕ} (hb : b < n) (ha : a < n) (hne : a ≠ b) :
    0 < cycSub n b a := by
  rw [cycSub_eq_if hb ha]; split_ifs <;> omega

private lemma cycSub_swap {n b a : ℕ} (hb : b < n) (ha : a < n) (hne : a ≠ b) :
    cycSub n a b = n - cycSub n b a := by
  rw [cycSub_eq_if ha hb, cycSub_eq_if hb ha]; split_ifs <;> omega

private lemma cycSub_add_mod {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (cycSub n b a + cycSub n c b) % n = cycSub n c a := by
  rw [cycSub_eq_if hb ha, cycSub_eq_if hc hb, cycSub_eq_if hc ha]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c
  · rw [ite_true h1, ite_true h2, ite_true (by omega), mod_eq_if (by omega)]; split_ifs <;> omega
  · rw [ite_true h1, ite_false h2, mod_eq_if (by omega)]; split_ifs <;> omega
  · rw [ite_false h1, ite_true h2, mod_eq_if (by omega)]; split_ifs <;> omega
  · rw [ite_false h1, ite_false h2, ite_false (by omega), mod_eq_if (by omega)]; split_ifs <;> omega

private lemma cycSub_shift {n b a s : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n ((b + s) % n) ((a + s) % n) = cycSub n b a := by
  have hn : 0 < n := by omega
  set s' := s % n
  have hs' : s' < n := Nat.mod_lt _ hn
  rw [← Nat.add_mod_mod b s n, ← Nat.add_mod_mod a s n,
    cycSub_eq_if (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), cycSub_eq_if hb ha,
    mod_eq_if (show b + s' < 2 * n by omega), mod_eq_if (show a + s' < 2 * n by omega)]
  split_ifs <;> omega

private lemma add_cycSub_mod {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + cycSub n b a) % n = b := by
  rw [cycSub_eq_if hb ha]
  by_cases h : a ≤ b
  · rw [ite_true h, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [ite_false h, show a + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma add_mod_eq_iff_cycSub {n a s b : ℕ} (ha : a < n) (hs : s < n) (hb : b < n) :
    (a + s) % n = b ↔ s = cycSub n b a := by
  refine ⟨fun h => ?_, fun h => h ▸ add_cycSub_mod ha hb⟩
  rw [mod_eq_if (by omega)] at h; rw [cycSub_eq_if hb ha]; split_ifs at h ⊢ <;> omega

private lemma cycSub_mul_mod {n c b a : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n ((c * b) % n) ((c * a) % n) = (c * cycSub n b a) % n := by
  have hn : 0 < n := by omega
  have hb_eq : b = (a + cycSub n b a) % n := (add_cycSub_mod ha hb).symm
  have hcb : (c * b) % n = ((c * a) % n + (c * cycSub n b a) % n) % n := by
    conv_lhs => rw [hb_eq]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, left_distrib, Nat.add_mod]
  exact ((add_mod_eq_iff_cycSub (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)).mp hcb.symm).symm

private lemma orient2D_cyclic (p q r : ℝ × ℝ) : orient2D p q r = orient2D q r p := by
  unfold orient2D; ring

private lemma orient2D_swap23 (p q r : ℝ × ℝ) : orient2D p r q = -orient2D p q r := by
  unfold orient2D; ring

theorem orient2D_parabolaSet (n : ℕ) (a b c : Fin n) :
    orient2D (parabolaSet n a) (parabolaSet n b) (parabolaSet n c) =
      ((b.1 : ℝ) - a.1) * ((c.1 : ℝ) - a.1) * ((c.1 : ℝ) - b.1) := by
  unfold orient2D parabolaSet; ring

theorem parabolaSet_inConvexCCWPosition (n : ℕ) (hn : 3 ≤ n) :
    InConvexCCWPosition (parabolaSet n) := by
  let _ := hn
  refine ⟨⟨fun i j hij => Fin.ext (Nat.cast_injective (congrArg Prod.fst hij)), ?_⟩, ?_⟩
  · intro i j k hij hjk hik
    rw [orient2D_parabolaSet]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact sub_ne_zero.mpr (fun h => hij (Fin.ext (Nat.cast_injective h.symm)))
    · exact sub_ne_zero.mpr (fun h => hik (Fin.ext (Nat.cast_injective h.symm)))
    · exact sub_ne_zero.mpr (fun h => hjk (Fin.ext (Nat.cast_injective h.symm)))
  · intro a b c hab hbc
    rw [orient2D_parabolaSet]
    exact mul_pos (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hab))
      (sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hab hbc)))) (sub_pos.mpr (Nat.cast_lt.mpr hbc))

private lemma convex_ccw_triple_iff {n : ℕ} (a b c : Fin n)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    (cycSub n b.1 a.1 < cycSub n c.1 a.1) ↔
      ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) := by
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
  dsimp only at hab hbc hac ⊢
  simp only [Fin.lt_def]
  rw [cycSub_eq_if hb ha, cycSub_eq_if hc ha]
  split_ifs <;> omega

private lemma planarTurn_eq_convexTurn_of_convexCCW {n : ℕ} {S : Fin n → ℝ × ℝ}
    (hS : InConvexCCWPosition S) {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    planarTurn (S a) (S b) (S c) = convexTurn a b c := by
  have hccw : ∀ x y z : Fin n, ((x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)) →
      0 < orient2D (S x) (S y) (S z) := by
    rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hS.2 x y z h1 h2
    · rw [orient2D_cyclic]; exact hS.2 y z x h1 h2
    · rw [orient2D_cyclic, orient2D_cyclic]; exact hS.2 z x y h1 h2
  have hab' := Fin.val_ne_of_ne hab
  have hbc' := Fin.val_ne_of_ne hbc
  have hac' := Fin.val_ne_of_ne hac
  unfold planarTurn convexTurn
  change (if 0 < orient2D (S a) (S b) (S c) then Turn.L else Turn.R) =
    (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  by_cases hcyc : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true (hccw a b c ((convex_ccw_triple_iff a b c hab' hbc' hac').mp hcyc)), ite_true hcyc]
  · have hnot : ¬ ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :=
      fun h => hcyc ((convex_ccw_triple_iff a b c hab' hbc' hac').mpr h)
    have hrev : (a < c ∧ c < b) ∨ (c < b ∧ b < a) ∨ (b < a ∧ a < c) := by
      simp only [Fin.lt_def] at hnot ⊢; omega
    have hpos_rev := hccw a c b hrev
    rw [orient2D_swap23] at hpos_rev
    rw [ite_false (fun h => lt_asymm h (neg_pos.mp hpos_rev)), ite_false hcyc]

theorem turningCode_eq_convexTurningCode_of_convexCCW {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (π : Equiv.Perm (Fin n)) :
    turningCode S π = convexTurningCode π := by
  let _ := hn
  funext i
  exact planarTurn_eq_convexTurn_of_convexCCW hS
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))

theorem convexDecomposable_imp_gpDecomposable {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (w : Fin (n - 2) → Turn) :
    ConvexDecomposable n w → GPDecomposable S w := by
  rintro ⟨hn0, heven, P, hcode, hdisj, hcov⟩
  exact ⟨hn0, heven, hS.1, P, fun j =>
    (turningCode_eq_convexTurningCode_of_convexCCW (by omega) S hS (P j)).trans (hcode j),
    hdisj, hcov⟩

/-! ### Section 2: Step-Sum Criterion, Vertex Relabeling & Klein-4 Symmetries -/

private lemma convexTurn_of_steps {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) :
    convexTurn a b c = if cycSub n b.1 a.1 + cycSub n c.1 b.1 < n then Turn.L else Turn.R := by
  have ha := a.2; have hb := b.2; have hc := c.2
  set d1 := cycSub n b.1 a.1
  set d2 := cycSub n c.1 b.1
  have hd1_lt : d1 < n := cycSub_lt ha
  have hd2_lt : d2 < n := cycSub_lt hb
  have hd1_pos : 0 < d1 := cycSub_pos hb ha (Fin.val_ne_of_ne hab)
  have hd2_pos : 0 < d2 := cycSub_pos hc hb (Fin.val_ne_of_ne hbc)
  unfold convexTurn
  change (if d1 < cycSub n c.1 a.1 then Turn.L else Turn.R) =
    (if d1 + d2 < n then Turn.L else Turn.R)
  have hsum : cycSub n c.1 a.1 = (d1 + d2) % n := (cycSub_add_mod ha hb hc).symm
  rw [hsum, mod_eq_if (by omega)]
  split_ifs <;> first | rfl | omega

private lemma mem_pathEdges_mul_left {n : ℕ} (σ π : Equiv.Perm (Fin n)) (u v : Fin n) :
    s(u, v) ∈ pathEdges (σ * π) ↔ s(σ.symm u, σ.symm v) ∈ pathEdges π := by
  simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
    Function.comp_apply, Sym2.eq_iff]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, Or.inl ⟨by rw [← h1, Equiv.symm_apply_apply], by rw [← h2, Equiv.symm_apply_apply]⟩⟩
    · exact ⟨i, Or.inr ⟨by rw [← h1, Equiv.symm_apply_apply], by rw [← h2, Equiv.symm_apply_apply]⟩⟩
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, Or.inl ⟨by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩⟩
    · exact ⟨i, Or.inr ⟨by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩⟩

private lemma relabel_edge_partition {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Fin m → Equiv.Perm (Fin n))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (pathEdges (P j₁)) (pathEdges (P j₂)))
    (hcov : ∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j)) :
    (Pairwise fun j₁ j₂ => Disjoint (pathEdges (σ * P j₁)) (pathEdges (σ * P j₂))) ∧
    (∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (σ * P j)) := by
  refine ⟨fun j₁ j₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => ?_, fun u v huv => ?_⟩
  · induction e using Sym2.ind with | _ u v =>
      rw [mem_pathEdges_mul_left] at he1 he2
      exact Finset.disjoint_left.mp (hdisj hne) he1 he2
  · rcases hcov (σ.symm u) (σ.symm v) (fun h => huv (σ.symm.injective h)) with ⟨j, hj⟩
    exact ⟨j, (mem_pathEdges_mul_left σ (P j) u v).mpr hj⟩

private lemma reflFun_invol {n : ℕ} (x : Fin n) :
    (⟨(n - ((n - x.1) % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩ : Fin n) = x := by
  have hx := x.2
  ext; dsimp only
  by_cases h0 : x.1 = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show n - x.1 < n by omega),
      show n - (n - x.1) = x.1 by omega, Nat.mod_eq_of_lt hx]

private def reflPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(n - x.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  invFun x := ⟨(n - x.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  left_inv := reflFun_invol
  right_inv := reflFun_invol

private def revOrderPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨n - 1 - x.1, by omega⟩
  invFun x := ⟨n - 1 - x.1, by omega⟩
  left_inv x := by ext; dsimp; omega
  right_inv x := by ext; dsimp; omega

private lemma reflVal_eq {n x : ℕ} (hx : x < n) :
    (n - x) % n = if x = 0 then 0 else n - x := by
  by_cases h0 : x = 0
  · subst h0; rw [ite_true rfl, Nat.sub_zero, Nat.mod_self]
  · rw [ite_false h0]; exact Nat.mod_eq_of_lt (by omega)

private lemma convexTurn_refl {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    convexTurn (reflPerm n a) (reflPerm n b) (reflPerm n c) = flipTurn (convexTurn a b c) := by
  have hrab : (reflPerm n a).1 ≠ (reflPerm n b).1 :=
    Fin.val_ne_of_ne (fun h => hab ((reflPerm n).injective h))
  have hrbc : (reflPerm n b).1 ≠ (reflPerm n c).1 :=
    Fin.val_ne_of_ne (fun h => hbc ((reflPerm n).injective h))
  have hrac : (reflPerm n a).1 ≠ (reflPerm n c).1 :=
    Fin.val_ne_of_ne (fun h => hac ((reflPerm n).injective h))
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
  unfold convexTurn
  change (if cycSub n (reflPerm n b).1 (reflPerm n a).1 < cycSub n (reflPerm n c).1 (reflPerm n a).1
    then Turn.L else Turn.R) = flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n (reflPerm n b).1 (reflPerm n a).1 < cycSub n (reflPerm n c).1 (reflPerm n a).1) ↔
      ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff _ _ _ hrab hrbc hrac, convex_ccw_triple_iff _ _ _ hab' hbc' hac']
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def, reflPerm, Equiv.coe_fn_mk]
    rw [reflVal_eq ha, reflVal_eq hb, reflVal_eq hc]
    by_cases ha0 : av = 0 <;> by_cases hb0 : bv = 0 <;> by_cases hc0 : cv = 0 <;>
      simp only [ha0, hb0, hc0, ↓reduceIte] <;> omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (fun ha => (hiff.mp ha) h)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

private lemma convexTurningCode_refl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (reflPerm n * π) = compCode (convexTurningCode π) := by
  funext i
  unfold convexTurningCode compCode
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  exact convexTurn_refl
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))

private lemma pathEdges_revOrder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    pathEdges (π * revOrderPerm n) = pathEdges π := by
  ext e; simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
    Function.comp_apply, revOrderPerm, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨n - 2 - i.1, by omega⟩, ?_⟩
    have h1 : (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨(n - 2 - i.1) + 1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨n - 1 - (i.1 + 1), by omega⟩ : Fin n) = ⟨n - 2 - i.1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2, Sym2.eq_swap]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨n - 2 - i.1, by omega⟩, ?_⟩
    have h1 : (⟨n - 1 - (n - 2 - i.1), by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨n - 1 - (n - 2 - i.1 + 1), by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2, Sym2.eq_swap]

private lemma convexTurn_swap13 {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    convexTurn c b a = flipTurn (convexTurn a b c) := by
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
  unfold convexTurn
  change (if cycSub n b.1 c.1 < cycSub n a.1 c.1 then Turn.L else Turn.R) =
    flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n b.1 c.1 < cycSub n a.1 c.1) ↔ ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff c b a hbc'.symm hab'.symm hac'.symm,
      convex_ccw_triple_iff a b c hab' hbc' hac']
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def]; omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (fun ha => (hiff.mp ha) h)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

private lemma convexTurningCode_revOrder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (π * revOrderPerm n) = revCompCode (convexTurningCode π) := by
  funext i; have hi := i.2
  unfold convexTurningCode revCompCode
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, revOrderPerm, Equiv.coe_fn_mk]
  let k : Fin (n - 2) := ⟨n - 2 - 1 - i.1, by omega⟩; have hk := k.2
  have h0 : (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨k.1 + 2, by omega⟩ := by ext; dsimp [k]; omega
  have h1 : (⟨n - 1 - (i.1 + 1), by omega⟩ : Fin n) = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
  have h2 : (⟨n - 1 - (i.1 + 2), by omega⟩ : Fin n) = ⟨k.1, by omega⟩ := by ext; dsimp [k]; omega
  change convexTurn (π ⟨n - 1 - i.1, _⟩) (π ⟨n - 1 - (i.1 + 1), _⟩) (π ⟨n - 1 - (i.1 + 2), _⟩) =
    flipTurn (convexTurn (π ⟨k.1, _⟩) (π ⟨k.1 + 1, _⟩) (π ⟨k.1 + 2, _⟩))
  have h0' : (⟨n - 1 - i.1, _⟩ : Fin n) = ⟨k.1 + 2, _⟩ := Fin.ext (congrArg Fin.val h0)
  have h1' : (⟨n - 1 - (i.1 + 1), _⟩ : Fin n) = ⟨k.1 + 1, _⟩ := Fin.ext (congrArg Fin.val h1)
  have h2' : (⟨n - 1 - (i.1 + 2), _⟩ : Fin n) = ⟨k.1, _⟩ := Fin.ext (congrArg Fin.val h2)
  rw [h0', h1', h2']
  exact convexTurn_swap13
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))
    (perm_step_ne π _ _ (by omega))

theorem klein4_convex_decomp_iff (n : ℕ) (w : Fin (n - 2) → Turn) :
    (ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCode w) ↔ ConvexDecomposable n w) := by
  have hci : ∀ {k} (u : Fin k → Turn), compCode (compCode u) = u := fun u => by
    funext i; unfold compCode; cases u i <;> rfl
  have hrci : ∀ {k} (u : Fin k → Turn), revCompCode (revCompCode u) = u := fun {k} u => by
    funext i; unfold revCompCode
    have hi : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := by ext; dsimp; omega
    rw [hi]; cases u i <;> rfl
  have hc_imp : ∀ u : Fin (n - 2) → Turn, ConvexDecomposable n u → ConvexDecomposable n (compCode u) := by
    rintro u ⟨hn0, hev, P, hc, hd, hv⟩
    rcases relabel_edge_partition (reflPerm n) P hd hv with ⟨hd', hv'⟩
    exact ⟨hn0, hev, fun j => reflPerm n * P j, fun j => (convexTurningCode_refl _).trans (hc j ▸ rfl), hd', hv'⟩
  have hrc_imp : ∀ u : Fin (n - 2) → Turn, ConvexDecomposable n u → ConvexDecomposable n (revCompCode u) := by
    rintro u ⟨hn0, hev, P, hc, hd, hv⟩
    refine ⟨hn0, hev, fun j => P j * revOrderPerm n,
      fun j => (convexTurningCode_revOrder _).trans (hc j ▸ rfl),
      fun j₁ j₂ h => ?_, fun x y h => ?_⟩
    · dsimp only; rw [pathEdges_revOrder, pathEdges_revOrder]; exact hd h
    · rcases hv x y h with ⟨j, hj⟩; exact ⟨j, by dsimp only; rwa [pathEdges_revOrder]⟩
  have hcomp : ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w :=
    ⟨fun h => hci w ▸ hc_imp _ h, hc_imp w⟩
  have hrevComp : ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w :=
    ⟨fun h => hrci w ▸ hrc_imp _ h, hrc_imp w⟩
  have hrev_eq : revCode w = compCode (revCompCode w) := by
    funext i; unfold revCode compCode revCompCode; cases w _ <;> rfl
  refine ⟨hcomp, hrevComp, ?_⟩
  rw [hrev_eq]
  exact ⟨fun h => hrevComp.mp (hci (revCompCode w) ▸ hc_imp _ h), fun h => hc_imp _ (hrevComp.mpr h)⟩

/-! ### Section 3: Walecki Zigzag Engine & All-Left Level Relabeling -/

private def waleckiFunNat (m j t : ℕ) : ℕ :=
  (if t % 2 = 0 then j + 2 * m - t / 2 else j + (t + 1) / 2) % (2 * m)

private def waleckiInvStep (m d : ℕ) : ℕ :=
  if d = 0 then 0 else if d ≤ m then 2 * d - 1 else 2 * (2 * m - d)

private lemma waleckiInvStep_lt {m d : ℕ} (hm : 0 < m) (hd : d < 2 * m) :
    waleckiInvStep m d < 2 * m := by
  unfold waleckiInvStep; split_ifs <;> omega

private def waleckiPerm (m : ℕ) (j : Fin m) : Equiv.Perm (Fin (2 * m)) where
  toFun t := ⟨waleckiFunNat m j.1 t.1, Nat.mod_lt _ (by have := j.2; omega)⟩
  invFun v := ⟨waleckiInvStep m (cycSub (2 * m) v.1 j.1),
    waleckiInvStep_lt (Nat.zero_lt_of_lt j.2) (cycSub_lt (by have := j.2; omega))⟩
  left_inv t := by
    have hj := j.2; have ht_lt := t.2; ext; dsimp only
    unfold waleckiFunNat waleckiInvStep
    by_cases ht : t.1 % 2 = 0
    · rw [ite_true ht]; set x := (j.1 + 2 * m - t.1 / 2) % (2 * m)
      have hx_lt : x < 2 * m := Nat.mod_lt _ (by omega)
      have hx := mod_eq_if (show j.1 + 2 * m - t.1 / 2 < 2 * (2 * m) by omega); change x = _ at hx
      rw [cycSub_eq_if hx_lt (by omega)]; split_ifs at hx ⊢ <;> omega
    · rw [ite_false ht]; set x := (j.1 + (t.1 + 1) / 2) % (2 * m)
      have hx_lt : x < 2 * m := Nat.mod_lt _ (by omega)
      have hx := mod_eq_if (show j.1 + (t.1 + 1) / 2 < 2 * (2 * m) by omega); change x = _ at hx
      rw [cycSub_eq_if hx_lt (by omega)]; split_ifs at hx ⊢ <;> omega
  right_inv v := by
    have hj := j.2; have hv := v.2; ext; dsimp only
    set d := cycSub (2 * m) v.1 j.1
    have hd_lt : d < 2 * m := cycSub_lt (show j.1 < 2 * m by omega)
    have hd_eq := cycSub_eq_if hv (show j.1 < 2 * m by omega); change d = _ at hd_eq
    unfold waleckiFunNat waleckiInvStep
    by_cases hd0 : d = 0
    · rw [ite_true hd0, ite_true (show 0 % 2 = 0 by omega), show 0 / 2 = 0 by omega,
        Nat.sub_zero, mod_eq_if (by omega)]
      split_ifs at hd_eq ⊢ <;> omega
    · rw [ite_false hd0]
      by_cases hdm : d ≤ m
      · rw [ite_true hdm, ite_false (by omega), show (2 * d - 1 + 1) / 2 = d by omega,
          add_cycSub_mod (by omega) hv]
      · rw [ite_false hdm, ite_true (by omega), show 2 * (2 * m - d) / 2 = 2 * m - d by omega,
          mod_eq_if (by omega)]
        split_ifs at hd_eq ⊢ <;> omega

@[simp] private lemma waleckiPerm_val (m : ℕ) (j : Fin m) (t : Fin (2 * m)) :
    (waleckiPerm m j t).1 = waleckiFunNat m j.1 t.1 := rfl

private lemma walecki_edge_owner {m : ℕ} (j : Fin m) {u v : Fin (2 * m)}
    (h : s(u, v) ∈ pathEdges (waleckiPerm m j)) : ((u.1 + v.1) % (2 * m)) / 2 = j.1 := by
  have hj := j.2; simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff] at h
  rcases h with ⟨i, hpair⟩; have hi_lt := i.2
  have hsum : u.1 + v.1 = (waleckiPerm m j ⟨i.1, by omega⟩).1 + (waleckiPerm m j ⟨i.1 + 1, by omega⟩).1 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [hsum, waleckiPerm_val, waleckiPerm_val]; dsimp only
  unfold waleckiFunNat
  by_cases hi : i.1 % 2 = 0
  · have hi1 : ¬ ((i.1 + 1) % 2 = 0) := by omega
    rw [ite_true hi, ite_false hi1, Nat.mod_add_mod, Nat.add_mod_mod,
      show (j.1 + 2 * m - i.1 / 2) + (j.1 + (i.1 + 1 + 1) / 2) = (2 * j.1 + 1) + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * j.1 + 1 < 2 * m by omega)]
    omega
  · have hi1 : (i.1 + 1) % 2 = 0 := by omega
    rw [ite_false hi, ite_true hi1, Nat.mod_add_mod, Nat.add_mod_mod,
      show (j.1 + (i.1 + 1) / 2) + (j.1 + 2 * m - (i.1 + 1) / 2) = 2 * j.1 + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * j.1 < 2 * m by omega)]
    omega

private lemma walecki_edges_partition (m : ℕ) (hm : 2 ≤ m) :
    (Pairwise fun j₁ j₂ => Disjoint (pathEdges (waleckiPerm m j₁)) (pathEdges (waleckiPerm m j₂))) ∧
    (∀ u v : Fin (2 * m), u ≠ v → ∃ j, s(u, v) ∈ pathEdges (waleckiPerm m j)) := by
  refine ⟨fun j₁ j₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => ?_, fun u v huv => ?_⟩
  · induction e using Sym2.ind with | _ u v =>
      exact hne (Fin.ext ((walecki_edge_owner j₁ he1).symm.trans (walecki_edge_owner j₂ he2)))
  · have hu := u.2; have hv := v.2; have huv_val := Fin.val_ne_of_ne huv
    set sm := (u.1 + v.1) % (2 * m)
    have hsm_lt : sm < 2 * m := Nat.mod_lt _ (by omega)
    have hsm_eq := mod_eq_if (show u.1 + v.1 < 2 * (2 * m) by omega); change sm = _ at hsm_eq
    set jv := sm / 2
    have hjv_lt : jv < m := by omega
    refine ⟨⟨jv, hjv_lt⟩, ?_⟩
    simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    set d := cycSub (2 * m) u.1 jv
    have hd_lt : d < 2 * m := cycSub_lt (by omega)
    have hd_eq := cycSub_eq_if hu (show jv < 2 * m by omega); change d = _ at hd_eq
    by_cases hpar : sm % 2 = 0
    · have hd_ne0 : d ≠ 0 := by split_ifs at hsm_eq hd_eq <;> omega
      have hd_nem : d ≠ m := by split_ifs at hsm_eq hd_eq <;> omega
      by_cases hdm : d < m
      · refine ⟨⟨2 * d - 1, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;> ext <;>
          simp only [waleckiPerm, Equiv.coe_fn_mk, waleckiFunNat]
        · rw [ite_false (by omega), show (2 * d - 1 + 1) / 2 = d by omega, add_cycSub_mod (by omega) hu]
        · rw [ite_true (by omega), show (2 * d - 1 + 1) / 2 = d by omega, mod_eq_if (by omega)]
          split_ifs at hsm_eq hd_eq ⊢ <;> omega
      · set r := 2 * m - d
        refine ⟨⟨2 * r - 1, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;> ext <;>
          simp only [waleckiPerm, Equiv.coe_fn_mk, waleckiFunNat]
        · rw [ite_false (by omega), show (2 * r - 1 + 1) / 2 = r by omega, mod_eq_if (by omega)]
          split_ifs at hsm_eq hd_eq ⊢ <;> omega
        · rw [ite_true (by omega), show (2 * r - 1 + 1) / 2 = r by omega, mod_eq_if (by omega)]
          split_ifs at hsm_eq hd_eq ⊢ <;> omega
    · by_cases hd_hi : 1 ≤ d ∧ d ≤ m
      · set r := d - 1
        refine ⟨⟨2 * r, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;> ext <;>
          simp only [waleckiPerm, Equiv.coe_fn_mk, waleckiFunNat]
        · rw [ite_true (by omega), show (2 * r) / 2 = r by omega, mod_eq_if (by omega)]
          split_ifs at hsm_eq hd_eq ⊢ <;> omega
        · rw [ite_false (by omega), show (2 * r + 1 + 1) / 2 = d by omega, add_cycSub_mod (by omega) hu]
      · by_cases hd0 : d = 0
        · refine ⟨⟨0, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;> ext <;> simp only [waleckiPerm_val]
          · change (jv + 2 * m - 0) % (2 * m) = u.1
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (show jv < 2 * m by omega)]
            split_ifs at hd_eq <;> omega
          · change (jv + 1) % (2 * m) = v.1
            rw [Nat.mod_eq_of_lt (show jv + 1 < 2 * m by omega)]
            split_ifs at hsm_eq hd_eq <;> omega
        · set r := 2 * m - d
          refine ⟨⟨2 * r, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;> ext <;>
            simp only [waleckiPerm, Equiv.coe_fn_mk, waleckiFunNat]
          · rw [ite_true (by omega), show (2 * r) / 2 = r by omega, mod_eq_if (by omega)]
            split_ifs at hsm_eq hd_eq ⊢ <;> omega
          · rw [ite_false (by omega), show (2 * r + 1 + 1) / 2 = r + 1 by omega, mod_eq_if (by omega)]
            split_ifs at hsm_eq hd_eq ⊢ <;> omega

private lemma walecki_step {m : ℕ} (j : Fin m) {t : ℕ} (ht : t + 1 < 2 * m) :
    cycSub (2 * m) (waleckiPerm m j ⟨t + 1, ht⟩).1 (waleckiPerm m j ⟨t, by omega⟩).1 =
      if t % 2 = 0 then t + 1 else 2 * m - (t + 1) := by
  have hj := j.2
  have hn : 0 < 2 * m := by omega
  simp only [waleckiPerm, Equiv.coe_fn_mk, waleckiFunNat]
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar, ite_false (by omega), ite_true hpar]; symm
    apply (add_mod_eq_iff_cycSub (Nat.mod_lt _ hn) (by omega) (Nat.mod_lt _ hn)).mp
    rw [Nat.mod_add_mod, show j.1 + 2 * m - t / 2 + (t + 1) = j.1 + (t + 1 + 1) / 2 + 2 * m by omega,
      Nat.add_mod_right]
  · rw [ite_false hpar, ite_true (by omega), ite_false hpar]; symm
    apply (add_mod_eq_iff_cycSub (Nat.mod_lt _ hn) (by omega) (Nat.mod_lt _ hn)).mp
    rw [Nat.mod_add_mod, show j.1 + (t + 1) / 2 + (2 * m - (t + 1)) = j.1 + 2 * m - (t + 1) / 2 by omega]

attribute [irreducible] waleckiPerm

theorem zigzag_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m) (zigzagCode (2 * m)) := by
  rcases walecki_edges_partition m hm with ⟨hdisj, hcov⟩
  have hdiv : 2 * m / 2 = m := by omega
  refine ⟨by omega, ⟨m, by ring⟩, fun j => waleckiPerm m (Fin.cast hdiv j), ?_, ?_, ?_⟩
  · intro j; funext i; have hi := i.2; unfold zigzagCode
    set j' := Fin.cast hdiv j
    rw [convexTurningCode_apply (waleckiPerm m j') i (by omega) (by omega) (by omega),
      convexTurn_of_steps (perm_step_ne (waleckiPerm m j') (by omega) (by omega) (by omega))
        (perm_step_ne (waleckiPerm m j') (by omega) (by omega) (by omega)),
      walecki_step j' (by omega), walecki_step j' (by omega)]
    split_ifs <;> first | rfl | omega
  · exact fun j₁ j₂ hne => hdisj (fun h => hne (Fin.ext (congrArg (@Fin.val m) h)))
  · intro u v huv; rcases hcov u v huv with ⟨j, hj⟩
    refine ⟨Fin.cast hdiv.symm j, ?_⟩
    have hcast : Fin.cast hdiv (Fin.cast hdiv.symm j) = j := Fin.ext rfl
    dsimp only; rwa [hcast]

theorem zigzag_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S (zigzagCode (2 * m)) :=
  convexDecomposable_imp_gpDecomposable (by omega) S hS _ (zigzag_convex_decomp m hm)

private def allLeftLvl (m x : ℕ) : ℕ := m - 1 - min x (2 * m - 1 - x)

private lemma allLeftLvl_lt {m : ℕ} (hm : 1 ≤ m) (x : ℕ) : allLeftLvl m x < m := by
  unfold allLeftLvl; omega

private def allLeftFunNat (m x : ℕ) : ℕ :=
  allLeftLvl m x + (if x % 2 = 0 then 0 else m)

private def allLeftInvNat (m y : ℕ) : ℕ :=
  let x0 := m - 1 - (y % m)
  if (x0 % 2 = 0 ∧ y < m) ∨ (¬ (x0 % 2 = 0) ∧ ¬ (y < m)) then x0 else 2 * m - 1 - x0

private def allLeftPerm (m : ℕ) (hm : 2 ≤ m) : Equiv.Perm (Fin (2 * m)) where
  toFun x := ⟨allLeftFunNat m x.1, by have hx := x.2; unfold allLeftFunNat allLeftLvl; split_ifs <;> omega⟩
  invFun y := ⟨allLeftInvNat m y.1, by
    have _ := hm; have hy := y.2; have hrm := Nat.mod_lt y.1 (show 0 < m by omega)
    unfold allLeftInvNat; dsimp only; split_ifs <;> omega⟩
  left_inv x := by
    have hx := x.2; ext; dsimp only
    unfold allLeftFunNat allLeftInvNat
    have hlvl : allLeftLvl m x.1 < m := by unfold allLeftLvl; omega
    by_cases hxpar : x.1 % 2 = 0
    · simp only [hxpar, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hlvl]
      unfold allLeftLvl at hlvl ⊢; simp only [Nat.min_def] at hlvl ⊢; split_ifs <;> omega
    · simp only [hxpar, ↓reduceIte, Nat.add_mod_right, Nat.mod_eq_of_lt hlvl]
      unfold allLeftLvl at hlvl ⊢; simp only [Nat.min_def] at hlvl ⊢; split_ifs <;> omega
  right_inv y := by
    have hy := y.2; ext; dsimp only
    unfold allLeftInvNat; dsimp only
    set r := y.1 % m
    have hr : r < m := Nat.mod_lt _ (by omega)
    have hy_mod : r = if y.1 < m then y.1 else y.1 - m := mod_eq_if (by omega)
    set x0 := m - 1 - r
    by_cases hc : (x0 % 2 = 0 ∧ y.1 < m) ∨ (¬ (x0 % 2 = 0) ∧ ¬ (y.1 < m))
    · rw [ite_true hc]; unfold allLeftFunNat allLeftLvl
      rw [show min x0 (2 * m - 1 - x0) = x0 by omega]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_true h1]; rw [ite_true h2] at hy_mod; omega
      · rw [ite_false h1]; rw [ite_false h2] at hy_mod; omega
    · rw [ite_false hc]; unfold allLeftFunNat allLeftLvl
      rw [show 2 * m - 1 - (2 * m - 1 - x0) = x0 by omega,
        show min (2 * m - 1 - x0) x0 = x0 by omega]
      by_cases h1 : x0 % 2 = 0 <;> by_cases h2 : y.1 < m
      · exact False.elim (hc (Or.inl ⟨h1, h2⟩))
      · rw [ite_false (show ¬ ((2 * m - 1 - x0) % 2 = 0) by omega)]
        rw [ite_false h2] at hy_mod; omega
      · rw [ite_true (show (2 * m - 1 - x0) % 2 = 0 by omega)]
        rw [ite_true h2] at hy_mod; omega
      · exact False.elim (hc (Or.inr ⟨h1, h2⟩))

private lemma allLeft_walecki_step (m : ℕ) (hm : 2 ≤ m) (j : Fin m) {t : ℕ} (ht : t + 1 < 2 * m) :
    let π := allLeftPerm m hm * waleckiPerm m j
    let u0 := waleckiFunNat m j.1 t
    let u1 := waleckiFunNat m j.1 (t + 1)
    cycSub (2 * m) (π ⟨t + 1, ht⟩).1 (π ⟨t, by omega⟩).1 =
      (if t % 2 = 0 then m + allLeftLvl m u1 - allLeftLvl m u0
       else allLeftLvl m u1 - allLeftLvl m u0) ∧
    (¬ (t % 2 = 0) → allLeftLvl m u0 < allLeftLvl m u1) := by
  have hj := j.2; dsimp only
  set u0 := waleckiFunNat m j.1 t with hu0_def
  set u1 := waleckiFunNat m j.1 (t + 1) with hu1_def
  set l0 := allLeftLvl m u0
  set l1 := allLeftLvl m u1
  have hl0 : l0 < m := allLeftLvl_lt (by omega) u0
  have hl1 : l1 < m := allLeftLvl_lt (by omega) u1
  have hodd : ¬ (t % 2 = 0) → u0 % 2 = u1 % 2 ∧ l0 < l1 := fun hpar => by
    dsimp only [l0, l1, allLeftLvl]
    rw [hu0_def, hu1_def]; unfold waleckiFunNat
    rw [ite_false hpar, ite_true (show (t + 1) % 2 = 0 by omega),
      Nat.mod_eq_of_lt (show j.1 + (t + 1) / 2 < 2 * m by omega),
      mod_eq_if (show j.1 + 2 * m - (t + 1) / 2 < 2 * (2 * m) by omega)]
    simp only [Nat.min_def]; split_ifs <;> omega
  refine ⟨?_, fun hpar => (hodd hpar).2⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, allLeftPerm, Equiv.coe_fn_mk,
    waleckiPerm_val]
  unfold allLeftFunNat
  change cycSub (2 * m) (l1 + if u1 % 2 = 0 then 0 else m) (l0 + if u0 % 2 = 0 then 0 else m) = _
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar]
    have hdiff : u0 % 2 ≠ u1 % 2 := by
      rw [hu0_def, hu1_def]; unfold waleckiFunNat
      rw [ite_true hpar, ite_false (show ¬ ((t + 1) % 2 = 0) by omega),
        mod_eq_if (show j.1 + 2 * m - t / 2 < 2 * (2 * m) by omega),
        mod_eq_if (show j.1 + (t + 1 + 1) / 2 < 2 * (2 * m) by omega)]
      split_ifs <;> omega
    by_cases hu0_ev : u0 % 2 = 0
    · rw [ite_true hu0_ev, ite_false (show ¬ (u1 % 2 = 0) by omega),
        cycSub_eq_if (by omega) (by omega)]; split_ifs <;> omega
    · rw [ite_false hu0_ev, ite_true (show u1 % 2 = 0 by omega),
        cycSub_eq_if (by omega) (by omega)]; split_ifs <;> omega
  · rw [ite_false hpar]
    rcases hodd hpar with ⟨hpar_eq, hlt_l⟩
    rw [hpar_eq]
    by_cases hu1_ev : u1 % 2 = 0
    · rw [ite_true hu1_ev, add_zero, add_zero, cycSub_eq_if (by omega) (by omega),
        ite_true (show l0 ≤ l1 by omega)]
    · rw [ite_false hu1_ev, cycSub_eq_if (by omega) (by omega),
        ite_true (show l0 + m ≤ l1 + m by omega)]; omega

attribute [irreducible] allLeftPerm

theorem allLeft_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m) (allLeftCode (2 * m)) := by
  rcases walecki_edges_partition m hm with ⟨hdisj, hcov⟩
  rcases relabel_edge_partition (allLeftPerm m hm) (waleckiPerm m) hdisj hcov with ⟨hdisj', hcov'⟩
  have hdiv : 2 * m / 2 = m := by omega
  refine ⟨by omega, ⟨m, by ring⟩, fun j => allLeftPerm m hm * waleckiPerm m (Fin.cast hdiv j), ?_, ?_, ?_⟩
  · intro j; funext i; have hi := i.2; unfold allLeftCode
    set j' := Fin.cast hdiv j; set π := allLeftPerm m hm * waleckiPerm m j'
    rcases allLeft_walecki_step m hm j' (t := i.1) (by omega) with ⟨hs1, hlt1⟩
    rcases allLeft_walecki_step m hm j' (t := i.1 + 1) (by omega) with ⟨hs2, hlt2⟩
    rw [convexTurningCode_apply π i (by omega) (by omega) (by omega),
      convexTurn_of_steps (perm_step_ne π (by omega) (by omega) (by omega))
        (perm_step_ne π (by omega) (by omega) (by omega)),
      hs1, hs2]
    have hl0 := allLeftLvl_lt (m := m) (by omega) (waleckiFunNat m j'.1 i.1)
    have hl1 := allLeftLvl_lt (m := m) (by omega) (waleckiFunNat m j'.1 (i.1 + 1))
    have hl2 := allLeftLvl_lt (m := m) (by omega) (waleckiFunNat m j'.1 (i.1 + 1 + 1))
    have hsum_lt :
        (if i.1 % 2 = 0 then
          m + allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1)) - allLeftLvl m (waleckiFunNat m j'.1 i.1)
        else allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1)) - allLeftLvl m (waleckiFunNat m j'.1 i.1)) +
        (if (i.1 + 1) % 2 = 0 then
          m + allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1 + 1)) - allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1))
        else allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1 + 1)) - allLeftLvl m (waleckiFunNat m j'.1 (i.1 + 1))) <
        2 * m := by
      by_cases hpar : i.1 % 2 = 0
      · have hp2 : ¬ ((i.1 + 1) % 2 = 0) := by omega
        have hlt := hlt2 hp2
        rw [ite_true hpar, ite_false hp2]; omega
      · have hp2 : (i.1 + 1) % 2 = 0 := by omega
        have hlt := hlt1 hpar
        rw [ite_false hpar, ite_true hp2]; omega
    exact ite_true hsum_lt Turn.L Turn.R
  · exact fun j₁ j₂ hne => hdisj' (fun h => hne (Fin.ext (congrArg (@Fin.val m) h)))
  · intro u v huv; rcases hcov' u v huv with ⟨j, hj⟩
    refine ⟨Fin.cast hdiv.symm j, ?_⟩
    have hcast : Fin.cast hdiv (Fin.cast hdiv.symm j) = j := Fin.ext rfl
    dsimp only; rwa [hcast]

theorem allLeft_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S (allLeftCode (2 * m)) :=
  convexDecomposable_imp_gpDecomposable (by omega) S hS _ (allLeft_convex_decomp m hm)

/-! ### Section 4: Antipodal Half-Turn Terrace Framework & Balanced Two-Run Family -/

private def shiftPerm (n s : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.1 + s) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  invFun x := ⟨cycSub n x.1 (s % n), cycSub_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt x.2))⟩
  left_inv x := by
    have hx := x.2; have hs : s % n < n := Nat.mod_lt _ (by omega); ext; dsimp
    rw [show (x.1 + s) % n = (s % n + x.1) % n by rw [add_comm, Nat.mod_add_mod]]
    exact ((add_mod_eq_iff_cycSub hs hx (Nat.mod_lt _ (by omega))).mp rfl).symm
  right_inv x := by
    have hx := x.2; have hs : s % n < n := Nat.mod_lt _ (by omega); ext; dsimp
    rw [← Nat.add_mod_mod, add_comm, add_cycSub_mod hs hx]

private lemma convexTurningCode_shift {n : ℕ} (s : ℕ) (π : Equiv.Perm (Fin n)) :
    convexTurningCode (shiftPerm n s * π) = convexTurningCode π := by
  funext i; unfold convexTurningCode convexTurn
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm, Equiv.coe_fn_mk]
  change (if cycSub n _ _ < cycSub n _ _ then Turn.L else Turn.R) =
    (if cycSub n _ _ < cycSub n _ _ then Turn.L else Turn.R)
  rw [cycSub_shift (π _).2 (π _).2, cycSub_shift (π _).2 (π _).2]

private lemma add_m_mod_m {m x : ℕ} (hm0 : 0 < m) (hx : x < 2 * m) :
    ((x + m) % (2 * m)) % m = x % m := by
  let _ := hm0
  rw [mod_eq_if (show x + m < 2 * (2 * m) by omega), mod_eq_if hx]
  by_cases hlt : x < m
  · rw [ite_true (show x + m < 2 * m by omega), ite_true hlt, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rw [ite_false (show ¬ (x + m < 2 * m) by omega), ite_false hlt,
      show x + m - 2 * m = x - m by omega, Nat.mod_eq_of_lt (by omega)]

private def terraceFunNat (m : ℕ) (qHalf : Fin m → Fin (2 * m)) (t : Fin (2 * m)) : ℕ :=
  if h : t.1 < m then (qHalf ⟨t.1, h⟩).1
  else ((qHalf ⟨2 * m - 1 - t.1, by omega⟩).1 + m) % (2 * m)

private lemma terraceFunNat_lt {m : ℕ} (hm : 2 ≤ m) (qHalf : Fin m → Fin (2 * m)) (t : Fin (2 * m)) :
    terraceFunNat m qHalf t < 2 * m := by
  unfold terraceFunNat
  by_cases h : t.1 < m
  · rw [dite_true h]; exact (qHalf _).2
  · rw [dite_false h]; exact Nat.mod_lt _ (by omega)

private def terraceInvNat (m : ℕ) (hm0 : 0 < m) (qHalf : Fin m → Fin (2 * m))
    (rInv : Fin m → Fin m) (v : ℕ) : ℕ :=
  let idx := rInv ⟨v % m, Nat.mod_lt _ hm0⟩
  if (qHalf idx).1 = v then idx.1 else 2 * m - 1 - idx.1

private lemma terraceInvNat_lt {m : ℕ} (hm0 : 0 < m) (qHalf : Fin m → Fin (2 * m))
    (rInv : Fin m → Fin m) (v : ℕ) :
    terraceInvNat m hm0 qHalf rInv v < 2 * m := by
  unfold terraceInvNat; dsimp only
  have hlt := (rInv ⟨v % m, Nat.mod_lt _ hm0⟩).2
  split_ifs <;> omega

private def terracePerm (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1) :
    Equiv.Perm (Fin (2 * m)) where
  toFun t := ⟨terraceFunNat m qHalf t, terraceFunNat_lt hm qHalf t⟩
  invFun v := ⟨terraceInvNat m (by omega) qHalf rInv v.1, terraceInvNat_lt (by omega) qHalf rInv v.1⟩
  left_inv t := by
    have ht_lt := t.2; ext; dsimp only
    by_cases ht : t.1 < m
    · have htf : terraceFunNat m qHalf t = (qHalf ⟨t.1, ht⟩).1 := by
        unfold terraceFunNat; exact dite_true ht _ _
      rw [htf]; unfold terraceInvNat; dsimp only
      rw [hr_left ⟨t.1, ht⟩, ite_true rfl]
    · let k : Fin m := ⟨2 * m - 1 - t.1, by omega⟩
      have htf : terraceFunNat m qHalf t = ((qHalf k).1 + m) % (2 * m) := by
        unfold terraceFunNat; rw [dite_false ht]
      rw [htf]; unfold terraceInvNat; dsimp only
      have hqk := (qHalf k).2
      have hcast : (⟨(((qHalf k).1 + m) % (2 * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(qHalf k).1 % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (add_m_mod_m (by omega) hqk)
      rw [hcast, hr_left k]
      have hne : ¬ ((qHalf k).1 = ((qHalf k).1 + m) % (2 * m)) := by
        rw [mod_eq_if (by omega)]; split_ifs <;> omega
      rw [ite_false hne]; dsimp [k]; omega
  right_inv v := by
    have hv_lt := v.2
    let idx := rInv ⟨v.1 % m, Nat.mod_lt _ (by omega)⟩
    have hidx_lt := idx.2; have hqidx := (qHalf idx).2
    have hrmod : (qHalf idx).1 % m = v.1 % m := hr_right ⟨v.1 % m, Nat.mod_lt _ (by omega)⟩
    by_cases heq : (qHalf idx).1 = v.1
    · have hu : (⟨terraceInvNat m (by omega) qHalf rInv v.1,
          terraceInvNat_lt (by omega) qHalf rInv v.1⟩ : Fin (2 * m)) = ⟨idx.1, by omega⟩ := by
        ext; dsimp only; unfold terraceInvNat; dsimp only; exact ite_true heq _ _
      ext; dsimp only; rw [hu]; unfold terraceFunNat; rw [dite_true hidx_lt]; exact heq
    · have hu : (⟨terraceInvNat m (by omega) qHalf rInv v.1,
          terraceInvNat_lt (by omega) qHalf rInv v.1⟩ : Fin (2 * m)) = ⟨2 * m - 1 - idx.1, by omega⟩ := by
        ext; dsimp only; unfold terraceInvNat; dsimp only; exact ite_false heq _ _
      ext; dsimp only; rw [hu]; unfold terraceFunNat
      rw [dite_false (show ¬ (2 * m - 1 - idx.1 < m) by omega)]; dsimp only
      have hk : (⟨2 * m - 1 - (2 * m - 1 - idx.1), by omega⟩ : Fin m) = idx := by ext; dsimp; omega
      rw [hk, mod_eq_if (show (qHalf idx).1 + m < 2 * (2 * m) by omega)]
      rw [mod_eq_if hqidx, mod_eq_if hv_lt] at hrmod
      split_ifs at hrmod ⊢ <;> omega

@[simp] private lemma terracePerm_val (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (t : Fin (2 * m)) :
    (terracePerm m hm qHalf rInv hr_left hr_right t).1 = terraceFunNat m qHalf t :=
  rfl

attribute [irreducible] terracePerm

private lemma terrace_half_step_pos (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (k : Fin (m - 1)) :
    let d := cycSub (2 * m) (qHalf ⟨k.1 + 1, by omega⟩).1 (qHalf ⟨k.1, by omega⟩).1
    0 < d ∧ d ≠ m := by
  let Q0 := terracePerm m hm qHalf rInv hr_left hr_right
  set qa := (qHalf ⟨k.1, by omega⟩).1; set qb := (qHalf ⟨k.1 + 1, by omega⟩).1
  have hqa := (qHalf ⟨k.1, by omega⟩).2; have hqb := (qHalf ⟨k.1 + 1, by omega⟩).2
  have hne : qa ≠ qb := fun heq => by
    have h1 : Q0 ⟨k.1, by omega⟩ = Q0 ⟨k.1 + 1, by omega⟩ := by
      ext; dsimp only [Q0]; rw [terracePerm_val, terracePerm_val]
      unfold terraceFunNat
      rw [dite_true (show k.1 < m by omega), dite_true (show k.1 + 1 < m by omega)]; exact heq
    exact perm_step_ne Q0 (by omega) (by omega) (by omega) h1
  refine ⟨cycSub_pos hqb hqa hne, fun hdm => ?_⟩
  have hqb_eq : qb = (qa + m) % (2 * m) := by
    have h := add_cycSub_mod hqa hqb; rw [hdm] at h; exact h.symm
  have h1 := hr_left ⟨k.1 + 1, by omega⟩
  have hcast : (⟨qb % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨qa % m, Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext (hqb_eq ▸ add_m_mod_m (by omega) hqa)
  rw [hcast, hr_left ⟨k.1, by omega⟩] at h1
  have hv := congrArg Fin.val h1; dsimp only at hv; omega

private lemma terracePerm_step (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (i : Fin (2 * m - 1)) :
    let Q0 := terracePerm m hm qHalf rInv hr_left hr_right
    cycSub (2 * m) (Q0 ⟨i.1 + 1, by omega⟩).1 (Q0 ⟨i.1, by omega⟩).1 =
      if h1 : i.1 < m - 1 then cycSub (2 * m) (qHalf ⟨i.1 + 1, by omega⟩).1 (qHalf ⟨i.1, by omega⟩).1
      else if h2 : i.1 = m - 1 then m
      else 2 * m - cycSub (2 * m) (qHalf ⟨2 * m - 1 - i.1, by omega⟩).1
        (qHalf ⟨2 * m - 2 - i.1, by omega⟩).1 := by
  have hi_lt := i.2; dsimp only
  simp only [terracePerm_val, terraceFunNat]
  by_cases h1 : i.1 < m - 1
  · rw [dite_true h1, dite_true (by omega), dite_true (by omega)]
  · rw [dite_false h1]
    by_cases h2 : i.1 = m - 1
    · rw [dite_true h2, dite_false (show ¬ (i.1 + 1 < m) by omega), dite_true (show i.1 < m by omega)]
      have hk : (⟨2 * m - 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨i.1, by omega⟩ := by ext; dsimp; omega
      rw [hk]; exact ((add_mod_eq_iff_cycSub (qHalf _).2 (by omega) (Nat.mod_lt _ (by omega))).mp rfl).symm
    · rw [dite_false h2, dite_false (by omega), dite_false (by omega)]
      have h_idx : (⟨2 * m - 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨2 * m - 2 - i.1, by omega⟩ := by
        ext; dsimp; omega
      rw [h_idx]
      set qa := (qHalf ⟨2 * m - 2 - i.1, by omega⟩).1
      set qb := (qHalf ⟨2 * m - 1 - i.1, by omega⟩).1
      have hqa := (qHalf ⟨2 * m - 2 - i.1, by omega⟩).2
      have hqb := (qHalf ⟨2 * m - 1 - i.1, by omega⟩).2
      have hne : qa ≠ qb := fun heq => by
        have hk := (terrace_half_step_pos m hm qHalf rInv hr_left hr_right ⟨2 * m - 2 - i.1, by omega⟩).1
        have hs : (⟨2 * m - 2 - i.1 + 1, by omega⟩ : Fin m) = ⟨2 * m - 1 - i.1, by omega⟩ := by
          ext; dsimp; omega
        dsimp only at hk; rw [hs] at hk; change 0 < cycSub (2 * m) qb qa at hk
        rw [heq, cycSub_eq_if hqb hqb, ite_true (le_refl _)] at hk; omega
      rw [cycSub_shift hqa hqb, cycSub_swap hqb hqa hne]

private lemma terracePerm_code (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (hstep_sum : ∀ k : ℕ, (hk : k + 2 < m) →
      cycSub (2 * m) (qHalf ⟨k + 1, by omega⟩).1 (qHalf ⟨k, by omega⟩).1 +
      cycSub (2 * m) (qHalf ⟨k + 2, by omega⟩).1 (qHalf ⟨k + 1, by omega⟩).1 < 2 * m)
    (hlast : cycSub (2 * m) (qHalf ⟨m - 1, by omega⟩).1 (qHalf ⟨m - 2, by omega⟩).1 < m) :
    convexTurningCode (terracePerm m hm qHalf rInv hr_left hr_right) =
      twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm) := by
  let Q0 := terracePerm m hm qHalf rInv hr_left hr_right
  funext i; have hi_lt := i.2; unfold twoRunCode Function.comp
  simp only [Fin.val_cast]
  rw [convexTurningCode_apply Q0 i (by omega) (by omega) (by omega),
    convexTurn_of_steps (perm_step_ne Q0 (by omega) (by omega) (by omega))
      (perm_step_ne Q0 (by omega) (by omega) (by omega)),
    terracePerm_step m hm qHalf rInv hr_left hr_right ⟨i.1, by omega⟩,
    terracePerm_step m hm qHalf rInv hr_left hr_right ⟨i.1 + 1, by omega⟩]; dsimp only
  by_cases hi1 : i.1 < m - 2
  · rw [dite_true (show i.1 < m - 1 by omega), dite_true (show i.1 + 1 < m - 1 by omega),
      ite_true (show i.1 < m - 1 by omega), ite_true (hstep_sum i.1 (by omega))]
  · by_cases hi2 : i.1 = m - 2
    · rw [dite_true (show i.1 < m - 1 by omega), dite_false (show ¬ (i.1 + 1 < m - 1) by omega),
        dite_true (show i.1 + 1 = m - 1 by omega), ite_true (show i.1 < m - 1 by omega)]
      have hidx1 : (⟨i.1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
      have hidx0 : (⟨i.1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
      rw [hidx1, hidx0]; exact ite_true (by omega) Turn.L Turn.R
    · by_cases hi3 : i.1 = m - 1
      · rw [dite_false (show ¬ (i.1 < m - 1) by omega), dite_true hi3,
          dite_false (show ¬ (i.1 + 1 < m - 1) by omega), dite_false (show ¬ (i.1 + 1 = m - 1) by omega),
          ite_false (show ¬ (i.1 < m - 1) by omega)]
        have hk1 : (⟨2 * m - 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
        have hk2 : (⟨2 * m - 2 - (i.1 + 1), by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
        rw [hk1, hk2]; exact ite_false (by omega) Turn.L Turn.R
      · rw [dite_false (show ¬ (i.1 < m - 1) by omega), dite_false hi3,
          dite_false (show ¬ (i.1 + 1 < m - 1) by omega), dite_false (show ¬ (i.1 + 1 = m - 1) by omega),
          ite_false (show ¬ (i.1 < m - 1) by omega)]
        let r := 2 * m - 3 - i.1
        have h1 : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨r + 2, by omega⟩ := by ext; dsimp [r]; omega
        have h2 : (⟨2 * m - 2 - i.1, by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := by ext; dsimp [r]; omega
        have h3 : (⟨2 * m - 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := by ext; dsimp [r]; omega
        have h4 : (⟨2 * m - 2 - (i.1 + 1), by omega⟩ : Fin m) = ⟨r, by omega⟩ := by ext; dsimp [r]; omega
        rw [h1, h2, h3, h4]
        have hsum := hstep_sum r (by omega)
        have hd1 := cycSub_lt (qHalf ⟨r + 1, by omega⟩).2 (b := (qHalf ⟨r + 2, by omega⟩).1)
        have hd0 := cycSub_lt (qHalf ⟨r, by omega⟩).2 (b := (qHalf ⟨r + 1, by omega⟩).1)
        exact ite_false (by omega) Turn.L Turn.R

private def halfChordLen {m : ℕ} (qHalf : Fin m → Fin (2 * m)) (k : Fin (m - 1)) : ℕ :=
  let d := cycSub (2 * m) (qHalf ⟨k.1 + 1, by omega⟩).1 (qHalf ⟨k.1, by omega⟩).1
  min d (2 * m - d)

private def terraceFamily (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) : Equiv.Perm (Fin (2 * m)) :=
  shiftPerm (2 * m) j.1 * terracePerm m hm qHalf rInv hr_left hr_right

private lemma terraceFamily_val (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (t : ℕ) (ht : t < 2 * m) :
    (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨t, ht⟩).1 =
      if h : t < m then ((qHalf ⟨t, h⟩).1 + j.1) % (2 * m)
      else ((qHalf ⟨2 * m - 1 - t, by omega⟩).1 + (j.1 + m)) % (2 * m) := by
  simp only [terraceFamily, Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm,
    Equiv.coe_fn_mk, terracePerm_val, terraceFunNat]
  by_cases h : t < m
  · rw [dite_true h, dite_true h]
  · rw [dite_false h, dite_false h, Nat.mod_add_mod]
    have hadd : (qHalf ⟨2 * m - 1 - t, by omega⟩).1 + m + j.1 =
        (qHalf ⟨2 * m - 1 - t, by omega⟩).1 + (j.1 + m) := by omega
    rw [hadd]

private lemma terraceFamily_step (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (i : Fin (2 * m - 1)) :
    let Pj := terraceFamily m hm qHalf rInv hr_left hr_right j
    cycSub (2 * m) (Pj ⟨i.1 + 1, by omega⟩).1 (Pj ⟨i.1, by omega⟩).1 =
      if h1 : i.1 < m - 1 then cycSub (2 * m) (qHalf ⟨i.1 + 1, by omega⟩).1 (qHalf ⟨i.1, by omega⟩).1
      else if h2 : i.1 = m - 1 then m
      else 2 * m - cycSub (2 * m) (qHalf ⟨2 * m - 1 - i.1, by omega⟩).1
        (qHalf ⟨2 * m - 2 - i.1, by omega⟩).1 := by
  dsimp only [terraceFamily]
  exact (cycSub_shift ((terracePerm m hm qHalf rInv hr_left hr_right) _).2
    ((terracePerm m hm qHalf rInv hr_left hr_right) _).2).trans
    (terracePerm_step m hm qHalf rInv hr_left hr_right i)

private lemma terraceFamily_code (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (hstep_sum : ∀ k : ℕ, (hk : k + 2 < m) →
      cycSub (2 * m) (qHalf ⟨k + 1, by omega⟩).1 (qHalf ⟨k, by omega⟩).1 +
      cycSub (2 * m) (qHalf ⟨k + 2, by omega⟩).1 (qHalf ⟨k + 1, by omega⟩).1 < 2 * m)
    (hlast : cycSub (2 * m) (qHalf ⟨m - 1, by omega⟩).1 (qHalf ⟨m - 2, by omega⟩).1 < m)
    (j : Fin (2 * m / 2)) :
    convexTurningCode (terraceFamily m hm qHalf rInv hr_left hr_right j) =
      twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm) :=
  (convexTurningCode_shift _ _).trans
    (terracePerm_code m hm qHalf rInv hr_left hr_right hstep_sum hlast)

attribute [irreducible] terraceFamily

private lemma terraceFamily_val_lt (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (t : ℕ) (ht : t < 2 * m) (h : t < m) :
    (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨t, ht⟩).1 =
      ((qHalf ⟨t, h⟩).1 + j.1) % (2 * m) := by
  rw [terraceFamily_val m hm qHalf rInv hr_left hr_right j t ht, dite_true h]

private lemma terraceFamily_val_ge (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (t : ℕ) (ht : t < 2 * m) (h : ¬ (t < m)) :
    (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨t, ht⟩).1 =
      ((qHalf ⟨2 * m - 1 - t, by omega⟩).1 + (j.1 + m)) % (2 * m) := by
  rw [terraceFamily_val m hm qHalf rInv hr_left hr_right j t ht, dite_false h]

private lemma terraceFamily_step_lt (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (i : Fin (2 * m - 1)) (h1 : i.1 < m - 1) :
    cycSub (2 * m)
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1 + 1, by omega⟩).1
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1, by omega⟩).1 =
    cycSub (2 * m) (qHalf ⟨i.1 + 1, by omega⟩).1 (qHalf ⟨i.1, by omega⟩).1 := by
  have hs := terraceFamily_step m hm qHalf rInv hr_left hr_right j i
  dsimp only at hs; rw [dite_true h1] at hs; exact hs

private lemma terraceFamily_step_eq (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (i : Fin (2 * m - 1)) (h2 : i.1 = m - 1) :
    cycSub (2 * m)
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1 + 1, by omega⟩).1
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1, by omega⟩).1 = m := by
  have hs := terraceFamily_step m hm qHalf rInv hr_left hr_right j i
  dsimp only at hs; rw [dite_false (by omega), dite_true h2] at hs; exact hs

private lemma terraceFamily_step_gt (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (j : Fin (2 * m / 2)) (i : Fin (2 * m - 1)) (h1 : ¬ (i.1 < m - 1)) (h2 : i.1 ≠ m - 1) :
    cycSub (2 * m)
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1 + 1, by omega⟩).1
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1, by omega⟩).1 =
    2 * m - cycSub (2 * m) (qHalf ⟨2 * m - 1 - i.1, by omega⟩).1
      (qHalf ⟨2 * m - 2 - i.1, by omega⟩).1 := by
  have hs := terraceFamily_step m hm qHalf rInv hr_left hr_right j i
  dsimp only at hs; rw [dite_false h1, dite_false h2] at hs; exact hs

private lemma terraceFamily_diam_edge (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    {u v : Fin (2 * m)} (huv : u ≠ v) (hduv_m : cycSub (2 * m) v.1 u.1 = m) :
    ∃ j : Fin (2 * m / 2),
      s(u, v) ∈ pathEdges (terraceFamily m hm qHalf rInv hr_left hr_right j) ∧
      ∀ j', s(u, v) ∈ pathEdges (terraceFamily m hm qHalf rInv hr_left hr_right j') → j' = j := by
  have hm0 : 0 < m := by omega
  have hu := u.2; have hv := v.2; have huv_val := Fin.val_ne_of_ne huv
  set qm := (qHalf ⟨m - 1, by omega⟩).1; have hqm := (qHalf ⟨m - 1, by omega⟩).2
  set s := cycSub (2 * m) u.1 qm; have hs_lt : s < 2 * m := cycSub_lt hqm
  let j0 : Fin (2 * m / 2) := ⟨s % m, by have := Nat.mod_lt s hm0; omega⟩
  have hqm_s : (qm + s) % (2 * m) = u.1 := add_cycSub_mod hqm hu
  have huv_m : (u.1 + m) % (2 * m) = v.1 := by
    have h := add_cycSub_mod hu hv
    rwa [hduv_m] at h
  have hqm_sm : (qm + s + m) % (2 * m) = v.1 := by rw [← Nat.mod_add_mod, hqm_s, huv_m]
  refine ⟨j0, ?_, ?_⟩
  · simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have ha := terraceFamily_val m hm qHalf rInv hr_left hr_right j0 (m - 1) (by omega)
    rw [dite_true (show m - 1 < m by omega)] at ha
    have hb := terraceFamily_val m hm qHalf rInv hr_left hr_right j0 (m - 1 + 1) (by omega)
    rw [dite_false (show ¬ (m - 1 + 1 < m) by omega)] at hb
    have hk : (⟨2 * m - 1 - (m - 1 + 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    rw [hk] at hb
    by_cases hsh : s < m
    · have hj0 : j0.1 = s := Nat.mod_eq_of_lt hsh
      exact Or.inl ⟨Fin.ext (by dsimp only; rw [ha, hj0, hqm_s]),
        Fin.ext (by dsimp only; rw [hb, hj0, show qm + (s + m) = qm + s + m by omega, hqm_sm])⟩
    · have hj0 : j0.1 = s - m := by dsimp [j0]; rw [mod_eq_if (by omega), ite_false hsh]
      refine Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩
      · dsimp only; rw [ha, hj0, show (qm + (s - m)) % (2 * m) = (qm + (s - m) + 2 * m) % (2 * m) by
          rw [Nat.add_mod_right], show qm + (s - m) + 2 * m = qm + s + m by omega, hqm_sm]
      · dsimp only; rw [hb, hj0, show qm + (s - m + m) = qm + s by omega, hqm_s]
  · intro j' hj'; have hj'_lt := j'.2
    simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff] at hj'
    rcases hj' with ⟨i, hpair⟩; have hi_lt := i.2
    have hstep_i := terraceFamily_step m hm qHalf rInv hr_left hr_right j' i
    dsimp only at hstep_i
    have hi_mid : i.1 = m - 1 := by
      by_contra hne_mid
      have hnot_m : cycSub (2 * m)
          (terraceFamily m hm qHalf rInv hr_left hr_right j' ⟨i.1 + 1, by omega⟩).1
          (terraceFamily m hm qHalf rInv hr_left hr_right j' ⟨i.1, by omega⟩).1 ≠ m := by
        rw [hstep_i]
        by_cases h1 : i.1 < m - 1
        · rw [dite_true h1]
          exact (terrace_half_step_pos m hm qHalf rInv hr_left hr_right ⟨i.1, h1⟩).2
        · rw [dite_false h1, dite_false hne_mid]
          have hk := terrace_half_step_pos m hm qHalf rInv hr_left hr_right ⟨2 * m - 2 - i.1, by omega⟩
          dsimp only at hk
          have hs : (⟨2 * m - 2 - i.1 + 1, by omega⟩ : Fin m) = ⟨2 * m - 1 - i.1, by omega⟩ := by
            ext; dsimp; omega
          rw [hs] at hk
          have hlt := cycSub_lt (qHalf ⟨2 * m - 2 - i.1, by omega⟩).2
            (b := (qHalf ⟨2 * m - 1 - i.1, by omega⟩).1)
          omega
      apply hnot_m; rcases hpair with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
      · rw [hu', hv']; exact hduv_m
      · rw [hu', hv', cycSub_swap hv hu huv_val]; omega
    have ha := terraceFamily_val m hm qHalf rInv hr_left hr_right j' i.1 (by omega)
    rw [dite_true (show i.1 < m by omega)] at ha
    have hi_eq : (⟨i.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hi_mid; rw [hi_eq] at ha
    ext; dsimp [j0]
    rcases hpair with ⟨hu', _⟩ | ⟨hv', _⟩
    · have hjeq : j'.1 = s := (add_mod_eq_iff_cycSub hqm (by omega) hu).mp
        (ha.symm.trans (congrArg Fin.val hu'))
      rw [hjeq, Nat.mod_eq_of_lt (by omega)]
    · have hv_eq := ha.symm.trans (congrArg Fin.val hv')
      have hu_eq : (qm + (j'.1 + m)) % (2 * m) = u.1 := by
        rw [← add_assoc, ← Nat.mod_add_mod, hv_eq]
        have hvu : cycSub (2 * m) u.1 v.1 = m := by rw [cycSub_swap hv hu huv_val]; omega
        have h := add_cycSub_mod hv hu; rwa [hvu] at h
      have hjeq : j'.1 + m = s := (add_mod_eq_iff_cycSub hqm (by omega) hu).mp hu_eq
      rw [← hjeq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def terraceChordOwner (m : ℕ) (hm : 2 ≤ m) (qHalf : Fin m → Fin (2 * m))
    (k0 : Fin (m - 1)) (u v : Fin (2 * m)) : Fin (2 * m / 2) :=
  let dk := cycSub (2 * m) (qHalf ⟨k0.1 + 1, by omega⟩).1 (qHalf ⟨k0.1, by omega⟩).1
  let w0 := if cycSub (2 * m) v.1 u.1 = dk then u.1 else v.1
  let s := cycSub (2 * m) w0 (qHalf ⟨k0.1, by omega⟩).1
  ⟨s % m, by have := Nat.mod_lt s (show 0 < m by omega); omega⟩

private lemma terraceChordOwner_val (m : ℕ) (hm : 2 ≤ m) (qHalf : Fin m → Fin (2 * m))
    (k0 : Fin (m - 1)) (u v : Fin (2 * m)) :
    (terraceChordOwner m hm qHalf k0 u v).1 =
      let dk := cycSub (2 * m) (qHalf ⟨k0.1 + 1, by omega⟩).1 (qHalf ⟨k0.1, by omega⟩).1
      let w0 := if cycSub (2 * m) v.1 u.1 = dk then u.1 else v.1
      cycSub (2 * m) w0 (qHalf ⟨k0.1, by omega⟩).1 % m := rfl

attribute [irreducible] terraceChordOwner

private lemma terraceFamily_chord_mem (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (k0 : Fin (m - 1)) {u v : Fin (2 * m)} (huv : u ≠ v)
    (hdk_len : halfChordLen qHalf k0 =
      min (cycSub (2 * m) v.1 u.1) (2 * m - cycSub (2 * m) v.1 u.1)) :
    s(u, v) ∈ pathEdges (terraceFamily m hm qHalf rInv hr_left hr_right
      (terraceChordOwner m hm qHalf k0 u v)) := by
  have hu := u.2; have hv := v.2; have huv_val := Fin.val_ne_of_ne huv; have hk0 := k0.2
  set duv := cycSub (2 * m) v.1 u.1
  have hduv_lt : duv < 2 * m := cycSub_lt hu
  have hduv_pos : 0 < duv := cycSub_pos hv hu huv_val
  set qa := (qHalf ⟨k0.1, by omega⟩).1; set qb := (qHalf ⟨k0.1 + 1, by omega⟩).1
  have hqa := (qHalf ⟨k0.1, by omega⟩).2; have hqb := (qHalf ⟨k0.1 + 1, by omega⟩).2
  set dk := cycSub (2 * m) qb qa; have hdk_lt : dk < 2 * m := cycSub_lt hqa
  have hlen : min dk (2 * m - dk) = min duv (2 * m - duv) := hdk_len
  let w0 : ℕ := if duv = dk then u.1 else v.1
  let w1 : ℕ := if duv = dk then v.1 else u.1
  have hw0_lt : w0 < 2 * m := by dsimp [w0]; split_ifs <;> omega
  have hw1_lt : w1 < 2 * m := by dsimp [w1]; split_ifs <;> omega
  have hw_step : cycSub (2 * m) w1 w0 = dk := by
    dsimp [w0, w1]; by_cases hdir : duv = dk
    · rw [ite_true hdir, ite_true hdir]; exact hdir
    · rw [ite_false hdir, ite_false hdir, cycSub_swap hv hu huv_val]; omega
  set s := cycSub (2 * m) w0 qa; have hs_lt : s < 2 * m := cycSub_lt hqa
  have hqa_s : (qa + s) % (2 * m) = w0 := add_cycSub_mod hqa hw0_lt
  have hqb_eq : qb = (qa + dk) % (2 * m) := (add_cycSub_mod hqa hqb).symm
  have hqb_s : (qb + s) % (2 * m) = w1 := by
    calc (qb + s) % (2 * m) = ((qa + dk) % (2 * m) + s) % (2 * m) := by rw [hqb_eq]
      _ = ((qa + s) % (2 * m) + dk) % (2 * m) := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod, show qa + dk + s = qa + s + dk by omega]
      _ = w1 := by rw [hqa_s, ← hw_step, add_cycSub_mod hw0_lt hw1_lt]
  let j0 := terraceChordOwner m hm qHalf k0 u v
  have hj0_val : j0.1 = s % m := terraceChordOwner_val m hm qHalf k0 u v
  simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
  by_cases hsh : s < m
  · refine ⟨⟨k0.1, by omega⟩, ?_⟩
    have hj0 : j0.1 = s := hj0_val.trans (Nat.mod_eq_of_lt hsh)
    have ha := (terraceFamily_val m hm qHalf rInv hr_left hr_right j0 k0.1 (by omega)).trans
      (by rw [dite_true (show k0.1 < m by omega), hj0, hqa_s])
    have hb := (terraceFamily_val m hm qHalf rInv hr_left hr_right j0 (k0.1 + 1) (by omega)).trans
      (by rw [dite_true (show k0.1 + 1 < m by omega), hj0, hqb_s])
    by_cases hdir : duv = dk
    · left; exact ⟨Fin.ext (ha.trans (ite_true hdir u.1 v.1)),
        Fin.ext (hb.trans (ite_true hdir v.1 u.1))⟩
    · right; exact ⟨Fin.ext (ha.trans (ite_false hdir u.1 v.1)),
        Fin.ext (hb.trans (ite_false hdir v.1 u.1))⟩
  · refine ⟨⟨2 * m - 2 - k0.1, by omega⟩, ?_⟩
    have hj0 : j0.1 + m = s := by rw [hj0_val, mod_eq_if (by omega), ite_false hsh]; omega
    have ha := terraceFamily_val m hm qHalf rInv hr_left hr_right j0 (2 * m - 2 - k0.1) (by omega)
    rw [dite_false (show ¬ (2 * m - 2 - k0.1 < m) by omega), hj0] at ha
    have hk1 : (⟨2 * m - 1 - (2 * m - 2 - k0.1), by omega⟩ : Fin m) = ⟨k0.1 + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hk1, hqb_s] at ha
    have hb := terraceFamily_val m hm qHalf rInv hr_left hr_right j0 (2 * m - 2 - k0.1 + 1) (by omega)
    rw [dite_false (show ¬ (2 * m - 2 - k0.1 + 1 < m) by omega), hj0] at hb
    have hk2 : (⟨2 * m - 1 - (2 * m - 2 - k0.1 + 1), by omega⟩ : Fin m) = ⟨k0.1, by omega⟩ := by
      ext; dsimp; omega
    rw [hk2, hqa_s] at hb
    by_cases hdir : duv = dk
    · right; exact ⟨Fin.ext (ha.trans (ite_true hdir v.1 u.1)),
        Fin.ext (hb.trans (ite_true hdir u.1 v.1))⟩
    · left; exact ⟨Fin.ext (ha.trans (ite_false hdir v.1 u.1)),
        Fin.ext (hb.trans (ite_false hdir u.1 v.1))⟩

private lemma terraceFamily_non_diam_edge (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    {u v : Fin (2 * m)} (huv : u ≠ v) (hnot_m : cycSub (2 * m) v.1 u.1 ≠ m)
    (j : Fin (2 * m / 2))
    (hj : s(u, v) ∈ pathEdges (terraceFamily m hm qHalf rInv hr_left hr_right j)) :
    ∃ (k : Fin (m - 1)) (δ : ℕ), δ < 2 * m ∧ δ % m = j.1 ∧
      ((u.1 = ((qHalf ⟨k.1, by omega⟩).1 + δ) % (2 * m) ∧
        v.1 = ((qHalf ⟨k.1 + 1, by omega⟩).1 + δ) % (2 * m)) ∨
       (v.1 = ((qHalf ⟨k.1, by omega⟩).1 + δ) % (2 * m) ∧
        u.1 = ((qHalf ⟨k.1 + 1, by omega⟩).1 + δ) % (2 * m))) := by
  have hu := u.2; have hv := v.2; have huv_val := Fin.val_ne_of_ne huv; have hj_lt := j.2
  simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff] at hj
  rcases hj with ⟨i, hpair⟩; have hi_lt := i.2
  have hc0 : (terraceFamily m hm qHalf rInv hr_left hr_right j
      ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < 2 * m)⟩).1 =
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1, by omega⟩).1 :=
    congrArg (fun x => (terraceFamily m hm qHalf rInv hr_left hr_right j x).1) (Fin.ext rfl)
  have hc1 : (terraceFamily m hm qHalf rInv hr_left hr_right j
      ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 =
      (terraceFamily m hm qHalf rInv hr_left hr_right j ⟨i.1 + 1, by omega⟩).1 :=
    congrArg (fun x => (terraceFamily m hm qHalf rInv hr_left hr_right j x).1) (Fin.ext rfl)
  have hi_ne_mid : i.1 ≠ m - 1 := fun hmid => by
    have hs := terraceFamily_step_eq m hm qHalf rInv hr_left hr_right j i hmid
    rcases hpair with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
    · rw [← hc1, ← hc0, congrArg Fin.val hu', congrArg Fin.val hv'] at hs
      exact hnot_m hs
    · rw [← hc1, ← hc0, congrArg Fin.val hu', congrArg Fin.val hv', cycSub_swap hv hu huv_val] at hs
      omega
  by_cases hi_lt_m1 : i.1 < m - 1
  · refine ⟨⟨i.1, hi_lt_m1⟩, j.1, by omega, Nat.mod_eq_of_lt (by omega), ?_⟩
    have hv0 := hc0.trans (terraceFamily_val_lt m hm qHalf rInv hr_left hr_right j i.1 (by omega) (by omega))
    have hv1 := hc1.trans (terraceFamily_val_lt m hm qHalf rInv hr_left hr_right j (i.1 + 1) (by omega) (by omega))
    rcases hpair with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
    · exact Or.inl ⟨(congrArg Fin.val hu').symm.trans hv0, (congrArg Fin.val hv').symm.trans hv1⟩
    · exact Or.inr ⟨(congrArg Fin.val hv').symm.trans hv0, (congrArg Fin.val hu').symm.trans hv1⟩
  · refine ⟨⟨2 * m - 2 - i.1, by omega⟩, j.1 + m, by omega,
      by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], ?_⟩
    have hv0 : (terraceFamily m hm qHalf rInv hr_left hr_right j
        ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < 2 * m)⟩).1 =
        ((qHalf ⟨(⟨2 * m - 2 - i.1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩).1 + (j.1 + m)) % (2 * m) := by
      rw [hc0, terraceFamily_val_ge m hm qHalf rInv hr_left hr_right j i.1 (by omega) (by omega)]
      have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨2 * m - 2 - i.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    have hv1 : (terraceFamily m hm qHalf rInv hr_left hr_right j
        ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 =
        ((qHalf ⟨(⟨2 * m - 2 - i.1, by omega⟩ : Fin (m - 1)).1, by omega⟩).1 + (j.1 + m)) % (2 * m) := by
      rw [hc1, terraceFamily_val_ge m hm qHalf rInv hr_left hr_right j (i.1 + 1) (by omega) (by omega)]
      have hidx : (⟨2 * m - 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨2 * m - 2 - i.1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    rcases hpair with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
    · exact Or.inr ⟨(congrArg Fin.val hv').symm.trans hv1, (congrArg Fin.val hu').symm.trans hv0⟩
    · exact Or.inl ⟨(congrArg Fin.val hu').symm.trans hv1, (congrArg Fin.val hv').symm.trans hv0⟩

private lemma shifted_halfChordLen (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) {u v : Fin (2 * m)} (huv : u ≠ v)
    (k : Fin (m - 1)) (δ : ℕ)
    (h : (u.1 = ((qHalf ⟨k.1, by omega⟩).1 + δ) % (2 * m) ∧
          v.1 = ((qHalf ⟨k.1 + 1, by omega⟩).1 + δ) % (2 * m)) ∨
         (v.1 = ((qHalf ⟨k.1, by omega⟩).1 + δ) % (2 * m) ∧
          u.1 = ((qHalf ⟨k.1 + 1, by omega⟩).1 + δ) % (2 * m))) :
    halfChordLen qHalf k =
      min (cycSub (2 * m) v.1 u.1) (2 * m - cycSub (2 * m) v.1 u.1) := by
  have hu := u.2; have hv := v.2; have huv_val := Fin.val_ne_of_ne huv
  have hqa := (qHalf ⟨k.1, by omega⟩).2; have hqb := (qHalf ⟨k.1 + 1, by omega⟩).2
  unfold halfChordLen; dsimp only
  rcases h with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
  · have hd : cycSub (2 * m) v.1 u.1 =
        cycSub (2 * m) (qHalf ⟨k.1 + 1, by omega⟩).1 (qHalf ⟨k.1, by omega⟩).1 := by
      rw [hv', hu']; exact cycSub_shift (by omega) (by omega)
    rw [hd]
  · have hd : cycSub (2 * m) u.1 v.1 =
        cycSub (2 * m) (qHalf ⟨k.1 + 1, by omega⟩).1 (qHalf ⟨k.1, by omega⟩).1 := by
      rw [hu', hv']; exact cycSub_shift (by omega) (by omega)
    have hduv_lt : cycSub (2 * m) v.1 u.1 < 2 * m := cycSub_lt hu
    have hduv_pos : 0 < cycSub (2 * m) v.1 u.1 := cycSub_pos hv hu huv_val
    rw [cycSub_swap hv hu huv_val] at hd
    rw [← hd]; omega

private lemma same_orient_shift_eq {M a δ₁ δ₂ : ℕ} (hM : 0 < M) (ha : a < M)
    (hδ₁ : δ₁ < M) (hδ₂ : δ₂ < M) (h : (a + δ₁) % M = (a + δ₂) % M) : δ₁ = δ₂ := by
  have h1 := (add_mod_eq_iff_cycSub ha hδ₁ (Nat.mod_lt (a + δ₂) hM)).mp h
  have h2 := (add_mod_eq_iff_cycSub ha hδ₂ (Nat.mod_lt (a + δ₂) hM)).mp rfl
  exact h1.trans h2.symm

private lemma opp_orient_shift_false {m a b δ₁ δ₂ : ℕ} (ha : a < 2 * m) (hb : b < 2 * m)
    (hd_pos : 0 < cycSub (2 * m) b a) (hd_ne : cycSub (2 * m) b a ≠ m)
    (hA : (a + δ₁) % (2 * m) = (b + δ₂) % (2 * m))
    (hB : (b + δ₁) % (2 * m) = (a + δ₂) % (2 * m)) : False := by
  have hab : a ≠ b := fun h => by
    rw [h, cycSub_eq_if hb hb, ite_true (le_refl _), Nat.sub_self] at hd_pos
    exact Nat.lt_irrefl 0 hd_pos
  have lhs : cycSub (2 * m) ((b + δ₁) % (2 * m)) ((a + δ₁) % (2 * m)) = cycSub (2 * m) b a :=
    cycSub_shift (by omega) (by omega)
  have rhs : cycSub (2 * m) ((a + δ₂) % (2 * m)) ((b + δ₂) % (2 * m)) = cycSub (2 * m) a b :=
    cycSub_shift (by omega) (by omega)
  rw [hB, hA, rhs, cycSub_swap hb ha hab] at lhs
  have hlt : cycSub (2 * m) b a < 2 * m := cycSub_lt ha
  exact hd_ne (by omega)

private lemma terrace_shift_unique (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (cInv : Fin (m - 1) → Fin (m - 1))
    (hc_left : ∀ (k : Fin (m - 1)) (hlt : halfChordLen qHalf k - 1 < m - 1),
      cInv ⟨halfChordLen qHalf k - 1, hlt⟩ = k)
    {u v : Fin (2 * m)} (huv : u ≠ v)
    (k₁ k₂ : Fin (m - 1)) (δ₁ δ₂ : ℕ) (hδ₁ : δ₁ < 2 * m) (hδ₂ : δ₂ < 2 * m)
    (hp₁ : (u.1 = ((qHalf ⟨k₁.1, by omega⟩).1 + δ₁) % (2 * m) ∧
            v.1 = ((qHalf ⟨k₁.1 + 1, by omega⟩).1 + δ₁) % (2 * m)) ∨
           (v.1 = ((qHalf ⟨k₁.1, by omega⟩).1 + δ₁) % (2 * m) ∧
            u.1 = ((qHalf ⟨k₁.1 + 1, by omega⟩).1 + δ₁) % (2 * m)))
    (hp₂ : (u.1 = ((qHalf ⟨k₂.1, by omega⟩).1 + δ₂) % (2 * m) ∧
            v.1 = ((qHalf ⟨k₂.1 + 1, by omega⟩).1 + δ₂) % (2 * m)) ∨
           (v.1 = ((qHalf ⟨k₂.1, by omega⟩).1 + δ₂) % (2 * m) ∧
            u.1 = ((qHalf ⟨k₂.1 + 1, by omega⟩).1 + δ₂) % (2 * m))) :
    δ₁ = δ₂ := by
  have hcl_eq : halfChordLen qHalf k₁ = halfChordLen qHalf k₂ :=
    (shifted_halfChordLen m hm qHalf huv k₁ δ₁ hp₁).trans
      (shifted_halfChordLen m hm qHalf huv k₂ δ₂ hp₂).symm
  have hd₁ := terrace_half_step_pos m hm qHalf rInv hr_left hr_right k₁
  have hd₁_lt : cycSub (2 * m) (qHalf ⟨k₁.1 + 1, by omega⟩).1 (qHalf ⟨k₁.1, by omega⟩).1 < 2 * m :=
    cycSub_lt (qHalf _).2
  have hlt₁ : halfChordLen qHalf k₁ - 1 < m - 1 := by unfold halfChordLen; dsimp only; omega
  have hlt₂ : halfChordLen qHalf k₂ - 1 < m - 1 := by rw [← hcl_eq]; exact hlt₁
  have hk_eq : k₁ = k₂ := by
    have h1 := hc_left k₁ hlt₁
    have h2 := hc_left k₂ hlt₂
    have hc : (⟨halfChordLen qHalf k₁ - 1, hlt₁⟩ : Fin (m - 1)) =
        ⟨halfChordLen qHalf k₂ - 1, hlt₂⟩ := Fin.ext (congrArg (· - 1) hcl_eq)
    exact h1.symm.trans ((congrArg cInv hc).trans h2)
  cases hk_eq
  have ha := (qHalf ⟨k₁.1, by omega⟩).2
  have hb := (qHalf ⟨k₁.1 + 1, by omega⟩).2
  rcases hp₁ with ⟨hu₁, hv₁⟩ | ⟨hv₁, hu₁⟩ <;> rcases hp₂ with ⟨hu₂, hv₂⟩ | ⟨hv₂, hu₂⟩
  · exact same_orient_shift_eq (by omega) ha hδ₁ hδ₂ (hu₁.symm.trans hu₂)
  · exact False.elim (opp_orient_shift_false ha hb hd₁.1 hd₁.2
      (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂))
  · exact False.elim (opp_orient_shift_false ha hb hd₁.1 hd₁.2
      (hv₁.symm.trans hv₂) (hu₁.symm.trans hu₂))
  · exact same_orient_shift_eq (by omega) ha hδ₁ hδ₂ (hv₁.symm.trans hv₂)

private theorem antipodal_terrace_convex_decomp (m : ℕ) (hm : 2 ≤ m)
    (qHalf : Fin m → Fin (2 * m)) (rInv : Fin m → Fin m)
    (hr_left : ∀ i : Fin m, rInv ⟨(qHalf i).1 % m, Nat.mod_lt _ (by omega)⟩ = i)
    (hr_right : ∀ y : Fin m, (qHalf (rInv y)).1 % m = y.1)
    (cInv : Fin (m - 1) → Fin (m - 1))
    (hc_right : ∀ ℓ : Fin (m - 1), halfChordLen qHalf (cInv ℓ) = ℓ.1 + 1)
    (hc_left : ∀ (k : Fin (m - 1)) (hlt : halfChordLen qHalf k - 1 < m - 1),
      cInv ⟨halfChordLen qHalf k - 1, hlt⟩ = k)
    (hstep_sum : ∀ k : ℕ, (hk : k + 2 < m) →
      cycSub (2 * m) (qHalf ⟨k + 1, by omega⟩).1 (qHalf ⟨k, by omega⟩).1 +
      cycSub (2 * m) (qHalf ⟨k + 2, by omega⟩).1 (qHalf ⟨k + 1, by omega⟩).1 < 2 * m)
    (hlast : cycSub (2 * m) (qHalf ⟨m - 1, by omega⟩).1 (qHalf ⟨m - 2, by omega⟩).1 < m) :
    ConvexDecomposable (2 * m) (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) := by
  refine ⟨by omega, ⟨m, by ring⟩, terraceFamily m hm qHalf rInv hr_left hr_right,
    terraceFamily_code m hm qHalf rInv hr_left hr_right hstep_sum hlast, ?_, ?_⟩
  · intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by
        rintro rfl; simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff] at he1
        rcases he1 with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
          exact perm_step_ne (terraceFamily m hm qHalf rInv hr_left hr_right j₁)
            (by omega) (by omega) (by omega) (h1.trans h2.symm)
      by_cases hdiam : cycSub (2 * m) v.1 u.1 = m
      · rcases terraceFamily_diam_edge m hm qHalf rInv hr_left hr_right huv hdiam with ⟨j0, _, huq⟩
        exact hne ((huq j₁ he1).trans (huq j₂ he2).symm)
      · rcases terraceFamily_non_diam_edge m hm qHalf rInv hr_left hr_right huv hdiam j₁ he1 with
          ⟨k₁, δ₁, hδ₁_lt, hδ₁_mod, hp₁⟩
        rcases terraceFamily_non_diam_edge m hm qHalf rInv hr_left hr_right huv hdiam j₂ he2 with
          ⟨k₂, δ₂, hδ₂_lt, hδ₂_mod, hp₂⟩
        have hδ_eq := terrace_shift_unique m hm qHalf rInv hr_left hr_right cInv hc_left
          huv k₁ k₂ δ₁ δ₂ hδ₁_lt hδ₂_lt hp₁ hp₂
        exact hne (Fin.ext (hδ₁_mod.symm.trans ((congrArg (· % m) hδ_eq).trans hδ₂_mod)))
  · intro u v huv; have hu := u.2; have hv := v.2
    set duv := cycSub (2 * m) v.1 u.1
    have hduv_lt : duv < 2 * m := cycSub_lt hu
    have hduv_pos : 0 < duv := cycSub_pos hv hu (Fin.val_ne_of_ne huv)
    set ℓ := min duv (2 * m - duv)
    by_cases hdiam : ℓ = m
    · rcases terraceFamily_diam_edge m hm qHalf rInv hr_left hr_right huv (by omega) with ⟨j0, hj0, _⟩
      exact ⟨j0, hj0⟩
    · have hℓ_lt : ℓ - 1 < m - 1 := by omega
      let k0 := cInv ⟨ℓ - 1, hℓ_lt⟩
      have hdk_len : halfChordLen qHalf k0 = ℓ :=
        (hc_right ⟨ℓ - 1, hℓ_lt⟩).trans (by dsimp only; omega)
      exact ⟨terraceChordOwner m hm qHalf k0 u v,
        terraceFamily_chord_mem m hm qHalf rInv hr_left hr_right k0 huv hdk_len⟩

/-! #### Case 4a: Even `m = 2 * c ≥ 2` via Involution Multiplier `M_{m - 1}` -/

private lemma mulMinusOne_sq_id {m xv : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) :
    (m - 1) * (m - 1) * xv = 2 * m * ((m / 2 - 1) * xv) + xv := by
  set c' := m / 2 - 1
  have hm_eq : m = 2 * c' + 2 := by omega
  have hm1 : m - 1 = 2 * c' + 1 := by omega
  rw [hm1, hm_eq]; ring

private lemma mulMinusOne_invol (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0) (x : Fin (2 * m)) :
    (⟨((m - 1) * (((m - 1) * x.1) % (2 * m))) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = x := by
  ext; dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc,
    mulMinusOne_sq_id hm heven, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]

private def mulMinusOnePerm (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0) : Equiv.Perm (Fin (2 * m)) where
  toFun x := ⟨((m - 1) * x.1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨((m - 1) * x.1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  left_inv := mulMinusOne_invol m hm heven
  right_inv := mulMinusOne_invol m hm heven

private lemma mulMinusOne_walecki_step (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0)
    (j : Fin m) {t : ℕ} (ht : t + 1 < 2 * m) :
    let π := mulMinusOnePerm m hm heven * waleckiPerm m j
    cycSub (2 * m) (π ⟨t + 1, ht⟩).1 (π ⟨t, by omega⟩).1 =
      if t % 2 = 0 then if t + 1 ≤ m then m - (t + 1) else 3 * m - (t + 1) else t + 1 := by
  dsimp only
  set a := (waleckiPerm m j ⟨t, by omega⟩).1; set b := (waleckiPerm m j ⟨t + 1, ht⟩).1
  have ha := (waleckiPerm m j ⟨t, by omega⟩).2; have hb := (waleckiPerm m j ⟨t + 1, ht⟩).2
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, mulMinusOnePerm, Equiv.coe_fn_mk]
  change cycSub (2 * m) (((m - 1) * b) % (2 * m)) (((m - 1) * a) % (2 * m)) = _
  rw [cycSub_mul_mod hb ha, walecki_step j ht]
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar, ite_true hpar]; set s := t / 2
    by_cases hle : t + 1 ≤ m
    · rw [ite_true hle]
      set d := m / 2 - 1 - s
      have hprod : (m - 1) * (t + 1) = 2 * m * s + (m - (t + 1)) := by
        have h1 : m - 1 = 2 * s + 2 * d + 1 := by omega
        have h2 : t + 1 = 2 * s + 1 := by omega
        have h3 : m = 2 * s + 2 * d + 2 := by omega
        have h4 : m - (t + 1) = 2 * d + 1 := by omega
        rw [h4, h1, h2, h3]; ring
      rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_false hle]
      set u := s - m / 2
      set v := m - 1 - s
      have hprod : (m - 1) * (t + 1) = 2 * m * (s - 1) + (3 * m - (t + 1)) := by
        have h1 : m - 1 = 2 * u + 2 * v + 1 := by omega
        have h2 : t + 1 = 4 * u + 2 * v + 3 := by omega
        have h3 : m = 2 * u + 2 * v + 2 := by omega
        have h4 : s - 1 = 2 * u + v := by omega
        have h5 : 3 * m - (t + 1) = 2 * u + 4 * v + 3 := by omega
        rw [h5, h4, h1, h2, h3]; ring
      rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_false hpar, ite_false hpar]; set s := (t + 1) / 2
    set d := m - 1 - s
    have hprod : (m - 1) * (2 * m - (t + 1)) = 2 * m * d + (t + 1) := by
      have h1 : m - 1 = s + d := by omega
      have h2 : 2 * m - (t + 1) = 2 * d + 2 := by omega
      have h3 : m = s + d + 1 := by omega
      have h4 : t + 1 = 2 * s := by omega
      rw [h2, h4, h1, h3]; ring
    rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

attribute [irreducible] mulMinusOnePerm

private lemma balanced_two_run_even_m (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0) :
    ConvexDecomposable (2 * m)
      (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) := by
  rcases walecki_edges_partition m hm with ⟨hdisj, hcov⟩
  rcases relabel_edge_partition (mulMinusOnePerm m hm heven) (waleckiPerm m) hdisj hcov with ⟨hdisj', hcov'⟩
  have hdiv : 2 * m / 2 = m := by omega
  refine ⟨by omega, ⟨m, by ring⟩,
    fun j => mulMinusOnePerm m hm heven * waleckiPerm m (Fin.cast hdiv j), ?_, ?_, ?_⟩
  · intro j; funext i; have hi := i.2; unfold twoRunCode Function.comp
    simp only [Fin.val_cast]
    set j' := Fin.cast hdiv j; set π := mulMinusOnePerm m hm heven * waleckiPerm m j'
    rw [convexTurningCode_apply π i (by omega) (by omega) (by omega),
      convexTurn_of_steps (perm_step_ne π (by omega) (by omega) (by omega))
        (perm_step_ne π (by omega) (by omega) (by omega)),
      mulMinusOne_walecki_step m hm heven j' (by omega),
      mulMinusOne_walecki_step m hm heven j' (by omega)]
    by_cases hpar : i.1 % 2 = 0
    · rw [ite_true hpar, ite_false (show ¬ ((i.1 + 1) % 2 = 0) by omega)]
      split_ifs <;> first | rfl | omega
    · rw [ite_false hpar, ite_true (show (i.1 + 1) % 2 = 0 by omega)]
      split_ifs <;> first | rfl | omega
  · exact fun j₁ j₂ hne => hdisj' (fun h => hne (Fin.ext (congrArg (@Fin.val m) h)))
  · intro u v huv; rcases hcov' u v huv with ⟨j, hj⟩
    refine ⟨Fin.cast hdiv.symm j, ?_⟩
    have hcast : Fin.cast hdiv (Fin.cast hdiv.symm j) = j := Fin.ext rfl
    dsimp only; rwa [hcast]

/-! #### Case 4b: `m = 3` (`q0 = (0, 4, 5, 2, 1, 3)`) & Odd `m = 2q + 1 ≥ 5` Closed-Form Terrace -/

private def m3Half (i : Fin 3) : Fin 6 :=
  if i.1 = 0 then ⟨0, by decide⟩ else if i.1 = 1 then ⟨4, by decide⟩ else ⟨5, by decide⟩

private def m3RInv (y : Fin 3) : Fin 3 := y

private def m3CInv (ℓ : Fin 2) : Fin 2 :=
  if ℓ.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private lemma balanced_two_run_m3 :
    ConvexDecomposable (2 * 3)
      (twoRunCode (3 - 1) (3 - 1) ∘ Fin.cast (twoRun_balanced_len 3 (by omega))) := by
  refine antipodal_terrace_convex_decomp 3 (by omega) m3Half m3RInv ?_ ?_ m3CInv ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · decide
  · rintro (_ | k) hk
    · decide +revert
    · omega
  · decide

private def oddTerraceHalfNat (q i : ℕ) : ℕ :=
  let m := 2 * q + 1
  if i = 0 then 0
  else if i ≤ q then
    (if i % 2 = 1 then i else m - i) + (if ((i + 1) / 2) % 2 = 1 then m else 0)
  else
    let t := m - 1 - i
    (if t % 2 = 0 then t + 2 else m - t) + (if (((t + 1) / 2) + q) % 2 = 1 then m else 0)

private lemma oddTerraceHalfNat_lt {q i : ℕ} (hq : 2 ≤ q) (hi : i < 2 * q + 1) :
    oddTerraceHalfNat q i < 2 * (2 * q + 1) := by
  unfold oddTerraceHalfNat; dsimp only; split_ifs <;> omega

private def oddTerraceHalf (q : ℕ) (hq : 2 ≤ q) (i : Fin (2 * q + 1)) : Fin (2 * (2 * q + 1)) :=
  ⟨oddTerraceHalfNat q i.1, oddTerraceHalfNat_lt hq i.2⟩

private def oddResidueModNat (q i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i ≤ q then (if i % 2 = 1 then i else 2 * q + 1 - i)
  else let t := 2 * q + 1 - 1 - i; if t % 2 = 0 then t + 2 else 2 * q + 1 - t

private def oddResidueInvNat (q y : ℕ) : ℕ :=
  if y = 0 then 0
  else if y % 2 = 1 then if y ≤ q then y else 2 * q + 1 - y
  else if y ≤ q + 1 then 2 * q + 1 + 1 - y else y - 1

private def oddResidueInv (q : ℕ) (hq : 2 ≤ q) (y : Fin (2 * q + 1)) : Fin (2 * q + 1) :=
  ⟨oddResidueInvNat q y.1, by have _ := hq; have hy := y.2; unfold oddResidueInvNat; split_ifs <;> omega⟩

private def oddChordInvNat (q ℓ : ℕ) : ℕ :=
  let m := 2 * q + 1
  if ℓ = m - 1 then 1
  else if ℓ = 1 then q + 1
  else if ℓ % 2 = 0 then
    let u := ℓ / 2; if (u + q) % 2 = 1 then q + 1 - u else q + 1 + u
  else
    let u := (m - ℓ) / 2; if (u + q) % 2 = 0 then q + 1 - u else q + 1 + u

private def oddStepNat (q k : ℕ) : ℕ :=
  let m := 2 * q + 1
  if k = 1 then m + 1
  else if k ≤ q then if k % 2 = 0 then 2 * (q + 1 - k) else 2 * k - 1
  else if k = q + 1 then 1
  else let s := k - (q + 1); if (s + q) % 2 = 0 then 2 * s else m - 2 * s

private lemma add_ite_self_mod {a m : ℕ} (p : Prop) [Decidable p] (ha : a < m) :
    (a + if p then m else 0) % m = a := by
  by_cases hp : p
  · rw [ite_true hp, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [ite_false hp, add_zero, Nat.mod_eq_of_lt ha]

private lemma oddTerraceHalfNat_mod {q i : ℕ} (hq : 2 ≤ q) (hi : i < 2 * q + 1) :
    oddTerraceHalfNat q i % (2 * q + 1) = oddResidueModNat q i := by
  let _ := hq
  unfold oddTerraceHalfNat oddResidueModNat; dsimp only
  by_cases h0 : i = 0
  · rw [ite_true h0, ite_true h0, Nat.zero_mod]
  · rw [ite_false h0, ite_false h0]
    by_cases hle : i ≤ q
    · rw [ite_true hle, ite_true hle]
      exact add_ite_self_mod _ (by split_ifs <;> omega)
    · rw [ite_false hle, ite_false hle]
      exact add_ite_self_mod _ (by split_ifs <;> omega)

private lemma oddTerraceHalf_step (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2 * q) :
    cycSub (2 * (2 * q + 1)) (oddTerraceHalf q hq ⟨k, by omega⟩).1
      (oddTerraceHalf q hq ⟨k - 1, by omega⟩).1 = oddStepNat q k := by
  dsimp only [oddTerraceHalf]
  have hlt1 : oddTerraceHalfNat q k < 2 * (2 * q + 1) := oddTerraceHalfNat_lt hq (by omega)
  have hlt0 : oddTerraceHalfNat q (k - 1) < 2 * (2 * q + 1) := oddTerraceHalfNat_lt hq (by omega)
  by_cases hk1 : k = 1
  · subst hk1
    have ha : oddTerraceHalfNat q (1 - 1) = 0 := rfl
    have hb : oddTerraceHalfNat q 1 = 1 + (2 * q + 1) := by
      unfold oddTerraceHalfNat; dsimp only
      rw [ite_false (by omega), ite_true (by omega), ite_true rfl, ite_true rfl]
    have hs : oddStepNat q 1 = 2 * q + 1 + 1 := rfl
    rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
  · by_cases hkq : k ≤ q
    · by_cases hkpar : k % 2 = 0
      · have ha : oddTerraceHalfNat q (k - 1) = (k - 1) + (if ((k / 2) % 2 = 1) then 2 * q + 1 else 0) := by
          unfold oddTerraceHalfNat; dsimp only
          rw [ite_false (by omega), ite_true (by omega), ite_true (by omega),
            show (k - 1 + 1) / 2 = k / 2 by omega]
        have hb : oddTerraceHalfNat q k = (2 * q + 1 - k) + (if ((k / 2) % 2 = 1) then 2 * q + 1 else 0) := by
          unfold oddTerraceHalfNat; dsimp only
          rw [ite_false (by omega), ite_true hkq, ite_false (by omega),
            show (k + 1) / 2 = k / 2 by omega]
        have hs : oddStepNat q k = 2 * (q + 1 - k) := by
          unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_true hkq, ite_true hkpar]
        rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
      · by_cases hb_bit : (k / 2) % 2 = 1
        · have ha : oddTerraceHalfNat q (k - 1) = (2 * q + 1 - (k - 1)) + (2 * q + 1) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_true (by omega), ite_false (by omega),
              show (k - 1 + 1) / 2 = k / 2 by omega, ite_true hb_bit]
          have hb : oddTerraceHalfNat q k = k + 0 := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_true hkq, ite_true (by omega), ite_false (by omega)]
          have hs : oddStepNat q k = 2 * k - 1 := by
            unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_true hkq, ite_false hkpar]
          rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
        · have ha : oddTerraceHalfNat q (k - 1) = (2 * q + 1 - (k - 1)) + 0 := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_true (by omega), ite_false (by omega),
              show (k - 1 + 1) / 2 = k / 2 by omega, ite_false hb_bit]
          have hb : oddTerraceHalfNat q k = k + (2 * q + 1) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_true hkq, ite_true (by omega), ite_true (by omega)]
          have hs : oddStepNat q k = 2 * k - 1 := by
            unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_true hkq, ite_false hkpar]
          rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
    · by_cases hkq1 : k = q + 1
      · subst hkq1
        have hs : oddStepNat q (q + 1) = 1 := by
          unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_false hkq, ite_true rfl]
        by_cases hqpar : q % 2 = 1
        · have ha : oddTerraceHalfNat q (q + 1 - 1) = q + (if ((q + 1) / 2) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_true (by omega), ite_true (by omega),
              show q + 1 - 1 = q by omega]
          have hb : oddTerraceHalfNat q (q + 1) = (q + 1) + (if ((q + 1) / 2) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (by omega), ite_false hkq, ite_true (by omega),
              show 2 * q + 1 - 1 - (q + 1) + 2 = q + 1 by omega,
              show ((2 * q + 1 - 1 - (q + 1) + 1) / 2 + q) % 2 = ((q + 1) / 2) % 2 by omega]
          rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
        · have hbit_eq : (((2 * q + 1 - 1 - (q + 1) + 1) / 2) + q) % 2 = ((q + 1) / 2) % 2 := by omega
          have ha : oddTerraceHalfNat q (q + 1 - 1) =
              (q + 1) + (if ((q + 1) / 2) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (show ¬ (q + 1 - 1 = 0) by omega),
              ite_true (show q + 1 - 1 ≤ q by omega),
              ite_false (show ¬ ((q + 1 - 1) % 2 = 1) by omega),
              show 2 * q + 1 - (q + 1 - 1) = q + 1 by omega,
              show q + 1 - 1 + 1 = q + 1 by omega]
          have hb : oddTerraceHalfNat q (q + 1) =
              (q + 2) + (if ((q + 1) / 2) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (show ¬ (q + 1 = 0) by omega), ite_false hkq,
              ite_false (show ¬ ((2 * q + 1 - 1 - (q + 1)) % 2 = 0) by omega), hbit_eq,
              show 2 * q + 1 - (2 * q + 1 - 1 - (q + 1)) = q + 2 by omega]
          rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
      · set s := k - (q + 1)
        by_cases hspar : (s + q) % 2 = 0
        · have hs : oddStepNat q k = 2 * s := by
            unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_false hkq, ite_false hkq1, ite_true hspar]
          have hbit_eq : (((q - 1 - s + 1) / 2) + q) % 2 = (((q - s + 1) / 2) + q) % 2 := by omega
          have ha : oddTerraceHalfNat q (k - 1) =
              (q - s + 2) + (if (((q - s + 1) / 2) + q) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (show ¬ (k - 1 = 0) by omega),
              ite_false (show ¬ (k - 1 ≤ q) by omega),
              ite_true (show (2 * q + 1 - 1 - (k - 1)) % 2 = 0 by omega),
              show 2 * q + 1 - 1 - (k - 1) = q - s by omega]
          have hb : oddTerraceHalfNat q k =
              (q + s + 2) + (if (((q - s + 1) / 2) + q) % 2 = 1 then 2 * q + 1 else 0) := by
            unfold oddTerraceHalfNat; dsimp only
            rw [ite_false (show ¬ (k = 0) by omega), ite_false hkq,
              ite_false (show ¬ ((2 * q + 1 - 1 - k) % 2 = 0) by omega),
              show 2 * q + 1 - 1 - k = q - 1 - s by omega, hbit_eq]; omega
          rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
        · have hs : oddStepNat q k = 2 * q + 1 - 2 * s := by
            unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_false hkq, ite_false hkq1, ite_false hspar]
          by_cases hb_bit : (((q - s + 1) / 2) + q) % 2 = 1
          · have ha : oddTerraceHalfNat q (k - 1) = (q + s + 1) + (2 * q + 1) := by
              unfold oddTerraceHalfNat; dsimp only
              rw [ite_false (show ¬ (k - 1 = 0) by omega),
                ite_false (show ¬ (k - 1 ≤ q) by omega),
                ite_false (show ¬ ((2 * q + 1 - 1 - (k - 1)) % 2 = 0) by omega),
                show 2 * q + 1 - 1 - (k - 1) = q - s by omega, ite_true hb_bit]; omega
            have hb : oddTerraceHalfNat q k = (q - s + 1) + 0 := by
              unfold oddTerraceHalfNat; dsimp only
              rw [ite_false (show ¬ (k = 0) by omega), ite_false hkq,
                ite_true (show (2 * q + 1 - 1 - k) % 2 = 0 by omega),
                show 2 * q + 1 - 1 - k = q - 1 - s by omega,
                ite_false (show ¬ ((((q - 1 - s + 1) / 2) + q) % 2 = 1) by omega)]; omega
            rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega
          · have ha : oddTerraceHalfNat q (k - 1) = (q + s + 1) + 0 := by
              unfold oddTerraceHalfNat; dsimp only
              rw [ite_false (show ¬ (k - 1 = 0) by omega),
                ite_false (show ¬ (k - 1 ≤ q) by omega),
                ite_false (show ¬ ((2 * q + 1 - 1 - (k - 1)) % 2 = 0) by omega),
                show 2 * q + 1 - 1 - (k - 1) = q - s by omega, ite_false hb_bit]; omega
            have hb : oddTerraceHalfNat q k = (q - s + 1) + (2 * q + 1) := by
              unfold oddTerraceHalfNat; dsimp only
              rw [ite_false (show ¬ (k = 0) by omega), ite_false hkq,
                ite_true (show (2 * q + 1 - 1 - k) % 2 = 0 by omega),
                show 2 * q + 1 - 1 - k = q - 1 - s by omega,
                ite_true (show (((q - 1 - s + 1) / 2) + q) % 2 = 1 by omega)]; omega
            rw [cycSub_eq_if hlt1 hlt0, ha, hb, hs]; split_ifs <;> omega

private lemma oddStep_le_of_ge2 (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k ∧ k ≤ 2 * q) :
    oddStepNat q k ≤ 2 * q - 1 := by
  unfold oddStepNat; rw [ite_false (by omega)]
  by_cases hkq : k ≤ q
  · rw [ite_true hkq]; split_ifs <;> omega
  · rw [ite_false hkq]
    by_cases hkq1 : k = q + 1
    · rw [ite_true hkq1]; omega
    · rw [ite_false hkq1]; dsimp only; split_ifs <;> omega

private lemma oddResidue_left_inv {q i : ℕ} (hq : 2 ≤ q) (hi : i < 2 * q + 1) :
    oddResidueInvNat q (oddResidueModNat q i) = i := by
  let _ := hq; let _ := hi
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases hle : i ≤ q
    · by_cases hpar : i % 2 = 1
      · have hm : oddResidueModNat q i = i := by
          unfold oddResidueModNat; rw [ite_false h0, ite_true hle, ite_true hpar]
        rw [hm]; unfold oddResidueInvNat
        rw [ite_false h0, ite_true hpar, ite_true hle]
      · have hm : oddResidueModNat q i = 2 * q + 1 - i := by
          unfold oddResidueModNat; rw [ite_false h0, ite_true hle, ite_false hpar]
        rw [hm]; unfold oddResidueInvNat
        rw [ite_false (by omega), ite_true (by omega), ite_false (by omega)]; omega
    · let t := 2 * q + 1 - 1 - i
      by_cases htpar : t % 2 = 0
      · have hm : oddResidueModNat q i = t + 2 := by
          unfold oddResidueModNat; rw [ite_false h0, ite_false hle]; dsimp only
          change (if t % 2 = 0 then t + 2 else 2 * q + 1 - t) = t + 2
          rw [ite_true htpar]
        rw [hm]; unfold oddResidueInvNat
        rw [ite_false (by omega), ite_false (by omega), ite_true (by omega)]; omega
      · have hm : oddResidueModNat q i = 2 * q + 1 - t := by
          unfold oddResidueModNat; rw [ite_false h0, ite_false hle]; dsimp only
          change (if t % 2 = 0 then t + 2 else 2 * q + 1 - t) = 2 * q + 1 - t
          rw [ite_false htpar]
        rw [hm]; unfold oddResidueInvNat
        rw [ite_false (by omega), ite_false (by omega), ite_false (by omega)]; omega

private lemma oddResidue_right_inv {q y : ℕ} (hq : 2 ≤ q) (hy : y < 2 * q + 1) :
    oddResidueModNat q (oddResidueInvNat q y) = y := by
  let _ := hq; let _ := hy
  by_cases h0 : y = 0
  · subst h0; rfl
  · by_cases hypar : y % 2 = 1
    · by_cases hyle : y ≤ q
      · have hi : oddResidueInvNat q y = y := by
          unfold oddResidueInvNat; rw [ite_false h0, ite_true hypar, ite_true hyle]
        rw [hi]; unfold oddResidueModNat
        rw [ite_false h0, ite_true hyle, ite_true hypar]
      · have hi : oddResidueInvNat q y = 2 * q + 1 - y := by
          unfold oddResidueInvNat; rw [ite_false h0, ite_true hypar, ite_false hyle]
        rw [hi]; unfold oddResidueModNat
        rw [ite_false (by omega), ite_true (by omega), ite_false (by omega)]; omega
    · by_cases hyle : y ≤ q + 1
      · have hi : oddResidueInvNat q y = 2 * q + 1 + 1 - y := by
          unfold oddResidueInvNat; rw [ite_false h0, ite_false hypar, ite_true hyle]
        rw [hi]; unfold oddResidueModNat
        rw [ite_false (by omega), ite_false (by omega)]; dsimp only
        rw [ite_true (by omega)]; omega
      · have hi : oddResidueInvNat q y = y - 1 := by
          unfold oddResidueInvNat; rw [ite_false h0, ite_false hypar, ite_false hyle]
        rw [hi]; unfold oddResidueModNat
        rw [ite_false (by omega), ite_false (by omega)]; dsimp only
        rw [ite_false (by omega)]; omega

private lemma oddChord_right_inv {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ 2 * q) :
    min (oddStepNat q (oddChordInvNat q ℓ)) (2 * (2 * q + 1) - oddStepNat q (oddChordInvNat q ℓ)) = ℓ := by
  let _ := hq; let _ := hℓ
  by_cases h1 : ℓ = 2 * q + 1 - 1
  · have hk : oddChordInvNat q ℓ = 1 := by unfold oddChordInvNat; dsimp only; rw [ite_true h1]
    rw [hk]; unfold oddStepNat; dsimp only; rw [ite_true rfl]; omega
  · by_cases h2 : ℓ = 1
    · have hk : oddChordInvNat q ℓ = q + 1 := by
        unfold oddChordInvNat; dsimp only; rw [ite_false h1, ite_true h2]
      rw [hk]; unfold oddStepNat; dsimp only
      rw [ite_false (by omega), ite_false (by omega), ite_true rfl]; omega
    · by_cases h3 : ℓ % 2 = 0
      · let u := ℓ / 2
        by_cases h4 : (u + q) % 2 = 1
        · have hk : oddChordInvNat q ℓ = q + 1 - u := by
            unfold oddChordInvNat; dsimp only
            rw [ite_false h1, ite_false h2, ite_true h3]
            change (if (u + q) % 2 = 1 then q + 1 - u else q + 1 + u) = q + 1 - u
            rw [ite_true h4]
          rw [hk]; unfold oddStepNat; dsimp only
          rw [ite_false (by omega), ite_true (by omega), ite_true (by omega)]; omega
        · have hk : oddChordInvNat q ℓ = q + 1 + u := by
            unfold oddChordInvNat; dsimp only
            rw [ite_false h1, ite_false h2, ite_true h3]
            change (if (u + q) % 2 = 1 then q + 1 - u else q + 1 + u) = q + 1 + u
            rw [ite_false h4]
          rw [hk]; unfold oddStepNat; dsimp only
          rw [ite_false (by omega), ite_false (by omega), ite_false (by omega), ite_true (by omega)]
          omega
      · let u := (2 * q + 1 - ℓ) / 2
        by_cases h4 : (u + q) % 2 = 0
        · have hk : oddChordInvNat q ℓ = q + 1 - u := by
            unfold oddChordInvNat; dsimp only
            rw [ite_false h1, ite_false h2, ite_false h3]
            change (if (u + q) % 2 = 0 then q + 1 - u else q + 1 + u) = q + 1 - u
            rw [ite_true h4]
          rw [hk]; unfold oddStepNat; dsimp only
          rw [ite_false (by omega), ite_true (by omega), ite_false (by omega)]; omega
        · have hk : oddChordInvNat q ℓ = q + 1 + u := by
            unfold oddChordInvNat; dsimp only
            rw [ite_false h1, ite_false h2, ite_false h3]
            change (if (u + q) % 2 = 0 then q + 1 - u else q + 1 + u) = q + 1 + u
            rw [ite_false h4]
          rw [hk]; unfold oddStepNat; dsimp only
          rw [ite_false (by omega), ite_false (by omega), ite_false (by omega), ite_false (by omega)]
          omega

private lemma oddChord_left_inv {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k ∧ k ≤ 2 * q) :
    oddChordInvNat q (min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k)) = k := by
  let _ := hq; let _ := hk
  by_cases hk1 : k = 1
  · subst hk1
    have hd : min (oddStepNat q 1) (2 * (2 * q + 1) - oddStepNat q 1) = 2 * q + 1 - 1 := by
      unfold oddStepNat; dsimp only; rw [ite_true rfl]; omega
    rw [hd]; unfold oddChordInvNat; dsimp only; rw [ite_true rfl]
  · by_cases hkq : k ≤ q
    · by_cases hkpar : k % 2 = 0
      · have hd : min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) = 2 * (q + 1 - k) := by
          unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_true hkq, ite_true hkpar]; omega
        rw [hd]; unfold oddChordInvNat; dsimp only
        rw [ite_false (by omega), ite_false (by omega), ite_true (by omega),
          show 2 * (q + 1 - k) / 2 = q + 1 - k by omega, ite_true (by omega)]; omega
      · have hd : min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) = 2 * k - 1 := by
          unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_true hkq, ite_false hkpar]; omega
        rw [hd]; unfold oddChordInvNat; dsimp only
        rw [ite_false (by omega), ite_false (by omega), ite_false (by omega),
          show (2 * q + 1 - (2 * k - 1)) / 2 = q + 1 - k by omega, ite_true (by omega)]; omega
    · by_cases hkq1 : k = q + 1
      · subst hkq1
        have hd : min (oddStepNat q (q + 1)) (2 * (2 * q + 1) - oddStepNat q (q + 1)) = 1 := by
          unfold oddStepNat; dsimp only; rw [ite_false hk1, ite_false hkq, ite_true rfl]; omega
        rw [hd]; unfold oddChordInvNat; dsimp only; rw [ite_false (by omega), ite_true rfl]
      · let s := k - (q + 1)
        by_cases hspar : (s + q) % 2 = 0
        · have hd : min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) = 2 * s := by
            unfold oddStepNat; dsimp only
            rw [ite_false hk1, ite_false hkq, ite_false hkq1]
            change min (if (s + q) % 2 = 0 then 2 * s else 2 * q + 1 - 2 * s)
              (2 * (2 * q + 1) - if (s + q) % 2 = 0 then 2 * s else 2 * q + 1 - 2 * s) = 2 * s
            rw [ite_true hspar]; omega
          rw [hd]; unfold oddChordInvNat; dsimp only
          rw [ite_false (by omega), ite_false (by omega), ite_true (by omega),
            show 2 * s / 2 = s by omega, ite_false (by omega)]; omega
        · have hd : min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) = 2 * q + 1 - 2 * s := by
            unfold oddStepNat; dsimp only
            rw [ite_false hk1, ite_false hkq, ite_false hkq1]
            change min (if (s + q) % 2 = 0 then 2 * s else 2 * q + 1 - 2 * s)
              (2 * (2 * q + 1) - if (s + q) % 2 = 0 then 2 * s else 2 * q + 1 - 2 * s) = 2 * q + 1 - 2 * s
            rw [ite_false hspar]; omega
          rw [hd]; unfold oddChordInvNat; dsimp only
          rw [ite_false (by omega), ite_false (by omega), ite_false (by omega),
            show (2 * q + 1 - (2 * q + 1 - 2 * s)) / 2 = s by omega, ite_false hspar]; omega

private lemma balanced_two_run_odd_ge5 (q : ℕ) (hq : 2 ≤ q) :
    ConvexDecomposable (2 * (2 * q + 1))
      (twoRunCode (2 * q + 1 - 1) (2 * q + 1 - 1) ∘
        Fin.cast (twoRun_balanced_len (2 * q + 1) (by omega))) := by
  let rInv := oddResidueInv q hq
  let cInv : Fin (2 * q + 1 - 1) → Fin (2 * q + 1 - 1) := fun ℓ0 =>
    ⟨oddChordInvNat q (ℓ0.1 + 1) - 1, by
      have hℓ0 := ℓ0.2; unfold oddChordInvNat; dsimp only; split_ifs <;> omega⟩
  apply antipodal_terrace_convex_decomp (2 * q + 1) (by omega) (oddTerraceHalf q hq) rInv
  · intro i; have hi := i.2; ext
    dsimp only [rInv, oddResidueInv, oddTerraceHalf]
    rw [oddTerraceHalfNat_mod hq hi]
    exact oddResidue_left_inv hq hi
  · intro y; have hy := y.2
    have hri : oddResidueInvNat q y.1 < 2 * q + 1 := (oddResidueInv q hq y).2
    dsimp only [rInv, oddResidueInv, oddTerraceHalf]
    rw [oddTerraceHalfNat_mod hq hri]
    exact oddResidue_right_inv hq hy
  · intro ℓ0; have hℓ0 := ℓ0.2; unfold halfChordLen; dsimp only
    set ℓ := ℓ0.1 + 1
    have hk_pos : 1 ≤ oddChordInvNat q ℓ ∧ oddChordInvNat q ℓ ≤ 2 * q := by
      unfold oddChordInvNat; dsimp only; split_ifs <;> omega
    have hk_eq : (cInv ℓ0).1 + 1 = oddChordInvNat q ℓ := by
      change (oddChordInvNat q ℓ - 1) + 1 = oddChordInvNat q ℓ; omega
    have hstep := oddTerraceHalf_step q hq (oddChordInvNat q ℓ) hk_pos
    have hidx1 : (⟨(cInv ℓ0).1 + 1, by omega⟩ : Fin (2 * q + 1)) = ⟨oddChordInvNat q ℓ, by omega⟩ :=
      Fin.ext hk_eq
    have hidx0 : (⟨(cInv ℓ0).1, by omega⟩ : Fin (2 * q + 1)) = ⟨oddChordInvNat q ℓ - 1, by omega⟩ :=
      Fin.ext rfl
    rw [hidx1, hidx0, hstep]
    exact oddChord_right_inv hq (by omega)
  · intro k0 _; have hk0 := k0.2; ext
    set k := k0.1 + 1
    have hstep := oddTerraceHalf_step q hq k (by omega)
    have hsub : (⟨k - 1, by omega⟩ : Fin (2 * q + 1)) = ⟨k0.1, by omega⟩ := Fin.ext rfl
    rw [hsub] at hstep
    have hcl_val : halfChordLen (oddTerraceHalf q hq) k0 =
        min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) := by
      unfold halfChordLen; dsimp only; rw [hstep]
    have hM_pos : 1 ≤ min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) := by
      unfold oddStepNat; dsimp only; split_ifs <;> omega
    dsimp only [cInv]
    rw [hcl_val, show min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) - 1 + 1 =
      min (oddStepNat q k) (2 * (2 * q + 1) - oddStepNat q k) by omega]
    have hinv := oddChord_left_inv hq (k := k) (by omega)
    rw [hinv]; rfl
  · intro k hk
    have hs1 := oddTerraceHalf_step q hq (k + 1) (by omega)
    have hs2 := oddTerraceHalf_step q hq (k + 2) (by omega)
    have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin (2 * q + 1)) = ⟨k, by omega⟩ := Fin.ext rfl
    have hsub2 : (⟨k + 2 - 1, by omega⟩ : Fin (2 * q + 1)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
    rw [hsub1] at hs1; rw [hsub2] at hs2; rw [hs1, hs2]
    have hle2 := oddStep_le_of_ge2 q (k + 2) hq (by omega)
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : oddStepNat q (0 + 1) = 2 * q + 2 := rfl
      rw [h1]; omega
    · have hle1 := oddStep_le_of_ge2 q (k + 1) hq (by omega); omega
  · have hs := oddTerraceHalf_step q hq (2 * q) (by omega)
    have hsub1 : (⟨2 * q, by omega⟩ : Fin (2 * q + 1)) = ⟨2 * q + 1 - 1, by omega⟩ := Fin.ext rfl
    have hsub0 : (⟨2 * q - 1, by omega⟩ : Fin (2 * q + 1)) = ⟨2 * q + 1 - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hsub1, hsub0] at hs; rw [hs]
    have hle := oddStep_le_of_ge2 q (2 * q) hq (by omega); omega

theorem balanced_two_run_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m)
      (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) := by
  by_cases heven : m % 2 = 0
  · exact balanced_two_run_even_m m hm heven
  · by_cases hm3 : m = 3
    · subst hm3; exact balanced_two_run_m3
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨(m - 1) / 2, by omega⟩
      exact balanced_two_run_odd_ge5 q (by omega)

theorem balanced_two_run_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S
      (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) :=
  convexDecomposable_imp_gpDecomposable (by omega) S hS _ (balanced_two_run_convex_decomp m hm)

/-! ### Section 5: Piecewise-Affine Walecki Relabeling for `n ≡ 2 (mod 4)` (`L^m R^(m-2)`) -/

private def inArcB (q x : ℕ) : ℕ := if q + 1 ≤ x ∧ x ≤ 3 * q + 1 then 1 else 0

private lemma inArcB_le_one (q x : ℕ) : inArcB q x ≤ 1 := by
  unfold inArcB; split_ifs <;> omega

private def paFunNat (q x : ℕ) : ℕ :=
  (2 * q * x + inArcB q x) % (2 * (2 * q + 1))

private def paInvNat (q y : ℕ) : ℕ :=
  let m := 2 * q + 1
  let x0 := ((m - 2) * (y / 2)) % m
  if y % 2 = 0 then if inArcB q x0 = 0 then x0 else x0 + m
  else if inArcB q x0 = 1 then x0 else x0 + m

private def piecewiseAffinePerm (q : ℕ) (hq : 1 ≤ q) : Equiv.Perm (Fin (2 * (2 * q + 1))) where
  toFun x := ⟨paFunNat q x.1, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨paInvNat q y.1, by
    have _ := hq; have hy := y.2
    unfold paInvNat; dsimp only
    have hx0 : ((2 * q + 1 - 2) * (y.1 / 2)) % (2 * q + 1) < 2 * q + 1 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega⟩
  left_inv x := by
    have hx := x.2; ext; dsimp only
    unfold paFunNat paInvNat; dsimp only
    let m := 2 * q + 1
    have hm0 : 0 < m := by omega
    have hb := inArcB_le_one q x.1
    have he_eq : (2 * q * x.1) % (2 * m) = 2 * ((q * x.1) % m) := by
      rw [show 2 * q * x.1 = 2 * (q * x.1) by ring, Nat.mul_mod_mul_left]
    set r := (q * x.1) % m; have hr_lt : r < m := Nat.mod_lt _ hm0
    have hy_eq : (2 * q * x.1 + inArcB q x.1) % (2 * m) = 2 * r + inArcB q x.1 := by
      rw [← Nat.mod_add_mod, he_eq, Nat.mod_eq_of_lt (by omega)]
    change (let x0 := ((m - 2) * (((2 * q * x.1 + inArcB q x.1) % (2 * m)) / 2)) % m;
      if ((2 * q * x.1 + inArcB q x.1) % (2 * m)) % 2 = 0 then
        if inArcB q x0 = 0 then x0 else x0 + m
      else if inArcB q x0 = 1 then x0 else x0 + m) = x.1
    dsimp only
    rw [hy_eq, show (2 * r + inArcB q x.1) / 2 = r by omega,
      show (2 * r + inArcB q x.1) % 2 = inArcB q x.1 by omega]
    have hx0_eq : ((m - 2) * r) % m = x.1 % m := by
      dsimp [r]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc]
      set q' := q - 1
      have hinv0 : (m - 2) * q = m * q' + 1 := by
        have h1 : m - 2 = 2 * q' + 1 := by omega
        have h2 : q = q' + 1 := by omega
        have h3 : m = 2 * q' + 3 := by omega
        rw [h1, h3, h2]; ring
      have hinv : (m - 2) * q * x.1 = m * (q' * x.1) + x.1 := by rw [hinv0]; ring
      rw [hinv, Nat.mul_add_mod]
    rw [hx0_eq]
    by_cases hlt : x.1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      by_cases hb0 : inArcB q x.1 = 0
      · rw [ite_true hb0, ite_true hb0]
      · rw [ite_false hb0, ite_true (by omega)]
    · have hxm : x.1 % m = x.1 - m := by rw [mod_eq_if (show x.1 < 2 * m by omega), ite_false hlt]
      have hflip : inArcB q (x.1 - m) = 1 - inArcB q x.1 := by unfold inArcB; split_ifs <;> omega
      rw [hxm, hflip]
      by_cases hb0 : inArcB q x.1 = 0
      · rw [ite_true hb0, ite_false (by omega)]; omega
      · rw [ite_false hb0, ite_false (by omega)]; omega
  right_inv y := by
    have hy := y.2; ext; dsimp only
    unfold paFunNat paInvNat; dsimp only
    let m := 2 * q + 1
    have hm0 : 0 < m := by omega
    set k := y.1 / 2; have hk_lt : k < m := by omega
    set x0 := ((m - 2) * k) % m; have hx0_lt : x0 < m := Nat.mod_lt _ hm0
    have hqx0 : (q * x0) % m = k := by
      dsimp [x0]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc]
      set q' := q - 1
      have hinv : q * (m - 2) * k = m * (q' * k) + k := by
        have h1 : m - 2 = 2 * q' + 1 := by omega
        have h2 : q = q' + 1 := by omega
        have h3 : m = 2 * q' + 3 := by omega
        rw [h1, h2, h3]; ring
      rw [hinv, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    have hqx0m : (q * (x0 + m)) % m = k := by rw [left_distrib, Nat.add_mul_mod_self_right, hqx0]
    have h2qx : ∀ z : ℕ, (q * z) % m = k → (2 * q * z + inArcB q z) % (2 * m) = 2 * k + inArcB q z := by
      intro z hz
      have he : (2 * q * z) % (2 * m) = 2 * k := by
        rw [show 2 * q * z = 2 * (q * z) by ring, Nat.mul_mod_mul_left, hz]
      have hbz := inArcB_le_one q z
      rw [← Nat.mod_add_mod, he, Nat.mod_eq_of_lt (by omega)]
    change (2 * q * (if y.1 % 2 = 0 then if inArcB q x0 = 0 then x0 else x0 + m
        else if inArcB q x0 = 1 then x0 else x0 + m) +
      inArcB q (if y.1 % 2 = 0 then if inArcB q x0 = 0 then x0 else x0 + m
        else if inArcB q x0 = 1 then x0 else x0 + m)) % (2 * m) = y.1
    by_cases hy_par : y.1 % 2 = 0
    · rw [ite_true hy_par]
      by_cases hb0 : inArcB q x0 = 0
      · rw [ite_true hb0, h2qx x0 hqx0, hb0]; omega
      · have hb1 : inArcB q (x0 + m) = 0 := by dsimp [inArcB] at hb0 ⊢; split_ifs at hb0 ⊢ <;> omega
        rw [ite_false hb0, h2qx (x0 + m) hqx0m, hb1]; omega
    · rw [ite_false hy_par]
      by_cases hb0 : inArcB q x0 = 1
      · rw [ite_true hb0, h2qx x0 hqx0, hb0]; omega
      · have hb1 : inArcB q (x0 + m) = 1 := by dsimp [inArcB] at hb0 ⊢; split_ifs at hb0 ⊢ <;> omega
        rw [ite_false hb0, h2qx (x0 + m) hqx0m, hb1]; omega

private lemma cycSub_even_plus_bit {n e0 e1 b0 b1 : ℕ} (he0 : e0 < n) (he1 : e1 < n)
    (hne : e0 ≠ e1) (hev0 : e0 % 2 = 0) (hev1 : e1 % 2 = 0) (hn_ev : n % 2 = 0)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) :
    cycSub n (e1 + b1) (e0 + b0) = cycSub n e1 e0 + b1 - b0 := by
  rw [cycSub_eq_if (by omega) (by omega), cycSub_eq_if he1 he0]
  by_cases h : e0 ≤ e1
  · rw [ite_true h, ite_true (by omega)]; omega
  · rw [ite_false h, ite_false (by omega)]; omega

private lemma piecewiseAffine_walecki_step (q : ℕ) (hq : 1 ≤ q)
    (j : Fin (2 * q + 1)) {t : ℕ} (ht : t + 1 < 2 * (2 * q + 1)) :
    let m := 2 * q + 1; let π := piecewiseAffinePerm q hq * waleckiPerm m j
    let u0 := (waleckiPerm m j ⟨t, by omega⟩).1; let u1 := (waleckiPerm m j ⟨t + 1, ht⟩).1
    cycSub (2 * m) (π ⟨t + 1, ht⟩).1 (π ⟨t, by omega⟩).1 =
      if t % 2 = 0 then
        if t + 1 < m then m - (t + 1) + inArcB q u1 - inArcB q u0
        else if t + 1 = m then 1
        else 3 * m - (t + 1) + inArcB q u1 - inArcB q u0
      else (t + 1) + inArcB q u1 - inArcB q u0 := by
  have hj := j.2; dsimp only; let m := 2 * q + 1
  set u0 := (waleckiPerm m j ⟨t, by omega⟩).1; set u1 := (waleckiPerm m j ⟨t + 1, ht⟩).1
  have hu0 := (waleckiPerm m j ⟨t, by omega⟩).2; have hu1 := (waleckiPerm m j ⟨t + 1, ht⟩).2
  set b0 := inArcB q u0; set b1 := inArcB q u1
  have hb0 := inArcB_le_one q u0; have hb1 := inArcB_le_one q u1
  set e0 := (2 * q * u0) % (2 * m); set e1 := (2 * q * u1) % (2 * m)
  have he0_lt : e0 < 2 * m := Nat.mod_lt _ (by omega); have he1_lt : e1 < 2 * m := Nat.mod_lt _ (by omega)
  have he0_ev : e0 % 2 = 0 := by
    dsimp [e0]; rw [show 2 * q * u0 = 2 * (q * u0) by ring, Nat.mul_mod_mul_left]; omega
  have he1_ev : e1 % 2 = 0 := by
    dsimp [e1]; rw [show 2 * q * u1 = 2 * (q * u1) by ring, Nat.mul_mod_mul_left]; omega
  have hp0 : (2 * q * u0 + b0) % (2 * m) = e0 + b0 := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show e0 + b0 < 2 * m by omega)]
  have hp1 : (2 * q * u1 + b1) % (2 * m) = e1 + b1 := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show e1 + b1 < 2 * m by omega)]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, piecewiseAffinePerm, Equiv.coe_fn_mk, paFunNat]
  change cycSub (2 * m) ((2 * q * u1 + b1) % (2 * m)) ((2 * q * u0 + b0) % (2 * m)) = _
  rw [hp0, hp1]
  have hed_eq : cycSub (2 * m) e1 e0 = (2 * q * cycSub (2 * m) u1 u0) % (2 * m) := cycSub_mul_mod hu1 hu0
  rw [walecki_step j ht] at hed_eq
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar]; rw [ite_true hpar] at hed_eq
    set s := t / 2
    by_cases hlt_m : t + 1 < m
    · rw [ite_true hlt_m]
      set d := q - 1 - s
      have hed : cycSub (2 * m) e1 e0 = m - (t + 1) := by
        rw [hed_eq]
        have hprod : 2 * q * (t + 1) = 2 * m * s + (m - (t + 1)) := by
          have h1 : q = s + d + 1 := by omega
          have h2 : t + 1 = 2 * s + 1 := by omega
          have h3 : m = 2 * s + 2 * d + 3 := by omega
          have h4 : m - (t + 1) = 2 * d + 2 := by omega
          rw [h4, h1, h2, h3]; ring
        rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hne : e0 ≠ e1 := fun h => by rw [h, cycSub_eq_if he1_lt he1_lt, ite_true (le_refl _)] at hed; omega
      rw [cycSub_even_plus_bit he0_lt he1_lt hne he0_ev he1_ev (by omega) hb0 hb1, hed]
    · rw [ite_false hlt_m]
      by_cases heq_m : t + 1 = m
      · rw [ite_true heq_m]
        have hed : cycSub (2 * m) e1 e0 = 0 := by
          rw [hed_eq, heq_m, show 2 * q * m = 2 * m * q by ring, Nat.mul_mod_right]
        have he_same : e1 = e0 := by
          have h := add_cycSub_mod he0_lt he1_lt; rw [hed, add_zero, Nat.mod_eq_of_lt he0_lt] at h; exact h.symm
        have hb0_z : b0 = 0 := by
          dsimp only [b0, u0]; rw [waleckiPerm_val]; dsimp only
          unfold waleckiFunNat inArcB
          rw [ite_true hpar, show t / 2 = q by omega,
            mod_eq_if (show j.1 + 2 * m - q < 2 * (2 * m) by omega)]; split_ifs <;> omega
        have hb1_o : b1 = 1 := by
          dsimp only [b1, u1]; rw [waleckiPerm_val]; dsimp only
          unfold waleckiFunNat inArcB
          rw [ite_false (show ¬ ((t + 1) % 2 = 0) by omega),
            show (t + 1 + 1) / 2 = q + 1 by omega,
            Nat.mod_eq_of_lt (show j.1 + (q + 1) < 2 * m by omega),
            ite_true (show q + 1 ≤ j.1 + (q + 1) ∧ j.1 + (q + 1) ≤ 3 * q + 1 by omega)]
        rw [he_same, hb0_z, hb1_o, add_zero, cycSub_eq_if (by omega) he0_lt, ite_true (by omega)]; omega
      · rw [ite_false heq_m]
        set u := s - (q + 1)
        set v := 2 * q - s
        have hed : cycSub (2 * m) e1 e0 = 3 * m - (t + 1) := by
          rw [hed_eq]
          have hprod : 2 * q * (t + 1) = 2 * m * (s - 1) + (3 * m - (t + 1)) := by
            have h1 : q = u + v + 1 := by omega
            have h2 : t + 1 = 4 * u + 2 * v + 5 := by omega
            have h3 : m = 2 * u + 2 * v + 3 := by omega
            have h4 : s - 1 = 2 * u + v + 1 := by omega
            have h5 : 3 * m - (t + 1) = 2 * u + 4 * v + 4 := by omega
            rw [h5, h4, h1, h2, h3]; ring
          rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hne : e0 ≠ e1 := fun h => by rw [h, cycSub_eq_if he1_lt he1_lt, ite_true (le_refl _)] at hed; omega
        rw [cycSub_even_plus_bit he0_lt he1_lt hne he0_ev he1_ev (by omega) hb0 hb1, hed]
  · rw [ite_false hpar]; rw [ite_false hpar] at hed_eq
    set s := (t + 1) / 2
    set d := 2 * q - s
    have hed : cycSub (2 * m) e1 e0 = t + 1 := by
      rw [hed_eq]
      have hprod : 2 * q * (2 * m - (t + 1)) = 2 * m * d + (t + 1) := by
        have h1 : 2 * q = s + d := by omega
        have h2 : 2 * m - (t + 1) = 2 * d + 2 := by omega
        have h3 : m = s + d + 1 := by omega
        have h4 : t + 1 = 2 * s := by omega
        rw [h2, h4, h1, h3]; ring
      rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hne : e0 ≠ e1 := fun h => by rw [h, cycSub_eq_if he1_lt he1_lt, ite_true (le_refl _)] at hed; omega
    rw [cycSub_even_plus_bit he0_lt he1_lt hne he0_ev he1_ev (by omega) hb0 hb1, hed]

attribute [irreducible] piecewiseAffinePerm

theorem piecewise_affine_odd_half_decomp (q : ℕ) (hq : 1 ≤ q) :
    ConvexDecomposable (2 * (2 * q + 1))
      (twoRunCode (2 * q + 1) (2 * q + 1 - 2) ∘ Fin.cast (twoRun_odd_len₁ q hq)) ∧
    ConvexDecomposable (2 * (2 * q + 1))
      (twoRunCode (2 * q + 1 - 2) (2 * q + 1) ∘ Fin.cast (twoRun_odd_len₂ q hq)) := by
  let m := 2 * q + 1; have hm : 2 ≤ m := by omega
  have hfirst : ConvexDecomposable (2 * m)
      (twoRunCode m (m - 2) ∘ Fin.cast (twoRun_odd_len₁ q hq)) := by
    rcases walecki_edges_partition m hm with ⟨hdisj, hcov⟩
    rcases relabel_edge_partition (piecewiseAffinePerm q hq) (waleckiPerm m) hdisj hcov with ⟨hdisj', hcov'⟩
    have hdiv : 2 * m / 2 = m := by omega
    refine ⟨by omega, ⟨m, by ring⟩,
      fun j => piecewiseAffinePerm q hq * waleckiPerm m (Fin.cast hdiv j), ?_, ?_, ?_⟩
    · intro j; funext i; have hi := i.2; unfold twoRunCode Function.comp
      simp only [Fin.val_cast]
      set j' := Fin.cast hdiv j; have hj' := j'.2
      set π := piecewiseAffinePerm q hq * waleckiPerm m j'
      rw [convexTurningCode_apply π i (by omega) (by omega) (by omega),
        convexTurn_of_steps (perm_step_ne π (by omega) (by omega) (by omega))
          (perm_step_ne π (by omega) (by omega) (by omega)),
        piecewiseAffine_walecki_step q hq j' (by omega),
        piecewiseAffine_walecki_step q hq j' (by omega)]
      simp only [waleckiPerm_val]; dsimp only [m]
      set b0 := inArcB q (waleckiFunNat (2 * q + 1) j'.1 i.1)
      set b1 := inArcB q (waleckiFunNat (2 * q + 1) j'.1 (i.1 + 1))
      set b2 := inArcB q (waleckiFunNat (2 * q + 1) j'.1 (i.1 + 1 + 1))
      have hb0 := inArcB_le_one q (waleckiFunNat (2 * q + 1) j'.1 i.1)
      have hb1 := inArcB_le_one q (waleckiFunNat (2 * q + 1) j'.1 (i.1 + 1))
      have hb2 := inArcB_le_one q (waleckiFunNat (2 * q + 1) j'.1 (i.1 + 1 + 1))
      by_cases hlt_m1 : i.1 < 2 * q
      · by_cases hpar : i.1 % 2 = 0
        · simp only [show i.1 < 2 * q + 1 by omega, hpar, show i.1 + 1 < 2 * q + 1 by omega,
            show ¬ ((i.1 + 1) % 2 = 0) by omega, ↓reduceIte]
          exact ite_true (by omega) Turn.L Turn.R
        · by_cases hlt2 : i.1 + 1 + 1 < 2 * q + 1
          · simp only [show i.1 < 2 * q + 1 by omega, hpar, show (i.1 + 1) % 2 = 0 by omega, hlt2, ↓reduceIte]
            exact ite_true (by omega) Turn.L Turn.R
          · simp only [show i.1 < 2 * q + 1 by omega, hpar, show (i.1 + 1) % 2 = 0 by omega,
              hlt2, eq_true (show i.1 + 1 + 1 = 2 * q + 1 by omega), ↓reduceIte]
            exact ite_true (by omega) Turn.L Turn.R
      · by_cases heq_m1 : i.1 = 2 * q
        · have hb1_eq : b1 = 1 := by
            dsimp only [b1]; unfold waleckiFunNat inArcB
            rw [ite_false (show ¬ ((i.1 + 1) % 2 = 0) by omega),
              show (i.1 + 1 + 1) / 2 = q + 1 by omega,
              Nat.mod_eq_of_lt (show j'.1 + (q + 1) < 2 * (2 * q + 1) by omega),
              ite_true (show q + 1 ≤ j'.1 + (q + 1) ∧ j'.1 + (q + 1) ≤ 3 * q + 1 by omega)]
          simp only [show i.1 < 2 * q + 1 by omega, show i.1 % 2 = 0 by omega,
            show ¬ (i.1 + 1 < 2 * q + 1) by omega, eq_true (show i.1 + 1 = 2 * q + 1 by omega),
            show ¬ ((i.1 + 1) % 2 = 0) by omega, ↓reduceIte]
          exact ite_true (by omega) Turn.L Turn.R
        · by_cases hpar : i.1 % 2 = 0
          · simp only [show ¬ (i.1 < 2 * q + 1) by omega, hpar,
              show ¬ (i.1 + 1 < 2 * q + 1) by omega, show ¬ (i.1 + 1 = 2 * q + 1) by omega,
              show ¬ ((i.1 + 1) % 2 = 0) by omega, ↓reduceIte]
            exact ite_false (by omega) Turn.L Turn.R
          · simp only [show ¬ (i.1 < 2 * q + 1) by omega, hpar, show (i.1 + 1) % 2 = 0 by omega,
              show ¬ (i.1 + 1 + 1 < 2 * q + 1) by omega, show ¬ (i.1 + 1 + 1 = 2 * q + 1) by omega, ↓reduceIte]
            exact ite_false (by omega) Turn.L Turn.R
    · exact fun j₁ j₂ hne => hdisj' (fun h => hne (Fin.ext (congrArg (@Fin.val m) h)))
    · intro u v huv; rcases hcov' u v huv with ⟨j, hj⟩
      refine ⟨Fin.cast hdiv.symm j, ?_⟩
      have hcast : Fin.cast hdiv (Fin.cast hdiv.symm j) = j := Fin.ext rfl
      dsimp only; rwa [hcast]
  have hsecond : ConvexDecomposable (2 * m)
      (twoRunCode (m - 2) m ∘ Fin.cast (twoRun_odd_len₂ q hq)) := by
    have hrc : revCompCode (twoRunCode m (m - 2) ∘ Fin.cast (twoRun_odd_len₁ q hq)) =
        (twoRunCode (m - 2) m ∘ Fin.cast (twoRun_odd_len₂ q hq)) := by
      funext i; have hi := i.2; unfold revCompCode twoRunCode Function.comp; simp only [Fin.val_cast]
      by_cases h : i.1 < m - 2
      · rw [ite_false (show ¬ (2 * (2 * q + 1) - 2 - 1 - i.1 < m) by omega), ite_true h]; rfl
      · rw [ite_true (show 2 * (2 * q + 1) - 2 - 1 - i.1 < m by omega), ite_false h]; rfl
    rw [← hrc]
    exact (klein4_convex_decomp_iff (2 * m) _).2.1.mpr hfirst
  exact ⟨hfirst, hsecond⟩

/-! ### Section 6: Universal Frequency Upper Bound on General-Position Point Sets -/

private def pairFlipFun (n : ℕ) (m : Fin (2 ^ ((n - 2) / 2))) (x : Fin n) : Fin n :=
  if hx : 2 ≤ x.1 ∧ (x.1 - 2) / 2 < (n - 2) / 2 then
    if (m.1 / 2 ^ ((x.1 - 2) / 2)) % 2 = 1 then
      ⟨if (x.1 - 2) % 2 = 0 then x.1 + 1 else x.1 - 1, by have := x.2; split_ifs <;> omega⟩
    else x
  else x

private lemma pairFlipFun_involutive (n : ℕ) (m : Fin (2 ^ ((n - 2) / 2))) (x : Fin n) :
    pairFlipFun n m (pairFlipFun n m x) = x := by
  have hx_lt := x.2
  by_cases hx : 2 ≤ x.1 ∧ (x.1 - 2) / 2 < (n - 2) / 2
  · by_cases hb : (m.1 / 2 ^ ((x.1 - 2) / 2)) % 2 = 1
    · by_cases hpar : (x.1 - 2) % 2 = 0
      · have h1 : pairFlipFun n m x = ⟨x.1 + 1, by omega⟩ := by
          unfold pairFlipFun; rw [dite_true hx, ite_true hb]; ext; dsimp; rw [ite_true hpar]
        rw [h1]; unfold pairFlipFun; rw [dite_true (by dsimp; omega)]
        dsimp only
        rw [ite_true (by rwa [show (x.1 + 1 - 2) / 2 = (x.1 - 2) / 2 by omega])]
        ext; dsimp; rw [ite_false (by omega)]
      · have h1 : pairFlipFun n m x = ⟨x.1 - 1, by omega⟩ := by
          unfold pairFlipFun; rw [dite_true hx, ite_true hb]; ext; dsimp; rw [ite_false hpar]
        rw [h1]; unfold pairFlipFun; rw [dite_true (by dsimp; omega)]
        dsimp only
        rw [ite_true (by rwa [show (x.1 - 1 - 2) / 2 = (x.1 - 2) / 2 by omega])]
        ext; dsimp; rw [ite_true (by omega)]; omega
    · have h1 : pairFlipFun n m x = x := by unfold pairFlipFun; rw [dite_true hx, ite_false hb]
      rw [h1, h1]
  · have h1 : pairFlipFun n m x = x := by unfold pairFlipFun; rw [dite_false hx]
    rw [h1, h1]

private def pairFlipPerm (n : ℕ) (m : Fin (2 ^ ((n - 2) / 2))) : Equiv.Perm (Fin n) where
  toFun := pairFlipFun n m
  invFun := pairFlipFun n m
  left_inv := pairFlipFun_involutive n m
  right_inv := pairFlipFun_involutive n m

private lemma exists_min_bit_diff : ∀ (k : ℕ) {m₁ m₂ : ℕ},
    m₁ < 2 ^ k → m₂ < 2 ^ k → m₁ ≠ m₂ →
    ∃ r₀ : ℕ, r₀ < k ∧ ((m₁ / 2 ^ r₀) % 2) ≠ ((m₂ / 2 ^ r₀) % 2) ∧
      ∀ r : ℕ, r < r₀ → ((m₁ / 2 ^ r) % 2) = ((m₂ / 2 ^ r) % 2)
  | 0, m₁, m₂, h₁, h₂, hne => by change m₁ < 1 at h₁; change m₂ < 1 at h₂; omega
  | k + 1, m₁, m₂, h₁, h₂, hne => by
      by_cases h0 : m₁ % 2 = m₂ % 2
      · set P := 2 ^ k
        have hpow : 2 ^ (k + 1) = 2 * P := by dsimp [P]; ring
        rw [hpow] at h₁ h₂
        rcases exists_min_bit_diff k (m₁ := m₁ / 2) (m₂ := m₂ / 2)
          (by omega) (by omega) (by omega) with ⟨r₀, hr₀_lt, hr₀_ne, hr₀_min⟩
        have hshift : ∀ a r : ℕ, (a / 2) / 2 ^ r = a / 2 ^ (r + 1) := fun a r => by
          rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ r = 2 ^ (r + 1) by ring]
        refine ⟨r₀ + 1, by omega, by rwa [← hshift, ← hshift], fun r hr => ?_⟩
        rcases r with _ | r'
        · change (m₁ / 1) % 2 = (m₂ / 1) % 2; rw [Nat.div_one, Nat.div_one]; exact h0
        · rw [← hshift, ← hshift]; exact hr₀_min r' (by omega)
      · exact ⟨0, by omega,
          by change (m₁ / 1) % 2 ≠ (m₂ / 1) % 2; rwa [Nat.div_one, Nat.div_one],
          fun r hr => by omega⟩

open Classical in
theorem universal_pairing_freq_le {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => turningCode S π = w)).card *
      2 ^ ((n - 2) / 2) ≤ n.factorial := by
  let _ := hn
  let k := (n - 2) / 2
  have hk_le : 2 * k ≤ n - 2 := Nat.mul_div_le (n - 2) 2
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => turningCode S π = w)
  let U := (Finset.univ : Finset (Fin (2 ^ k)))
  let Pset : Finset (Equiv.Perm (Fin n) × Fin (2 ^ k)) := F ×ˢ U
  let Φ : Equiv.Perm (Fin n) × Fin (2 ^ k) → Equiv.Perm (Fin n) := fun p => p.1 * pairFlipPerm n p.2
  have hinj : Set.InjOn Φ (Pset : Set _) := by
    rintro ⟨π₁, m₁⟩ hp₁ ⟨π₂, m₂⟩ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    change (π₁, m₁) ∈ F ×ˢ U at hp₁
    change (π₂, m₂) ∈ F ×ˢ U at hp₂
    rw [Finset.mem_product] at hp₁ hp₂
    have hcode₁ : turningCode S π₁ = w := (Finset.mem_filter.mp hp₁.1).2
    have hcode₂ : turningCode S π₂ = w := (Finset.mem_filter.mp hp₂.1).2
    dsimp only [Φ] at heq
    by_cases hm_eq : m₁ = m₂
    · subst hm_eq; exact Prod.ext (mul_right_cancel heq) rfl
    · exfalso
      rcases exists_min_bit_diff k m₁.2 m₂.2 (Fin.val_ne_of_ne hm_eq) with ⟨r₀, hr₀_lt, hr₀_ne, hr₀_min⟩
      have hrel : ∀ y : Fin n, π₂ y = π₁ (pairFlipFun n m₁ (pairFlipFun n m₂ y)) := fun y => by
        have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => σ (pairFlipPerm n m₂ y)) heq
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, pairFlipPerm, Equiv.coe_fn_mk] at h1
        rw [pairFlipFun_involutive] at h1; exact h1.symm
      let y₁ : Fin n := ⟨2 * r₀ + 1, by omega⟩
      let y₂ : Fin n := ⟨2 * r₀ + 2, by omega⟩
      let y₃ : Fin n := ⟨2 * r₀ + 3, by omega⟩
      have hy₁ : pairFlipFun n m₁ (pairFlipFun n m₂ y₁) = y₁ := by
        by_cases hr0 : r₀ = 0
        · have hlt : ¬ (2 ≤ y₁.1 ∧ (y₁.1 - 2) / 2 < (n - 2) / 2) := by dsimp [y₁, k] at *; omega
          have hs2 : pairFlipFun n m₂ y₁ = y₁ := by unfold pairFlipFun; rw [dite_false hlt]
          rw [hs2]; unfold pairFlipFun; rw [dite_false hlt]
        · have hx : 2 ≤ y₁.1 ∧ (y₁.1 - 2) / 2 < (n - 2) / 2 := by dsimp [y₁, k] at *; omega
          have hdiv : (y₁.1 - 2) / 2 = r₀ - 1 := by dsimp [y₁]; omega
          have hmin := hr₀_min (r₀ - 1) (by omega)
          by_cases hb : (m₂.1 / 2 ^ (r₀ - 1)) % 2 = 1
          · have hb1 : (m₁.1 / 2 ^ (r₀ - 1)) % 2 = 1 := hmin.trans hb
            have hs2 : pairFlipFun n m₂ y₁ = ⟨2 * r₀, by omega⟩ := by
              unfold pairFlipFun; rw [dite_true hx, hdiv, ite_true hb]
              ext; dsimp [y₁]; rw [ite_false (by omega)]
            rw [hs2]; unfold pairFlipFun; rw [dite_true (by dsimp [k] at *; omega)]
            dsimp only
            rw [ite_true (by rwa [show (2 * r₀ - 2) / 2 = r₀ - 1 by omega])]
            ext; dsimp [y₁]; rw [ite_true (by omega)]
          · have hb1 : ¬ ((m₁.1 / 2 ^ (r₀ - 1)) % 2 = 1) := by rwa [hmin]
            have hs2 : pairFlipFun n m₂ y₁ = y₁ := by
              unfold pairFlipFun; rw [dite_true hx, hdiv, ite_false hb]
            rw [hs2]; unfold pairFlipFun; rw [dite_true hx, hdiv, ite_false hb1]
      have hy₂₃ : pairFlipFun n m₁ (pairFlipFun n m₂ y₂) = y₃ ∧
          pairFlipFun n m₁ (pairFlipFun n m₂ y₃) = y₂ := by
        have hx2 : 2 ≤ y₂.1 ∧ (y₂.1 - 2) / 2 < (n - 2) / 2 := by dsimp [y₂, k] at *; omega
        have hx3 : 2 ≤ y₃.1 ∧ (y₃.1 - 2) / 2 < (n - 2) / 2 := by dsimp [y₃, k] at *; omega
        have hd2 : (y₂.1 - 2) / 2 = r₀ := by dsimp [y₂]; omega
        have hd3 : (y₃.1 - 2) / 2 = r₀ := by dsimp [y₃]; omega
        have hb1_lt : (m₁.1 / 2 ^ r₀) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb2_lt : (m₂.1 / 2 ^ r₀) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases hb1 : (m₁.1 / 2 ^ r₀) % 2 = 1
        · have hb2 : ¬ ((m₂.1 / 2 ^ r₀) % 2 = 1) := by omega
          have hs2 : pairFlipFun n m₂ y₂ = y₂ := by unfold pairFlipFun; rw [dite_true hx2, hd2, ite_false hb2]
          have hs3 : pairFlipFun n m₂ y₃ = y₃ := by unfold pairFlipFun; rw [dite_true hx3, hd3, ite_false hb2]
          rw [hs2, hs3]; constructor
          · unfold pairFlipFun; rw [dite_true hx2, hd2, ite_true hb1]; ext; dsimp [y₂, y₃]; rw [ite_true (by omega)]
          · unfold pairFlipFun; rw [dite_true hx3, hd3, ite_true hb1]; ext; dsimp [y₂, y₃]; rw [ite_false (by omega)]
        · have hb2 : (m₂.1 / 2 ^ r₀) % 2 = 1 := by omega
          have hs2 : pairFlipFun n m₂ y₂ = y₃ := by
            unfold pairFlipFun; rw [dite_true hx2, hd2, ite_true hb2]; ext; dsimp [y₂, y₃]; rw [ite_true (by omega)]
          have hs3 : pairFlipFun n m₂ y₃ = y₂ := by
            unfold pairFlipFun; rw [dite_true hx3, hd3, ite_true hb2]; ext; dsimp [y₂, y₃]; rw [ite_false (by omega)]
          rw [hs2, hs3]; constructor
          · unfold pairFlipFun; rw [dite_true hx3, hd3, ite_false hb1]
          · unfold pairFlipFun; rw [dite_true hx2, hd2, ite_false hb1]
      let idx : Fin (n - 2) := ⟨2 * r₀ + 1, by omega⟩
      have hturn_eq : turningCode S π₁ idx = turningCode S π₂ idx := by rw [hcode₁, hcode₂]
      rw [turningCode_apply S π₁ idx y₁.2 y₂.2 y₃.2,
        turningCode_apply S π₂ idx y₁.2 y₂.2 y₃.2] at hturn_eq
      change planarTurn (S (π₁ y₁)) (S (π₁ y₂)) (S (π₁ y₃)) =
        planarTurn (S (π₂ y₁)) (S (π₂ y₂)) (S (π₂ y₃)) at hturn_eq
      rw [hrel y₁, hrel y₂, hrel y₃, hy₁, hy₂₃.1, hy₂₃.2] at hturn_eq
      have horient_ne := hS.2 (π₁ y₁) (π₁ y₂) (π₁ y₃)
        (perm_step_ne π₁ (by omega) (by omega) (by omega))
        (perm_step_ne π₁ (by omega) (by omega) (by omega))
        (perm_step_ne π₁ (by omega) (by omega) (by omega))
      unfold planarTurn at hturn_eq
      rw [orient2D_swap23 (S (π₁ y₁)) (S (π₁ y₂)) (S (π₁ y₃))] at hturn_eq
      set val := orient2D (S (π₁ y₁)) (S (π₁ y₂)) (S (π₁ y₃))
      rcases lt_trichotomy 0 val with hpos | hzero | hneg
      · rw [ite_true hpos, ite_false (show ¬ (0 < -val) from fun h => lt_asymm hpos (neg_pos.mp h))] at hturn_eq
        exact Turn.noConfusion hturn_eq
      · exact horient_ne hzero.symm
      · rw [ite_false (show ¬ (0 < val) from fun h => lt_asymm h hneg),
          ite_true (show 0 < -val from neg_pos.mpr hneg)] at hturn_eq
        exact Turn.noConfusion hturn_eq
  have hcard := Finset.card_le_card_of_injOn Φ
    (fun x _ => Finset.mem_univ (Φ x) : ∀ x ∈ Pset,
      Φ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) hinj
  dsimp only [Pset, U] at hcard
  rw [Finset.card_product, Finset.card_fin, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
  exact hcard

end TurningCodes
