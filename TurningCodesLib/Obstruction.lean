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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TurningCodes

/-! ### Section 1: Conditional, Cyclic-Subtraction & Klein-4 Helpers -/

private lemma ite_true {α : Type*} {p : Prop} [inst : Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

private lemma ite_false {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

private lemma mod_eq_if {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  by_cases h : x < n
  · rw [ite_true h]; exact Nat.mod_eq_of_lt h
  · rw [ite_false h, Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

private def cycSub (n b a : ℕ) : ℕ := (b + n - a) % n

private lemma cycSub_lt {n b a : ℕ} (ha : a < n) : cycSub n b a < n :=
  Nat.mod_lt _ (by omega)

private lemma cycSub_eq_if {n b a : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n b a = if a ≤ b then b - a else b + n - a := by
  unfold cycSub; rw [mod_eq_if (by omega)]
  by_cases h : a ≤ b
  · rw [ite_true h, ite_false (by omega)]; omega
  · rw [ite_false h, ite_true (by omega)]

private lemma cycSub_swap {n b a : ℕ} (hb : b < n) (ha : a < n) (hne : a ≠ b) :
    cycSub n a b = n - cycSub n b a := by
  rw [cycSub_eq_if ha hb, cycSub_eq_if hb ha]; split_ifs <;> omega

private lemma add_cycSub_mod {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + cycSub n b a) % n = b := by
  rw [cycSub_eq_if hb ha]
  by_cases h : a ≤ b
  · rw [ite_true h, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [ite_false h, show a + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cycSub_shift {n b a s : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n ((b + s) % n) ((a + s) % n) = cycSub n b a := by
  have hn : 0 < n := by omega
  set s' := s % n
  have hs' : s' < n := Nat.mod_lt _ hn
  have hbs : (b + s) % n = (b + s') % n := (Nat.add_mod_mod b s n).symm
  have has : (a + s) % n = (a + s') % n := (Nat.add_mod_mod a s n).symm
  rw [hbs, has,
    cycSub_eq_if (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), cycSub_eq_if hb ha,
    mod_eq_if (show b + s' < 2 * n by omega), mod_eq_if (show a + s' < 2 * n by omega)]
  split_ifs <;> omega

private lemma convex_ccw_triple_iff {n : ℕ} {a b c : Fin n} (hab : a ≠ b) :
    (cycSub n b.1 a.1 < cycSub n c.1 a.1) ↔
      ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) := by
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
  dsimp only at hab' ⊢
  rw [cycSub_eq_if hb ha, cycSub_eq_if hc ha]
  simp only [Fin.lt_def]
  split_ifs <;> omega

private def rotPerm (n : ℕ) (r : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.1 + r.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩
  invFun x := ⟨(x.1 + n - r.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩; rcases r with ⟨r, hr⟩; ext; dsimp
    have := Nat.mod_lt (x + r) (show 0 < n by omega)
    rw [mod_eq_if (by omega), mod_eq_if (show x + r < 2 * n by omega)]; split_ifs <;> omega
  right_inv x := by
    rcases x with ⟨x, hx⟩; rcases r with ⟨r, hr⟩; ext; dsimp
    have := Nat.mod_lt (x + n - r) (show 0 < n by omega)
    rw [mod_eq_if (by omega), mod_eq_if (show x + n - r < 2 * n by omega)]; split_ifs <;> omega

@[simp]
private lemma rotPerm_apply_val {n : ℕ} (r x : Fin n) :
    (rotPerm n r x).1 = (x.1 + r.1) % n := rfl

@[simp]
private lemma rotPerm_symm_apply_val {n : ℕ} (r x : Fin n) :
    ((rotPerm n r).symm x).1 = (x.1 + n - r.1) % n := rfl

private lemma convexTurn_rot {n : ℕ} (r a b c : Fin n) :
    convexTurn (rotPerm n r a) (rotPerm n r b) (rotPerm n r c) = convexTurn a b c := by
  unfold convexTurn
  change (if cycSub n (rotPerm n r b).1 (rotPerm n r a).1 <
      cycSub n (rotPerm n r c).1 (rotPerm n r a).1 then Turn.L else Turn.R) =
    (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  simp only [rotPerm_apply_val, cycSub_shift b.2 a.2, cycSub_shift c.2 a.2]

private lemma convexTurningCode_rot {n : ℕ} (r : Fin n) (π : Equiv.Perm (Fin n)) :
    convexTurningCode (rotPerm n r * π) = convexTurningCode π := by
  funext i; unfold convexTurningCode
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, convexTurn_rot]

private lemma convexTurningCode_rot_symm {n : ℕ} (r : Fin n) (π : Equiv.Perm (Fin n)) :
    convexTurningCode ((rotPerm n r).symm * π) = convexTurningCode π := by
  have h := convexTurningCode_rot r ((rotPerm n r).symm * π)
  have hmul : rotPerm n r * ((rotPerm n r).symm * π) = π := by ext x; simp
  rw [hmul] at h; exact h.symm

private lemma mem_pathEdges_mul_left {n : ℕ} (σ π : Equiv.Perm (Fin n)) (u v : Fin n) :
    s(u, v) ∈ pathEdges (σ * π) ↔ s(σ.symm u, σ.symm v) ∈ pathEdges π := by
  simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
    Function.comp_apply, Sym2.eq_iff]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩ <;> [rw [← h1]; rw [← h2]] <;> simp
    · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩ <;> [rw [← h1]; rw [← h2]] <;> simp
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩ <;> [rw [h1]; rw [h2]] <;> simp
    · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩ <;> [rw [h1]; rw [h2]] <;> simp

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
  rcases x with ⟨x, hx⟩; ext; dsimp
  have := Nat.mod_lt (n - x) (show 0 < n by omega)
  rw [mod_eq_if (by omega), mod_eq_if (show n - x < 2 * n by omega)]; split_ifs <;> omega

private def reflPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(n - x.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  invFun x := ⟨(n - x.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  left_inv := reflFun_invol
  right_inv := reflFun_invol

private def revOrderPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨n - 1 - x.1, by have := x.2; omega⟩
  invFun x := ⟨n - 1 - x.1, by have := x.2; omega⟩
  left_inv x := by have := x.2; ext; dsimp; omega
  right_inv x := by have := x.2; ext; dsimp; omega

private lemma convexTurningCode_refl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (reflPerm n * π) = compCode (convexTurningCode π) := by
  funext i; have := i.2; unfold convexTurningCode compCode convexTurn
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  set a := π ⟨i.1, _⟩; set b := π ⟨i.1 + 1, _⟩; set c := π ⟨i.1 + 2, _⟩
  have hab : a ≠ b := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hbc : b ≠ c := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hac : a ≠ c := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hab_r : reflPerm n a ≠ reflPerm n b := fun h => hab ((reflPerm n).injective h)
  change (if cycSub n (reflPerm n b).1 (reflPerm n a).1 < cycSub n (reflPerm n c).1 (reflPerm n a).1
    then Turn.L else Turn.R) = flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n (reflPerm n b).1 (reflPerm n a).1 < cycSub n (reflPerm n c).1 (reflPerm n a).1) ↔
      ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff hab_r, convex_ccw_triple_iff hab]
    have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
    have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def, reflPerm, Equiv.coe_fn_mk]
    rw [mod_eq_if (by omega), mod_eq_if (by omega), mod_eq_if (by omega)]; split_ifs <;> omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (by simpa [h] using hiff)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

private lemma pathEdges_revOrder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    pathEdges (π * revOrderPerm n) = pathEdges π := by
  ext e; simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
    Function.comp_apply, revOrderPerm, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.2
    let j : Fin (n - 1) := ⟨n - 2 - i.1, by omega⟩
    refine ⟨j, ?_⟩
    rw [Sym2.eq_swap]
    congr 2 <;> (ext; dsimp [j]; omega)
  · rintro ⟨i, rfl⟩
    have hi := i.2
    let j : Fin (n - 1) := ⟨n - 2 - i.1, by omega⟩
    refine ⟨j, ?_⟩
    rw [Sym2.eq_swap]
    congr 2 <;> (ext; dsimp [j]; omega)

private lemma convexTurningCode_revOrder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    convexTurningCode (π * revOrderPerm n) = revCompCode (convexTurningCode π) := by
  funext i; have hi := i.2; unfold convexTurningCode revCompCode
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, revOrderPerm, Equiv.coe_fn_mk]
  let k : Fin (n - 2) := ⟨n - 2 - 1 - i.1, by omega⟩; have hk := k.2
  have h0 : (⟨n - 1 - i.1, by omega⟩ : Fin n) =
      ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ := by ext; dsimp [k]; omega
  have h1 : (⟨n - 1 - (i.1 + 1), by omega⟩ : Fin n) =
      ⟨k.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2 : k.1 + 2 < n)⟩ := by
    ext; dsimp [k]; omega
  have h2 : (⟨n - 1 - (i.1 + 2), by omega⟩ : Fin n) =
      ⟨k.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2 : k.1 + 2 < n))⟩ := by
    ext; dsimp [k]; omega
  change convexTurn (π ⟨n - 1 - i.1, by omega⟩) (π ⟨n - 1 - (i.1 + 1), by omega⟩)
      (π ⟨n - 1 - (i.1 + 2), by omega⟩) =
    flipTurn (convexTurn (π ⟨k.1, _⟩) (π ⟨k.1 + 1, _⟩) (π ⟨k.1 + 2, _⟩))
  rw [h0, h1, h2]
  set a := π ⟨k.1, _⟩; set b := π ⟨k.1 + 1, _⟩; set c := π ⟨k.1 + 2, _⟩
  have hab : a ≠ b := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hbc : b ≠ c := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  have hac : a ≠ c := fun h => by have := π.injective h; simp [Fin.ext_iff] at this
  unfold convexTurn
  change (if cycSub n b.1 c.1 < cycSub n a.1 c.1 then Turn.L else Turn.R) =
    flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n b.1 c.1 < cycSub n a.1 c.1) ↔ ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff hbc.symm, convex_ccw_triple_iff hab]
    have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
    have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def]; omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (by simpa [h] using hiff)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

private lemma klein4_decomp_iff (n : ℕ) (w : Fin (n - 2) → Turn) :
    (ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCode w) ↔ ConvexDecomposable n w) := by
  have hci : ∀ {k} (u : Fin k → Turn), compCode (compCode u) = u := fun u => by
    funext i; unfold compCode; cases u i <;> rfl
  have hrci : ∀ {k : ℕ} (u : Fin k → Turn), revCompCode (revCompCode u) = u := by
    intro k u; funext i; have hi_lt := i.2; unfold revCompCode
    have hi : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := by ext; dsimp; omega
    change flipTurn (flipTurn (u ⟨k - 1 - (k - 1 - i.1), by omega⟩)) = u i
    rw [hi]; cases u i <;> rfl
  have hc_imp : ∀ u : Fin (n - 2) → Turn, ConvexDecomposable n u → ConvexDecomposable n (compCode u) := by
    rintro u ⟨hn0, hev, P, hc, hd, hv⟩
    rcases relabel_edge_partition (reflPerm n) P hd hv with ⟨hd', hv'⟩
    exact ⟨hn0, hev, fun j => reflPerm n * P j, fun j => (convexTurningCode_refl _).trans (hc j ▸ rfl), hd', hv'⟩
  have hrc_imp : ∀ u : Fin (n - 2) → Turn, ConvexDecomposable n u → ConvexDecomposable n (revCompCode u) := by
    rintro u ⟨hn0, hev, P, hc, hd, hv⟩
    refine ⟨hn0, hev, fun j => P j * revOrderPerm n, fun j => (convexTurningCode_revOrder _).trans (hc j ▸ rfl),
      fun j₁ j₂ h => ?_, fun x y h => ?_⟩
    · dsimp only; rw [pathEdges_revOrder, pathEdges_revOrder]; exact hd h
    · rcases hv x y h with ⟨j, hj⟩; exact ⟨j, by dsimp only; rwa [pathEdges_revOrder]⟩
  have hcomp : ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w :=
    ⟨fun h => hci w ▸ hc_imp _ h, hc_imp w⟩
  have hrevComp : ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w :=
    ⟨fun h => hrci w ▸ hrc_imp _ h, hrc_imp w⟩
  have hrev_eq : revCode w = compCode (revCompCode w) := by
    funext i; unfold revCode compCode revCompCode; cases w _ <;> rfl
  have hrev : ConvexDecomposable n (revCode w) ↔ ConvexDecomposable n w := by
    rw [hrev_eq]
    exact ⟨fun h => hrevComp.mp (hci (revCompCode w) ▸ hc_imp _ h),
      fun h => hc_imp _ (hrevComp.mpr h)⟩
  exact ⟨hcomp, hrevComp, hrev⟩

/-! ### Section 2: Zigzag Uniqueness & Lemma N1 (`llrlParam`) -/

private lemma convexTurn_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {a b c : Fin m} (hab : a ≠ b) :
    convexTurn (f a) (f b) (f c) = convexTurn a b c := by
  unfold convexTurn
  change (if cycSub n (f b).1 (f a).1 < cycSub n (f c).1 (f a).1 then Turn.L else Turn.R) =
    (if cycSub m b.1 a.1 < cycSub m c.1 a.1 then Turn.L else Turn.R)
  have hfab : f a ≠ f b := fun h => hab (hf.injective h)
  have hiff : (cycSub n (f b).1 (f a).1 < cycSub n (f c).1 (f a).1) ↔
      (cycSub m b.1 a.1 < cycSub m c.1 a.1) := by
    rw [convex_ccw_triple_iff hfab, convex_ccw_triple_iff hab]; simp only [hf.lt_iff_lt]
  by_cases h : cycSub m b.1 a.1 < cycSub m c.1 a.1
  · rw [ite_true (hiff.mpr h), ite_true h]
  · rw [ite_false (mt hiff.mp h), ite_false h]

private lemma strictMono_fin_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  have hge : ∀ m : ℕ, (hm : m < k) → m ≤ (f ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (f ⟨m, by omega⟩).1 < (f ⟨m + 1, hm⟩).1 := hf (by rw [Fin.lt_def]; dsimp; omega)
      omega
  have hle : ∀ d : ℕ, ∀ i : Fin k, k - 1 - i.1 = d → (f i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      rintro ⟨i, hi⟩ hd; have := (f ⟨i, hi⟩).2; dsimp at hd ⊢; omega
    | succ d ih =>
      rintro ⟨i, hi⟩ hd
      dsimp at hd ⊢
      have hi1 : i + 1 < k := by omega
      have h1 := ih ⟨i + 1, hi1⟩ (by dsimp; omega)
      have h2 : (f ⟨i, hi⟩).1 < (f ⟨i + 1, hi1⟩).1 := hf (by rw [Fin.lt_def]; dsimp; omega)
      dsimp at h1; omega
  intro i; ext; exact le_antisymm (hle (k - 1 - i.1) i rfl) (hge i.1 i.2)

private def zigzagFun (n : ℕ) (s : Fin n) (t : Fin n) : Fin n :=
  ⟨if t.1 % 2 = 0 then (s.1 + n - t.1 / 2) % n else (s.1 + (t.1 + 1) / 2) % n,
   by have := s.2; split_ifs <;> exact Nat.mod_lt _ (by omega)⟩

private lemma zigzag_zero_eq {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hcode : convexTurningCode σ = zigzagCode n) :
    ∀ t : Fin n, σ t = zigzagFun n ⟨0, by omega⟩ t := by
  have hpos : ∀ t : Fin n, 0 < t.1 → 0 < (σ t).1 := by
    intro t ht
    have hne : σ t ≠ σ ⟨0, by omega⟩ := fun h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; omega
    rw [h0] at hne
    have hne' : (σ t).1 ≠ 0 := Fin.val_ne_of_ne hne
    omega
  have hstep : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ n - 2) →
      (if t % 2 = 1 then (σ ⟨t, by omega⟩).1 < (σ ⟨t + 1, by omega⟩).1
       else (σ ⟨t + 1, by omega⟩).1 < (σ ⟨t, by omega⟩).1) := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base =>
      intro _ht2
      rw [ite_true (show 1 % 2 = 1 from rfl)]
      have hc0 := congrFun hcode ⟨0, by omega⟩
      unfold convexTurningCode zigzagCode at hc0
      change convexTurn (σ ⟨0, _⟩) (σ ⟨1, _⟩) (σ ⟨2, _⟩) = (if 0 % 2 = 0 then Turn.L else Turn.R) at hc0
      rw [h0, ite_true rfl] at hc0
      unfold convexTurn at hc0
      have hs1 := (σ ⟨1, by omega⟩).2
      have hs2 := (σ ⟨2, by omega⟩).2
      have hlt1 : ((σ ⟨1, by omega⟩).1 + n - 0) % n = (σ ⟨1, by omega⟩).1 := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs1]
      have hlt2 : ((σ ⟨2, by omega⟩).1 + n - 0) % n = (σ ⟨2, by omega⟩).1 := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs2]
      change (if ((σ ⟨1, by omega⟩).1 + n - 0) % n < ((σ ⟨2, by omega⟩).1 + n - 0) % n
        then Turn.L else Turn.R) = Turn.L at hc0
      rw [hlt1, hlt2] at hc0
      by_cases h : (σ ⟨1, by omega⟩).1 < (σ ⟨2, by omega⟩).1
      · exact h
      · rw [ite_false h] at hc0; cases hc0
    | succ t ht1 ih =>
      intro ht2
      have ih' := ih (by omega)
      have hct := congrFun hcode ⟨t, by omega⟩
      unfold convexTurningCode zigzagCode convexTurn at hct
      set a := σ ⟨t, by omega⟩; set b := σ ⟨t + 1, by omega⟩; set c := σ ⟨t + 2, by omega⟩
      have hab_ne : a ≠ b := fun h => by have := σ.injective h; simp [Fin.ext_iff] at this
      have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne hab_ne
      have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) =
        (if t % 2 = 0 then Turn.L else Turn.R) at hct
      by_cases hpar : t % 2 = 1
      · rw [ite_true hpar] at ih'
        rw [ite_false (show ¬ (t % 2 = 0) by omega)] at hct
        rw [ite_false (show ¬ ((t + 1) % 2 = 1) by omega)]
        by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
        · rw [ite_true hccw] at hct; cases hct
        · have hnot := mt (convex_ccw_triple_iff hab_ne).mpr hccw
          simp only [Fin.lt_def] at hnot; omega
      · rw [ite_false hpar] at ih'
        rw [ite_true (show t % 2 = 0 by omega)] at hct
        rw [ite_true (show (t + 1) % 2 = 1 by omega)]
        by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
        · have hyes := (convex_ccw_triple_iff hab_ne).mp hccw
          simp only [Fin.lt_def] at hyes; omega
        · rw [ite_false hccw] at hct; cases hct
  have hstep2 : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ n - 3) →
      (if t % 2 = 1 then (σ ⟨t, by omega⟩).1 < (σ ⟨t + 2, by omega⟩).1
       else (σ ⟨t + 2, by omega⟩).1 < (σ ⟨t, by omega⟩).1) := by
    intro t ht1 ht2
    have h1 := hstep t ht1 (by omega)
    have hct := congrFun hcode ⟨t, by omega⟩
    unfold convexTurningCode zigzagCode convexTurn at hct
    set a := σ ⟨t, by omega⟩; set b := σ ⟨t + 1, by omega⟩; set c := σ ⟨t + 2, by omega⟩
    have hab_ne : a ≠ b := fun h => by have := σ.injective h; simp [Fin.ext_iff] at this
    have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne hab_ne
    have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
      have := σ.injective h; simp [Fin.ext_iff] at this
    have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by
      have := σ.injective h; simp [Fin.ext_iff] at this
    change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) =
      (if t % 2 = 0 then Turn.L else Turn.R) at hct
    by_cases hpar : t % 2 = 1
    · rw [ite_true hpar] at h1 ⊢
      rw [ite_false (show ¬ (t % 2 = 0) by omega)] at hct
      by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
      · rw [ite_true hccw] at hct; cases hct
      · have hnot := mt (convex_ccw_triple_iff hab_ne).mpr hccw
        simp only [Fin.lt_def] at hnot; omega
    · rw [ite_false hpar] at h1 ⊢
      rw [ite_true (show t % 2 = 0 by omega)] at hct
      by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
      · have hyes := (convex_ccw_triple_iff hab_ne).mp hccw
        simp only [Fin.lt_def] at hyes; omega
      · rw [ite_false hccw] at hct; cases hct
  let idx : Fin (n - 1) → Fin n := fun j =>
    let d := j.1 + 1
    ⟨if d ≤ n / 2 then 2 * d - 1 else 2 * (n - d),
      by have := j.2; dsimp only [d]; split_ifs <;> omega⟩
  let f : Fin (n - 1) → Fin (n - 1) := fun j =>
    ⟨(σ (idx j)).1 - 1, by
      have hj_lt := j.2
      have hgt : 0 < (idx j).1 := by dsimp [idx]; split_ifs <;> omega
      have := hpos (idx j) hgt
      have := (σ (idx j)).2
      omega⟩
  have hf_adj : ∀ r : ℕ, (hr : r + 1 < n - 1) → f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩ := by
    intro r hr
    rw [Fin.lt_def]
    change (σ (idx ⟨r, by omega⟩)).1 - 1 < (σ (idx ⟨r + 1, hr⟩)).1 - 1
    have hp_l : 0 < (σ (idx ⟨r, by omega⟩)).1 := hpos _ (by dsimp [idx]; split_ifs <;> omega)
    have hp_r : 0 < (σ (idx ⟨r + 1, hr⟩)).1 := hpos _ (by dsimp [idx]; split_ifs <;> omega)
    suffices hlt : (σ (idx ⟨r, by omega⟩)).1 < (σ (idx ⟨r + 1, hr⟩)).1 by omega
    by_cases h1 : r + 1 < n / 2
    · have e1 : idx ⟨r, by omega⟩ = ⟨2 * (r + 1) - 1, by omega⟩ := by
        ext; dsimp [idx]; rw [ite_true (by omega)]
      have e2 : idx ⟨r + 1, hr⟩ = ⟨2 * (r + 1) - 1 + 2, by omega⟩ := by
        ext; dsimp [idx]; rw [ite_true (by omega)]; omega
      rw [e1, e2]
      have hs := hstep2 (2 * (r + 1) - 1) (by omega) (by omega)
      rwa [ite_true (by omega)] at hs
    · by_cases h2 : r + 1 = n / 2
      · by_cases hn2 : n % 2 = 0
        · have e1 : idx ⟨r, by omega⟩ = ⟨n - 2 + 1, by omega⟩ := by
            ext; dsimp [idx]; rw [ite_true (by omega)]; omega
          have e2 : idx ⟨r + 1, hr⟩ = ⟨n - 2, by omega⟩ := by
            ext; dsimp [idx]; rw [ite_false (by omega)]; omega
          rw [e1, e2]
          have hs := hstep (n - 2) (by omega) (by omega)
          rwa [ite_false (by omega)] at hs
        · have e1 : idx ⟨r, by omega⟩ = ⟨n - 2, by omega⟩ := by
            ext; dsimp [idx]; rw [ite_true (by omega)]; omega
          have e2 : idx ⟨r + 1, hr⟩ = ⟨n - 2 + 1, by omega⟩ := by
            ext; dsimp [idx]; rw [ite_false (by omega)]; omega
          rw [e1, e2]
          have hs := hstep (n - 2) (by omega) (by omega)
          rwa [ite_true (by omega)] at hs
      · set t := 2 * (n - (r + 2))
        have e1 : idx ⟨r, by omega⟩ = ⟨t + 2, by omega⟩ := by
          ext; dsimp [idx, t]; rw [ite_false (by omega)]; omega
        have e2 : idx ⟨r + 1, hr⟩ = ⟨t, by omega⟩ := by
          ext; dsimp [idx, t]; rw [ite_false (by omega)]
        rw [e1, e2]
        have hs := hstep2 t (by omega) (by omega)
        rwa [ite_false (by omega)] at hs
  have hmono_add : ∀ (k : ℕ), 0 < k → ∀ (a : ℕ) (h : a + k < n - 1),
      f ⟨a, by omega⟩ < f ⟨a + k, h⟩ := by
    intro k hk0
    induction k, hk0 using Nat.le_induction with
    | base => intro a h; exact hf_adj a h
    | succ k _hk ih => intro a h; exact lt_trans (ih a (by omega)) (hf_adj (a + k) h)
  have hf_mono : StrictMono f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [Fin.lt_def] at hab; dsimp at hab
    have heq : (⟨b, hb⟩ : Fin (n - 1)) = ⟨a + (b - a), by omega⟩ := by ext; dsimp; omega
    rw [heq]
    exact hmono_add (b - a) (by omega) a (by omega)
  have hf_id := strictMono_fin_id hf_mono
  rintro ⟨t, ht_lt⟩
  by_cases ht0 : t = 0
  · subst ht0; rw [h0]; ext; simp [zigzagFun]
  · by_cases hpar : t % 2 = 0
    · let j : Fin (n - 1) := ⟨n - 1 - t / 2, by omega⟩
      have hj := congrArg Fin.val (hf_id j)
      dsimp only [f, j] at hj
      have hidx : idx ⟨n - 1 - t / 2, by omega⟩ = ⟨t, ht_lt⟩ := by
        ext; dsimp [idx]; rw [ite_false (by omega)]; omega
      rw [hidx] at hj
      have hp := hpos ⟨t, ht_lt⟩ (by dsimp; omega)
      ext; dsimp [zigzagFun]; rw [ite_true hpar, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · let j : Fin (n - 1) := ⟨(t - 1) / 2, by omega⟩
      have hj := congrArg Fin.val (hf_id j)
      dsimp only [f, j] at hj
      have hidx : idx ⟨(t - 1) / 2, by omega⟩ = ⟨t, ht_lt⟩ := by
        ext; dsimp [idx]; rw [ite_true (by omega)]; omega
      rw [hidx] at hj
      have hp := hpos ⟨t, ht_lt⟩ (by dsimp; omega)
      ext; dsimp [zigzagFun]; rw [ite_false hpar, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma eq_zigzagFun_of_convexTurningCode {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hcode : convexTurningCode π = zigzagCode n) :
    ∀ t : Fin n, π t = zigzagFun n (π ⟨0, by omega⟩) t := by
  set s := π ⟨0, by omega⟩
  have hs_lt := s.2
  let σ : Equiv.Perm (Fin n) := (rotPerm n s).symm * π
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, rotPerm_symm_apply_val]
    rw [Nat.add_sub_cancel_left, Nat.mod_self]
  have hσcode : convexTurningCode σ = zigzagCode n := by
    rw [convexTurningCode_rot_symm, hcode]
  have hz := zigzag_zero_eq hn σ hσ0 hσcode
  rintro ⟨t, ht_lt⟩
  have h1 : π ⟨t, ht_lt⟩ = rotPerm n s (σ ⟨t, ht_lt⟩) := by simp [σ]
  rw [h1, hz ⟨t, ht_lt⟩]
  ext; simp only [rotPerm_apply_val, zigzagFun]
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar, ite_true hpar, Nat.zero_add, Nat.mod_add_mod]
    have hcomm : n - t / 2 + s.1 = s.1 + n - t / 2 := by omega
    rw [hcomm]
  · rw [ite_false hpar, ite_false hpar, Nat.zero_add, Nat.mod_add_mod, Nat.add_comm]

private def zigzagInv (n : ℕ) (s : Fin n) (v : Fin n) : Fin n :=
  let d := (v.1 + n - s.1) % n
  ⟨if d = 0 then 0 else if d ≤ n / 2 then 2 * d - 1 else 2 * (n - d), by
    have hd : d < n := Nat.mod_lt _ (Nat.zero_lt_of_lt s.2)
    dsimp only [d]; split_ifs <;> omega⟩

private def zigzagPerm (n : ℕ) (s : Fin n) : Equiv.Perm (Fin n) where
  toFun := zigzagFun n s
  invFun := zigzagInv n s
  left_inv := by
    rintro ⟨t, ht_lt⟩
    rcases s with ⟨s, hs_lt⟩
    ext; simp only [zigzagFun, zigzagInv]
    by_cases ht : t % 2 = 0
    · set x := (s + n - t / 2) % n
      have hx_lt : x < n := Nat.mod_lt _ (by omega)
      have hx : x = if s + n - t / 2 < n then s + n - t / 2 else s + n - t / 2 - n :=
        mod_eq_if (by omega)
      change (let d := ((if t % 2 = 0 then x else (s + (t + 1) / 2) % n) + n - s) % n;
        if d = 0 then 0 else if d ≤ n / 2 then 2 * d - 1 else 2 * (n - d)) = t
      dsimp only
      rw [ite_true ht, mod_eq_if (show x + n - s < 2 * n by omega)]
      split_ifs at hx ⊢ <;> omega
    · set x := (s + (t + 1) / 2) % n
      have hx_lt : x < n := Nat.mod_lt _ (by omega)
      have hx : x = if s + (t + 1) / 2 < n then s + (t + 1) / 2 else s + (t + 1) / 2 - n :=
        mod_eq_if (by omega)
      change (let d := ((if t % 2 = 0 then (s + n - t / 2) % n else x) + n - s) % n;
        if d = 0 then 0 else if d ≤ n / 2 then 2 * d - 1 else 2 * (n - d)) = t
      dsimp only
      rw [ite_false ht, mod_eq_if (show x + n - s < 2 * n by omega)]
      split_ifs at hx ⊢ <;> omega
  right_inv := by
    rintro ⟨v, hv_lt⟩
    rcases s with ⟨s, hs_lt⟩
    ext; simp only [zigzagFun, zigzagInv]
    set d := (v + n - s) % n
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hd_eq : d = if v + n - s < n then v + n - s else v + n - s - n :=
      mod_eq_if (by omega)
    change (let x := if d = 0 then 0 else if d ≤ n / 2 then 2 * d - 1 else 2 * (n - d);
      if x % 2 = 0 then (s + n - x / 2) % n else (s + (x + 1) / 2) % n) = v
    dsimp only
    by_cases hd0 : d = 0
    · rw [ite_true hd0, ite_true rfl, Nat.zero_div, Nat.sub_zero, mod_eq_if (by omega)]
      split_ifs at hd_eq ⊢ <;> omega
    · rw [ite_false hd0]
      by_cases hdm : d ≤ n / 2
      · rw [ite_true hdm, ite_false (show ¬ ((2 * d - 1) % 2 = 0) by omega),
          show (2 * d - 1 + 1) / 2 = d by omega, mod_eq_if (by omega)]
        split_ifs at hd_eq ⊢ <;> omega
      · rw [ite_false hdm, ite_true (show (2 * (n - d)) % 2 = 0 by omega),
          show 2 * (n - d) / 2 = n - d by omega, mod_eq_if (by omega)]
        split_ifs at hd_eq ⊢ <;> omega

@[simp]
private lemma zigzagPerm_apply {n : ℕ} (s t : Fin n) :
    zigzagPerm n s t = zigzagFun n s t := rfl

private lemma zigzagPerm_eq_rot_zero {n : ℕ} (s : Fin n) :
    zigzagPerm n s = rotPerm n s * zigzagPerm n ⟨0, Nat.zero_lt_of_lt s.2⟩ := by
  rcases s with ⟨s, hs_lt⟩
  ext ⟨t, ht_lt⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, zigzagPerm_apply, rotPerm_apply_val,
    zigzagFun]
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar, ite_true hpar, Nat.zero_add, Nat.mod_add_mod]
    have hcomm : s + n - t / 2 = n - t / 2 + s := by omega
    rw [hcomm]
  · rw [ite_false hpar, ite_false hpar, Nat.zero_add, Nat.mod_add_mod, Nat.add_comm]

private lemma convexTurningCode_zigzagPerm {n : ℕ} (hn : 3 ≤ n) (s : Fin n) :
    convexTurningCode (zigzagPerm n s) = zigzagCode n := by
  rw [zigzagPerm_eq_rot_zero, convexTurningCode_rot]
  funext ⟨i, hi_lt⟩
  unfold convexTurningCode zigzagCode
  simp only [zigzagPerm_apply]
  let z0 := zigzagPerm n ⟨0, by omega⟩
  let a : Fin n := z0 ⟨i, by omega⟩
  let b : Fin n := z0 ⟨i + 1, by omega⟩
  let c : Fin n := z0 ⟨i + 2, by omega⟩
  have hab : a ≠ b := fun h => by have := z0.injective h; simp [Fin.ext_iff] at this
  change convexTurn a b c = (if i % 2 = 0 then Turn.L else Turn.R)
  unfold convexTurn
  change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) =
    (if i % 2 = 0 then Turn.L else Turn.R)
  by_cases hpar : i % 2 = 0
  · have hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1 := by
      rw [convex_ccw_triple_iff hab]
      simp only [Fin.lt_def, a, b, c, z0, zigzagPerm_apply, zigzagFun, Nat.zero_add]
      rw [ite_true hpar, ite_false (show ¬ ((i + 1) % 2 = 0) by omega),
        ite_true (show (i + 2) % 2 = 0 by omega),
        mod_eq_if (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
    rw [ite_true hccw, ite_true hpar]
  · have hnot : ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
      rw [convex_ccw_triple_iff hab]
      simp only [Fin.lt_def, a, b, c, z0, zigzagPerm_apply, zigzagFun, Nat.zero_add]
      rw [ite_false hpar, ite_true (show (i + 1) % 2 = 0 by omega),
        ite_false (show ¬ ((i + 2) % 2 = 0) by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ite_false hnot, ite_false hpar]

private def liftZeroFun (n : ℕ) (hn : 1 ≤ n) (f : Fin (n - 1) → Fin (n - 1)) (k : Fin n) :
    Fin n :=
  ⟨if hk : k.1 = 0 then 0 else (f ⟨k.1 - 1, by have := k.2; omega⟩).1 + 1, by
    by_cases hk : k.1 = 0
    · simp [hk]; omega
    · simp [hk]; have := (f ⟨k.1 - 1, by have := k.2; omega⟩).2; omega⟩

private def liftZeroAt (n : ℕ) (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (n - 1))) :
    Equiv.Perm (Fin n) where
  toFun := liftZeroFun n hn τ
  invFun := liftZeroFun n hn τ.symm
  left_inv := by
    rintro ⟨k, hk_lt⟩; ext; simp only [liftZeroFun]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]
      have hne : ¬ ((τ ⟨k - 1, by omega⟩).1 + 1 = 0) := by omega
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(τ ⟨k - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin (n - 1)) =
          τ ⟨k - 1, by omega⟩ := by ext; dsimp
      rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
  right_inv := by
    rintro ⟨v, hv_lt⟩; ext; simp only [liftZeroFun]
    by_cases hv : v = 0
    · subst hv; simp
    · simp only [hv, ↓reduceDIte]
      have hne : ¬ ((τ.symm ⟨v - 1, by omega⟩).1 + 1 = 0) := by omega
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(τ.symm ⟨v - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin (n - 1)) =
          τ.symm ⟨v - 1, by omega⟩ := by ext; dsimp
      rw [hsub, Equiv.apply_symm_apply]; dsimp; omega

private lemma liftZeroAt_zero {n : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (n - 1)))
    (h0 : 0 < n) :
    liftZeroAt n hn τ ⟨0, h0⟩ = ⟨0, h0⟩ := by
  ext; simp [liftZeroAt, liftZeroFun]

private lemma liftZeroAt_succ {n : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (n - 1)))
    (u : Fin (n - 1)) (hu1 : u.1 + 1 < n) :
    liftZeroAt n hn τ ⟨u.1 + 1, hu1⟩ =
      ⟨(τ u).1 + 1, by have := (τ u).2; omega⟩ := by
  rcases u with ⟨u, hu⟩
  ext; simp only [liftZeroAt, Equiv.coe_fn_mk, liftZeroFun]
  have hne : ¬ (u + 1 = 0) := by omega
  simp only [hne, ↓reduceDIte]
  have heq : (⟨u + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨u, hu⟩ := rfl
  rw [heq]

/-- Lemma N1 closed-form path `P_{i, d}` on `Fin (2 * m)` for `llrlCode m`. -/
private def llrlParam (m : ℕ) (hm : 2 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) : Equiv.Perm (Fin (2 * m)) :=
  rotPerm (2 * m) i * liftZeroAt (2 * m) (by omega) (zigzagPerm (2 * m - 1) ⟨d - 1, by omega⟩)

private lemma convexTurningCode_llrlParam {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) :
    convexTurningCode (llrlParam m (by omega) i d hd1 hd2) = llrlCode m := by
  unfold llrlParam
  rw [convexTurningCode_rot]
  set τ := zigzagPerm (2 * m - 1) ⟨d - 1, by omega⟩
  funext ⟨idx, hidx_lt⟩
  by_cases h0 : idx = 0
  · subst h0
    unfold convexTurningCode llrlCode
    dsimp only
    rw [ite_true rfl]
    rw [liftZeroAt_zero, liftZeroAt_succ (u := ⟨0, by omega⟩)]
    have heq2 : (⟨0 + 2, _⟩ : Fin (2 * m)) = ⟨1 + 1, by omega⟩ := rfl
    rw [heq2, liftZeroAt_succ (u := ⟨1, by omega⟩)]
    have v1 : (⟨(τ ⟨0, by omega⟩).1 + 1, by have := (τ ⟨0, by omega⟩).2; omega⟩ : Fin (2 * m)) =
        ⟨d, by omega⟩ := by
      ext; simp only [τ, zigzagPerm_apply, zigzagFun, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have v2 : (⟨(τ ⟨1, by omega⟩).1 + 1, by have := (τ ⟨1, by omega⟩).2; omega⟩ : Fin (2 * m)) =
        ⟨d + 1, by omega⟩ := by
      ext; simp only [τ, zigzagPerm_apply, zigzagFun]
      rw [ite_false (show ¬ ((1 : ℕ) % 2 = 0) by omega),
        show (1 + 1) / 2 = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [v1, v2]
    unfold convexTurn
    change (if cycSub (2 * m) d 0 < cycSub (2 * m) (d + 1) 0 then Turn.L else Turn.R) = Turn.L
    have hab : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨d, by omega⟩ := fun h => by
      simp [Fin.ext_iff] at h; omega
    have hccw : cycSub (2 * m) d 0 < cycSub (2 * m) (d + 1) 0 := by
      rw [convex_ccw_triple_iff (a := ⟨0, by omega⟩) (b := ⟨d, by omega⟩) (c := ⟨d + 1, by omega⟩) hab]
      simp only [Fin.lt_def]; omega
    rw [ite_true hccw]
  · let j : Fin (2 * m - 3) := ⟨idx - 1, by omega⟩
    let succEmb : Fin (2 * m - 1) → Fin (2 * m) := fun u => ⟨u.1 + 1, by have := u.2; omega⟩
    have hmono : StrictMono succEmb := fun x y hxy => by
      rw [Fin.lt_def] at hxy ⊢; dsimp [succEmb]; omega
    unfold convexTurningCode llrlCode
    dsimp only
    rw [ite_false h0]
    have i0 : (⟨idx, by omega⟩ : Fin (2 * m)) = ⟨j.1 + 1, by omega⟩ := by ext; dsimp [j]; omega
    have i1 : (⟨idx + 1, by omega⟩ : Fin (2 * m)) = ⟨(j.1 + 1) + 1, by omega⟩ := by ext; dsimp [j]; omega
    have i2 : (⟨idx + 2, by omega⟩ : Fin (2 * m)) = ⟨(j.1 + 2) + 1, by omega⟩ := by ext; dsimp [j]; omega
    rw [i0, i1, i2,
      liftZeroAt_succ (u := ⟨j.1, by omega⟩),
      liftZeroAt_succ (u := ⟨j.1 + 1, by omega⟩),
      liftZeroAt_succ (u := ⟨j.1 + 2, by omega⟩)]
    change convexTurn (succEmb (τ ⟨j.1, by omega⟩)) (succEmb (τ ⟨j.1 + 1, by omega⟩))
      (succEmb (τ ⟨j.1 + 2, by omega⟩)) = _
    have hτ_ne : τ ⟨j.1, by omega⟩ ≠ τ ⟨j.1 + 1, by omega⟩ := fun h => by
      have := τ.injective h; simp [Fin.ext_iff] at this
    rw [convexTurn_strictMono hmono hτ_ne]
    have hz := congrFun (convexTurningCode_zigzagPerm (n := 2 * m - 1) (by omega) ⟨d - 1, by omega⟩) j
    unfold convexTurningCode zigzagCode at hz
    dsimp only [j] at hz
    rw [hz]
    by_cases hpar : (idx - 1) % 2 = 0
    · rw [ite_true hpar, ite_true (by omega)]
    · rw [ite_false hpar, ite_false (by omega)]

private lemma eq_llrlParam_of_convexTurningCode {m : ℕ} (hm : 3 ≤ m)
    (π : Equiv.Perm (Fin (2 * m))) (hcode : convexTurningCode π = llrlCode m) :
    ∃ (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2),
      π = llrlParam m (by omega) (π ⟨0, by omega⟩) d hd1 hd2 := by
  set i0 := π ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin (2 * m)) := (rotPerm (2 * m) i0).symm * π
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, rotPerm_symm_apply_val]
    rw [Nat.add_sub_cancel_left, Nat.mod_self]
  have hσcode : convexTurningCode σ = llrlCode m := by
    rw [convexTurningCode_rot_symm, hcode]
  have hpos : ∀ t : Fin (2 * m), 0 < t.1 → 0 < (σ t).1 := by
    intro t ht
    have hne : σ t ≠ σ ⟨0, by omega⟩ := fun h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; omega
    rw [hσ0] at hne
    have := Fin.val_ne_of_ne hne; dsimp at this; omega
  have hpos_symm : ∀ v : Fin (2 * m), 0 < v.1 → 0 < (σ.symm v).1 := by
    intro v hv
    by_contra h0
    have heq : σ.symm v = ⟨0, by omega⟩ := by ext; dsimp; omega
    have hv0 : v = σ ⟨0, by omega⟩ := by rw [← heq]; simp
    rw [hσ0] at hv0; simp [Fin.ext_iff] at hv0; omega
  let τ : Equiv.Perm (Fin (2 * m - 1)) :=
    { toFun := fun u => ⟨(σ ⟨u.1 + 1, by have := u.2; omega⟩).1 - 1, by
        have hu := u.2
        have := hpos ⟨u.1 + 1, by omega⟩ (by dsimp; omega)
        have := (σ ⟨u.1 + 1, by omega⟩).2; omega⟩
      invFun := fun w => ⟨(σ.symm ⟨w.1 + 1, by have := w.2; omega⟩).1 - 1, by
        have hw := w.2
        have := hpos_symm ⟨w.1 + 1, by omega⟩ (by dsimp; omega)
        have := (σ.symm ⟨w.1 + 1, by omega⟩).2; omega⟩
      left_inv := by
        rintro ⟨u, hu⟩; ext; dsimp
        have hp := hpos ⟨u + 1, by omega⟩ (by dsimp; omega)
        have hs := (σ ⟨u + 1, by omega⟩).2
        have hsub : (⟨(σ ⟨u + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin (2 * m)) =
            σ ⟨u + 1, by omega⟩ := by ext; dsimp; omega
        rw [hsub, Equiv.symm_apply_apply]; rfl
      right_inv := by
        rintro ⟨w, hw⟩; ext; dsimp
        have hp := hpos_symm ⟨w + 1, by omega⟩ (by dsimp; omega)
        have hs := (σ.symm ⟨w + 1, by omega⟩).2
        have hsub : (⟨(σ.symm ⟨w + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin (2 * m)) =
            σ.symm ⟨w + 1, by omega⟩ := by ext; dsimp; omega
        rw [hsub, Equiv.apply_symm_apply]; rfl }
  let succEmb : Fin (2 * m - 1) → Fin (2 * m) := fun u => ⟨u.1 + 1, by have := u.2; omega⟩
  have hmono : StrictMono succEmb := fun x y hxy => by
    rw [Fin.lt_def] at hxy ⊢; dsimp [succEmb]; omega
  have hσ_succ : ∀ u : Fin (2 * m - 1), σ ⟨u.1 + 1, by have := u.2; omega⟩ = succEmb (τ u) := by
    rintro ⟨u, hu⟩; ext; dsimp [succEmb, τ]
    have := hpos ⟨u + 1, by omega⟩ (by dsimp; omega); omega
  have hτcode : convexTurningCode τ = zigzagCode (2 * m - 1) := by
    funext ⟨j, hj_lt⟩
    have hj := congrFun hσcode ⟨j + 1, by omega⟩
    unfold convexTurningCode llrlCode at hj
    dsimp only at hj
    rw [ite_false (by omega)] at hj
    have hτ_ne : τ ⟨j, by omega⟩ ≠ τ ⟨j + 1, by omega⟩ := fun h => by
      have := τ.injective h; simp [Fin.ext_iff] at this
    rw [hσ_succ ⟨j, by omega⟩, hσ_succ ⟨j + 1, by omega⟩, hσ_succ ⟨j + 2, by omega⟩,
      convexTurn_strictMono hmono hτ_ne] at hj
    unfold convexTurningCode zigzagCode
    dsimp only
    rw [hj]
    by_cases hpar : j % 2 = 0
    · rw [ite_true hpar, ite_true (by omega)]
    · rw [ite_false hpar, ite_false (by omega)]
  have hτ_eq := eq_zigzagFun_of_convexTurningCode (by omega) τ hτcode
  set d := (σ ⟨1, by omega⟩).1
  have hd1 : 1 ≤ d := hpos ⟨1, by omega⟩ (by dsimp; omega)
  have hd_lt : d < 2 * m := (σ ⟨1, by omega⟩).2
  have hτ0 : τ ⟨0, by omega⟩ = ⟨d - 1, by omega⟩ := by ext; dsimp [τ, d]
  have hd2 : d ≤ 2 * m - 2 := by
    by_contra hbad
    have hd_max : d = 2 * m - 1 := by omega
    have hc0 := congrFun hσcode ⟨0, by omega⟩
    unfold convexTurningCode llrlCode at hc0
    dsimp only at hc0
    rw [ite_true rfl] at hc0
    have hσ2 : σ ⟨0 + 2, by omega⟩ = ⟨1, by omega⟩ := by
      have hs2 := hσ_succ ⟨1, by omega⟩
      have ht1 := hτ_eq ⟨1, by omega⟩
      rw [hτ0] at ht1
      have heq2 : (⟨0 + 2, by omega⟩ : Fin (2 * m)) = ⟨1 + 1, by omega⟩ := rfl
      rw [heq2, hs2, ht1]
      ext; dsimp only [succEmb, zigzagFun]
      rw [ite_false (show ¬ ((1 : ℕ) % 2 = 0) by omega), hd_max,
        show 2 * m - 1 - 1 + (1 + 1) / 2 = 2 * m - 1 by omega, Nat.mod_self]
    rw [hσ0, hσ2] at hc0
    unfold convexTurn at hc0
    change (if cycSub (2 * m) d 0 < cycSub (2 * m) 1 0 then Turn.L else Turn.R) = Turn.L at hc0
    have hab0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨d, by omega⟩ := fun h => by
      simp [Fin.ext_iff] at h; omega
    have hnot : ¬ (cycSub (2 * m) d 0 < cycSub (2 * m) 1 0) := by
      rw [convex_ccw_triple_iff (a := ⟨0, by omega⟩) (b := ⟨d, by omega⟩) (c := ⟨1, by omega⟩) hab0]
      simp only [Fin.lt_def]; omega
    rw [ite_false hnot] at hc0; cases hc0
  refine ⟨d, hd1, hd2, ?_⟩
  ext ⟨k, hk_lt⟩
  have hπk : π ⟨k, hk_lt⟩ = rotPerm (2 * m) i0 (σ ⟨k, hk_lt⟩) := by simp [σ]
  rw [hπk]
  unfold llrlParam
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  change (rotPerm (2 * m) i0 (σ ⟨k, hk_lt⟩)).1 = (rotPerm (2 * m) i0 _).1
  congr 2
  by_cases hk0 : k = 0
  · subst hk0; rw [hσ0, liftZeroAt_zero]
  · have hk_eq : (⟨k, hk_lt⟩ : Fin (2 * m)) = ⟨(k - 1) + 1, by omega⟩ := by ext; dsimp; omega
    rw [hk_eq, hσ_succ ⟨k - 1, by omega⟩, hτ_eq ⟨k - 1, by omega⟩, hτ0,
      liftZeroAt_succ (u := ⟨k - 1, by omega⟩)]
    rfl

/-! ### Section 3: Lemmas N2–N6 & All-Even-`n` Boundary Near-Zigzag Obstruction -/

private def shFin {n : ℕ} (s : Fin n) (c : ℕ) : Fin n :=
  ⟨(s.1 + c) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt s.2)⟩

private lemma shFin_zero {n : ℕ} (s : Fin n) : shFin s 0 = s := by
  ext; dsimp [shFin]; exact Nat.mod_eq_of_lt s.2

private lemma shFin_add {n : ℕ} (s : Fin n) (a b : ℕ) :
    shFin (shFin s a) b = shFin s (a + b) := by
  ext; dsimp [shFin]; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma shFin_mod {n : ℕ} (s : Fin n) (a : ℕ) :
    shFin s (a % n) = shFin s a := by
  ext; dsimp [shFin]; rw [Nat.add_mod_mod]

private lemma shFin_inj {n : ℕ} (s : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : shFin s a = shFin s b) : a = b := by
  have hs := s.2
  have hv := congrArg Fin.val h
  dsimp [shFin] at hv
  rw [mod_eq_if (by omega), mod_eq_if (by omega)] at hv
  split_ifs at hv <;> omega

private lemma shFin_left_inj {n : ℕ} {s₁ s₂ : Fin n} (c : ℕ)
    (h : shFin s₁ c = shFin s₂ c) : s₁ = s₂ := by
  have hs1 := s₁.2; have hs2 := s₂.2
  have h1 : shFin s₁ (c % n) = shFin s₂ (c % n) := by rwa [shFin_mod, shFin_mod]
  set r := c % n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have hv := congrArg Fin.val h1
  dsimp [shFin] at hv
  rw [mod_eq_if (by omega), mod_eq_if (by omega)] at hv
  ext; split_ifs at hv <;> omega

private lemma cycSub_shFin {n : ℕ} (s : Fin n) {a b : ℕ} (hb : b < n) (ha : a < n) :
    cycSub n (shFin s b).1 (shFin s a).1 = cycSub n b a := by
  dsimp [shFin]
  rw [Nat.add_comm s.1 b, Nat.add_comm s.1 a]
  exact cycSub_shift hb ha

private def uVal (m d t : ℕ) : ℕ :=
  if t % 2 = 0 then (d - 1 + (2 * m - 1) - t / 2) % (2 * m - 1)
  else (d - 1 + (t + 1) / 2) % (2 * m - 1)

private lemma uVal_lt {m d t : ℕ} (hm : 1 ≤ m) : uVal m d t < 2 * m - 1 := by
  unfold uVal; split_ifs <;> exact Nat.mod_lt _ (by omega)

private lemma llrlParam_zero {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) (h0 : 0 < 2 * m) :
    llrlParam m hm i d hd1 hd2 ⟨0, h0⟩ = i := by
  unfold llrlParam
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftZeroAt_zero]
  ext; simp only [rotPerm_apply_val, Nat.zero_add, Nat.mod_eq_of_lt i.2]

private lemma llrlParam_pos {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * m) :
    llrlParam m hm i d hd1 hd2 ⟨k, hk2⟩ = shFin i (uVal m d (k - 1) + 1) := by
  unfold llrlParam
  have hk_eq : (⟨k, hk2⟩ : Fin (2 * m)) = ⟨(k - 1) + 1, by omega⟩ := by ext; dsimp; omega
  rw [hk_eq]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [liftZeroAt_succ (by omega) _ ⟨k - 1, by omega⟩ (by omega)]
  ext; simp only [rotPerm_apply_val, shFin, zigzagPerm_apply, zigzagFun, uVal]
  rw [Nat.add_comm i.1]

/-- Lemma N2 core: exact step residues of `llrlParam` at `k = 0`, odd `k`, and even `k`. -/
private lemma llrlParam_step {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {k : ℕ} (hk : k + 1 < 2 * m) :
    let P := llrlParam m (by omega) i d hd1 hd2
    cycSub (2 * m) (P ⟨k + 1, hk⟩).1 (P ⟨k, by omega⟩).1 =
      if k = 0 then d
      else if k % 2 = 1 then
        (if uVal m d (k - 1) + k < 2 * m - 1 then k else k + 1)
      else
        (if k ≤ uVal m d (k - 1) then 2 * m - k else 2 * m - 1 - k) := by
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_true rfl, llrlParam_zero (by omega) i d hd1 hd2 (by omega),
      llrlParam_pos (by omega) i d hd1 hd2 (by omega) hk]
    have hu0 : uVal m d 0 + 1 = d := by
      unfold uVal; rw [ite_true rfl, Nat.zero_div, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hu0]
    have h0_eq : cycSub (2 * m) (shFin i d).1 i.1 = cycSub (2 * m) (shFin i d).1 (shFin i 0).1 := by
      rw [shFin_zero]
    rw [h0_eq, cycSub_shFin i (by omega) (by omega),
      cycSub_eq_if (by omega) (by omega), ite_true (by omega), Nat.sub_zero]
  · rw [ite_false hk0,
      llrlParam_pos (by omega) i d hd1 hd2 (by omega) hk,
      llrlParam_pos (by omega) i d hd1 hd2 (by omega) (by omega)]
    have hu_prev := uVal_lt (m := m) (d := d) (t := k - 1) (by omega)
    have hu_curr := uVal_lt (m := m) (d := d) (t := k) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, cycSub_shFin i (by omega) (by omega)]
    set N := 2 * m - 1
    by_cases hodd : k % 2 = 1
    · rw [ite_true hodd]
      have hmod : (uVal m d (k - 1) + k) % N = uVal m d k := by
        unfold uVal
        rw [ite_true (show (k - 1) % 2 = 0 by omega), ite_false (show ¬ (k % 2 = 0) by omega),
          Nat.mod_add_mod]
        have hsum : d - 1 + N - (k - 1) / 2 + k = d - 1 + (k + 1) / 2 + N := by omega
        rw [hsum, Nat.add_mod_right]
      have hexp := mod_eq_if (x := uVal m d (k - 1) + k) (n := N) (by omega)
      rw [hmod] at hexp
      rw [cycSub_eq_if (by omega) (by omega)]
      by_cases hlt : uVal m d (k - 1) + k < N
      · rw [ite_true hlt] at hexp ⊢; rw [ite_true (by omega)]; omega
      · rw [ite_false hlt] at hexp ⊢; rw [ite_false (by omega)]; omega
    · rw [ite_false hodd]
      have hmod : (uVal m d k + k) % N = uVal m d (k - 1) := by
        unfold uVal
        rw [ite_true (show k % 2 = 0 by omega), ite_false (show ¬ ((k - 1) % 2 = 0) by omega),
          Nat.mod_add_mod]
        have hsum : d - 1 + N - k / 2 + k = d - 1 + (k - 1 + 1) / 2 + N := by omega
        rw [hsum, Nat.add_mod_right]
      have hexp := mod_eq_if (x := uVal m d k + k) (n := N) (by omega)
      rw [hmod] at hexp
      rw [cycSub_eq_if (by omega) (by omega)]
      by_cases hle : k ≤ uVal m d (k - 1)
      · have hlt : uVal m d k + k < N := by split_ifs at hexp <;> omega
        rw [ite_true hlt] at hexp
        rw [ite_true hle, ite_false (by omega)]; omega
      · have hge : ¬ (uVal m d k + k < N) := by split_ifs at hexp <;> omega
        rw [ite_false hge] at hexp
        rw [ite_false hle, ite_true (by omega)]; omega

/-- Every length-1 step in `llrlParam` occurs at `k ∈ {0, 1, 2m - 2}` and is CCW (`+1`). -/
private lemma llrlParam_len1_cases {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {k : ℕ} (hk : k + 1 < 2 * m)
    {s : Fin (2 * m)}
    (he : s(llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩,
            llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩) = s(s, shFin s 1)) :
    (k = 0 ∨ k = 1 ∨ k = 2 * m - 2) ∧
    llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩ = s ∧
    llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s 1 := by
  set P := llrlParam m (by omega) i d hd1 hd2
  have hstep := llrlParam_step hm i d hd1 hd2 hk
  dsimp only at hstep
  change cycSub (2 * m) (P ⟨k + 1, hk⟩).1 (P ⟨k, _⟩).1 = _ at hstep
  have h_s1 : cycSub (2 * m) (shFin s 1).1 s.1 = 1 := by
    have := cycSub_shFin s (b := 1) (a := 0) (by omega) (by omega)
    rw [shFin_zero] at this
    rw [this, cycSub_eq_if (by omega) (by omega), ite_true (by omega), Nat.sub_zero]
  have h_s1_rev : cycSub (2 * m) s.1 (shFin s 1).1 = 2 * m - 1 := by
    have hne : s.1 ≠ (shFin s 1).1 := fun h => by
      have := h_s1; rw [← h, cycSub_eq_if s.2 s.2, ite_true (le_refl _)] at this; omega
    rw [cycSub_swap (shFin s 1).2 s.2 hne, h_s1]
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨?_, h1, h2⟩
    rw [h1, h2, h_s1] at hstep
    split_ifs at hstep <;> omega
  · exfalso
    rw [h1, h2, h_s1_rev] at hstep
    split_ifs at hstep <;> omega

/-- Every length-2 step in `llrlParam` occurs at `k = 0`, `k = 2` (CW), `k = 2m - 3` (CW),
or `k = 2m - 2` (CCW). -/
private lemma llrlParam_len2_cases {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {k : ℕ} (hk : k + 1 < 2 * m)
    {s : Fin (2 * m)}
    (he : s(llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩,
            llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩) =
          s(shFin s (2 * m - 1), shFin s 1)) :
    (k = 0 ∧ ((llrlParam m (by omega) i d hd1 hd2 ⟨0, by omega⟩ = shFin s (2 * m - 1) ∧
               llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s 1) ∨
              (llrlParam m (by omega) i d hd1 hd2 ⟨0, by omega⟩ = shFin s 1 ∧
               llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s (2 * m - 1)))) ∨
    (k = 2 ∧ llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩ = shFin s 1 ∧
      llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s (2 * m - 1)) ∨
    (k = 2 * m - 3 ∧ llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩ = shFin s 1 ∧
      llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s (2 * m - 1)) ∨
    (k = 2 * m - 2 ∧ llrlParam m (by omega) i d hd1 hd2 ⟨k, by omega⟩ = shFin s (2 * m - 1) ∧
      llrlParam m (by omega) i d hd1 hd2 ⟨k + 1, hk⟩ = shFin s 1) := by
  set P := llrlParam m (by omega) i d hd1 hd2
  have hstep := llrlParam_step hm i d hd1 hd2 hk
  dsimp only at hstep
  change cycSub (2 * m) (P ⟨k + 1, hk⟩).1 (P ⟨k, _⟩).1 = _ at hstep
  have hu_lt := uVal_lt (m := m) (d := d) (t := k - 1) (by omega)
  have hk1_u : k = 1 → uVal m d (k - 1) < 2 * m - 2 := by
    rintro rfl; unfold uVal
    rw [ite_true rfl, Nat.zero_div, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have h_ccw : cycSub (2 * m) (shFin s 1).1 (shFin s (2 * m - 1)).1 = 2 := by
    rw [cycSub_shFin s (by omega) (by omega), cycSub_eq_if (by omega) (by omega),
      ite_false (by omega)]; omega
  have h_cw : cycSub (2 * m) (shFin s (2 * m - 1)).1 (shFin s 1).1 = 2 * m - 2 := by
    rw [cycSub_shFin s (by omega) (by omega), cycSub_eq_if (by omega) (by omega),
      ite_true (by omega)]; omega
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' := hstep; rw [h1, h2, h_ccw] at h2'
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩
    · have hk_last : k = 2 * m - 2 := by split_ifs at h2' <;> omega
      exact Or.inr (Or.inr (Or.inr ⟨hk_last, h1, h2⟩))
  · have h2' := hstep; rw [h1, h2, h_cw] at h2'
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩
    · have hk_cases : k = 2 ∨ k = 2 * m - 3 := by split_ifs at h2' <;> omega
      rcases hk_cases with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))

private lemma pathEdge_inj {n : ℕ} (π : Equiv.Perm (Fin n)) {i₁ i₂ : Fin (n - 1)}
    (h : s(π ⟨i₁.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i₁.2)⟩,
           π ⟨i₁.1 + 1, Nat.add_lt_of_lt_sub i₁.2⟩) =
         s(π ⟨i₂.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i₂.2)⟩,
           π ⟨i₂.1 + 1, Nat.add_lt_of_lt_sub i₂.2⟩)) : i₁ = i₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := π.injective h1; simp [Fin.ext_iff] at this; exact Fin.ext this
  · have e1 := π.injective h1; have e2 := π.injective h2
    simp [Fin.ext_iff] at e1 e2; omega

/-- Lemma N3: In any decomposition of `K_{2m}` into `m` spanning paths, the `2m` path endpoints
biject onto `Fin (2 * m)`, and there exists `s` that is a path start while `s + 1` is a path end. -/
private lemma decomp_endpoints_and_transition {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Equiv.Perm (Fin (2 * m)))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (pathEdges (P j₁)) (pathEdges (P j₂)))
    (hcov : ∀ u v : Fin (2 * m), u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j)) :
    let ep : Fin m × Bool → Fin (2 * m) := fun p =>
      if p.2 then P p.1 ⟨2 * m - 1, by omega⟩ else P p.1 ⟨0, by omega⟩
    Function.Bijective ep ∧
    ∃ s : Fin (2 * m),
      (∃ j, P j ⟨0, by omega⟩ = s) ∧ (∃ j, P j ⟨2 * m - 1, by omega⟩ = shFin s 1) := by
  intro ep
  let Umb : Finset (Fin m × Bool) :=
    (Finset.univ : Finset (Fin m)) ×ˢ ({false, true} : Finset Bool)
  have hUmb_mem : ∀ q : Fin m × Bool, q ∈ Umb :=
    fun ⟨j, b⟩ => Finset.mem_product.mpr ⟨Finset.mem_univ j, by dsimp; cases b <;> decide⟩
  have hUmb_card : Umb.card = 2 * m := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    change m * 2 = 2 * m; omega
  have hep_surj : Function.Surjective ep := by
    intro v
    by_contra hnone
    have hnot : ∀ j : Fin m, P j ⟨0, by omega⟩ ≠ v ∧ P j ⟨2 * m - 1, by omega⟩ ≠ v := by
      intro j
      refine ⟨fun h => hnone ⟨(j, false), by simpa [ep] using h⟩,
              fun h => hnone ⟨(j, true), by simpa [ep] using h⟩⟩
    let edgeOf : Fin m × Fin (2 * m - 1) → Sym2 (Fin (2 * m)) := fun p =>
      s(P p.1 ⟨p.2.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub p.2.2)⟩,
        P p.1 ⟨p.2.1 + 1, Nat.add_lt_of_lt_sub p.2.2⟩)
    have hedge_inj : Function.Injective edgeOf := by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      have hmem1 : edgeOf (j₁, i₁) ∈ pathEdges (P j₁) := Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
      have hmem2 : edgeOf (j₁, i₁) ∈ pathEdges (P j₂) := by
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
      have hj : j₁ = j₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hmem1 hmem2
      subst hj
      exact Prod.ext rfl (pathEdge_inj (P j₁) heq)
    let incEdges : Finset (Sym2 (Fin (2 * m))) := (Finset.univ.erase v).image (fun u => s(v, u))
    have hinc_card : incEdges.card = 2 * m - 1 := by
      have hinj : Set.InjOn (fun u : Fin (2 * m) => s(v, u)) (Finset.univ.erase v : Set _) := by
        intro u₁ hu₁ u₂ _ h
        have hv1 : u₁ ≠ v := (Finset.mem_erase.mp hu₁).1
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact False.elim (hv1 rfl)
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    let Sv : Finset (Fin m × Fin (2 * m - 1)) :=
      ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin (2 * m - 1)))).filter
        (fun p => edgeOf p ∈ incEdges)
    have hSv_img : Sv.image edgeOf = incEdges := by
      ext e
      simp only [Sv, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        have huv : v ≠ u := fun h => (Finset.mem_erase.mp hu).1 h.symm
        rcases hcov v u huv with ⟨j, hj⟩
        rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
        exact ⟨(j, i), by rw [show edgeOf (j, i) = s(v, u) from hi]; exact he, hi⟩
    have hSv_card1 : Sv.card = 2 * m - 1 := by
      have := Finset.card_image_of_injective Sv hedge_inj
      rw [hSv_img, hinc_card] at this
      exact this.symm
    have hk_mid : ∀ j : Fin m, 1 ≤ ((P j).symm v).1 ∧ ((P j).symm v).1 ≤ 2 * m - 2 := by
      intro j
      have h0 := (hnot j).1; have hlast := (hnot j).2
      have hk_lt := ((P j).symm v).2
      have hk_ne0 : ((P j).symm v).1 ≠ 0 := fun h => h0 (by
        have heq : (P j).symm v = ⟨0, by omega⟩ := Fin.ext h
        rw [← heq]; simp)
      have hk_nelast : ((P j).symm v).1 ≠ 2 * m - 1 := fun h => hlast (by
        have heq : (P j).symm v = ⟨2 * m - 1, by omega⟩ := Fin.ext h
        rw [← heq]; simp)
      omega
    let Ψ : Fin m × Bool → Fin m × Fin (2 * m - 1) := fun q =>
      let k := ((P q.1).symm v).1
      (q.1, if q.2 then ⟨k, by have := hk_mid q.1; omega⟩ else ⟨k - 1, by have := hk_mid q.1; omega⟩)
    have hΨ_inj : Function.Injective Ψ := by
      rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
      have hj : j₁ = j₂ := congrArg Prod.fst h
      subst hj
      have hi := congrArg (fun p => p.2.1) h
      dsimp [Ψ] at hi
      have := hk_mid j₁
      cases b₁ <;> cases b₂ <;> simp at hi ⊢ <;> omega
    have hΨ_img : Umb.image Ψ = Sv := by
      ext ⟨j, i⟩
      have hi_lt := i.2
      simp only [Sv, Finset.mem_image, hUmb_mem, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, incEdges,
        Finset.mem_erase, ne_eq, edgeOf, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨j', b⟩, hq⟩
        have hj : j' = j := congrArg Prod.fst hq
        subst j'
        have hi_eq : (if b then ⟨((P j).symm v).1, _⟩ else ⟨((P j).symm v).1 - 1, _⟩) = i :=
          congrArg Prod.snd hq
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hi_eq
          subst hi_eq
          refine ⟨P j ⟨((P j).symm v).1 - 1, by have := hk_mid j; omega⟩, ⟨?_, trivial⟩,
            Or.inr ⟨?_, rfl⟩⟩
          · intro h
            have heq : (P j).symm v = ⟨((P j).symm v).1 - 1, by have := hk_mid j; omega⟩ := by
              apply (P j).injective; simpa using h.symm
            have := congrArg Fin.val heq; dsimp at this; have := hk_mid j; omega
          · have hsub : (⟨((P j).symm v).1 - 1 + 1, by have := hk_mid j; omega⟩ : Fin (2 * m)) =
              (P j).symm v := by
              ext; dsimp; have := hk_mid j; omega
            rw [hsub]; simp
        · simp only [↓reduceIte] at hi_eq
          subst hi_eq
          refine ⟨P j ⟨((P j).symm v).1 + 1, by have := hk_mid j; omega⟩, ⟨?_, trivial⟩,
            Or.inl ⟨?_, rfl⟩⟩
          · intro h
            have heq : (P j).symm v = ⟨((P j).symm v).1 + 1, by have := hk_mid j; omega⟩ := by
              apply (P j).injective; simpa using h.symm
            have := congrArg Fin.val heq; dsimp at this; omega
          · have hsub : (⟨((P j).symm v).1, ((P j).symm v).2⟩ : Fin (2 * m)) = (P j).symm v := by
              ext; rfl
            rw [hsub]; simp
      · rintro ⟨u, ⟨_, _⟩, ⟨hv1, _⟩ | ⟨hv2, _⟩⟩
        · refine ⟨(j, true), ?_⟩
          have hk_eq : (P j).symm v = ⟨i.1, by omega⟩ := (Equiv.symm_apply_eq (P j)).mpr hv1
          ext <;> dsimp [Ψ]; rw [hk_eq]
        · refine ⟨(j, false), ?_⟩
          have hk_eq : (P j).symm v = ⟨i.1 + 1, by omega⟩ := (Equiv.symm_apply_eq (P j)).mpr hv2
          ext <;> dsimp [Ψ]; rw [hk_eq]; rfl
    have hSv_card2 : Sv.card = 2 * m := by
      rw [← hΨ_img, Finset.card_image_of_injective _ hΨ_inj, hUmb_card]
    omega
  have hep_bij : Function.Bijective ep := by
    have himg : Umb.image ep = Finset.univ := by
      ext y; simp only [Finset.mem_image, hUmb_mem, true_and, Finset.mem_univ, iff_true]
      exact hep_surj y
    have hinj_on : Set.InjOn ep Umb :=
      Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_univ, Fintype.card_fin, hUmb_card])
    exact ⟨fun x y h => hinj_on (Finset.mem_coe.mpr (hUmb_mem x))
      (Finset.mem_coe.mpr (hUmb_mem y)) h, hep_surj⟩
  refine ⟨hep_bij, ?_⟩
  let isStart : Fin (2 * m) → Prop := fun x => ∃ j, P j ⟨0, by omega⟩ = x
  let s0 := P ⟨0, by omega⟩ ⟨0, by omega⟩
  let e0 := P ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩
  have hs0 : isStart s0 := ⟨⟨0, by omega⟩, rfl⟩
  have he0_not_start : ¬ isStart e0 := by
    rintro ⟨j, hj⟩
    have heq : ep (j, false) = ep (⟨0, by omega⟩, true) := by simp [ep, hj, e0]
    have := congrArg Prod.snd (hep_bij.1 heq)
    simp at this
  set t0 := cycSub (2 * m) e0.1 s0.1
  have ht0_eq : shFin s0 t0 = e0 := by
    ext; dsimp [shFin, t0]; exact add_cycSub_mod s0.2 e0.2
  have hall : ¬ (∀ r < t0, isStart (shFin s0 r) → isStart (shFin s0 (r + 1))) := by
    intro hstep
    have hind : ∀ t ≤ t0, isStart (shFin s0 t) := by
      intro t
      induction t with
      | zero => intro _; rw [shFin_zero]; exact hs0
      | succ t ih => intro ht; exact hstep t (by omega) (ih (by omega))
    have := hind t0 (le_refl _)
    rw [ht0_eq] at this
    exact he0_not_start this
  push Not at hall
  rcases hall with ⟨r, _, hr_start, hr1_not_start⟩
  refine ⟨shFin s0 r, hr_start, ?_⟩
  rw [shFin_add]
  rcases hep_surj (shFin s0 (r + 1)) with ⟨⟨j, b⟩, hjb⟩
  cases b
  · exact False.elim (hr1_not_start ⟨j, by simpa [ep] using hjb⟩)
  · exact ⟨j, by simpa [ep] using hjb⟩

private lemma mem_pathEdges_at {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    {u v : Fin n} (hu : π ⟨k, Nat.lt_of_succ_lt hk⟩ = u) (hv : π ⟨k + 1, hk⟩ = v) :
    s(u, v) ∈ pathEdges π := by
  refine Finset.mem_image.mpr ⟨⟨k, Nat.lt_sub_of_add_lt hk⟩, Finset.mem_univ _, ?_⟩
  dsimp only; rw [hu, hv]

private lemma shFin_pred_succ {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m)) :
    shFin (shFin s (2 * m - 1)) 1 = s := by
  rw [shFin_add, show 2 * m - 1 + 1 = 2 * m by omega, ← shFin_mod s (2 * m), Nat.mod_self,
    shFin_zero]

private lemma llrlParam_one {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {hk : 1 < 2 * m} :
    llrlParam m hm2 i d hd1 hd2 ⟨1, hk⟩ = shFin i d := by
  rw [llrlParam_pos hm2 i d hd1 hd2 (by omega) hk]
  have hu : uVal m d 0 + 1 = d := by
    unfold uVal; rw [ite_true rfl, Nat.zero_div, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [hu]

private lemma llrlParam_two {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (i : Fin (2 * m)) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) {hk : 2 < 2 * m} :
    llrlParam m hm2 i d hd1 hd2 ⟨2, hk⟩ = shFin (shFin i d) 1 := by
  rw [llrlParam_pos hm2 i d hd1 hd2 (by omega) hk, shFin_add]
  have hu : uVal m d 1 + 1 = d + 1 := by
    unfold uVal; rw [ite_false (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show 2 - 1 = 1 from rfl, hu]

private lemma llrlParam_typeII {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (i : Fin (2 * m))
    (hd1 : 1 ≤ m) (hd2 : m ≤ 2 * m - 2) :
    llrlParam m hm2 i m hd1 hd2 ⟨2 * m - 1, by omega⟩ = shFin i 1 ∧
    llrlParam m hm2 i m hd1 hd2 ⟨2 * m - 2, by omega⟩ = shFin i (2 * m - 1) ∧
    llrlParam m hm2 i m hd1 hd2 ⟨2 * m - 4, by omega⟩ = shFin i (2 * m - 2) ∧
    llrlParam m hm2 i m hd1 hd2 ⟨2 * m - 4 + 1, by omega⟩ = shFin i 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [llrlParam_pos hm2 i m hd1 hd2 (by omega) (by omega)]
    have hu : uVal m m (2 * m - 1 - 1) = 0 := by
      unfold uVal
      rw [ite_true (by omega),
        show m - 1 + (2 * m - 1) - (2 * m - 1 - 1) / 2 = 2 * m - 1 by omega, Nat.mod_self]
    rw [hu]
  · rw [llrlParam_pos hm2 i m hd1 hd2 (by omega) (by omega)]
    have hu : uVal m m (2 * m - 2 - 1) = 2 * m - 2 := by
      unfold uVal
      rw [ite_false (by omega), show m - 1 + (2 * m - 2 - 1 + 1) / 2 = 2 * m - 2 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [hu, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  · rw [llrlParam_pos hm2 i m hd1 hd2 (by omega) (by omega)]
    have hu : uVal m m (2 * m - 4 - 1) = 2 * m - 3 := by
      unfold uVal
      rw [ite_false (by omega), show m - 1 + (2 * m - 4 - 1 + 1) / 2 = 2 * m - 3 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [hu, show 2 * m - 3 + 1 = 2 * m - 2 by omega]
  · rw [llrlParam_pos hm2 i m hd1 hd2 (by omega) (by omega)]
    have hu : uVal m m (2 * m - 4 + 1 - 1) = 1 := by
      unfold uVal
      rw [ite_true (by omega),
        show m - 1 + (2 * m - 1) - (2 * m - 4 + 1 - 1) / 2 = 1 + (2 * m - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hu]

private lemma llrlParam_d1_edge3 {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (s : Fin (2 * m))
    (hd1 : 1 ≤ 1) (hd2 : 1 ≤ 2 * m - 2) :
    llrlParam m hm2 (shFin s (2 * m - 1)) 1 hd1 hd2 ⟨3, by omega⟩ = shFin s (2 * m - 2) ∧
    llrlParam m hm2 (shFin s (2 * m - 1)) 1 hd1 hd2 ⟨3 + 1, by omega⟩ = shFin s 2 := by
  refine ⟨?_, ?_⟩
  · rw [llrlParam_pos hm2 _ 1 hd1 hd2 (by omega) (by omega), shFin_add]
    have hu2 : uVal m 1 2 = 2 * m - 2 := by
      unfold uVal; rw [ite_true rfl]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 3 - 1 = 2 from rfl, hu2, ← shFin_mod s,
      show (2 * m - 1 + (2 * m - 2 + 1)) % (2 * m) = 2 * m - 2 by
        rw [show 2 * m - 1 + (2 * m - 2 + 1) = (2 * m - 2) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  · rw [llrlParam_pos hm2 _ 1 hd1 hd2 (by omega) (by omega), shFin_add]
    have hu3 : uVal m 1 3 = 2 := by
      unfold uVal; rw [ite_false (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
    rw [show 3 + 1 - 1 = 3 from rfl, hu3, ← shFin_mod s,
      show (2 * m - 1 + (2 + 1)) % (2 * m) = 2 by
        rw [show 2 * m - 1 + 3 = 2 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]

private lemma llrlParam_dgt1_step3 {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (i s : Fin (2 * m))
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) (hd_ne1 : d ≠ 1) (hid : shFin i d = s) :
    llrlParam m hm2 i d hd1 hd2 ⟨2 + 1, by omega⟩ = shFin s (2 * m - 1) := by
  rw [llrlParam_pos hm2 i d hd1 hd2 (by omega) (by omega)]
  have hu2 : uVal m d 2 = d - 2 := by
    unfold uVal; rw [ite_true rfl]; dsimp
    rw [show d - 1 + (2 * m - 1) - 1 = (d - 2) + (2 * m - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [show 2 + 1 - 1 = 2 from rfl, hu2]
  apply shFin_left_inj 1
  rw [shFin_add, show d - 2 + 1 + 1 = d by omega, hid, shFin_pred_succ (by omega)]

private lemma llrlParam_d2_vals {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m} (s : Fin (2 * m))
    (hd1 : 1 ≤ 2) (hd2 : 2 ≤ 2 * m - 2) :
    llrlParam m hm2 (shFin s (2 * m - 1)) 2 hd1 hd2 ⟨2 * m - 1, by omega⟩ = shFin s (m + 1) ∧
    llrlParam m hm2 (shFin s (2 * m - 1)) 2 hd1 hd2 ⟨2, by omega⟩ = shFin s 2 ∧
    llrlParam m hm2 (shFin s (2 * m - 1)) 2 hd1 hd2 ⟨3, by omega⟩ = s ∧
    llrlParam m hm2 (shFin s (2 * m - 1)) 2 hd1 hd2 ⟨3 + 1, by omega⟩ = shFin s 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [llrlParam_pos hm2 _ 2 hd1 hd2 (by omega) (by omega), shFin_add]
    have hu : uVal m 2 (2 * m - 1 - 1) = m + 1 := by
      unfold uVal
      rw [ite_true (by omega),
        show 2 - 1 + (2 * m - 1) - (2 * m - 1 - 1) / 2 = m + 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [hu, ← shFin_mod s,
      show (2 * m - 1 + (m + 1 + 1)) % (2 * m) = m + 1 by
        rw [show 2 * m - 1 + (m + 1 + 1) = (m + 1) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  · rw [llrlParam_two hm _ 2 hd1 hd2, shFin_add, shFin_add, ← shFin_mod s,
      show (2 * m - 1 + 2 + 1) % (2 * m) = 2 by
        rw [show 2 * m - 1 + 2 + 1 = 2 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
  · rw [llrlParam_pos hm2 _ 2 hd1 hd2 (by omega) (by omega), shFin_add]
    have hu2 : uVal m 2 2 = 0 := by
      unfold uVal; rw [ite_true rfl,
        show 2 - 1 + (2 * m - 1) - 2 / 2 = 2 * m - 1 by omega, Nat.mod_self]
    rw [show 3 - 1 = 2 from rfl, hu2, ← shFin_add, shFin_pred_succ (by omega)]
  · rw [llrlParam_pos hm2 _ 2 hd1 hd2 (by omega) (by omega), shFin_add]
    have hu3 : uVal m 2 3 = 3 := by
      unfold uVal; rw [ite_false (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
    rw [show 3 + 1 - 1 = 3 from rfl, hu3, ← shFin_mod s,
      show (2 * m - 1 + (3 + 1)) % (2 * m) = 3 by
        rw [show 2 * m - 1 + 4 = 3 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]

private lemma llrlParam_nonTypeII_last_step {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m}
    (i : Fin (2 * m)) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2) (hd_nem : d ≠ m) :
    llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 1, by omega⟩ =
      shFin (llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 2, by omega⟩) 1 := by
  have hstep := llrlParam_step hm i d hd1 hd2 (k := 2 * m - 2) (by omega)
  dsimp only at hstep
  have hu : ¬ (2 * m - 2 ≤ uVal m d (2 * m - 2 - 1)) := by
    unfold uVal; rw [ite_false (by omega)]
    have hsum : d - 1 + (2 * m - 2 - 1 + 1) / 2 = d + m - 2 := by omega
    rw [hsum, mod_eq_if (by omega)]; split_ifs <;> omega
  rw [ite_false (by omega), ite_false (by omega), ite_false hu,
    show 2 * m - 1 - (2 * m - 2) = 1 by omega] at hstep
  set x := llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 2, by omega⟩
  set y := llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 2 + 1, by omega⟩
  change cycSub (2 * m) y.1 x.1 = 1 at hstep
  have hy : y = shFin x 1 := by
    have hmod := add_cycSub_mod x.2 y.2; rw [hstep] at hmod; exact Fin.ext hmod.symm
  have heq : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq]; exact hy

private lemma llrlParam_penult_cases {m : ℕ} (hm : 3 ≤ m) {hm2 : 2 ≤ m}
    (i s : Fin (2 * m)) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2)
    (hs : llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 2, by omega⟩ = s) :
    llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 3, by omega⟩ = shFin s 2 ∨
    llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 3, by omega⟩ = shFin s 3 := by
  have hstep := llrlParam_step hm i d hd1 hd2 (k := 2 * m - 3) (by omega)
  dsimp only at hstep
  rw [ite_false (by omega), ite_true (by omega)] at hstep
  have heq : (⟨2 * m - 3 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  set y := llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 3, by omega⟩
  have hcy : cycSub (2 * m) s.1 y.1 = 2 * m - 3 ∨ cycSub (2 * m) s.1 y.1 = 2 * m - 2 := by
    change cycSub (2 * m) (llrlParam m hm2 i d hd1 hd2 ⟨2 * m - 3 + 1, _⟩).1 y.1 = _ at hstep
    rw [heq, hs] at hstep; split_ifs at hstep <;> omega
  rcases hcy with h3 | h2
  · right
    apply shFin_left_inj (2 * m - 3)
    have hy : shFin y (2 * m - 3) = s := by
      ext; dsimp [shFin]; rw [← h3, add_cycSub_mod y.2 s.2]
    rw [hy, shFin_add, show 3 + (2 * m - 3) = 2 * m by omega,
      ← shFin_mod s (2 * m), Nat.mod_self, shFin_zero]
  · left
    apply shFin_left_inj (2 * m - 2)
    have hy : shFin y (2 * m - 2) = s := by
      ext; dsimp [shFin]; rw [← h2, add_cycSub_mod y.2 s.2]
    rw [hy, shFin_add, show 2 + (2 * m - 2) = 2 * m by omega,
      ← shFin_mod s (2 * m), Nat.mod_self, shFin_zero]

/-- All-even-`n` boundary near-zigzag non-decomposability (`Proposition 1.8` of
`arXiv:2612.11185v1`): for every `m ≥ 3`, `llrlCode m` (`LL(RL)^(m - 2)`) does not decompose
the complete convex geometric graph `K_{2m}`. -/
theorem llrlCode_not_convexDecomposable (m : ℕ) (hm : 3 ≤ m) :
    ¬ ConvexDecomposable (2 * m) (llrlCode m) := by
  rintro ⟨_, _, P_raw, hcode_raw, hdisj_raw, hcov_raw⟩
  have hdiv : 2 * m / 2 = m := by omega
  let P : Fin m → Equiv.Perm (Fin (2 * m)) := fun j => P_raw (Fin.cast hdiv.symm j)
  have hcode : ∀ j : Fin m, convexTurningCode (P j) = llrlCode m := fun j => hcode_raw _
  have hdisj : Pairwise fun j₁ j₂ => Disjoint (pathEdges (P j₁)) (pathEdges (P j₂)) :=
    fun _ _ hne => hdisj_raw (fun h => by have hv := congrArg Fin.val h; exact hne (Fin.ext hv))
  have hcov : ∀ u v : Fin (2 * m), u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j) := fun u v huv => by
    rcases hcov_raw u v huv with ⟨j, hj⟩; exact ⟨Fin.cast hdiv j, hj⟩
  rcases decomp_endpoints_and_transition (by omega) P hdisj hcov with
    ⟨hep_bij, s, ⟨j_start, hj_start⟩, ⟨jP, hjP_end⟩⟩
  have hstart_inj : ∀ j₁ j₂ : Fin m, P j₁ ⟨0, by omega⟩ = P j₂ ⟨0, by omega⟩ → j₁ = j₂ :=
    fun j₁ j₂ h => congrArg Prod.fst (hep_bij.1 (a₁ := (j₁, false)) (a₂ := (j₂, false)) h)
  have hend_inj : ∀ j₁ j₂ : Fin m,
      P j₁ ⟨2 * m - 1, by omega⟩ = P j₂ ⟨2 * m - 1, by omega⟩ → j₁ = j₂ :=
    fun j₁ j₂ h => congrArg Prod.fst (hep_bij.1 (a₁ := (j₁, true)) (a₂ := (j₂, true)) h)
  have hstart_ne_end : ∀ j₁ j₂ : Fin m,
      P j₁ ⟨0, by omega⟩ ≠ P j₂ ⟨2 * m - 1, by omega⟩ := fun j₁ j₂ h => by
    have := congrArg Prod.snd (hep_bij.1 (a₁ := (j₁, false)) (a₂ := (j₂, true)) h); cases this
  rcases eq_llrlParam_of_convexTurningCode hm (P jP) (hcode jP) with ⟨dP, hdP1, hdP2, hP_eq⟩
  set iP := P jP ⟨0, by omega⟩
  by_cases hdPm : dP = m
  · -- Case A (`dP = m`)
    subst dP
    rcases llrlParam_typeII hm iP hdP1 hdP2 with ⟨hPt_end, hPt_m2, hPt_m4, hPt_m3⟩
    have hiP_eq : iP = s := shFin_left_inj 1 (by rw [← hPt_end, ← hP_eq, hjP_end])
    have hs_ne_s1 : s ≠ shFin s 1 := fun h => by
      have := shFin_inj s (a := 0) (b := 1) (by omega) (by omega) (by rw [shFin_zero]; exact h)
      omega
    rcases hcov s (shFin s 1) hs_ne_s1 with ⟨jQ, hjQ⟩
    rcases Finset.mem_image.mp hjQ with ⟨⟨kQ, hkQ_lt⟩, _, hkQ_edge⟩
    dsimp only at hkQ_edge
    rcases eq_llrlParam_of_convexTurningCode hm (P jQ) (hcode jQ) with ⟨dQ, hdQ1, hdQ2, hQ_eq⟩
    set iQ := P jQ ⟨0, by omega⟩
    have hkQ_edge' : s(llrlParam m (by omega) iQ dQ hdQ1 hdQ2 ⟨kQ, by omega⟩,
        llrlParam m (by omega) iQ dQ hdQ1 hdQ2 ⟨kQ + 1, by omega⟩) = s(s, shFin s 1) := by
      rwa [← hQ_eq]
    rcases llrlParam_len1_cases hm iQ dQ hdQ1 hdQ2 (by omega) hkQ_edge' with
      ⟨hkQ_pos | hkQ_pos | hkQ_pos, hQ_k, hQ_k1⟩
    · subst hkQ_pos
      have hj_eq : jQ = jP := hstart_inj jQ jP ((by rwa [hQ_eq] : P jQ ⟨0, _⟩ = s).trans hiP_eq.symm)
      subst hj_eq
      have hPm1 : P jQ ⟨1, by omega⟩ = shFin s m := by rw [hP_eq, llrlParam_one hm, hiP_eq]
      have hQm1 : P jQ ⟨1, by omega⟩ = shFin s 1 := by rwa [hQ_eq]
      have := shFin_inj s (a := m) (b := 1) (by omega) (by omega) (hPm1.symm.trans hQm1); omega
    · subst hkQ_pos
      have hiQ_dQ : shFin iQ dQ = s := (llrlParam_one hm iQ dQ hdQ1 hdQ2).symm.trans hQ_k
      have hj_ne : jQ ≠ jP := fun h => by
        subst h
        have hP1 : P jQ ⟨1, by omega⟩ = shFin s m := by rw [hP_eq, llrlParam_one hm, hiP_eq]
        have hQ1 : P jQ ⟨1, by omega⟩ = s := by rwa [hQ_eq]
        have := shFin_inj s (a := m) (b := 0) (by omega) (by omega)
          (by rw [shFin_zero]; exact hP1.symm.trans hQ1)
        omega
      by_cases hdQ_one : dQ = 1
      · subst hdQ_one
        have hiQ_eq : iQ = shFin s (2 * m - 1) :=
          shFin_left_inj 1 (hiQ_dQ.trans (shFin_pred_succ (by omega) s).symm)
        have hQ_eq' := hQ_eq; rw [hiQ_eq] at hQ_eq'
        rcases llrlParam_d1_edge3 hm s hdQ1 hdQ2 with ⟨hQ3, hQ4⟩
        have heQ := mem_pathEdges_at (P jQ) 3 (by omega)
          ((Equiv.congr_fun hQ_eq' _).trans hQ3) ((Equiv.congr_fun hQ_eq' _).trans hQ4)
        have heP := mem_pathEdges_at (P jP) (2 * m - 4) (by omega)
          (((Equiv.congr_fun hP_eq _).trans hPt_m4).trans (congrArg (fun x => shFin x (2 * m - 2)) hiP_eq))
          (((Equiv.congr_fun hP_eq _).trans hPt_m3).trans (congrArg (fun x => shFin x 2) hiP_eq))
        exact Finset.disjoint_left.mp (hdisj hj_ne) heQ heP
      · have hQ3 := llrlParam_dgt1_step3 hm (hm2 := by omega) iQ s dQ hdQ1 hdQ2 hdQ_one hiQ_dQ
        have heQ := mem_pathEdges_at (P jQ) 2 (by omega)
          ((Equiv.congr_fun hQ_eq _).trans hQ_k1) ((Equiv.congr_fun hQ_eq _).trans hQ3)
        have hP_m1 : P jP ⟨2 * m - 2 + 1, by omega⟩ = shFin s 1 := by
          rw [show (⟨2 * m - 2 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hjP_end]
        have heP : s(shFin s 1, shFin s (2 * m - 1)) ∈ pathEdges (P jP) := by
          rw [Sym2.eq_swap]
          exact mem_pathEdges_at (P jP) (2 * m - 2) (by omega)
            (by rw [hP_eq, hPt_m2, hiP_eq]) hP_m1
        exact Finset.disjoint_left.mp (hdisj hj_ne) heQ heP
    · subst hkQ_pos
      have hQ_end : P jQ ⟨2 * m - 1, by omega⟩ = shFin s 1 := by
        rw [show (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hQ_eq]; exact hQ_k1
      have hj_eq : jQ = jP := hend_inj jQ jP (hQ_end.trans hjP_end.symm)
      subst hj_eq
      have hP_m2 : P jQ ⟨2 * m - 2, by omega⟩ = shFin s (2 * m - 1) := by
        rw [hP_eq, hPt_m2, hiP_eq]
      have hQ_m2 : P jQ ⟨2 * m - 2, by omega⟩ = s := by rwa [hQ_eq]
      have := shFin_inj s (a := 2 * m - 1) (b := 0) (by omega) (by omega)
        (by rw [shFin_zero]; exact hP_m2.symm.trans hQ_m2)
      omega
  · -- Case B (`dP ≠ m`)
    have hP_last := llrlParam_nonTypeII_last_step hm (hm2 := by omega) iP dP hdP1 hdP2 hdPm
    have hP_m2_param : llrlParam m (by omega) iP dP hdP1 hdP2 ⟨2 * m - 2, by omega⟩ = s :=
      shFin_left_inj 1 (by rw [← hP_last, ← hP_eq, hjP_end])
    have hP_m2_eq : P jP ⟨2 * m - 2, by omega⟩ = s := by rw [hP_eq, hP_m2_param]
    have hP_m3_cases := llrlParam_penult_cases hm iP s dP hdP1 hdP2 hP_m2_param
    have hlen2_ne : shFin s (2 * m - 1) ≠ shFin s 1 := fun h => by
      have := shFin_inj s (by omega) (by omega) h; omega
    rcases hcov (shFin s (2 * m - 1)) (shFin s 1) hlen2_ne with ⟨jQ, hjQ⟩
    rcases Finset.mem_image.mp hjQ with ⟨⟨kQ, hkQ_lt⟩, _, hkQ_edge⟩
    dsimp only at hkQ_edge
    rcases eq_llrlParam_of_convexTurningCode hm (P jQ) (hcode jQ) with ⟨dQ, hdQ1, hdQ2, hQ_eq⟩
    set iQ := P jQ ⟨0, by omega⟩
    have hkQ_edge' : s(llrlParam m (by omega) iQ dQ hdQ1 hdQ2 ⟨kQ, by omega⟩,
        llrlParam m (by omega) iQ dQ hdQ1 hdQ2 ⟨kQ + 1, by omega⟩) =
        s(shFin s (2 * m - 1), shFin s 1) := by rwa [← hQ_eq]
    rcases llrlParam_len2_cases hm iQ dQ hdQ1 hdQ2 (by omega) hkQ_edge' with
      ⟨hkQ0, ⟨hQ0, hQ1⟩ | ⟨hQ0, _⟩⟩ | ⟨hkQ2, hQ2, _⟩ | ⟨hkQm3, hQm3, hQm2⟩ | ⟨hkQm2, hQm2, hQm1⟩
    · subst hkQ0
      have hiQ_eq : iQ = shFin s (2 * m - 1) :=
        (Equiv.congr_fun hQ_eq ⟨0, by omega⟩).trans hQ0
      have hdQ_eq2 : dQ = 2 := by
        have h1 : shFin s ((2 * m - 1 + dQ) % (2 * m)) = shFin s 1 := by
          rw [shFin_mod, ← shFin_add, ← hiQ_eq,
            ← llrlParam_one hm (hm2 := by omega) iQ dQ hdQ1 hdQ2 (hk := by omega), hQ1]
        have hmod := shFin_inj s (Nat.mod_lt _ (by omega)) (by omega) h1
        rw [mod_eq_if (by omega)] at hmod; split_ifs at hmod <;> omega
      subst hdQ_eq2
      have hQ_eq' := hQ_eq; rw [hiQ_eq] at hQ_eq'
      rcases llrlParam_d2_vals hm (hm2 := by omega) s hdQ1 hdQ2 with ⟨hQ_end, hQ2_v, hQ3_v, hQ4_v⟩
      have hj_ne : jQ ≠ jP := fun h => by
        subst h
        have hQe : P jQ ⟨2 * m - 1, by omega⟩ = shFin s (m + 1) := by rw [hQ_eq', hQ_end]
        have := shFin_inj s (a := m + 1) (b := 1) (by omega) (by omega) (hQe.symm.trans hjP_end)
        omega
      have hP_m2_next : P jP ⟨2 * m - 3 + 1, by omega⟩ = s := by
        rw [show (⟨2 * m - 3 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2, by omega⟩ from
          Fin.ext (by dsimp; omega), hP_m2_eq]
      rcases hP_m3_cases with hPm3 | hPm3
      · have heQ := mem_pathEdges_at (P jQ) 2 (by omega)
          ((Equiv.congr_fun hQ_eq' _).trans hQ2_v) ((Equiv.congr_fun hQ_eq' _).trans hQ3_v)
        have heP := mem_pathEdges_at (P jP) (2 * m - 3) (by omega)
          ((Equiv.congr_fun hP_eq _).trans hPm3) hP_m2_next
        exact Finset.disjoint_left.mp (hdisj hj_ne) heQ heP
      · have heQ : s(shFin s 3, s) ∈ pathEdges (P jQ) := by
          rw [Sym2.eq_swap]
          exact mem_pathEdges_at (P jQ) 3 (by omega)
            ((Equiv.congr_fun hQ_eq' _).trans hQ3_v) ((Equiv.congr_fun hQ_eq' _).trans hQ4_v)
        have heP := mem_pathEdges_at (P jP) (2 * m - 3) (by omega)
          ((Equiv.congr_fun hP_eq _).trans hPm3) hP_m2_next
        exact Finset.disjoint_left.mp (hdisj hj_ne) heQ heP
    · subst hkQ0
      exact hstart_ne_end jQ jP ((by rwa [hQ_eq] : P jQ ⟨0, _⟩ = shFin s 1).trans hjP_end.symm)
    · subst hkQ2
      have hiQ_dQ : shFin iQ dQ = s :=
        shFin_left_inj 1 ((llrlParam_two hm (hm2 := by omega) iQ dQ hdQ1 hdQ2).symm.trans hQ2)
      have hQ1_val : P jQ ⟨1, by omega⟩ = s := by rw [hQ_eq, llrlParam_one hm, hiQ_dQ]
      have hQ2_val : P jQ ⟨1 + 1, by omega⟩ = shFin s 1 := by rwa [hQ_eq]
      have hj_ne : jQ ≠ jP := fun h => by
        subst h
        have := (P jQ).injective (hQ2_val.trans hjP_end.symm)
        simp [Fin.ext_iff] at this; omega
      have hP_m1_next : P jP ⟨2 * m - 2 + 1, by omega⟩ = shFin s 1 := by
        rw [show (⟨2 * m - 2 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hjP_end]
      exact Finset.disjoint_left.mp (hdisj hj_ne)
        (mem_pathEdges_at (P jQ) 1 (by omega) hQ1_val hQ2_val)
        (mem_pathEdges_at (P jP) (2 * m - 2) (by omega) hP_m2_eq hP_m1_next)
    · subst hkQm3
      have hdQ_nem : dQ ≠ m := fun h => by
        subst dQ
        rcases llrlParam_typeII hm (hm2 := by omega) iQ hdQ1 hdQ2 with ⟨_, hQt_m2, _, hQt_m3⟩
        have e1 : (⟨2 * m - 3, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 4 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have e2 : (⟨2 * m - 3 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e1, hQt_m3] at hQm3; rw [e2, hQt_m2] at hQm2
        have hcy : cycSub (2 * m) (shFin iQ (2 * m - 1)).1 (shFin iQ 2).1 =
            cycSub (2 * m) (shFin s (2 * m - 1)).1 (shFin s 1).1 := by rw [← hQm3, ← hQm2]
        rw [cycSub_shFin iQ (by omega) (by omega), cycSub_shFin s (by omega) (by omega),
          cycSub_eq_if (by omega) (by omega), cycSub_eq_if (by omega) (by omega),
          ite_true (by omega), ite_true (by omega)] at hcy
        omega
      have hQ_last := llrlParam_nonTypeII_last_step hm (hm2 := by omega) iQ dQ hdQ1 hdQ2 hdQ_nem
      have hQm2' : llrlParam m (by omega) iQ dQ hdQ1 hdQ2 ⟨2 * m - 2, by omega⟩ =
          shFin s (2 * m - 1) := by
        rw [show (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 3 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]; exact hQm2
      have hQ_end : P jQ ⟨2 * m - 1, by omega⟩ = s := by
        rw [hQ_eq, hQ_last, hQm2', shFin_pred_succ (by omega)]
      exact hstart_ne_end j_start jQ (hj_start.trans hQ_end.symm)
    · subst hkQm2
      have hQ_end : P jQ ⟨2 * m - 1, by omega⟩ = shFin s 1 := by
        rw [show (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 2 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hQ_eq]; exact hQm1
      have hj_eq : jQ = jP := hend_inj jQ jP (hQ_end.trans hjP_end.symm)
      subst hj_eq
      have hQ_m2 : P jQ ⟨2 * m - 2, by omega⟩ = shFin s (2 * m - 1) := by rwa [hQ_eq]
      have := shFin_inj s (a := 0) (b := 2 * m - 1) (by omega) (by omega)
        (by rw [shFin_zero]; exact hP_m2_eq.symm.trans hQ_m2)
      omega

/-- Corollary N6: Full 4-element Klein-4 orbit of `llrlCode m` (`LL(RL)*`, `RR(LR)*`,
`(LR)*LL`, `(RL)*RR`) fails to decompose convex `K_{2m}` for all `m ≥ 3`. -/
theorem boundary_nearZigzag_orbit_not_convexDecomposable (m : ℕ) (hm : 3 ≤ m) :
    ¬ ConvexDecomposable (2 * m) (llrlCode m) ∧
    ¬ ConvexDecomposable (2 * m) (compCode (llrlCode m)) ∧
    ¬ ConvexDecomposable (2 * m) (revCode (llrlCode m)) ∧
    ¬ ConvexDecomposable (2 * m) (revCompCode (llrlCode m)) := by
  have h0 := llrlCode_not_convexDecomposable m hm
  rcases klein4_decomp_iff (2 * m) (llrlCode m) with ⟨hc, hrc, hr⟩
  exact ⟨h0, mt hc.mp h0, mt hr.mp h0, mt hrc.mp h0⟩

attribute [irreducible] llrlParam

/-! ### Section 4: Exact Convex Near-Zigzag Frequency Formula (`n * C(n - 2, k)`) -/

private lemma convexTurn_swap13 {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    convexTurn c b a = flipTurn (convexTurn a b c) := by
  unfold convexTurn
  change (if cycSub n b.1 c.1 < cycSub n a.1 c.1 then Turn.L else Turn.R) =
    flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n b.1 c.1 < cycSub n a.1 c.1) ↔ ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff hbc.symm, convex_ccw_triple_iff hab]
    have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
    have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def]; omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (by simpa [h] using hiff)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

/-- Alternating `R, L, R, L, ...` turns starting from `g 0 < g 1` trap every subsequent vertex
strictly inside the open interval `(g 0, g 1)`. -/
private lemma zigzag_sandwich_lt {n m : ℕ} (g : Fin (m + 2) → Fin n)
    (hinj : Function.Injective g)
    (h01 : (g ⟨0, by omega⟩).1 < (g ⟨1, by omega⟩).1)
    (hturns : ∀ t : ℕ, (ht : t < m) →
      convexTurn (g ⟨t, by omega⟩) (g ⟨t + 1, by omega⟩) (g ⟨t + 2, by omega⟩) =
        if t % 2 = 0 then Turn.R else Turn.L) :
    ∀ t : ℕ, (ht : t < m) →
      (g ⟨0, by omega⟩).1 < (g ⟨t + 2, by omega⟩).1 ∧
      (g ⟨t + 2, by omega⟩).1 < (g ⟨1, by omega⟩).1 := by
  have hind : ∀ t : ℕ, (ht : t < m) →
      if t % 2 = 0 then
        (g ⟨0, by omega⟩).1 ≤ (g ⟨t, by omega⟩).1 ∧
        (g ⟨t, by omega⟩).1 < (g ⟨t + 2, by omega⟩).1 ∧
        (g ⟨t + 2, by omega⟩).1 < (g ⟨t + 1, by omega⟩).1 ∧
        (g ⟨t + 1, by omega⟩).1 ≤ (g ⟨1, by omega⟩).1
      else
        (g ⟨0, by omega⟩).1 < (g ⟨t + 1, by omega⟩).1 ∧
        (g ⟨t + 1, by omega⟩).1 < (g ⟨t + 2, by omega⟩).1 ∧
        (g ⟨t + 2, by omega⟩).1 < (g ⟨t, by omega⟩).1 ∧
        (g ⟨t, by omega⟩).1 ≤ (g ⟨1, by omega⟩).1 := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [ite_true rfl]
      have htr := hturns 0 ht
      rw [ite_true rfl] at htr
      set a := g ⟨0, by omega⟩; set b := g ⟨1, by omega⟩; set c := g ⟨2, by omega⟩
      have hab : a ≠ b := fun h => by have := hinj h; simp at this
      have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp at this
      have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp at this
      unfold convexTurn at htr
      change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) = Turn.R at htr
      by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
      · rw [ite_true hccw] at htr; cases htr
      · have hnot := mt (convex_ccw_triple_iff hab).mpr hccw
        simp only [Fin.lt_def] at hnot; omega
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have htr := hturns (t + 1) ht
      set a := g ⟨t + 1, by omega⟩; set b := g ⟨t + 2, by omega⟩; set c := g ⟨t + 3, by omega⟩
      have hab : a ≠ b := fun h => by have := hinj h; simp [Fin.ext_iff] at this
      have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp [Fin.ext_iff] at this
      have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp [Fin.ext_iff] at this
      unfold convexTurn at htr
      change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) = _ at htr
      by_cases hpar : t % 2 = 0
      · rw [ite_true hpar] at ih'
        rw [ite_false (show ¬ ((t + 1) % 2 = 0) by omega)] at htr ⊢
        by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
        · have hyes := (convex_ccw_triple_iff hab).mp hccw
          simp only [Fin.lt_def] at hyes; omega
        · rw [ite_false hccw] at htr; cases htr
      · rw [ite_false hpar] at ih'
        rw [ite_true (show (t + 1) % 2 = 0 by omega)] at htr ⊢
        by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
        · rw [ite_true hccw] at htr; cases htr
        · have hnot := mt (convex_ccw_triple_iff hab).mpr hccw
          simp only [Fin.lt_def] at hnot; omega
  intro t ht
  have h := hind t ht
  by_cases hpar : t % 2 = 0
  · rw [ite_true hpar] at h; omega
  · rw [ite_false hpar] at h; omega

/-- Forced Hull Bridge Lemma: In every path `π` realizing `nearZigzagCode n k` (`1 ≤ k`,
`k + 3 ≤ n`), normalizing the bridge endpoint `r` to `0` forces the other bridge endpoint
to be `n - 1` (`σ k = 0, σ (k + 1) = n - 1` for even `k`; `σ k = n - 1, σ (k + 1) = 0` for odd `k`). -/
private lemma nearZigzag_forced_bridge_odd {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (hodd : k % 2 = 1) (σ : Equiv.Perm (Fin n))
    (hσcode : convexTurningCode σ = nearZigzagCode n k)
    (hσ_k1 : σ ⟨k + 1, by omega⟩ = ⟨0, by omega⟩) :
    σ ⟨k, by omega⟩ = ⟨n - 1, by omega⟩ := by
    set b := σ ⟨k, by omega⟩
    have hb_pos : 0 < b.1 := by
      have hne : b ≠ σ ⟨k + 1, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      rw [hσ_k1] at hne
      have := Fin.val_ne_of_ne hne; dsimp at this; omega
    -- Turn `k` (`(b, 0, σ(k+2))`) is `L`, forcing `0 < (σ(k+2)).1 < b.1`
    have hk2_lt_b : 0 < (σ ⟨k + 2, by omega⟩).1 ∧ (σ ⟨k + 2, by omega⟩).1 < b.1 := by
      have htk := congrFun hσcode ⟨k, by omega⟩
      unfold convexTurningCode nearZigzagCode at htk
      dsimp only at htk
      rw [ite_false (by omega), ite_true hodd, hσ_k1] at htk
      set c := σ ⟨k + 2, by omega⟩
      have hb0 : b ≠ ⟨0, by omega⟩ := fun h => by rw [Fin.ext_iff] at h; dsimp at h; omega
      have hc0 : c.1 ≠ 0 := fun h => by
        have hc_eq : c = ⟨0, by omega⟩ := Fin.ext h
        have := σ.injective (hc_eq.trans hσ_k1.symm); simp [Fin.ext_iff] at this
      have hbc : b.1 ≠ c.1 := fun h => by
        have := σ.injective (Fin.ext h); simp [Fin.ext_iff] at this
      unfold convexTurn at htk
      change (if cycSub n 0 b.1 < cycSub n c.1 b.1 then Turn.L else Turn.R) = Turn.L at htk
      by_cases hccw : cycSub n 0 b.1 < cycSub n c.1 b.1
      · have hyes := (convex_ccw_triple_iff (a := b) (b := ⟨0, by omega⟩) (c := c) hb0).mp hccw
        simp only [Fin.lt_def] at hyes; omega
      · rw [ite_false hccw] at htk; cases htk
    -- Suffix sandwich on `(0, σ(k+2), ..., σ(n-1))`
    let g2 : Fin ((n - 3 - k) + 2) → Fin n := fun t => σ ⟨k + 1 + t.1, by omega⟩
    have hg2_inj : Function.Injective g2 := fun x y h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; exact Fin.ext (by omega)
    have hg2_0 : g2 ⟨0, by omega⟩ = σ ⟨k + 1, by omega⟩ := rfl
    have hg2_1 : g2 ⟨1, by omega⟩ = σ ⟨k + 2, by omega⟩ := rfl
    have hg2_01 : (g2 ⟨0, by omega⟩).1 < (g2 ⟨1, by omega⟩).1 := by
      rw [hg2_0, hg2_1, hσ_k1]; exact hk2_lt_b.1
    have hg2_turns : ∀ t : ℕ, (ht : t < n - 3 - k) →
        convexTurn (g2 ⟨t, by omega⟩) (g2 ⟨t + 1, by omega⟩) (g2 ⟨t + 2, by omega⟩) =
          if t % 2 = 0 then Turn.R else Turn.L := by
      intro t ht
      have htr := congrFun hσcode ⟨k + 1 + t, by omega⟩
      unfold convexTurningCode nearZigzagCode at htr
      dsimp only [g2] at htr ⊢
      have e1 : (⟨k + 1 + (t + 1), by omega⟩ : Fin n) = ⟨k + 1 + t + 1, by omega⟩ := by
        apply Fin.ext; change k + 1 + (t + 1) = k + 1 + t + 1; omega
      have e2 : (⟨k + 1 + (t + 2), by omega⟩ : Fin n) = ⟨k + 1 + t + 2, by omega⟩ := by
        apply Fin.ext; change k + 1 + (t + 2) = k + 1 + t + 2; omega
      rw [e1, e2, htr, ite_false (by omega)]
      by_cases hp : t % 2 = 0
      · rw [ite_true hp, ite_false (by omega)]
      · rw [ite_false hp, ite_true (by omega)]
    have hsuf := zigzag_sandwich_lt g2 hg2_inj hg2_01 hg2_turns
    -- Reversed prefix sandwich on `(0, b, σ(k-1), ..., σ 0)`
    let g1 : Fin (k + 2) → Fin n := fun t => σ ⟨k + 1 - t.1, by omega⟩
    have hg1_inj : Function.Injective g1 := fun x y h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; have := x.2; have := y.2; exact Fin.ext (by omega)
    have hg1_0 : g1 ⟨0, by omega⟩ = σ ⟨k + 1, by omega⟩ := rfl
    have hg1_1 : g1 ⟨1, by omega⟩ = σ ⟨k, by omega⟩ := rfl
    have hg1_01 : (g1 ⟨0, by omega⟩).1 < (g1 ⟨1, by omega⟩).1 := by
      rw [hg1_0, hg1_1, hσ_k1]; exact hb_pos
    have hg1_turns : ∀ t : ℕ, (ht : t < k) →
        convexTurn (g1 ⟨t, by omega⟩) (g1 ⟨t + 1, by omega⟩) (g1 ⟨t + 2, by omega⟩) =
          if t % 2 = 0 then Turn.R else Turn.L := by
      intro t ht
      have htr := congrFun hσcode ⟨k - 1 - t, by omega⟩
      unfold convexTurningCode nearZigzagCode at htr
      dsimp only [g1] at htr ⊢
      have e0 : (⟨k + 1 - t, by omega⟩ : Fin n) = ⟨k - 1 - t + 2, by omega⟩ := by
        apply Fin.ext; change k + 1 - t = k - 1 - t + 2; omega
      have e1 : (⟨k + 1 - (t + 1), by omega⟩ : Fin n) = ⟨k - 1 - t + 1, by omega⟩ := by
        apply Fin.ext; change k + 1 - (t + 1) = k - 1 - t + 1; omega
      have e2 : (⟨k + 1 - (t + 2), by omega⟩ : Fin n) = ⟨k - 1 - t, by omega⟩ := by
        apply Fin.ext; change k + 1 - (t + 2) = k - 1 - t; omega
      rw [e0, e1, e2]
      have hab : σ ⟨k - 1 - t, by omega⟩ ≠ σ ⟨k - 1 - t + 1, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      have hbc : σ ⟨k - 1 - t + 1, by omega⟩ ≠ σ ⟨k - 1 - t + 2, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      have hac : σ ⟨k - 1 - t, by omega⟩ ≠ σ ⟨k - 1 - t + 2, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      rw [convexTurn_swap13 hab hbc hac, htr, ite_true (by omega)]
      by_cases hp : t % 2 = 0
      · rw [ite_true hp, ite_true (by omega)]; rfl
      · rw [ite_false hp, ite_false (by omega)]; rfl
    have hpre := zigzag_sandwich_lt g1 hg1_inj hg1_01 hg1_turns
    have hb_lt := b.2
    by_contra hb_ne
    have hb_lt_max : b.1 < n - 1 := by
      have : b.1 ≠ n - 1 := fun h => hb_ne (Fin.ext h); omega
    let idx := σ.symm ⟨n - 1, by omega⟩
    have hidx_val : (σ idx).1 = n - 1 := by simp [idx]
    have hidx_lt := idx.2
    by_cases h1 : idx.1 < k
    · have hp := (hpre (k - 1 - idx.1) (by omega)).2
      rw [hg1_1] at hp
      dsimp only [g1] at hp
      have e_idx : (⟨k + 1 - (k - 1 - idx.1 + 2), by omega⟩ : Fin n) = idx := by
        apply Fin.ext; change k + 1 - (k - 1 - idx.1 + 2) = idx.1; omega
      rw [e_idx, hidx_val] at hp; omega
    · by_cases h2 : idx.1 = k
      · have : idx = ⟨k, by omega⟩ := Fin.ext h2
        rw [this] at hidx_val; omega
      · by_cases h3 : idx.1 = k + 1
        · have : idx = ⟨k + 1, by omega⟩ := Fin.ext h3
          rw [this, hσ_k1] at hidx_val; dsimp at hidx_val; omega
        · by_cases h4 : idx.1 = k + 2
          · have : idx = ⟨k + 2, by omega⟩ := Fin.ext h4
            rw [this] at hidx_val; omega
          · have hs := (hsuf (idx.1 - k - 3) (by omega)).2
            rw [hg2_1] at hs
            dsimp only [g2] at hs
            have e_idx : (⟨k + 1 + (idx.1 - k - 3 + 2), by omega⟩ : Fin n) = idx := by
              apply Fin.ext; change k + 1 + (idx.1 - k - 3 + 2) = idx.1; omega
            rw [e_idx, hidx_val] at hs; have := hk2_lt_b.2; omega

private lemma nearZigzag_forced_bridge_even {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (hodd : ¬ k % 2 = 1) (σ : Equiv.Perm (Fin n))
    (hσcode : convexTurningCode σ = nearZigzagCode n k)
    (hσ_k : σ ⟨k, by omega⟩ = ⟨0, by omega⟩) :
    σ ⟨k + 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    set b := σ ⟨k + 1, by omega⟩
    have hb_pos : 0 < b.1 := by
      have hne : b ≠ σ ⟨k, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      rw [hσ_k] at hne
      have := Fin.val_ne_of_ne hne; dsimp at this; omega
    -- Suffix sandwich on `(0, b, σ(k+2), ..., σ(n-1))`
    let g2 : Fin ((n - 2 - k) + 2) → Fin n := fun t => σ ⟨k + t.1, by omega⟩
    have hg2_inj : Function.Injective g2 := fun x y h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; exact Fin.ext (by omega)
    have hg2_0 : g2 ⟨0, by omega⟩ = σ ⟨k, by omega⟩ := rfl
    have hg2_1 : g2 ⟨1, by omega⟩ = σ ⟨k + 1, by omega⟩ := rfl
    have hg2_01 : (g2 ⟨0, by omega⟩).1 < (g2 ⟨1, by omega⟩).1 := by
      rw [hg2_0, hg2_1, hσ_k]; exact hb_pos
    have hg2_turns : ∀ t : ℕ, (ht : t < n - 2 - k) →
        convexTurn (g2 ⟨t, by omega⟩) (g2 ⟨t + 1, by omega⟩) (g2 ⟨t + 2, by omega⟩) =
          if t % 2 = 0 then Turn.R else Turn.L := by
      intro t ht
      have htr := congrFun hσcode ⟨k + t, by omega⟩
      unfold convexTurningCode nearZigzagCode at htr
      dsimp only [g2] at htr ⊢
      have e1 : (⟨k + (t + 1), by omega⟩ : Fin n) = ⟨k + t + 1, by omega⟩ := by
        apply Fin.ext; change k + (t + 1) = k + t + 1; omega
      have e2 : (⟨k + (t + 2), by omega⟩ : Fin n) = ⟨k + t + 2, by omega⟩ := by
        apply Fin.ext; change k + (t + 2) = k + t + 2; omega
      rw [e1, e2, htr, ite_false (by omega)]
      by_cases hp : t % 2 = 0
      · rw [ite_true hp, ite_false (by omega)]
      · rw [ite_false hp, ite_true (by omega)]
    have hsuf := zigzag_sandwich_lt g2 hg2_inj hg2_01 hg2_turns
    -- Turn `k - 1` (`(σ(k-1), 0, b)`) is `R` (since `k` even `>= 2`), forcing `0 < (σ(k-1)).1 < b.1`
    have hk1_lt_b : 0 < (σ ⟨k - 1, by omega⟩).1 ∧ (σ ⟨k - 1, by omega⟩).1 < b.1 := by
      have htk := congrFun hσcode ⟨k - 1, by omega⟩
      unfold convexTurningCode nearZigzagCode at htk
      dsimp only at htk
      have e1 : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
        apply Fin.ext; change k - 1 + 1 = k; omega
      have e2 : (⟨k - 1 + 2, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := by
        apply Fin.ext; change k - 1 + 2 = k + 1; omega
      rw [e1, e2, hσ_k, ite_true (by omega), ite_false (by omega)] at htk
      set a := σ ⟨k - 1, by omega⟩
      have ha0 : a ≠ ⟨0, by omega⟩ := fun h => by
        have := σ.injective (h.trans hσ_k.symm); rw [Fin.ext_iff] at this; dsimp at this; omega
      have ha0_val : a.1 ≠ 0 := Fin.val_ne_of_ne ha0
      have hab : a.1 ≠ b.1 := fun h => by
        have := σ.injective (Fin.ext h); rw [Fin.ext_iff] at this; dsimp at this; omega
      unfold convexTurn at htk
      change (if cycSub n 0 a.1 < cycSub n b.1 a.1 then Turn.L else Turn.R) = Turn.R at htk
      by_cases hccw : cycSub n 0 a.1 < cycSub n b.1 a.1
      · rw [ite_true hccw] at htk; cases htk
      · have hnot := mt (convex_ccw_triple_iff (a := a) (b := ⟨0, by omega⟩) (c := b) ha0).mpr hccw
        simp only [Fin.lt_def] at hnot; omega
    -- Reversed prefix sandwich on `(0, σ(k-1), ..., σ 0)`
    let g1 : Fin ((k - 1) + 2) → Fin n := fun t => σ ⟨k - t.1, by omega⟩
    have hg1_inj : Function.Injective g1 := fun x y h => by
      have := σ.injective h; simp [Fin.ext_iff] at this; have := x.2; have := y.2; exact Fin.ext (by omega)
    have hg1_0 : g1 ⟨0, by omega⟩ = σ ⟨k, by omega⟩ := rfl
    have hg1_1 : g1 ⟨1, by omega⟩ = σ ⟨k - 1, by omega⟩ := rfl
    have hg1_01 : (g1 ⟨0, by omega⟩).1 < (g1 ⟨1, by omega⟩).1 := by
      rw [hg1_0, hg1_1, hσ_k]; exact hk1_lt_b.1
    have hg1_turns : ∀ t : ℕ, (ht : t < k - 1) →
        convexTurn (g1 ⟨t, by omega⟩) (g1 ⟨t + 1, by omega⟩) (g1 ⟨t + 2, by omega⟩) =
          if t % 2 = 0 then Turn.R else Turn.L := by
      intro t ht
      have htr := congrFun hσcode ⟨k - 2 - t, by omega⟩
      unfold convexTurningCode nearZigzagCode at htr
      dsimp only [g1] at htr ⊢
      have e0 : (⟨k - t, by omega⟩ : Fin n) = ⟨k - 2 - t + 2, by omega⟩ := by
        apply Fin.ext; change k - t = k - 2 - t + 2; omega
      have e1 : (⟨k - (t + 1), by omega⟩ : Fin n) = ⟨k - 2 - t + 1, by omega⟩ := by
        apply Fin.ext; change k - (t + 1) = k - 2 - t + 1; omega
      have e2 : (⟨k - (t + 2), by omega⟩ : Fin n) = ⟨k - 2 - t, by omega⟩ := by
        apply Fin.ext; change k - (t + 2) = k - 2 - t; omega
      rw [e0, e1, e2]
      have hab : σ ⟨k - 2 - t, by omega⟩ ≠ σ ⟨k - 2 - t + 1, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      have hbc : σ ⟨k - 2 - t + 1, by omega⟩ ≠ σ ⟨k - 2 - t + 2, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      have hac : σ ⟨k - 2 - t, by omega⟩ ≠ σ ⟨k - 2 - t + 2, by omega⟩ := fun h => by
        have := σ.injective h; simp [Fin.ext_iff] at this
      rw [convexTurn_swap13 hab hbc hac, htr, ite_true (by omega)]
      by_cases hp : t % 2 = 0
      · rw [ite_true hp, ite_true (by omega)]; rfl
      · rw [ite_false hp, ite_false (by omega)]; rfl
    have hpre := zigzag_sandwich_lt g1 hg1_inj hg1_01 hg1_turns
    have hb_lt := b.2
    by_contra hb_ne
    have hb_lt_max : b.1 < n - 1 := by
      have : b.1 ≠ n - 1 := fun h => hb_ne (Fin.ext h); omega
    let idx := σ.symm ⟨n - 1, by omega⟩
    have hidx_val : (σ idx).1 = n - 1 := by simp [idx]
    have hidx_lt := idx.2
    by_cases h1 : idx.1 < k - 1
    · have hp := (hpre (k - 2 - idx.1) (by omega)).2
      rw [hg1_1] at hp
      dsimp only [g1] at hp
      have e_idx : (⟨k - (k - 2 - idx.1 + 2), by omega⟩ : Fin n) = idx := by
        apply Fin.ext; change k - (k - 2 - idx.1 + 2) = idx.1; omega
      rw [e_idx, hidx_val] at hp; have := hk1_lt_b.2; omega
    · by_cases h2 : idx.1 = k - 1
      · have : idx = ⟨k - 1, by omega⟩ := Fin.ext h2
        rw [this] at hidx_val; omega
      · by_cases h3 : idx.1 = k
        · have : idx = ⟨k, by omega⟩ := Fin.ext h3
          rw [this, hσ_k] at hidx_val; dsimp at hidx_val; omega
        · by_cases h4 : idx.1 = k + 1
          · have : idx = ⟨k + 1, by omega⟩ := Fin.ext h4
            rw [this] at hidx_val; omega
          · have hs := (hsuf (idx.1 - k - 2) (by omega)).2
            rw [hg2_1] at hs
            dsimp only [g2] at hs
            have e_idx : (⟨k + (idx.1 - k - 2 + 2), by omega⟩ : Fin n) = idx := by
              apply Fin.ext; change k + (idx.1 - k - 2 + 2) = idx.1; omega
            rw [e_idx, hidx_val] at hs; omega

private lemma nearZigzag_forced_bridge {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (π : Equiv.Perm (Fin n)) (hcode : convexTurningCode π = nearZigzagCode n k) :
    let r : Fin n := if k % 2 = 1 then π ⟨k + 1, by omega⟩ else π ⟨k, by omega⟩
    let σ : Equiv.Perm (Fin n) := (rotPerm n r).symm * π
    (if k % 2 = 1 then σ ⟨k, by omega⟩ = ⟨n - 1, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ = ⟨0, by omega⟩
     else σ ⟨k, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ = ⟨n - 1, by omega⟩) := by
  intro r σ
  have hσcode : convexTurningCode σ = nearZigzagCode n k := by
    rw [convexTurningCode_rot_symm, hcode]
  by_cases hodd : k % 2 = 1
  · rw [ite_true hodd]
    have hσ_k1 : σ ⟨k + 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp only [σ, r, ite_true hodd, Equiv.Perm.coe_mul, Function.comp_apply,
        rotPerm_symm_apply_val]
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    exact ⟨nearZigzag_forced_bridge_odd hk1 hk2 hodd σ hσcode hσ_k1, hσ_k1⟩
  · rw [ite_false hodd]
    have hσ_k : σ ⟨k, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp only [σ, r, ite_false hodd, Equiv.Perm.coe_mul, Function.comp_apply,
        rotPerm_symm_apply_val]
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    exact ⟨hσ_k, nearZigzag_forced_bridge_even hk1 hk2 hodd σ hσcode hσ_k⟩

private lemma dite_true {α : Type*} {p : Prop} [inst : Decidable p] (hp : p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = a hp := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

private def embZero {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) : Fin n :=
  ⟨if t.1 = 0 then 0 else (A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩).1 + 1, by
    by_cases ht : t.1 = 0
    · rw [ite_true ht]; omega
    · rw [ite_false ht]; have := (A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩).2; omega⟩

private lemma embZero_strictMono {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) : StrictMono (embZero hn hm A hA) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  rw [Fin.lt_def] at hxy ⊢
  change x < y at hxy
  dsimp only [embZero]
  by_cases hx0 : x = 0
  · rw [ite_true hx0, ite_false (by omega)]; omega
  · rw [ite_false hx0, ite_false (by omega)]
    have hlt : (⟨x - 1, by omega⟩ : Fin m) < ⟨y - 1, by omega⟩ := by
      rw [Fin.lt_def]; change x - 1 < y - 1; omega
    have hmono := (A.orderEmbOfFin hA).strictMono hlt
    rw [Fin.lt_def] at hmono; omega

private def embLastAux {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) : Fin n :=
  ⟨if t.1 = 0 then 0 else (A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩).1 + 2, by
    by_cases ht : t.1 = 0
    · rw [ite_true ht]; omega
    · rw [ite_false ht]; have := (A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩).2; omega⟩

private lemma embLastAux_strictMono {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) : StrictMono (embLastAux hn hm A hA) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  rw [Fin.lt_def] at hxy ⊢
  change x < y at hxy
  dsimp only [embLastAux]
  by_cases hx0 : x = 0
  · rw [ite_true hx0, ite_false (by omega)]; omega
  · rw [ite_false hx0, ite_false (by omega)]
    have hlt : (⟨x - 1, by omega⟩ : Fin m) < ⟨y - 1, by omega⟩ := by
      rw [Fin.lt_def]; change x - 1 < y - 1; omega
    have hmono := (A.orderEmbOfFin hA).strictMono hlt
    rw [Fin.lt_def] at hmono; omega

private def embLast {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) : Fin n :=
  rotPerm n ⟨n - 1, by omega⟩ (embLastAux hn hm A hA t)

private lemma embLast_val {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) :
    (embLast hn hm A hA t).1 =
      if t.1 = 0 then n - 1
      else (A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩).1 + 1 := by
  dsimp only [embLast, rotPerm_apply_val, embLastAux]
  by_cases ht : t.1 = 0
  · rw [ite_true ht, ite_true ht, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_false ht, ite_false ht]
    set u := A.orderEmbOfFin hA ⟨t.1 - 1, by have := t.2; omega⟩
    have hu := u.2
    rw [show u.1 + 2 + (n - 1) = (u.1 + 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private def rzigPerm (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin k) :=
  reflPerm k * zigzagPerm k ⟨0, by omega⟩

private lemma rzigPerm_zero {k : ℕ} (hk : 1 ≤ k) :
    rzigPerm k hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [rzigPerm, reflPerm, zigzagFun]

private def chainZero {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) : Fin n :=
  embZero hn hm A hA (rzigPerm (m + 1) (by omega) t)

private def chainLast {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (A : Finset (Fin (n - 2)))
    (hA : A.card = m) (t : Fin (m + 1)) : Fin n :=
  embLast hn hm A hA (zigzagPerm (m + 1) ⟨0, by omega⟩ t)

private lemma chainZero_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) :
    chainZero hn hm A hA ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  unfold chainZero; rw [rzigPerm_zero]; ext; dsimp [embZero]

private lemma chainLast_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) :
    chainLast hn hm A hA ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  unfold chainLast
  have hz0 : zigzagPerm (m + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [zigzagFun]
  rw [hz0]; ext; rw [embLast_val, ite_true rfl]

private lemma chainZero_pos {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) {t : Fin (m + 1)} (ht : t.1 ≠ 0) :
    1 ≤ (chainZero hn hm A hA t).1 ∧ (chainZero hn hm A hA t).1 ≤ n - 2 ∧
    ∃ hlt : (chainZero hn hm A hA t).1 - 1 < n - 2,
      (⟨(chainZero hn hm A hA t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A := by
  unfold chainZero
  set u := rzigPerm (m + 1) (by omega) t
  have hu_ne : u.1 ≠ 0 := fun h => ht (by
    have heq : u = rzigPerm (m + 1) (by omega) ⟨0, by omega⟩ := by
      rw [rzigPerm_zero]; exact Fin.ext h
    exact congrArg Fin.val ((rzigPerm (m + 1) (by omega)).injective heq))
  have hval : (embZero hn hm A hA u).1 =
      (A.orderEmbOfFin hA ⟨u.1 - 1, by have := u.2; omega⟩).1 + 1 := by
    dsimp [embZero]; rw [ite_false hu_ne]
  set x := A.orderEmbOfFin hA ⟨u.1 - 1, by have := u.2; omega⟩
  have hx_lt := x.2
  have hx_mem : x ∈ A := Finset.orderEmbOfFin_mem A hA _
  rw [hval]
  refine ⟨by omega, by omega, by omega, ?_⟩
  have heq : (⟨x.1 + 1 - 1, by omega⟩ : Fin (n - 2)) = x := Fin.ext (by change x.1 + 1 - 1 = x.1; omega)
  rwa [heq]

private lemma chainLast_pos {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) {t : Fin (m + 1)} (ht : t.1 ≠ 0) :
    1 ≤ (chainLast hn hm A hA t).1 ∧ (chainLast hn hm A hA t).1 ≤ n - 2 ∧
    ∃ hlt : (chainLast hn hm A hA t).1 - 1 < n - 2,
      (⟨(chainLast hn hm A hA t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A := by
  unfold chainLast
  set u := zigzagPerm (m + 1) ⟨0, by omega⟩ t
  have hu_ne : u.1 ≠ 0 := fun h => ht (by
    have hz0 : zigzagPerm (m + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [zigzagFun]
    have heq : u = zigzagPerm (m + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [hz0]; exact Fin.ext h
    exact congrArg Fin.val ((zigzagPerm (m + 1) ⟨0, by omega⟩).injective heq))
  have hval : (embLast hn hm A hA u).1 =
      (A.orderEmbOfFin hA ⟨u.1 - 1, by have := u.2; omega⟩).1 + 1 := by
    rw [embLast_val, ite_false hu_ne]
  set x := A.orderEmbOfFin hA ⟨u.1 - 1, by have := u.2; omega⟩
  have hx_lt := x.2
  have hx_mem : x ∈ A := Finset.orderEmbOfFin_mem A hA _
  rw [hval]
  refine ⟨by omega, by omega, by omega, ?_⟩
  have heq : (⟨x.1 + 1 - 1, by omega⟩ : Fin (n - 2)) = x := Fin.ext (by change x.1 + 1 - 1 = x.1; omega)
  rwa [heq]

private lemma chainZero_inj {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) :
    Function.Injective (chainZero hn hm A hA) :=
  (embZero_strictMono hn hm A hA).injective.comp (rzigPerm (m + 1) (by omega)).injective

private lemma chainLast_inj {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) :
    Function.Injective (chainLast hn hm A hA) :=
  (rotPerm n ⟨n - 1, by omega⟩).injective.comp
    ((embLastAux_strictMono hn hm A hA).injective.comp (zigzagPerm (m + 1) ⟨0, by omega⟩).injective)

private lemma chainZero_turn {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) {j : ℕ} (hj : j + 2 < m + 1) :
    convexTurn (chainZero hn hm A hA ⟨j, by omega⟩) (chainZero hn hm A hA ⟨j + 1, by omega⟩)
      (chainZero hn hm A hA ⟨j + 2, hj⟩) = if j % 2 = 0 then Turn.R else Turn.L := by
  unfold chainZero
  have hab : rzigPerm (m + 1) (by omega) ⟨j, by omega⟩ ≠
      rzigPerm (m + 1) (by omega) ⟨j + 1, by omega⟩ := fun h => by
    have := (rzigPerm (m + 1) (by omega)).injective h; simp [Fin.ext_iff] at this
  rw [convexTurn_strictMono (embZero_strictMono hn hm A hA) hab]
  have hcode := congrFun (convexTurningCode_refl (zigzagPerm (m + 1) ⟨0, by omega⟩)) ⟨j, by omega⟩
  rw [convexTurningCode_zigzagPerm (by omega)] at hcode
  unfold rzigPerm
  change convexTurningCode (reflPerm (m + 1) * zigzagPerm (m + 1) ⟨0, _⟩) ⟨j, by omega⟩ = _
  rw [hcode]
  unfold compCode zigzagCode; dsimp only; split_ifs <;> rfl

private lemma chainLast_turn {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) {j : ℕ} (hj : j + 2 < m + 1) :
    convexTurn (chainLast hn hm A hA ⟨j, by omega⟩) (chainLast hn hm A hA ⟨j + 1, by omega⟩)
      (chainLast hn hm A hA ⟨j + 2, hj⟩) = if j % 2 = 0 then Turn.L else Turn.R := by
  unfold chainLast embLast
  rw [convexTurn_rot]
  have hab : zigzagPerm (m + 1) ⟨0, by omega⟩ ⟨j, by omega⟩ ≠
      zigzagPerm (m + 1) ⟨0, by omega⟩ ⟨j + 1, by omega⟩ := fun h => by
    have := (zigzagPerm (m + 1) ⟨0, by omega⟩).injective h; simp [Fin.ext_iff] at this
  rw [convexTurn_strictMono (embLastAux_strictMono hn hm A hA) hab]
  have hz := congrFun (convexTurningCode_zigzagPerm (n := m + 1) (by omega) ⟨0, by omega⟩) ⟨j, by omega⟩
  exact hz

private lemma convexTurn_revOrder {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    convexTurn (revOrderPerm n a) (revOrderPerm n b) (revOrderPerm n c) =
      flipTurn (convexTurn a b c) := by
  have hab_r : revOrderPerm n a ≠ revOrderPerm n b := fun h => hab ((revOrderPerm n).injective h)
  unfold convexTurn
  change (if cycSub n (revOrderPerm n b).1 (revOrderPerm n a).1 <
      cycSub n (revOrderPerm n c).1 (revOrderPerm n a).1 then Turn.L else Turn.R) =
    flipTurn (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R)
  have hiff : (cycSub n (revOrderPerm n b).1 (revOrderPerm n a).1 <
      cycSub n (revOrderPerm n c).1 (revOrderPerm n a).1) ↔
      ¬ (cycSub n b.1 a.1 < cycSub n c.1 a.1) := by
    rw [convex_ccw_triple_iff hab_r, convex_ccw_triple_iff hab]
    have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
    have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    dsimp only at hab' hbc' hac' ⊢
    simp only [Fin.lt_def, revOrderPerm, Equiv.coe_fn_mk]
    omega
  by_cases h : cycSub n b.1 a.1 < cycSub n c.1 a.1
  · rw [ite_true h, ite_false (by simpa [h] using hiff)]; rfl
  · rw [ite_false h, ite_true (hiff.mpr h)]; rfl

private lemma zigzag_extremal_step {n m : ℕ} (_hm : 1 ≤ m) (g : Fin (m + 1) → Fin n)
    (hinj : Function.Injective g)
    (h01 : (g ⟨0, by omega⟩).1 < (g ⟨1, by omega⟩).1)
    (hturns : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (g ⟨j, by omega⟩) (g ⟨j + 1, by omega⟩) (g ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L) :
    ∀ (j u : ℕ) (hj : j < m) (hu : u < m + 1), j + 1 ≤ u →
      if j % 2 = 0 then (g ⟨u, hu⟩).1 ≤ (g ⟨j + 1, by omega⟩).1
      else (g ⟨j + 1, by omega⟩).1 ≤ (g ⟨u, hu⟩).1 := by
  have hstep : ∀ q : ℕ, (hq : q + 1 < m) →
      (if q % 2 = 0 then (g ⟨q, by omega⟩).1 < (g ⟨q + 1, by omega⟩).1
       else (g ⟨q + 1, by omega⟩).1 < (g ⟨q, by omega⟩).1) →
      (if q % 2 = 0 then
         (g ⟨q, by omega⟩).1 < (g ⟨q + 2, by omega⟩).1 ∧
         (g ⟨q + 2, by omega⟩).1 < (g ⟨q + 1, by omega⟩).1
       else
         (g ⟨q + 1, by omega⟩).1 < (g ⟨q + 2, by omega⟩).1 ∧
         (g ⟨q + 2, by omega⟩).1 < (g ⟨q, by omega⟩).1) := by
    intro q hq hadj
    have htr := hturns q (by omega)
    set a := g ⟨q, by omega⟩; set b := g ⟨q + 1, by omega⟩; set c := g ⟨q + 2, by omega⟩
    have hab : a ≠ b := fun h => by have := hinj h; simp [Fin.ext_iff] at this
    have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp [Fin.ext_iff] at this
    have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h => by have := hinj h; simp [Fin.ext_iff] at this
    unfold convexTurn at htr
    change (if cycSub n b.1 a.1 < cycSub n c.1 a.1 then Turn.L else Turn.R) = _ at htr
    by_cases hp : q % 2 = 0
    · rw [ite_true hp] at hadj htr ⊢
      by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
      · rw [ite_true hccw] at htr; cases htr
      · have hnot := mt (convex_ccw_triple_iff hab).mpr hccw
        simp only [Fin.lt_def] at hnot; omega
    · rw [ite_false hp] at hadj htr ⊢
      by_cases hccw : cycSub n b.1 a.1 < cycSub n c.1 a.1
      · have hyes := (convex_ccw_triple_iff hab).mp hccw
        simp only [Fin.lt_def] at hyes; omega
      · rw [ite_false hccw] at htr; cases htr
  have hadj : ∀ q : ℕ, (hq : q < m) →
      if q % 2 = 0 then (g ⟨q, by omega⟩).1 < (g ⟨q + 1, by omega⟩).1
      else (g ⟨q + 1, by omega⟩).1 < (g ⟨q, by omega⟩).1 := by
    intro q
    induction q with
    | zero => intro _; rw [ite_true rfl]; exact h01
    | succ q ih =>
      intro hq1
      have hs := hstep q hq1 (ih (by omega))
      by_cases hp : q % 2 = 0
      · rw [ite_true hp] at hs; rw [ite_false (by omega)]; exact hs.2
      · rw [ite_false hp] at hs; rw [ite_true (by omega)]; exact hs.1
  have hnest : ∀ (j d : ℕ) (hjd : j + d < m),
      min (g ⟨j, by omega⟩).1 (g ⟨j + 1, by omega⟩).1 ≤
        min (g ⟨j + d, by omega⟩).1 (g ⟨j + d + 1, by omega⟩).1 ∧
      max (g ⟨j + d, by omega⟩).1 (g ⟨j + d + 1, by omega⟩).1 ≤
        max (g ⟨j, by omega⟩).1 (g ⟨j + 1, by omega⟩).1 := by
    intro j d
    induction d with
    | zero =>
      intro hjd
      have e0 : (⟨j + 0, by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ :=
        Fin.ext (by change j + 0 = j; omega)
      have e1 : (⟨j + 0 + 1, by omega⟩ : Fin (m + 1)) = ⟨j + 1, by omega⟩ :=
        Fin.ext (by change j + 0 + 1 = j + 1; omega)
      rw [e0, e1]; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro hjd1
      rcases ih (by omega) with ⟨hmin, hmax⟩
      have hs := hstep (j + d) (by omega) (hadj (j + d) (by omega))
      have e1 : (⟨j + (d + 1), by omega⟩ : Fin (m + 1)) = ⟨j + d + 1, by omega⟩ :=
        Fin.ext (by change j + (d + 1) = j + d + 1; omega)
      have e2 : (⟨j + (d + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨j + d + 2, by omega⟩ :=
        Fin.ext (by change j + (d + 1) + 1 = j + d + 2; omega)
      rw [e1, e2]
      by_cases hp : (j + d) % 2 = 0
      · rw [ite_true hp] at hs; omega
      · rw [ite_false hp] at hs; omega
  intro j u hj hu hju
  have hn_u := hnest j (u - 1 - j) (by omega)
  have eu : (⟨j + (u - 1 - j) + 1, by omega⟩ : Fin (m + 1)) = ⟨u, hu⟩ :=
    Fin.ext (by change j + (u - 1 - j) + 1 = u; omega)
  rw [eu] at hn_u
  have hj_adj := hadj j hj
  by_cases hp : j % 2 = 0
  · rw [ite_true hp] at hj_adj ⊢; omega
  · rw [ite_false hp] at hj_adj ⊢; omega

private lemma same_range_zigzag_unique {n m : ℕ} (hm : 1 ≤ m)
    (f₁ f₂ : Fin (m + 1) → Fin n)
    (hinj₁ : Function.Injective f₁) (hinj₂ : Function.Injective f₂)
    (h0 : f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩)
    (h01₁ : (f₁ ⟨0, by omega⟩).1 < (f₁ ⟨1, by omega⟩).1)
    (h01₂ : (f₂ ⟨0, by omega⟩).1 < (f₂ ⟨1, by omega⟩).1)
    (hrange : ∀ v : Fin n, (∃ t, f₁ t = v) ↔ (∃ t, f₂ t = v))
    (hturns₁ : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (f₁ ⟨j, by omega⟩) (f₁ ⟨j + 1, by omega⟩) (f₁ ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L)
    (hturns₂ : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (f₂ ⟨j, by omega⟩) (f₂ ⟨j + 1, by omega⟩) (f₂ ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L) :
    f₁ = f₂ := by
  have hext₁ := zigzag_extremal_step hm f₁ hinj₁ h01₁ hturns₁
  have hext₂ := zigzag_extremal_step hm f₂ hinj₂ h01₂ hturns₂
  have hind : ∀ k : ℕ, (hk : k < m + 1) → ∀ s : ℕ, (hs : s ≤ k) →
      f₁ ⟨s, by omega⟩ = f₂ ⟨s, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      have hs0 : s = 0 := by omega
      subst hs0; exact h0
    | succ j ih =>
      intro hj1 s hs
      by_cases hsj : s ≤ j
      · exact ih (by omega) s hsj
      · have hs_eq : s = j + 1 := by omega
        subst hs_eq
        rcases (hrange (f₂ ⟨j + 1, hj1⟩)).mpr ⟨⟨j + 1, hj1⟩, rfl⟩ with ⟨u₁, hu₁⟩
        rcases (hrange (f₁ ⟨j + 1, hj1⟩)).mp ⟨⟨j + 1, hj1⟩, rfl⟩ with ⟨u₂, hu₂⟩
        have hu₁_ge : j + 1 ≤ u₁.1 := by
          by_contra hlt
          have heq := ih (by omega) u₁.1 (by omega)
          have h2 : f₂ ⟨u₁.1, by omega⟩ = f₂ ⟨j + 1, hj1⟩ := heq.symm.trans hu₁
          have := hinj₂ h2; simp [Fin.ext_iff] at this; omega
        have hu₂_ge : j + 1 ≤ u₂.1 := by
          by_contra hlt
          have heq := ih (by omega) u₂.1 (by omega)
          have h1 : f₁ ⟨u₂.1, by omega⟩ = f₁ ⟨j + 1, hj1⟩ := heq.trans hu₂
          have := hinj₁ h1; simp [Fin.ext_iff] at this; omega
        have hb₁ := hext₁ j u₁.1 (by omega) u₁.2 hu₁_ge
        have hb₂ := hext₂ j u₂.1 (by omega) u₂.2 hu₂_ge
        have hv₁ : (f₁ ⟨u₁.1, u₁.2⟩).1 = (f₂ ⟨j + 1, hj1⟩).1 := congrArg Fin.val hu₁
        have hv₂ : (f₂ ⟨u₂.1, u₂.2⟩).1 = (f₁ ⟨j + 1, hj1⟩).1 := congrArg Fin.val hu₂
        apply Fin.ext
        by_cases hp : j % 2 = 0
        · rw [ite_true hp] at hb₁ hb₂; omega
        · rw [ite_false hp] at hb₁ hb₂; omega
  funext ⟨t, ht⟩
  exact hind t ht t le_rfl

private lemma subset_chain_range_iff {n m : ℕ} (_hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m) (c : Fin n)
    (g : Fin (m + 1) → Fin n) (hginj : Function.Injective g)
    (hg0 : g ⟨0, by omega⟩ = c)
    (hg_mem : ∀ t : Fin (m + 1), t.1 ≠ 0 →
      1 ≤ (g t).1 ∧ ∃ hlt : (g t).1 - 1 < n - 2, (⟨(g t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A) :
    ∀ v : Fin n, (∃ t, g t = v) ↔
      (v = c ∨ (1 ≤ v.1 ∧ ∃ hlt : v.1 - 1 < n - 2, (⟨v.1 - 1, hlt⟩ : Fin (n - 2)) ∈ A)) := by
  let φ : Fin m → Fin (n - 2) := fun i =>
    let h := hg_mem ⟨i.1 + 1, by omega⟩ (by change i.1 + 1 ≠ 0; omega)
    ⟨(g ⟨i.1 + 1, by omega⟩).1 - 1, h.2.choose⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hi1 := (hg_mem ⟨i.1 + 1, by omega⟩ (by change i.1 + 1 ≠ 0; omega)).1
    have hj1 := (hg_mem ⟨j.1 + 1, by omega⟩ (by change j.1 + 1 ≠ 0; omega)).1
    have hval := congrArg Fin.val hij
    dsimp only [φ] at hval
    have hg_eq : g ⟨i.1 + 1, by omega⟩ = g ⟨j.1 + 1, by omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (hginj hg_eq)
    dsimp only at hidx
    exact Fin.ext (by omega)
  have hφ_sub : (Finset.univ : Finset (Fin m)).image φ ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hg_mem ⟨i.1 + 1, by omega⟩ (by change i.1 + 1 ≠ 0; omega)).2.choose_spec
  have hφ_eq : (Finset.univ : Finset (Fin m)).image φ = A :=
    Finset.eq_of_subset_of_card_le hφ_sub (by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin, hA])
  intro v
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t.1 = 0
    · left; rw [show t = ⟨0, by omega⟩ from Fin.ext ht, hg0]
    · right; exact hg_mem t ht
  · rintro (rfl | ⟨hv1, hlt, hmem⟩)
    · exact ⟨⟨0, by omega⟩, hg0⟩
    · have hx : (⟨v.1 - 1, hlt⟩ : Fin (n - 2)) ∈ (Finset.univ : Finset (Fin m)).image φ := by
        rwa [hφ_eq]
      rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
      refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
      have hi1 := (hg_mem ⟨i.1 + 1, by omega⟩ (by change i.1 + 1 ≠ 0; omega)).1
      have hval := congrArg Fin.val hi
      dsimp only [φ] at hval
      exact Fin.ext (by omega)

private lemma chainZero_unique {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m)
    (f : Fin (m + 1) → Fin n) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hf_mem : ∀ t : Fin (m + 1), t.1 ≠ 0 →
      1 ≤ (f t).1 ∧ ∃ hlt : (f t).1 - 1 < n - 2, (⟨(f t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A)
    (hfturns : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) (f ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L) :
    f = chainZero hn hm A hA := by
  have hc_mem : ∀ t : Fin (m + 1), t.1 ≠ 0 →
      1 ≤ (chainZero hn hm A hA t).1 ∧
      ∃ hlt : (chainZero hn hm A hA t).1 - 1 < n - 2,
        (⟨(chainZero hn hm A hA t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A :=
    fun t ht => ⟨(chainZero_pos hn hm A hA ht).1, (chainZero_pos hn hm A hA ht).2.2⟩
  have hrf := subset_chain_range_iff hm A hA ⟨0, by omega⟩ f hfinj hf0 hf_mem
  have hrc := subset_chain_range_iff hm A hA ⟨0, by omega⟩ (chainZero hn hm A hA)
    (chainZero_inj hn hm A hA) (chainZero_zero hn hm A hA) hc_mem
  have hf01 : (f ⟨0, by omega⟩).1 < (f ⟨1, by omega⟩).1 := by
    rw [hf0]; have := (hf_mem ⟨1, by omega⟩ (by change 1 ≠ 0; omega)).1; dsimp; omega
  have hc01 : (chainZero hn hm A hA ⟨0, by omega⟩).1 <
      (chainZero hn hm A hA ⟨1, by omega⟩).1 := by
    rw [chainZero_zero]
    have := (chainZero_pos hn hm A hA (t := ⟨1, by omega⟩) (by change 1 ≠ 0; omega)).1
    dsimp; omega
  exact same_range_zigzag_unique hm f (chainZero hn hm A hA) hfinj (chainZero_inj hn hm A hA)
    (hf0.trans (chainZero_zero hn hm A hA).symm) hf01 hc01
    (fun v => (hrf v).trans (hrc v).symm) hfturns (fun _ hj => chainZero_turn hn hm A hA hj)

private lemma chainLast_unique {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (A : Finset (Fin (n - 2))) (hA : A.card = m)
    (f : Fin (m + 1) → Fin n) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = ⟨n - 1, by omega⟩)
    (hf_mem : ∀ t : Fin (m + 1), t.1 ≠ 0 →
      1 ≤ (f t).1 ∧ ∃ hlt : (f t).1 - 1 < n - 2, (⟨(f t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A)
    (hfturns : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) (f ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.L else Turn.R) :
    f = chainLast hn hm A hA := by
  have hc_mem : ∀ t : Fin (m + 1), t.1 ≠ 0 →
      1 ≤ (chainLast hn hm A hA t).1 ∧
      ∃ hlt : (chainLast hn hm A hA t).1 - 1 < n - 2,
        (⟨(chainLast hn hm A hA t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ A :=
    fun t ht => ⟨(chainLast_pos hn hm A hA ht).1, (chainLast_pos hn hm A hA ht).2.2⟩
  have hrf := subset_chain_range_iff hm A hA ⟨n - 1, by omega⟩ f hfinj hf0 hf_mem
  have hrc := subset_chain_range_iff hm A hA ⟨n - 1, by omega⟩ (chainLast hn hm A hA)
    (chainLast_inj hn hm A hA) (chainLast_zero hn hm A hA) hc_mem
  let f' : Fin (m + 1) → Fin n := fun t => revOrderPerm n (f t)
  let c' : Fin (m + 1) → Fin n := fun t => revOrderPerm n (chainLast hn hm A hA t)
  have hf'01 : (f' ⟨0, by omega⟩).1 < (f' ⟨1, by omega⟩).1 := by
    dsimp only [f', revOrderPerm, Equiv.coe_fn_mk]; rw [hf0]
    rcases hf_mem ⟨1, by omega⟩ (by change 1 ≠ 0; omega) with ⟨_, hlt, _⟩
    dsimp only; omega
  have hc'01 : (c' ⟨0, by omega⟩).1 < (c' ⟨1, by omega⟩).1 := by
    dsimp only [c', revOrderPerm, Equiv.coe_fn_mk]; rw [chainLast_zero]
    have := (chainLast_pos hn hm A hA (t := ⟨1, by omega⟩) (by change 1 ≠ 0; omega)).2.1
    dsimp only; omega
  have hrange' : ∀ v : Fin n, (∃ t, f' t = v) ↔ (∃ t, c' t = v) := by
    intro v
    have he1 : (∃ t, f' t = v) ↔ (∃ t, f t = (revOrderPerm n).symm v) :=
      ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht]; simp [f']⟩,
       fun ⟨t, ht⟩ => ⟨t, by dsimp only [f']; rw [ht, Equiv.apply_symm_apply]⟩⟩
    have he2 : (∃ t, c' t = v) ↔ (∃ t, chainLast hn hm A hA t = (revOrderPerm n).symm v) :=
      ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht]; simp [c']⟩,
       fun ⟨t, ht⟩ => ⟨t, by dsimp only [c']; rw [ht, Equiv.apply_symm_apply]⟩⟩
    exact he1.trans ((hrf ((revOrderPerm n).symm v)).trans
      ((hrc ((revOrderPerm n).symm v)).symm.trans he2.symm))
  have hf'turns : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (f' ⟨j, by omega⟩) (f' ⟨j + 1, by omega⟩) (f' ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L := by
    intro j hj
    have hab : f ⟨j, by omega⟩ ≠ f ⟨j + 1, by omega⟩ := fun h => by
      have := hfinj h; simp [Fin.ext_iff] at this
    have hbc : f ⟨j + 1, by omega⟩ ≠ f ⟨j + 2, hj⟩ := fun h => by
      have := hfinj h; simp [Fin.ext_iff] at this
    have hac : f ⟨j, by omega⟩ ≠ f ⟨j + 2, hj⟩ := fun h => by
      have := hfinj h; simp [Fin.ext_iff] at this
    dsimp only [f']
    rw [convexTurn_revOrder hab hbc hac, hfturns j hj]
    split_ifs <;> rfl
  have hc'turns : ∀ j : ℕ, (hj : j + 2 < m + 1) →
      convexTurn (c' ⟨j, by omega⟩) (c' ⟨j + 1, by omega⟩) (c' ⟨j + 2, hj⟩) =
        if j % 2 = 0 then Turn.R else Turn.L := by
    intro j hj
    have hcinj := chainLast_inj hn hm A hA
    have hab : chainLast hn hm A hA ⟨j, by omega⟩ ≠ chainLast hn hm A hA ⟨j + 1, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hbc : chainLast hn hm A hA ⟨j + 1, by omega⟩ ≠ chainLast hn hm A hA ⟨j + 2, hj⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hac : chainLast hn hm A hA ⟨j, by omega⟩ ≠ chainLast hn hm A hA ⟨j + 2, hj⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    dsimp only [c']
    rw [convexTurn_revOrder hab hbc hac, chainLast_turn hn hm A hA hj]
    split_ifs <;> rfl
  have heq := same_range_zigzag_unique hm f' c'
    ((revOrderPerm n).injective.comp hfinj)
    ((revOrderPerm n).injective.comp (chainLast_inj hn hm A hA))
    (congrArg (revOrderPerm n) (hf0.trans (chainLast_zero hn hm A hA).symm))
    hf'01 hc'01 hrange' hf'turns hc'turns
  funext t
  exact (revOrderPerm n).injective (congrFun heq t)

private lemma sdiff_univ_card {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) :
    ((Finset.univ : Finset (Fin m)) \ S).card = m - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]

private lemma fin_bijective_of_injective {n : ℕ} {f : Fin n → Fin n}
    (hinj : Function.Injective f) : Function.Bijective f := by
  refine ⟨hinj, fun y => ?_⟩
  have heq : (Finset.univ : Finset (Fin n)).image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ hinj])
  have hy : y ∈ (Finset.univ : Finset (Fin n)).image f := by rw [heq]; exact Finset.mem_univ y
  rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private def nearZigzagBaseFun {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (S : Finset (Fin (n - 2))) (hS : S.card = k) (i : Fin n) : Fin n :=
  let Sc := (Finset.univ : Finset (Fin (n - 2))) \ S
  let hSc : Sc.card = n - 2 - k := sdiff_univ_card S hS
  if k % 2 = 1 then
    if i.1 ≤ k then
      chainLast hn hk1 S hS ⟨k - i.1, by omega⟩
    else
      chainZero hn (by omega) Sc hSc ⟨i.1 - (k + 1), by have := i.2; omega⟩
  else
    if i.1 ≤ k then
      chainZero hn hk1 S hS ⟨k - i.1, by omega⟩
    else
      chainLast hn (by omega) Sc hSc ⟨i.1 - (k + 1), by have := i.2; omega⟩

private lemma chainZero_ne_chainLast_disj {n m₁ m₂ : ℕ} (hn : 4 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {A B : Finset (Fin (n - 2))} (hA : A.card = m₁) (hB : B.card = m₂) (hdisj : Disjoint A B)
    (u : Fin (m₁ + 1)) (v : Fin (m₂ + 1)) :
    chainZero hn hm₁ A hA u ≠ chainLast hn hm₂ B hB v := by
  intro h
  by_cases hu : u.1 = 0
  · rw [show u = ⟨0, by omega⟩ from Fin.ext hu, chainZero_zero] at h
    by_cases hv : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv, chainLast_zero] at h
      have := congrArg Fin.val h; dsimp only at this; omega
    · have hv1 := (chainLast_pos hn hm₂ B hB hv).1
      rw [← h] at hv1; dsimp only at hv1; omega
  · rcases chainZero_pos hn hm₁ A hA hu with ⟨_, hu2, hult, humem⟩
    by_cases hv : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv, chainLast_zero] at h
      rw [h] at hu2; dsimp only at hu2; omega
    · rcases chainLast_pos hn hm₂ B hB hv with ⟨_, _, hvlt, hvmem⟩
      have helem : (⟨(chainZero hn hm₁ A hA u).1 - 1, hult⟩ : Fin (n - 2)) =
          ⟨(chainLast hn hm₂ B hB v).1 - 1, hvlt⟩ := Fin.ext (by dsimp only; rw [h])
      rw [helem] at humem
      exact Finset.disjoint_left.mp hdisj humem hvmem

private lemma nearZigzagBaseFun_inj {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (S : Finset (Fin (n - 2))) (hS : S.card = k) :
    Function.Injective (nearZigzagBaseFun hn hk1 hk2 S hS) := by
  intro x y hxy
  have hx_lt := x.2; have hy_lt := y.2
  unfold nearZigzagBaseFun at hxy
  set Sc := (Finset.univ : Finset (Fin (n - 2))) \ S
  set hSc : Sc.card = n - 2 - k := sdiff_univ_card S hS
  have hdisj_l : Disjoint Sc S :=
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ha).2 hb
  have hdisj_r : Disjoint S Sc := hdisj_l.symm
  dsimp only at hxy
  by_cases hodd : k % 2 = 1
  · rw [ite_true hodd, ite_true hodd] at hxy
    by_cases hx : x.1 ≤ k <;> by_cases hy : y.1 ≤ k
    · rw [ite_true hx, ite_true hy] at hxy
      have h := congrArg Fin.val (chainLast_inj hn hk1 S hS hxy)
      dsimp only at h; exact Fin.ext (by omega)
    · rw [ite_true hx, ite_false hy] at hxy
      exact False.elim (chainZero_ne_chainLast_disj hn (by omega) hk1 hSc hS hdisj_l _ _ hxy.symm)
    · rw [ite_false hx, ite_true hy] at hxy
      exact False.elim (chainZero_ne_chainLast_disj hn (by omega) hk1 hSc hS hdisj_l _ _ hxy)
    · rw [ite_false hx, ite_false hy] at hxy
      have h := congrArg Fin.val (chainZero_inj hn (by omega) Sc hSc hxy)
      dsimp only at h; exact Fin.ext (by omega)
  · rw [ite_false hodd, ite_false hodd] at hxy
    by_cases hx : x.1 ≤ k <;> by_cases hy : y.1 ≤ k
    · rw [ite_true hx, ite_true hy] at hxy
      have h := congrArg Fin.val (chainZero_inj hn hk1 S hS hxy)
      dsimp only at h; exact Fin.ext (by omega)
    · rw [ite_true hx, ite_false hy] at hxy
      exact False.elim (chainZero_ne_chainLast_disj hn hk1 (by omega) hS hSc hdisj_r _ _ hxy)
    · rw [ite_false hx, ite_true hy] at hxy
      exact False.elim (chainZero_ne_chainLast_disj hn hk1 (by omega) hS hSc hdisj_r _ _ hxy.symm)
    · rw [ite_false hx, ite_false hy] at hxy
      have h := congrArg Fin.val (chainLast_inj hn (by omega) Sc hSc hxy)
      dsimp only at h; exact Fin.ext (by omega)

open Classical in
private noncomputable def nearZigzagBasePerm {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (S : Finset (Fin (n - 2))) (hS : S.card = k) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (nearZigzagBaseFun hn hk1 hk2 S hS)
    (fin_bijective_of_injective (nearZigzagBaseFun_inj hn hk1 hk2 S hS))

private lemma nearZigzagBasePerm_apply {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (S : Finset (Fin (n - 2))) (hS : S.card = k) (i : Fin n) :
    nearZigzagBasePerm hn hk1 hk2 S hS i = nearZigzagBaseFun hn hk1 hk2 S hS i := rfl

private noncomputable def nearZigzagBuild {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (r : Fin n) (S : Finset (Fin (n - 2))) (hS : S.card = k) : Equiv.Perm (Fin n) :=
  rotPerm n r * nearZigzagBasePerm hn hk1 hk2 S hS

private lemma bridgeTurn_mid_last_zero {n : ℕ} (hn : 4 ≤ n) {x : Fin n}
    (hx1 : 1 ≤ x.1) (hx2 : x.1 ≤ n - 2) {h1 : n - 1 < n} {h0 : 0 < n} :
    convexTurn x ⟨n - 1, h1⟩ ⟨0, h0⟩ = Turn.L := by
  unfold convexTurn
  have hab : x ≠ ⟨n - 1, h1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hlt : cycSub n (n - 1) x.1 < cycSub n 0 x.1 := by
    exact (convex_ccw_triple_iff (a := x) (b := ⟨n - 1, h1⟩) (c := ⟨0, h0⟩) hab).mpr
      (Or.inr (Or.inr ⟨by rw [Fin.lt_def]; dsimp; omega, by rw [Fin.lt_def]; dsimp; omega⟩))
  exact ite_true hlt Turn.L Turn.R

private lemma bridgeTurn_last_zero_mid {n : ℕ} (hn : 4 ≤ n) {y : Fin n}
    (hy1 : 1 ≤ y.1) (hy2 : y.1 ≤ n - 2) {h1 : n - 1 < n} {h0 : 0 < n} :
    convexTurn ⟨n - 1, h1⟩ ⟨0, h0⟩ y = Turn.L := by
  unfold convexTurn
  have hab : (⟨n - 1, h1⟩ : Fin n) ≠ ⟨0, h0⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hlt : cycSub n 0 (n - 1) < cycSub n y.1 (n - 1) := by
    exact (convex_ccw_triple_iff (a := ⟨n - 1, h1⟩) (b := ⟨0, h0⟩) (c := y) hab).mpr
      (Or.inr (Or.inl ⟨by rw [Fin.lt_def]; dsimp; omega, by rw [Fin.lt_def]; dsimp; omega⟩))
  exact ite_true hlt Turn.L Turn.R

private lemma bridgeTurn_mid_zero_last {n : ℕ} (hn : 4 ≤ n) {x : Fin n}
    (hx1 : 1 ≤ x.1) (_hx2 : x.1 ≤ n - 2) {h0 : 0 < n} {h1 : n - 1 < n} :
    convexTurn x ⟨0, h0⟩ ⟨n - 1, h1⟩ = Turn.R := by
  unfold convexTurn
  have hab : x ≠ ⟨0, h0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hlt : ¬ cycSub n 0 x.1 < cycSub n (n - 1) x.1 := by
    rw [convex_ccw_triple_iff (a := x) (b := ⟨0, h0⟩) (c := ⟨n - 1, h1⟩) hab]
    simp only [Fin.lt_def]; omega
  exact ite_false hlt Turn.L Turn.R

private lemma bridgeTurn_zero_last_mid {n : ℕ} (hn : 4 ≤ n) {y : Fin n}
    (hy1 : 1 ≤ y.1) (_hy2 : y.1 ≤ n - 2) {h0 : 0 < n} {h1 : n - 1 < n} :
    convexTurn ⟨0, h0⟩ ⟨n - 1, h1⟩ y = Turn.R := by
  unfold convexTurn
  have hab : (⟨0, h0⟩ : Fin n) ≠ ⟨n - 1, h1⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hlt : ¬ cycSub n (n - 1) 0 < cycSub n y.1 0 := by
    rw [convex_ccw_triple_iff (a := ⟨0, h0⟩) (b := ⟨n - 1, h1⟩) (c := y) hab]
    simp only [Fin.lt_def]; omega
  exact ite_false hlt Turn.L Turn.R

private lemma convexTurningCode_nearZigzagBase_odd {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k + 3 ≤ n) (hodd : k % 2 = 1) (S : Finset (Fin (n - 2))) (hS : S.card = k)
    (idx : ℕ) (hidx : idx < n - 2) :
    convexTurningCode (nearZigzagBasePerm hn hk1 hk2 S hS) ⟨idx, hidx⟩ =
      nearZigzagCode n k ⟨idx, hidx⟩ := by
  unfold convexTurningCode nearZigzagCode
  dsimp only
  rw [nearZigzagBasePerm_apply, nearZigzagBasePerm_apply, nearZigzagBasePerm_apply]
  unfold nearZigzagBaseFun
  set Sc := (Finset.univ : Finset (Fin (n - 2))) \ S
  set hSc : Sc.card = n - 2 - k := sdiff_univ_card S hS
  dsimp only
  rw [ite_true hodd, ite_true hodd, ite_true hodd]
  by_cases h1 : idx + 2 ≤ k
  · rw [ite_true (show idx ≤ k by omega), ite_true (show idx + 1 ≤ k by omega),
      ite_true h1, ite_true (show idx < k by omega)]
    let j := k - 2 - idx
    have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨j + 2, by omega⟩ :=
      Fin.ext (by change k - idx = j + 2; omega)
    have e1 : (⟨k - (idx + 1), by omega⟩ : Fin (k + 1)) = ⟨j + 1, by omega⟩ :=
      Fin.ext (by change k - (idx + 1) = j + 1; omega)
    have e2 : (⟨k - (idx + 2), by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ :=
      Fin.ext (by change k - (idx + 2) = j; omega)
    rw [e0, e1, e2]
    have hcinj := chainLast_inj hn hk1 S hS
    have hab : chainLast hn hk1 S hS ⟨j, by omega⟩ ≠ chainLast hn hk1 S hS ⟨j + 1, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hbc : chainLast hn hk1 S hS ⟨j + 1, by omega⟩ ≠ chainLast hn hk1 S hS ⟨j + 2, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hac : chainLast hn hk1 S hS ⟨j, by omega⟩ ≠ chainLast hn hk1 S hS ⟨j + 2, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    rw [convexTurn_swap13 hab hbc hac, chainLast_turn hn hk1 S hS (by omega)]
    by_cases hp : idx % 2 = 0
    · rw [ite_true hp, ite_false (show ¬ j % 2 = 0 by omega)]; rfl
    · rw [ite_false hp, ite_true (show j % 2 = 0 by omega)]; rfl
  · by_cases h2 : idx = k - 1
    · rw [ite_true (show idx ≤ k by omega), ite_true (show idx + 1 ≤ k by omega),
        ite_false (show ¬ idx + 2 ≤ k by omega), ite_true (show idx < k by omega),
        ite_true (show idx % 2 = 0 by omega)]
      have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by change k - idx = 1; omega)
      have e1 : (⟨k - (idx + 1), by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change k - (idx + 1) = 0; omega)
      have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change idx + 2 - (k + 1) = 0; omega)
      rw [e0, e1, e2, chainLast_zero, chainZero_zero]
      rcases chainLast_pos hn hk1 S hS (t := ⟨1, by omega⟩) (by change 1 ≠ 0; omega) with
        ⟨hx1, hx2, _⟩
      exact bridgeTurn_mid_last_zero hn hx1 hx2
    · by_cases h3 : idx = k
      · rw [ite_true (show idx ≤ k by omega), ite_false (show ¬ idx + 1 ≤ k by omega),
          ite_false (show ¬ idx + 2 ≤ k by omega), ite_false (show ¬ idx < k by omega),
          ite_true (show idx % 2 = 1 by omega)]
        have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by change k - idx = 0; omega)
        have e1 : (⟨idx + 1 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by change idx + 1 - (k + 1) = 0; omega)
        have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by change idx + 2 - (k + 1) = 1; omega)
        rw [e0, e1, e2, chainLast_zero, chainZero_zero]
        rcases chainZero_pos hn (by omega) Sc hSc (t := ⟨1, by omega⟩)
          (by change 1 ≠ 0; omega) with ⟨hy1, hy2, _⟩
        exact bridgeTurn_last_zero_mid hn hy1 hy2
      · rw [ite_false (show ¬ idx ≤ k by omega), ite_false (show ¬ idx + 1 ≤ k by omega),
          ite_false (show ¬ idx + 2 ≤ k by omega), ite_false (show ¬ idx < k by omega)]
        let j := idx - (k + 1)
        have e1 : (⟨idx + 1 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (by change idx + 1 - (k + 1) = j + 1; omega)
        have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by change idx + 2 - (k + 1) = j + 2; omega)
        rw [e1, e2, chainZero_turn hn (by omega) Sc hSc (by omega)]
        by_cases hp : idx % 2 = 1
        · rw [ite_true hp, ite_false (show ¬ j % 2 = 0 by omega)]
        · rw [ite_false hp, ite_true (show j % 2 = 0 by omega)]

private lemma convexTurningCode_nearZigzagBase_even {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k + 3 ≤ n) (hodd : ¬ k % 2 = 1) (S : Finset (Fin (n - 2))) (hS : S.card = k)
    (idx : ℕ) (hidx : idx < n - 2) :
    convexTurningCode (nearZigzagBasePerm hn hk1 hk2 S hS) ⟨idx, hidx⟩ =
      nearZigzagCode n k ⟨idx, hidx⟩ := by
  unfold convexTurningCode nearZigzagCode
  dsimp only
  rw [nearZigzagBasePerm_apply, nearZigzagBasePerm_apply, nearZigzagBasePerm_apply]
  unfold nearZigzagBaseFun
  set Sc := (Finset.univ : Finset (Fin (n - 2))) \ S
  set hSc : Sc.card = n - 2 - k := sdiff_univ_card S hS
  dsimp only
  rw [ite_false hodd, ite_false hodd, ite_false hodd]
  by_cases h1 : idx + 2 ≤ k
  · rw [ite_true (show idx ≤ k by omega), ite_true (show idx + 1 ≤ k by omega),
      ite_true h1, ite_true (show idx < k by omega)]
    let j := k - 2 - idx
    have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨j + 2, by omega⟩ :=
      Fin.ext (by change k - idx = j + 2; omega)
    have e1 : (⟨k - (idx + 1), by omega⟩ : Fin (k + 1)) = ⟨j + 1, by omega⟩ :=
      Fin.ext (by change k - (idx + 1) = j + 1; omega)
    have e2 : (⟨k - (idx + 2), by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ :=
      Fin.ext (by change k - (idx + 2) = j; omega)
    rw [e0, e1, e2]
    have hcinj := chainZero_inj hn hk1 S hS
    have hab : chainZero hn hk1 S hS ⟨j, by omega⟩ ≠ chainZero hn hk1 S hS ⟨j + 1, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hbc : chainZero hn hk1 S hS ⟨j + 1, by omega⟩ ≠ chainZero hn hk1 S hS ⟨j + 2, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    have hac : chainZero hn hk1 S hS ⟨j, by omega⟩ ≠ chainZero hn hk1 S hS ⟨j + 2, by omega⟩ :=
      fun h => by have := hcinj h; simp [Fin.ext_iff] at this
    rw [convexTurn_swap13 hab hbc hac, chainZero_turn hn hk1 S hS (by omega)]
    by_cases hp : idx % 2 = 0
    · rw [ite_true hp, ite_true (show j % 2 = 0 by omega)]; rfl
    · rw [ite_false hp, ite_false (show ¬ j % 2 = 0 by omega)]; rfl
  · by_cases h2 : idx = k - 1
    · rw [ite_true (show idx ≤ k by omega), ite_true (show idx + 1 ≤ k by omega),
        ite_false (show ¬ idx + 2 ≤ k by omega), ite_true (show idx < k by omega),
        ite_false (show ¬ idx % 2 = 0 by omega)]
      have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by change k - idx = 1; omega)
      have e1 : (⟨k - (idx + 1), by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change k - (idx + 1) = 0; omega)
      have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change idx + 2 - (k + 1) = 0; omega)
      rw [e0, e1, e2, chainZero_zero, chainLast_zero]
      rcases chainZero_pos hn hk1 S hS (t := ⟨1, by omega⟩) (by change 1 ≠ 0; omega) with
        ⟨hx1, hx2, _⟩
      exact bridgeTurn_mid_zero_last hn hx1 hx2
    · by_cases h3 : idx = k
      · rw [ite_true (show idx ≤ k by omega), ite_false (show ¬ idx + 1 ≤ k by omega),
          ite_false (show ¬ idx + 2 ≤ k by omega), ite_false (show ¬ idx < k by omega),
          ite_false (show ¬ idx % 2 = 1 by omega)]
        have e0 : (⟨k - idx, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by change k - idx = 0; omega)
        have e1 : (⟨idx + 1 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by change idx + 1 - (k + 1) = 0; omega)
        have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by change idx + 2 - (k + 1) = 1; omega)
        rw [e0, e1, e2, chainZero_zero, chainLast_zero]
        rcases chainLast_pos hn (by omega) Sc hSc (t := ⟨1, by omega⟩)
          (by change 1 ≠ 0; omega) with ⟨hy1, hy2, _⟩
        exact bridgeTurn_zero_last_mid hn hy1 hy2
      · rw [ite_false (show ¬ idx ≤ k by omega), ite_false (show ¬ idx + 1 ≤ k by omega),
          ite_false (show ¬ idx + 2 ≤ k by omega), ite_false (show ¬ idx < k by omega)]
        let j := idx - (k + 1)
        have e1 : (⟨idx + 1 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (by change idx + 1 - (k + 1) = j + 1; omega)
        have e2 : (⟨idx + 2 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by change idx + 2 - (k + 1) = j + 2; omega)
        rw [e1, e2, chainLast_turn hn (by omega) Sc hSc (by omega)]
        by_cases hp : idx % 2 = 1
        · rw [ite_true hp, ite_true (show j % 2 = 0 by omega)]
        · rw [ite_false hp, ite_false (show ¬ j % 2 = 0 by omega)]

private lemma convexTurningCode_nearZigzagBuild {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k + 3 ≤ n) (r : Fin n) (S : Finset (Fin (n - 2))) (hS : S.card = k) :
    convexTurningCode (nearZigzagBuild hn hk1 hk2 r S hS) = nearZigzagCode n k := by
  unfold nearZigzagBuild
  rw [convexTurningCode_rot]
  funext ⟨idx, hidx⟩
  by_cases hodd : k % 2 = 1
  · exact convexTurningCode_nearZigzagBase_odd hn hk1 hk2 hodd S hS idx hidx
  · exact convexTurningCode_nearZigzagBase_even hn hk1 hk2 hodd S hS idx hidx

private lemma nearZigzagBuild_inj {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    {r₁ r₂ : Fin n} {S₁ S₂ : Finset (Fin (n - 2))}
    (hS₁ : S₁.card = k) (hS₂ : S₂.card = k)
    (heq : nearZigzagBuild hn hk1 hk2 r₁ S₁ hS₁ = nearZigzagBuild hn hk1 hk2 r₂ S₂ hS₂) :
    r₁ = r₂ ∧ S₁ = S₂ := by
  let idx0 : Fin n := if k % 2 = 1 then ⟨k + 1, by omega⟩ else ⟨k, by omega⟩
  have hbase0 : ∀ (S : Finset (Fin (n - 2))) (hS : S.card = k),
      nearZigzagBasePerm hn hk1 hk2 S hS idx0 = ⟨0, by omega⟩ := by
    intro S hS
    by_cases hodd : k % 2 = 1
    · have hidx : idx0 = ⟨k + 1, by omega⟩ := ite_true hodd _ _
      rw [hidx, nearZigzagBasePerm_apply]
      unfold nearZigzagBaseFun
      dsimp only
      rw [ite_true hodd, ite_false (by omega)]
      have e0 : (⟨k + 1 - (k + 1), by omega⟩ : Fin (n - 2 - k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change k + 1 - (k + 1) = 0; omega)
      rw [e0]; exact chainZero_zero hn (by omega) _ _
    · have hidx : idx0 = ⟨k, by omega⟩ := ite_false hodd _ _
      rw [hidx, nearZigzagBasePerm_apply]
      unfold nearZigzagBaseFun
      dsimp only
      rw [ite_false hodd, ite_true (by omega)]
      have e0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by change k - k = 0; omega)
      rw [e0]; exact chainZero_zero hn hk1 S hS
  have h0 := Equiv.congr_fun heq idx0
  simp only [nearZigzagBuild, Equiv.Perm.coe_mul, Function.comp_apply, hbase0] at h0
  have hrot0 : ∀ r : Fin n, rotPerm n r ⟨0, by omega⟩ = r := fun r => by
    ext; simp only [rotPerm_apply_val, Nat.zero_add]; exact Nat.mod_eq_of_lt r.2
  rw [hrot0, hrot0] at h0
  subst h0
  refine ⟨rfl, ?_⟩
  have hbase_eq : ∀ t : Fin n,
      nearZigzagBaseFun hn hk1 hk2 S₁ hS₁ t = nearZigzagBaseFun hn hk1 hk2 S₂ hS₂ t := by
    intro t
    have ht := Equiv.congr_fun heq t
    simp only [nearZigzagBuild, Equiv.Perm.coe_mul, Function.comp_apply,
      nearZigzagBasePerm_apply] at ht
    exact (rotPerm n r₁).injective ht
  apply Finset.eq_of_subset_of_card_le _ (by rw [hS₁, hS₂])
  intro x hx
  let v : Fin n := ⟨x.1 + 1, by have := x.2; omega⟩
  have hv1 : 1 ≤ v.1 := by dsimp [v]; omega
  have hvlt : v.1 - 1 < n - 2 := by dsimp [v]; exact x.2
  have hvx : (⟨v.1 - 1, hvlt⟩ : Fin (n - 2)) = x := Fin.ext rfl
  by_cases hodd : k % 2 = 1
  · have hc_mem : ∀ t : Fin (k + 1), t.1 ≠ 0 →
        1 ≤ (chainLast hn hk1 S₁ hS₁ t).1 ∧
        ∃ hlt : (chainLast hn hk1 S₁ hS₁ t).1 - 1 < n - 2,
          (⟨(chainLast hn hk1 S₁ hS₁ t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ S₁ :=
      fun t ht => ⟨(chainLast_pos hn hk1 S₁ hS₁ ht).1, (chainLast_pos hn hk1 S₁ hS₁ ht).2.2⟩
    have hrng := subset_chain_range_iff hk1 S₁ hS₁ ⟨n - 1, by omega⟩
      (chainLast hn hk1 S₁ hS₁) (chainLast_inj hn hk1 S₁ hS₁) (chainLast_zero hn hk1 S₁ hS₁) hc_mem
    rcases (hrng v).mpr (Or.inr ⟨hv1, hvlt, by rwa [hvx]⟩) with ⟨u, hu⟩
    have hu_ne : u.1 ≠ 0 := fun h => by
      rw [show u = ⟨0, by omega⟩ from Fin.ext h, chainLast_zero] at hu
      have := congrArg Fin.val hu; dsimp [v] at this; have := x.2; omega
    have hu_lt := u.2
    let i : Fin n := ⟨k - u.1, by omega⟩
    have hb := hbase_eq i
    unfold nearZigzagBaseFun at hb
    dsimp only [i] at hb
    rw [ite_true hodd, ite_true hodd, ite_true (by omega), ite_true (by omega)] at hb
    have eu : (⟨k - (k - u.1), by omega⟩ : Fin (k + 1)) = u :=
      Fin.ext (by change k - (k - u.1) = u.1; omega)
    rw [eu, hu] at hb
    rcases chainLast_pos hn hk1 S₂ hS₂ hu_ne with ⟨_, _, hlt2, hmem2⟩
    have helem : (⟨(chainLast hn hk1 S₂ hS₂ u).1 - 1, hlt2⟩ : Fin (n - 2)) = x :=
      Fin.ext (by dsimp only; rw [← hb]; exact congrArg Fin.val hvx)
    rwa [← helem]
  · have hc_mem : ∀ t : Fin (k + 1), t.1 ≠ 0 →
        1 ≤ (chainZero hn hk1 S₁ hS₁ t).1 ∧
        ∃ hlt : (chainZero hn hk1 S₁ hS₁ t).1 - 1 < n - 2,
          (⟨(chainZero hn hk1 S₁ hS₁ t).1 - 1, hlt⟩ : Fin (n - 2)) ∈ S₁ :=
      fun t ht => ⟨(chainZero_pos hn hk1 S₁ hS₁ ht).1, (chainZero_pos hn hk1 S₁ hS₁ ht).2.2⟩
    have hrng := subset_chain_range_iff hk1 S₁ hS₁ ⟨0, by omega⟩
      (chainZero hn hk1 S₁ hS₁) (chainZero_inj hn hk1 S₁ hS₁) (chainZero_zero hn hk1 S₁ hS₁) hc_mem
    rcases (hrng v).mpr (Or.inr ⟨hv1, hvlt, by rwa [hvx]⟩) with ⟨u, hu⟩
    have hu_ne : u.1 ≠ 0 := fun h => by
      rw [show u = ⟨0, by omega⟩ from Fin.ext h, chainZero_zero] at hu
      have := congrArg Fin.val hu; dsimp [v] at this; omega
    have hu_lt := u.2
    let i : Fin n := ⟨k - u.1, by omega⟩
    have hb := hbase_eq i
    unfold nearZigzagBaseFun at hb
    dsimp only [i] at hb
    rw [ite_false hodd, ite_false hodd, ite_true (by omega), ite_true (by omega)] at hb
    have eu : (⟨k - (k - u.1), by omega⟩ : Fin (k + 1)) = u :=
      Fin.ext (by change k - (k - u.1) = u.1; omega)
    rw [eu, hu] at hb
    rcases chainZero_pos hn hk1 S₂ hS₂ hu_ne with ⟨_, _, hlt2, hmem2⟩
    have helem : (⟨(chainZero hn hk1 S₂ hS₂ u).1 - 1, hlt2⟩ : Fin (n - 2)) = x :=
      Fin.ext (by dsimp only; rw [← hb]; exact congrArg Fin.val hvx)
    rwa [← helem]

private lemma revPrefix_turn_of_nearZigzag {n k : ℕ} (hk2 : k + 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσcode : convexTurningCode σ = nearZigzagCode n k)
    (j : ℕ) (hj : j + 2 < k + 1) :
    convexTurn (σ ⟨k - j, by omega⟩) (σ ⟨k - (j + 1), by omega⟩) (σ ⟨k - (j + 2), by omega⟩) =
      if (k - 2 - j) % 2 = 0 then Turn.R else Turn.L := by
  have htr := congrFun hσcode ⟨k - 2 - j, by omega⟩
  unfold convexTurningCode nearZigzagCode at htr
  dsimp only at htr
  have e0 : (⟨k - j, by omega⟩ : Fin n) = ⟨k - 2 - j + 2, by omega⟩ :=
    Fin.ext (by change k - j = k - 2 - j + 2; omega)
  have e1 : (⟨k - (j + 1), by omega⟩ : Fin n) = ⟨k - 2 - j + 1, by omega⟩ :=
    Fin.ext (by change k - (j + 1) = k - 2 - j + 1; omega)
  have e2 : (⟨k - (j + 2), by omega⟩ : Fin n) = ⟨k - 2 - j, by omega⟩ :=
    Fin.ext (by change k - (j + 2) = k - 2 - j; omega)
  rw [e0, e1, e2]
  have hab : σ ⟨k - 2 - j, by omega⟩ ≠ σ ⟨k - 2 - j + 1, by omega⟩ := fun h => by
    have := σ.injective h; simp [Fin.ext_iff] at this
  have hbc : σ ⟨k - 2 - j + 1, by omega⟩ ≠ σ ⟨k - 2 - j + 2, by omega⟩ := fun h => by
    have := σ.injective h; simp [Fin.ext_iff] at this
  have hac : σ ⟨k - 2 - j, by omega⟩ ≠ σ ⟨k - 2 - j + 2, by omega⟩ := fun h => by
    have := σ.injective h; simp [Fin.ext_iff] at this
  rw [convexTurn_swap13 hab hbc hac, htr, ite_true (by omega)]
  split_ifs <;> rfl

private lemma suffix_turn_of_nearZigzag {n k : ℕ} (hk2 : k + 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσcode : convexTurningCode σ = nearZigzagCode n k)
    (j : ℕ) (hj : j + 2 < n - 2 - k + 1) :
    convexTurn (σ ⟨k + 1 + j, by omega⟩) (σ ⟨k + 1 + (j + 1), by omega⟩)
      (σ ⟨k + 1 + (j + 2), by omega⟩) =
      if (k + 1 + j) % 2 = 1 then Turn.L else Turn.R := by
  have htr := congrFun hσcode ⟨k + 1 + j, by omega⟩
  unfold convexTurningCode nearZigzagCode at htr
  dsimp only at htr
  have e1 : (⟨k + 1 + (j + 1), by omega⟩ : Fin n) = ⟨k + 1 + j + 1, by omega⟩ :=
    Fin.ext (by change k + 1 + (j + 1) = k + 1 + j + 1; omega)
  have e2 : (⟨k + 1 + (j + 2), by omega⟩ : Fin n) = ⟨k + 1 + j + 2, by omega⟩ :=
    Fin.ext (by change k + 1 + (j + 2) = k + 1 + j + 2; omega)
  rw [e1, e2, htr, ite_false (by omega)]

private lemma nearZigzagBase_surj {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσcode : convexTurningCode σ = nearZigzagCode n k)
    (hbr : if k % 2 = 1 then σ ⟨k, by omega⟩ = ⟨n - 1, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ = ⟨0, by omega⟩
           else σ ⟨k, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    ∃ (S : Finset (Fin (n - 2))) (hS : S.card = k),
      nearZigzagBasePerm hn hk1 hk2 S hS = σ := by
  have hmid : ∀ i : Fin n, i.1 ≠ k → i.1 ≠ k + 1 → 1 ≤ (σ i).1 ∧ (σ i).1 ≤ n - 2 := by
    intro i hik hik1
    have hi_lt := (σ i).2
    by_cases hodd : k % 2 = 1
    · rw [ite_true hodd] at hbr
      have h0 : (σ i).1 ≠ 0 := fun h => hik1 (by
        have := σ.injective ((Fin.ext h).trans hbr.2.symm); exact congrArg Fin.val this)
      have hn1 : (σ i).1 ≠ n - 1 := fun h => hik (by
        have := σ.injective ((Fin.ext h).trans hbr.1.symm); exact congrArg Fin.val this)
      omega
    · rw [ite_false hodd] at hbr
      have h0 : (σ i).1 ≠ 0 := fun h => hik (by
        have := σ.injective ((Fin.ext h).trans hbr.1.symm); exact congrArg Fin.val this)
      have hn1 : (σ i).1 ≠ n - 1 := fun h => hik1 (by
        have := σ.injective ((Fin.ext h).trans hbr.2.symm); exact congrArg Fin.val this)
      omega
  let φ : Fin k → Fin (n - 2) := fun t =>
    ⟨(σ ⟨t.1, by have := t.2; omega⟩).1 - 1,
      by have := (hmid ⟨t.1, by have := t.2; omega⟩ (by dsimp; have := t.2; omega)
        (by dsimp; have := t.2; omega)).2; omega⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have ha1 := (hmid ⟨a.1, by have := a.2; omega⟩ (by dsimp; have := a.2; omega)
      (by dsimp; have := a.2; omega)).1
    have hb1 := (hmid ⟨b.1, by have := b.2; omega⟩ (by dsimp; have := b.2; omega)
      (by dsimp; have := b.2; omega)).1
    have hv := congrArg Fin.val hab; dsimp only [φ] at hv
    have hσeq : σ ⟨a.1, by have := a.2; omega⟩ = σ ⟨b.1, by have := b.2; omega⟩ :=
      Fin.ext (by omega)
    have := congrArg Fin.val (σ.injective hσeq); exact Fin.ext this
  let S : Finset (Fin (n - 2)) := (Finset.univ : Finset (Fin k)).image φ
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  let Sc := (Finset.univ : Finset (Fin (n - 2))) \ S
  have hSc : Sc.card = n - 2 - k := sdiff_univ_card S hS
  let f_pre : Fin (k + 1) → Fin n := fun u => σ ⟨k - u.1, by omega⟩
  let f_suf : Fin (n - 2 - k + 1) → Fin n := fun u => σ ⟨k + 1 + u.1, by have := u.2; omega⟩
  have hf_pre_inj : Function.Injective f_pre := fun x y h => by
    have := congrArg Fin.val (σ.injective h); dsimp at this; have := x.2; have := y.2
    exact Fin.ext (by omega)
  have hf_suf_inj : Function.Injective f_suf := fun x y h => by
    have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
  have hf_pre_mem : ∀ u : Fin (k + 1), u.1 ≠ 0 →
      1 ≤ (f_pre u).1 ∧ ∃ hlt : (f_pre u).1 - 1 < n - 2,
        (⟨(f_pre u).1 - 1, hlt⟩ : Fin (n - 2)) ∈ S := by
    intro u hu; have hu_lt := u.2
    dsimp only [f_pre]
    have hm := hmid ⟨k - u.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    refine ⟨hm.1, by omega, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨k - u.1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hf_suf_mem : ∀ u : Fin (n - 2 - k + 1), u.1 ≠ 0 →
      1 ≤ (f_suf u).1 ∧ ∃ hlt : (f_suf u).1 - 1 < n - 2,
        (⟨(f_suf u).1 - 1, hlt⟩ : Fin (n - 2)) ∈ Sc := by
    intro u hu; have hu_lt := u.2
    dsimp only [f_suf]
    have hm := hmid ⟨k + 1 + u.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    refine ⟨hm.1, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    have ht1 := (hmid ⟨t.1, by have := t.2; omega⟩ (by dsimp; have := t.2; omega)
      (by dsimp; have := t.2; omega)).1
    have hv := congrArg Fin.val ht; dsimp only [φ] at hv
    have hσeq : σ ⟨t.1, by have := t.2; omega⟩ = σ ⟨k + 1 + u.1, by omega⟩ := Fin.ext (by omega)
    have := congrArg Fin.val (σ.injective hσeq); dsimp at this; have := t.2; omega
  refine ⟨S, hS, ?_⟩
  by_cases hodd : k % 2 = 1
  · rw [ite_true hodd] at hbr
    have hpre_eq : f_pre = chainLast hn hk1 S hS := by
      refine chainLast_unique hn hk1 S hS f_pre hf_pre_inj hbr.1 hf_pre_mem fun j hj => ?_
      dsimp only [f_pre]; rw [revPrefix_turn_of_nearZigzag hk2 σ hσcode j hj]
      by_cases hp : j % 2 = 0
      · rw [ite_true hp, ite_false (by omega)]
      · rw [ite_false hp, ite_true (by omega)]
    have hsuf_eq : f_suf = chainZero hn (by omega) Sc hSc := by
      refine chainZero_unique hn (by omega) Sc hSc f_suf hf_suf_inj hbr.2 hf_suf_mem fun j hj => ?_
      dsimp only [f_suf]; rw [suffix_turn_of_nearZigzag hk2 σ hσcode j hj]
      by_cases hp : j % 2 = 0
      · rw [ite_true hp, ite_false (by omega)]
      · rw [ite_false hp, ite_true (by omega)]
    apply Equiv.ext; intro i; rw [nearZigzagBasePerm_apply]; unfold nearZigzagBaseFun; dsimp only
    rw [ite_true hodd]
    by_cases hi : i.1 ≤ k
    · rw [ite_true hi, ← hpre_eq]; dsimp only [f_pre]
      congr 1; exact Fin.ext (by change k - (k - i.1) = i.1; omega)
    · rw [ite_false hi, ← hsuf_eq]; dsimp only [f_suf]
      congr 1; exact Fin.ext (by change k + 1 + (i.1 - (k + 1)) = i.1; omega)
  · rw [ite_false hodd] at hbr
    have hpre_eq : f_pre = chainZero hn hk1 S hS := by
      refine chainZero_unique hn hk1 S hS f_pre hf_pre_inj hbr.1 hf_pre_mem fun j hj => ?_
      dsimp only [f_pre]; rw [revPrefix_turn_of_nearZigzag hk2 σ hσcode j hj]
      by_cases hp : j % 2 = 0
      · rw [ite_true hp, ite_true (by omega)]
      · rw [ite_false hp, ite_false (by omega)]
    have hsuf_eq : f_suf = chainLast hn (by omega) Sc hSc := by
      refine chainLast_unique hn (by omega) Sc hSc f_suf hf_suf_inj hbr.2 hf_suf_mem fun j hj => ?_
      dsimp only [f_suf]; rw [suffix_turn_of_nearZigzag hk2 σ hσcode j hj]
      by_cases hp : j % 2 = 0
      · rw [ite_true hp, ite_true (by omega)]
      · rw [ite_false hp, ite_false (by omega)]
    apply Equiv.ext; intro i; rw [nearZigzagBasePerm_apply]; unfold nearZigzagBaseFun; dsimp only
    rw [ite_false hodd]
    by_cases hi : i.1 ≤ k
    · rw [ite_true hi, ← hpre_eq]; dsimp only [f_pre]
      congr 1; exact Fin.ext (by change k - (k - i.1) = i.1; omega)
    · rw [ite_false hi, ← hsuf_eq]; dsimp only [f_suf]
      congr 1; exact Fin.ext (by change k + 1 + (i.1 - (k + 1)) = i.1; omega)

/-- Exact Convex Near-Zigzag Frequency Formula: for all `n ≥ 4` and `1 ≤ k` with `k + 3 ≤ n`,
the number of directed spanning paths on a convex `n`-gon realizing `nearZigzagCode n k`
is `n * Nat.choose (n - 2) k`. -/
theorem convexFreq_nearZigzagCode (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n) :
    convexFreq n (nearZigzagCode n k) = n * Nat.choose (n - 2) k := by
  unfold convexFreq
  let Dom : Finset (Fin n × Finset (Fin (n - 2))) :=
    (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.univ : Finset (Fin (n - 2))).powersetCard k)
  let Target : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) => convexTurningCode π = nearZigzagCode n k)
  have hbij : Dom.card = Target.card := by
    refine Finset.card_bij
      (fun p hp => nearZigzagBuild hn hk1 hk2 p.1 p.2
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2)
      (fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, convexTurningCode_nearZigzagBuild hn hk1 hk2 p.1 p.2 _⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun π hπ => ?_)
    · rcases nearZigzagBuild_inj hn hk1 hk2
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).2
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).2 heq with ⟨hr, hS⟩
      exact Prod.ext hr hS
    · have hcode := (Finset.mem_filter.mp hπ).2
      let r : Fin n := if k % 2 = 1 then π ⟨k + 1, by omega⟩ else π ⟨k, by omega⟩
      let σ : Equiv.Perm (Fin n) := (rotPerm n r).symm * π
      have hσcode : convexTurningCode σ = nearZigzagCode n k := by
        rw [convexTurningCode_rot_symm, hcode]
      have hbr := nearZigzag_forced_bridge hk1 hk2 π hcode
      rcases nearZigzagBase_surj hn hk1 hk2 σ hσcode hbr with ⟨S, hS, hbase⟩
      have hp : (r, S) ∈ Dom :=
        Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
      refine ⟨(r, S), hp, ?_⟩
      dsimp only
      unfold nearZigzagBuild
      rw [hbase]
      apply Equiv.ext; intro x
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply]
  change Target.card = n * Nat.choose (n - 2) k
  rw [← hbij]
  dsimp only [Dom]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]

attribute [irreducible] nearZigzagBasePerm nearZigzagBuild


namespace Obstruction

theorem klein4_decomp_iff (n : ℕ) (w : Fin (n - 2) → Turn) :
    (ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCode w) ↔ ConvexDecomposable n w) :=
  TurningCodes.klein4_decomp_iff n w

lemma pathEdge_inj {n : ℕ} (π : Equiv.Perm (Fin n)) {i₁ i₂ : Fin (n - 1)}
    (h : s(π ⟨i₁.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i₁.2)⟩,
           π ⟨i₁.1 + 1, Nat.add_lt_of_lt_sub i₁.2⟩) =
         s(π ⟨i₂.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i₂.2)⟩,
           π ⟨i₂.1 + 1, Nat.add_lt_of_lt_sub i₂.2⟩)) : i₁ = i₂ :=
  TurningCodes.pathEdge_inj π h

lemma lrrl6_forced_bridge (π : Equiv.Perm (Fin 6))
    (hcode : convexTurningCode π = nearZigzagCode 6 2) :
    ∃ (r : Fin 6) (σ : Equiv.Perm (Fin 6)),
      (∀ x : Fin 6, (π x).1 = ((σ x).1 + r.1) % 6) ∧
      convexTurningCode σ = nearZigzagCode 6 2 ∧
      σ ⟨2, by decide⟩ = ⟨0, by decide⟩ ∧
      σ ⟨3, by decide⟩ = ⟨5, by decide⟩ := by
  let r : Fin 6 := π ⟨2, by decide⟩
  let σ : Equiv.Perm (Fin 6) := (TurningCodes.rotPerm 6 r).symm * π
  have hσcode : convexTurningCode σ = nearZigzagCode 6 2 := by
    rw [TurningCodes.convexTurningCode_rot_symm, hcode]
  have hσ2 : σ ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
    ext; simp only [σ, r, Equiv.Perm.coe_mul, Function.comp_apply,
      TurningCodes.rotPerm_symm_apply_val]
    rw [Nat.add_sub_cancel_left, Nat.mod_self]
  have hσ3 : σ ⟨3, by decide⟩ = ⟨5, by decide⟩ :=
    TurningCodes.nearZigzag_forced_bridge_even (n := 6) (k := 2)
      (by decide) (by decide) (by decide) σ hσcode hσ2
  refine ⟨r, σ, fun x => ?_, hσcode, hσ2, hσ3⟩
  have hx : π x = TurningCodes.rotPerm 6 r (σ x) := by
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply]
  rw [hx]; rfl

end Obstruction

end TurningCodes
