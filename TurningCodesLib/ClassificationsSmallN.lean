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
public import TurningCodesLib.Obstruction

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TurningCodes

/-! ### Small-`n` Convex Classifications (`K_4`, `K_6`) & `K_8` Single-Switch Completion -/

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

private lemma card_filter_insert_notMem {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (p : α → Prop) [DecidablePred p] :
    ((insert a s).filter p).card = (if p a then 1 else 0) + (s.filter p).card := by
  by_cases hp : p a
  · have h : (insert a s).filter p = insert a (s.filter p) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hpx⟩ => hx.elim Or.inl (fun hxs => Or.inr ⟨hxs, hpx⟩),
             fun hx => hx.elim (fun e => ⟨Or.inl e, e.symm ▸ hp⟩) (fun ⟨hxs, hpx⟩ => ⟨Or.inr hxs, hpx⟩)⟩
    rw [h, ite_true hp, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1),
      Nat.add_comm]
  · have h : (insert a s).filter p = s.filter p := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hpx⟩ => ⟨hx.resolve_left (fun e => hp (e ▸ hpx)), hpx⟩,
             fun ⟨hx, hpx⟩ => ⟨Or.inr hx, hpx⟩⟩
    rw [h, ite_false hp, Nat.zero_add]

private def sw4Val (a b c d : Turn) : ℕ :=
  (if (a != b) = true then 1 else 0) +
  ((if (b != c) = true then 1 else 0) + (if (c != d) = true then 1 else 0))

private lemma turnSwitches_fin4 (w : Fin 4 → Turn) :
    turnSwitches w =
      sw4Val (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩) (w ⟨3, by decide⟩) := by
  unfold turnSwitches
  let p : Fin 3 → Prop := fun i =>
    (w ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < 4)⟩ !=
      w ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) = true
  have hu : (Finset.univ : Finset (Fin 3)) =
      insert ⟨0, by decide⟩ (insert ⟨1, by decide⟩ (insert ⟨2, by decide⟩ ∅)) := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.notMem_empty, or_false, Fin.ext_iff, true_iff]
    omega
  change ((Finset.univ : Finset (Fin 3)).filter p).card = _
  rw [hu,
    card_filter_insert_notMem _ _ (by decide) p,
    card_filter_insert_notMem _ _ (by decide) p,
    card_filter_insert_notMem _ _ (Finset.notMem_empty _) p,
    Finset.filter_empty, Finset.card_empty]
  exact congrArg _ (congrArg _ (Nat.add_zero _))

private def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ && allFin n (fun i => p i.succ)

private lemma allFin_iff : ∀ {n : ℕ} {p : Fin n → Bool},
    allFin n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
      simp only [allFin, Bool.and_eq_true, allFin_iff]
      refine ⟨fun ⟨h0, hs⟩ ⟨i, hi⟩ => ?_, fun h => ⟨h _, fun i => h i.succ⟩⟩
      cases i with
      | zero => exact h0
      | succ j => exact hs ⟨j, Nat.lt_of_succ_lt_succ hi⟩

private def countFin : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p =>
      match p ⟨0, Nat.zero_lt_succ n⟩ with
      | true => 1 + countFin n (fun i => p i.succ)
      | false => countFin n (fun i => p i.succ)

private lemma countFin_eq_zero_iff : ∀ {n : ℕ} {p : Fin n → Bool},
    countFin n p = 0 ↔ ∀ i : Fin n, p i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
      unfold countFin
      cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
      · change countFin n (fun i => p i.succ) = 0 ↔ _
        rw [countFin_eq_zero_iff]
        refine ⟨fun hs ⟨i, hi⟩ => ?_, fun h j => h j.succ⟩
        cases i with
        | zero => exact hp0
        | succ j => exact hs ⟨j, Nat.lt_of_succ_lt_succ hi⟩
      · change 1 + countFin n (fun i => p i.succ) = 0 ↔ _
        refine ⟨fun h => by omega, fun h => ?_⟩
        exact False.elim (Bool.noConfusion (hp0.symm.trans (h ⟨0, Nat.zero_lt_succ n⟩)))

private lemma countFin_eq_one_iff : ∀ {n : ℕ} {p : Fin n → Bool},
    countFin n p = 1 ↔
      (∃ i : Fin n, p i = true) ∧ (∀ i₁ i₂ : Fin n, p i₁ = true → p i₂ = true → i₁ = i₂)
  | 0, _ => ⟨fun h => Nat.noConfusion h, fun ⟨⟨i, _⟩, _⟩ => Fin.elim0 i⟩
  | n + 1, p => by
      unfold countFin
      cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
      · change countFin n (fun i => p i.succ) = 1 ↔ _
        rw [countFin_eq_one_iff]
        constructor
        · rintro ⟨⟨j, hj⟩, hunq⟩
          refine ⟨⟨j.succ, hj⟩, fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h₁ h₂ => ?_⟩
          cases i₁ with
          | zero => exact False.elim (Bool.noConfusion (hp0.symm.trans h₁))
          | succ j₁ =>
            cases i₂ with
            | zero => exact False.elim (Bool.noConfusion (hp0.symm.trans h₂))
            | succ j₂ =>
              have heq := congrArg Fin.val
                (hunq ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ h₁ h₂)
              change j₁ = j₂ at heq
              exact Fin.ext (congrArg Nat.succ heq)
        · rintro ⟨⟨⟨i, hi⟩, hpi⟩, hunq⟩
          cases i with
          | zero => exact False.elim (Bool.noConfusion (hp0.symm.trans hpi))
          | succ j =>
            refine ⟨⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, hpi⟩, fun j₁ j₂ h₁ h₂ => ?_⟩
            have heq := congrArg Fin.val (hunq j₁.succ j₂.succ h₁ h₂)
            change j₁.1 + 1 = j₂.1 + 1 at heq
            exact Fin.ext (by omega)
      · change 1 + countFin n (fun i => p i.succ) = 1 ↔ _
        have h1 : (1 + countFin n (fun i => p i.succ) = 1) ↔
            countFin n (fun i => p i.succ) = 0 := by omega
        rw [h1, countFin_eq_zero_iff]
        constructor
        · intro hall
          refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, hp0⟩, fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h₁ h₂ => ?_⟩
          cases i₁ with
          | zero =>
            cases i₂ with
            | zero => rfl
            | succ j₂ =>
              exact False.elim (Bool.noConfusion
                ((hall ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩).symm.trans h₂))
          | succ j₁ =>
            exact False.elim (Bool.noConfusion
              ((hall ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩).symm.trans h₁))
        · rintro ⟨_, hunq⟩ j
          cases hj : p j.succ
          · rfl
          · have heq := congrArg Fin.val (hunq ⟨0, Nat.zero_lt_succ n⟩ j.succ hp0 hj)
            change 0 = j.1 + 1 at heq
            omega

private def natGeBool : ℕ → ℕ → Bool
  | _, 0 => true
  | 0, _ + 1 => false
  | a + 1, b + 1 => natGeBool a b

private lemma natGeBool_iff : ∀ {a b : ℕ}, natGeBool a b = true ↔ b ≤ a
  | 0, 0 => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
  | a + 1, b + 1 => by simp only [natGeBool, natGeBool_iff]; omega

private def turnEq : Turn → Turn → Bool
  | Turn.L, Turn.L => true
  | Turn.R, Turn.R => true
  | _, _ => false

private lemma turnEq_iff {a b : Turn} : turnEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def nthNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

private def nthRow : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => nthRow rs k

private def lookupVertex (n : ℕ) (hn : 0 < n) (rows : List (List ℕ)) (j i : ℕ) : Fin n :=
  ⟨(nthNat (nthRow rows j) i) % n, Nat.mod_lt _ hn⟩

private def posOfNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, v => if Nat.beq x v then 0 else posOfNat xs v + 1

private def findPos (n : ℕ) (hn : 0 < n) (rows : List (List ℕ)) (j v : ℕ) : Fin n :=
  ⟨(posOfNat (nthRow rows j) v) % n, Nat.mod_lt _ hn⟩

private def adjPos (a b : ℕ) : Bool :=
  Nat.beq (a + 1) b || Nat.beq (b + 1) a

private lemma adjPos_symm (a b : ℕ) : adjPos a b = adjPos b a := by
  unfold adjPos; cases Nat.beq (a + 1) b <;> cases Nat.beq (b + 1) a <;> rfl

private lemma mem_pathEdges_iff_adjPos {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    s(u, v) ∈ pathEdges π ↔ adjPos (π.symm u).1 (π.symm v).1 = true := by
  simp only [pathEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff,
    adjPos, Bool.or_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨i, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · left
      have eu : π.symm u = ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < n)⟩ :=
        (Equiv.symm_apply_eq π).mpr hu.symm
      have ev : π.symm v = ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ :=
        (Equiv.symm_apply_eq π).mpr hv.symm
      rw [eu, ev]
    · right
      have ev : π.symm v = ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < n)⟩ :=
        (Equiv.symm_apply_eq π).mpr hv.symm
      have eu : π.symm u = ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ :=
        (Equiv.symm_apply_eq π).mpr hu.symm
      rw [eu, ev]
  · rintro (huv | hvu)
    · have hi : (π.symm u).1 < n - 1 := by have := (π.symm v).2; omega
      refine ⟨⟨(π.symm u).1, hi⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact (congrArg π (Fin.ext rfl : (⟨(π.symm u).1, _⟩ : Fin n) = π.symm u)).trans
          (Equiv.apply_symm_apply π u)
      · exact (congrArg π (Fin.ext huv : (⟨(π.symm u).1 + 1, _⟩ : Fin n) = π.symm v)).trans
          (Equiv.apply_symm_apply π v)
    · have hi : (π.symm v).1 < n - 1 := by have := (π.symm u).2; omega
      refine ⟨⟨(π.symm v).1, hi⟩, Or.inr ⟨?_, ?_⟩⟩
      · exact (congrArg π (Fin.ext rfl : (⟨(π.symm v).1, _⟩ : Fin n) = π.symm v)).trans
          (Equiv.apply_symm_apply π v)
      · exact (congrArg π (Fin.ext hvu : (⟨(π.symm v).1 + 1, _⟩ : Fin n) = π.symm u)).trans
          (Equiv.apply_symm_apply π u)

private def validDecompBool (m : ℕ) (hm : 2 ≤ m) (w : Fin (2 * m - 2) → Turn)
    (rows : List (List ℕ)) : Bool :=
  let hn : 0 < 2 * m := Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.mul_le_mul_left 2 hm)
  let f : Fin m → Fin (2 * m) → Fin (2 * m) := fun j x => lookupVertex (2 * m) hn rows j.1 x.1
  let g : Fin m → Fin (2 * m) → Fin (2 * m) := fun j v => findPos (2 * m) hn rows j.1 v.1
  allFin m (fun j => allFin (2 * m) (fun x => Nat.beq (g j (f j x)).1 x.1)) &&
  allFin m (fun j => allFin (2 * m) (fun y => Nat.beq (f j (g j y)).1 y.1)) &&
  allFin m (fun j =>
    allFin (2 * m - 2) (fun i =>
      turnEq
        (convexTurn
          (f j ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < 2 * m))⟩)
          (f j ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < 2 * m)⟩)
          (f j ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩))
        (w i))) &&
  allFin (2 * m) (fun u =>
    allFin (2 * m) (fun v =>
      natGeBool u.1 v.1 ||
        Nat.beq (countFin m (fun j => adjPos (g j u).1 (g j v).1)) 1))

private lemma convexDecomposable_of_validDecompBool (m : ℕ) (hm : 2 ≤ m)
    (w : Fin (2 * m - 2) → Turn) (rows : List (List ℕ))
    (hvalid : validDecompBool m hm w rows = true) :
    ConvexDecomposable (2 * m) w := by
  unfold validDecompBool at hvalid
  dsimp only at hvalid
  set hn : 0 < 2 * m := Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.mul_le_mul_left 2 hm)
  let f : Fin m → Fin (2 * m) → Fin (2 * m) := fun j x => lookupVertex (2 * m) hn rows j.1 x.1
  let g : Fin m → Fin (2 * m) → Fin (2 * m) := fun j v => findPos (2 * m) hn rows j.1 v.1
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨hleft_b, hright_b⟩, hcode_b⟩, hedge_b⟩
  let Pm : Fin m → Equiv.Perm (Fin (2 * m)) := fun j =>
    { toFun := f j
      invFun := g j
      left_inv := fun x => Fin.ext (Nat.beq_eq.mp ((allFin_iff.mp ((allFin_iff.mp hleft_b) j)) x))
      right_inv := fun y => Fin.ext (Nat.beq_eq.mp ((allFin_iff.mp ((allFin_iff.mp hright_b) j)) y)) }
  have hdiv : 2 * m / 2 = m := by omega
  have hcount_lt : ∀ u v : Fin (2 * m), u.1 < v.1 →
      countFin m (fun j => adjPos (g j u).1 (g j v).1) = 1 := by
    intro u v hlt
    have hb := (allFin_iff.mp ((allFin_iff.mp hedge_b) u)) v
    rw [Bool.or_eq_true, natGeBool_iff, Nat.beq_eq] at hb
    exact hb.resolve_left (by omega)
  have hcount_ne : ∀ u v : Fin (2 * m), u ≠ v →
      countFin m (fun j => adjPos (g j u).1 (g j v).1) = 1 := by
    intro u v huv
    rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact hcount_lt u v hlt
    · exact False.elim (huv (Fin.ext heq))
    · have hsym : (fun j : Fin m => adjPos (g j u).1 (g j v).1) =
          (fun j : Fin m => adjPos (g j v).1 (g j u).1) :=
        funext fun j => adjPos_symm (g j u).1 (g j v).1
      rw [hsym]; exact hcount_lt v u hgt
  refine ⟨hn, ⟨m, by omega⟩, fun j => Pm (Fin.cast hdiv j), ?_, ?_, ?_⟩
  · intro j; funext i
    exact turnEq_iff.mp ((allFin_iff.mp ((allFin_iff.mp hcode_b) (Fin.cast hdiv j))) i)
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => by
        subst h
        rcases Finset.mem_image.mp he₁ with ⟨i, _, hi⟩
        rw [Sym2.eq_iff] at hi
        have hsame : Pm (Fin.cast hdiv j₁) ⟨i.1, _⟩ = Pm (Fin.cast hdiv j₁) ⟨i.1 + 1, _⟩ :=
          hi.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm)
        have hv := congrArg Fin.val ((Pm (Fin.cast hdiv j₁)).injective hsame)
        change i.1 = i.1 + 1 at hv; omega
      have h₁ := (mem_pathEdges_iff_adjPos (Pm (Fin.cast hdiv j₁)) u v).mp he₁
      have h₂ := (mem_pathEdges_iff_adjPos (Pm (Fin.cast hdiv j₂)) u v).mp he₂
      have heq := (countFin_eq_one_iff.mp (hcount_ne u v huv)).2
        (Fin.cast hdiv j₁) (Fin.cast hdiv j₂) h₁ h₂
      have hv : j₁.1 = j₂.1 := congrArg (@Fin.val m) heq
      exact hne (Fin.ext hv)
  · intro u v huv
    rcases (countFin_eq_one_iff.mp (hcount_ne u v huv)).1 with ⟨j, hj⟩
    refine ⟨Fin.cast hdiv.symm j, ?_⟩
    dsimp only
    have hcast : Fin.cast hdiv (Fin.cast hdiv.symm j) = j := Fin.ext rfl
    rw [hcast]
    exact (mem_pathEdges_iff_adjPos (Pm j) u v).mpr hj


private lemma cycSub_shift6 {b a : ℕ} (hb : b < 6) (ha : a < 6) (s : ℕ) :
    cycSub 6 ((b + s) % 6) ((a + s) % 6) = cycSub 6 b a := by
  set s' := s % 6
  have hs' : s' < 6 := Nat.mod_lt _ (by decide)
  have hbs : (b + s) % 6 = (b + s') % 6 := (Nat.add_mod_mod b s 6).symm
  have has : (a + s) % 6 = (a + s') % 6 := (Nat.add_mod_mod a s 6).symm
  rw [hbs, has, cycSub_eq_if (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    cycSub_eq_if hb ha, mod_eq_if (show b + s' < 2 * 6 by omega),
    mod_eq_if (show a + s' < 2 * 6 by omega)]
  split_ifs <;> omega

private def diamStepVal (a b : ℕ) : ℕ :=
  if cycSub 6 b a = 3 then 1 else 0

private def pathDiamCount (π : Equiv.Perm (Fin 6)) : ℕ :=
  diamStepVal (π ⟨0, by decide⟩).1 (π ⟨1, by decide⟩).1 +
  diamStepVal (π ⟨1, by decide⟩).1 (π ⟨2, by decide⟩).1 +
  diamStepVal (π ⟨2, by decide⟩).1 (π ⟨3, by decide⟩).1 +
  diamStepVal (π ⟨3, by decide⟩).1 (π ⟨4, by decide⟩).1 +
  diamStepVal (π ⟨4, by decide⟩).1 (π ⟨5, by decide⟩).1

private lemma pathDiamCount_even_of_lrrl (π : Equiv.Perm (Fin 6))
    (hcode : convexTurningCode π = nearZigzagCode 6 2) :
    pathDiamCount π = 0 ∨ pathDiamCount π = 2 := by
  rcases Obstruction.lrrl6_forced_bridge π hcode with ⟨r, σ, hrot, hσcode, hσ2, hσ3⟩
  have hstep : ∀ x y : Fin 6, diamStepVal (π x).1 (π y).1 = diamStepVal (σ x).1 (σ y).1 := by
    intro x y; unfold diamStepVal; rw [hrot x, hrot y, cycSub_shift6 (σ y).2 (σ x).2 r.1]
  have hshift : pathDiamCount π = pathDiamCount σ := by
    unfold pathDiamCount; simp only [hstep]
  rw [hshift]
  have hz : (σ ⟨2, by decide⟩).1 = 0 := congrArg Fin.val hσ2
  have hw : (σ ⟨3, by decide⟩).1 = 5 := congrArg Fin.val hσ3
  have hmid : ∀ i : Fin 6, i ≠ ⟨2, by decide⟩ → i ≠ ⟨3, by decide⟩ →
      1 ≤ (σ i).1 ∧ (σ i).1 ≤ 4 := by
    intro i hi2 hi3
    have hlt := (σ i).2
    have h0 : (σ i).1 ≠ 0 := fun h => hi2 (σ.injective ((Fin.ext h).trans hσ2.symm))
    have h5 : (σ i).1 ≠ 5 := fun h => hi3 (σ.injective ((Fin.ext h).trans hσ3.symm))
    omega
  rcases hmid ⟨0, by decide⟩ (by decide) (by decide) with ⟨ha1, ha4⟩
  rcases hmid ⟨1, by decide⟩ (by decide) (by decide) with ⟨hb1, hb4⟩
  rcases hmid ⟨4, by decide⟩ (by decide) (by decide) with ⟨hc1, hc4⟩
  rcases hmid ⟨5, by decide⟩ (by decide) (by decide) with ⟨hd1, hd4⟩
  have hne : ∀ i j : Fin 6, i ≠ j → (σ i).1 ≠ (σ j).1 :=
    fun i j hij h => hij (σ.injective (Fin.ext h))
  set a := (σ ⟨0, by decide⟩).1
  set b := (σ ⟨1, by decide⟩).1
  set c := (σ ⟨4, by decide⟩).1
  set d := (σ ⟨5, by decide⟩).1
  change 1 ≤ a at ha1; change a ≤ 4 at ha4
  change 1 ≤ b at hb1; change b ≤ 4 at hb4
  change 1 ≤ c at hc1; change c ≤ 4 at hc4
  change 1 ≤ d at hd1; change d ≤ 4 at hd4
  have hab : a ≠ b := hne _ _ (by decide)
  have hac : a ≠ c := hne _ _ (by decide)
  have had : a ≠ d := hne _ _ (by decide)
  have hbc : b ≠ c := hne _ _ (by decide)
  have hbd : b ≠ d := hne _ _ (by decide)
  have hab_lt : a < b := by
    have ht0 := congrFun hσcode ⟨0, by decide⟩
    change convexTurn (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩) = Turn.L at ht0
    unfold convexTurn at ht0
    rw [hz] at ht0
    change (if ((b + 6 - a) % 6) < ((6 - a) % 6) then Turn.L else Turn.R) = Turn.L at ht0
    by_cases hlt : ((b + 6 - a) % 6) < ((6 - a) % 6)
    · rw [mod_eq_if (by omega), mod_eq_if (by omega)] at hlt; split_ifs at hlt <;> omega
    · rw [ite_false hlt] at ht0; cases ht0
  have hcd_lt : c < d := by
    have ht3 := congrFun hσcode ⟨3, by decide⟩
    change convexTurn (σ ⟨3, by decide⟩) (σ ⟨4, by decide⟩) (σ ⟨5, by decide⟩) = Turn.L at ht3
    unfold convexTurn at ht3
    rw [hw] at ht3
    change (if ((c + 6 - 5) % 6) < ((d + 6 - 5) % 6) then Turn.L else Turn.R) = Turn.L at ht3
    by_cases hlt : ((c + 6 - 5) % 6) < ((d + 6 - 5) % 6)
    · rw [mod_eq_if (by omega), mod_eq_if (by omega)] at hlt; split_ifs at hlt <;> omega
    · rw [ite_false hlt] at ht3; cases ht3
  unfold pathDiamCount
  rw [hz, hw]
  change diamStepVal a b + diamStepVal b 0 + diamStepVal 0 5 +
      diamStepVal 5 c + diamStepVal c d = 0 ∨
    diamStepVal a b + diamStepVal b 0 + diamStepVal 0 5 +
      diamStepVal 5 c + diamStepVal c d = 2
  have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hb_cases with hb_eq | hb_eq | hb_eq
  · have ha_eq : a = 1 := by omega
    have hc_eq : c = 3 := by omega
    have hd_eq : d = 4 := by omega
    rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide
  · have ha_cases : a = 1 ∨ a = 2 := by omega
    rcases ha_cases with ha_eq | ha_eq
    · have hc_eq : c = 2 := by omega
      have hd_eq : d = 4 := by omega
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide
    · have hc_eq : c = 1 := by omega
      have hd_eq : d = 4 := by omega
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide
  · have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with ha_eq | ha_eq | ha_eq
    · have hc_eq : c = 2 := by omega
      have hd_eq : d = 3 := by omega
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide
    · have hc_eq : c = 1 := by omega
      have hd_eq : d = 3 := by omega
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide
    · have hc_eq : c = 1 := by omega
      have hd_eq : d = 2 := by omega
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; decide

private def pairMatch (x y u v : Fin 6) : Bool :=
  (Nat.beq x.1 u.1 && Nat.beq y.1 v.1) || (Nat.beq x.1 v.1 && Nat.beq y.1 u.1)

private lemma pairMatch_iff {x y u v : Fin 6} :
    pairMatch x y u v = true ↔ s(x, y) = s(u, v) := by
  simp only [pairMatch, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Sym2.eq_iff, Fin.ext_iff]

private lemma diamStepVal_eq_pairMatch : ∀ x y : Fin 6,
    diamStepVal x.1 y.1 =
      (if pairMatch x y ⟨0, by decide⟩ ⟨3, by decide⟩ = true then 1 else 0) +
      (if pairMatch x y ⟨1, by decide⟩ ⟨4, by decide⟩ = true then 1 else 0) +
      (if pairMatch x y ⟨2, by decide⟩ ⟨5, by decide⟩ = true then 1 else 0) := by
  decide

private lemma countFin_succ {n : ℕ} (p : Fin (n + 1) → Bool) :
    countFin (n + 1) p =
      (if p ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) + countFin n (fun i => p i.succ) := by
  conv_lhs => unfold countFin
  cases p ⟨0, Nat.zero_lt_succ n⟩ <;> simp

private lemma countFin5_eq (g : ℕ → Bool) :
    countFin 5 (fun i => g i.1) =
      (if g 0 = true then 1 else 0) + (if g 1 = true then 1 else 0) +
      (if g 2 = true then 1 else 0) + (if g 3 = true then 1 else 0) +
      (if g 4 = true then 1 else 0) := by
  rw [countFin_succ, countFin_succ, countFin_succ, countFin_succ, countFin_succ]
  dsimp only [Fin.val_succ, countFin]
  simp only [Nat.reduceAdd]
  omega

private lemma lrrl_not_convexDecomposable : ¬ ConvexDecomposable 6 (nearZigzagCode 6 2) := by
  rintro ⟨_, _, P_raw, hcode_raw, hdisj_raw, hcov_raw⟩
  let P : Fin 3 → Equiv.Perm (Fin 6) := fun j => P_raw ⟨j.1, by have := j.2; omega⟩
  let vtx (j i : ℕ) : Fin 6 :=
    P ⟨j % 3, Nat.mod_lt _ (by decide)⟩ ⟨i % 6, Nat.mod_lt _ (by decide)⟩
  have hvtx : ∀ (j : Fin 3) (i : ℕ) (hi : i < 6), P j ⟨i, hi⟩ = vtx j.1 i :=
    fun j i hi => congrArg₂ (fun a b => P a b)
      (Fin.ext (Nat.mod_eq_of_lt j.2).symm) (Fin.ext (Nat.mod_eq_of_lt hi).symm)
  let hitBool (u v : Fin 6) (j i : ℕ) : Bool := pairMatch (vtx j i) (vtx j (i + 1)) u v
  have hmem_of_hit : ∀ (u v : Fin 6) (j : Fin 3) (i : Fin 5),
      hitBool u v j.1 i.1 = true → s(u, v) ∈ pathEdges (P j) := by
    intro u v j i hh
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [hvtx j i.1 (by have := i.2; omega), hvtx j (i.1 + 1) (by have := i.2; omega)]
    exact pairMatch_iff.mp hh
  have hedge_sum : ∀ u v : Fin 6, u ≠ v →
      countFin 5 (fun i => hitBool u v 0 i.1) +
      countFin 5 (fun i => hitBool u v 1 i.1) +
      countFin 5 (fun i => hitBool u v 2 i.1) = 1 := by
    intro u v huv
    rcases hcov_raw u v huv with ⟨j_raw, hj⟩
    let j₀ : Fin 3 := ⟨j_raw.1, by have := j_raw.2; omega⟩
    have hj₀_eq : P j₀ = P_raw j_raw := congrArg P_raw (Fin.ext rfl)
    rw [← hj₀_eq] at hj
    have hon : countFin 5 (fun i => hitBool u v j₀.1 i.1) = 1 := by
      rw [countFin_eq_one_iff]
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
        refine ⟨i, pairMatch_iff.mpr ?_⟩
        rwa [← hvtx j₀ i.1 (by have := i.2; omega), ← hvtx j₀ (i.1 + 1) (by have := i.2; omega)]
      · intro i₁ i₂ h₁ h₂
        apply Obstruction.pathEdge_inj (P j₀)
        rw [hvtx j₀ i₁.1 (by have := i₁.2; omega), hvtx j₀ (i₁.1 + 1) (by have := i₁.2; omega),
          hvtx j₀ i₂.1 (by have := i₂.2; omega), hvtx j₀ (i₂.1 + 1) (by have := i₂.2; omega)]
        exact (pairMatch_iff.mp h₁).trans (pairMatch_iff.mp h₂).symm
    have hoff : ∀ j : Fin 3, j ≠ j₀ → countFin 5 (fun i => hitBool u v j.1 i.1) = 0 := by
      intro j hne
      rw [countFin_eq_zero_iff]
      intro i
      cases hh : hitBool u v j.1 i.1
      · rfl
      · exfalso
        have hne_raw : (⟨j.1, by have := j.2; omega⟩ : Fin (6 / 2)) ≠ j_raw :=
          fun h => hne (Fin.ext (congrArg Fin.val h))
        exact Finset.disjoint_left.mp (hdisj_raw hne_raw) (hmem_of_hit u v j i hh) (hj₀_eq ▸ hj)
    have hj_cases : j₀.1 = 0 ∨ j₀.1 = 1 ∨ j₀.1 = 2 := by have := j₀.2; omega
    rcases hj_cases with hj0 | hj1 | hj2
    · have ej : j₀ = ⟨0, by decide⟩ := Fin.ext hj0
      have h_1 := hoff ⟨1, by decide⟩ (by rw [ej]; decide)
      have h_2 := hoff ⟨2, by decide⟩ (by rw [ej]; decide)
      rw [hj0] at hon; dsimp only at h_1 h_2; omega
    · have ej : j₀ = ⟨1, by decide⟩ := Fin.ext hj1
      have h_0 := hoff ⟨0, by decide⟩ (by rw [ej]; decide)
      have h_2 := hoff ⟨2, by decide⟩ (by rw [ej]; decide)
      rw [hj1] at hon; dsimp only at h_0 h_2; omega
    · have ej : j₀ = ⟨2, by decide⟩ := Fin.ext hj2
      have h_0 := hoff ⟨0, by decide⟩ (by rw [ej]; decide)
      have h_1 := hoff ⟨1, by decide⟩ (by rw [ej]; decide)
      rw [hj2] at hon; dsimp only at h_0 h_1; omega
  have hd0 := hedge_sum ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hd1 := hedge_sum ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hd2 := hedge_sum ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  simp only [countFin5_eq] at hd0 hd1 hd2
  have hp0 := pathDiamCount_even_of_lrrl (P ⟨0, by decide⟩) (hcode_raw _)
  have hp1 := pathDiamCount_even_of_lrrl (P ⟨1, by decide⟩) (hcode_raw _)
  have hp2 := pathDiamCount_even_of_lrrl (P ⟨2, by decide⟩) (hcode_raw _)
  have hexp : ∀ j : Fin 3, pathDiamCount (P j) =
      diamStepVal (vtx j.1 0).1 (vtx j.1 1).1 +
      diamStepVal (vtx j.1 1).1 (vtx j.1 2).1 +
      diamStepVal (vtx j.1 2).1 (vtx j.1 3).1 +
      diamStepVal (vtx j.1 3).1 (vtx j.1 4).1 +
      diamStepVal (vtx j.1 4).1 (vtx j.1 5).1 := by
    intro j; unfold pathDiamCount
    rw [hvtx j 0 (by decide), hvtx j 1 (by decide), hvtx j 2 (by decide),
      hvtx j 3 (by decide), hvtx j 4 (by decide), hvtx j 5 (by decide)]
  rw [hexp ⟨0, by decide⟩] at hp0
  rw [hexp ⟨1, by decide⟩] at hp1
  rw [hexp ⟨2, by decide⟩] at hp2
  dsimp only at hp0 hp1 hp2
  simp only [diamStepVal_eq_pairMatch] at hp0 hp1 hp2
  dsimp only [hitBool] at hd0 hd1 hd2
  simp only [Nat.reduceAdd] at hd0 hd1 hd2
  omega

private def mkCode2 (a b : Turn) (i : Fin 2) : Turn :=
  if i.1 = 0 then a else b

private lemma eq_mkCode2 (w : Fin 2 → Turn) :
    w = mkCode2 (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

/-- Every turning code `w : Fin 2 → Turn` (`4/4`) decomposes convex `K_4`. -/
theorem convexDecomposable_four_all (w : Fin 2 → Turn) : ConvexDecomposable 4 w := by
  have hLL : ConvexDecomposable 4 (mkCode2 Turn.L Turn.L) :=
    convexDecomposable_of_validDecompBool 2 (by decide) (mkCode2 Turn.L Turn.L)
      [[0, 1, 2, 3], [1, 3, 0, 2]] (by decide)
  have hLR : ConvexDecomposable 4 (mkCode2 Turn.L Turn.R) :=
    convexDecomposable_of_validDecompBool 2 (by decide) (mkCode2 Turn.L Turn.R)
      [[0, 1, 3, 2], [1, 2, 0, 3]] (by decide)
  have hcLL : compCode (mkCode2 Turn.L Turn.L) = mkCode2 Turn.R Turn.R := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hcLR : compCode (mkCode2 Turn.L Turn.R) = mkCode2 Turn.R Turn.L := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hRR : ConvexDecomposable 4 (mkCode2 Turn.R Turn.R) :=
    hcLL ▸ (Obstruction.klein4_decomp_iff 4 (mkCode2 Turn.L Turn.L)).1.mpr hLL
  have hRL : ConvexDecomposable 4 (mkCode2 Turn.R Turn.L) :=
    hcLR ▸ (Obstruction.klein4_decomp_iff 4 (mkCode2 Turn.L Turn.R)).1.mpr hLR
  rw [eq_mkCode2 w]
  cases w ⟨0, by decide⟩ <;> cases w ⟨1, by decide⟩
  · exact hLL
  · exact hLR
  · exact hRL
  · exact hRR

private def mkCode4 (a b c d : Turn) (i : Fin 4) : Turn :=
  if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d

private lemma eq_mkCode4 (w : Fin 4 → Turn) :
    w = mkCode4 (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩) (w ⟨3, by decide⟩) := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

private lemma klein4_mkCode4 (a b c d : Turn) :
    compCode (mkCode4 a b c d) = mkCode4 (flipTurn a) (flipTurn b) (flipTurn c) (flipTurn d) ∧
    revCode (mkCode4 a b c d) = mkCode4 d c b a ∧
    revCompCode (mkCode4 a b c d) = mkCode4 (flipTurn d) (flipTurn c) (flipTurn b) (flipTurn a) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega)

/-- Complete convex `K_6` classification: a turning code `w : Fin 4 → Turn` decomposes convex
`K_6` (`10/16` codes) if and only if `turnSwitches w ≠ 2`. -/
theorem convexDecomposable_six_iff (w : Fin 4 → Turn) :
    ConvexDecomposable 6 w ↔ turnSwitches w ≠ 2 := by
  have hLLLL : ConvexDecomposable 6 (mkCode4 Turn.L Turn.L Turn.L Turn.L) :=
    convexDecomposable_of_validDecompBool 3 (by decide) _
      [[0, 1, 2, 3, 4, 5], [1, 3, 5, 0, 2, 4], [2, 5, 1, 4, 0, 3]] (by decide)
  have hLLLR : ConvexDecomposable 6 (mkCode4 Turn.L Turn.L Turn.L Turn.R) :=
    convexDecomposable_of_validDecompBool 3 (by decide) _
      [[0, 1, 3, 4, 2, 5], [1, 4, 5, 0, 3, 2], [3, 5, 1, 2, 0, 4]] (by decide)
  have hLLRR : ConvexDecomposable 6 (mkCode4 Turn.L Turn.L Turn.R Turn.R) :=
    convexDecomposable_of_validDecompBool 3 (by decide) _
      [[0, 4, 5, 2, 1, 3], [1, 5, 0, 3, 2, 4], [2, 0, 1, 4, 3, 5]] (by decide)
  have hLRLR : ConvexDecomposable 6 (mkCode4 Turn.L Turn.R Turn.L Turn.R) :=
    convexDecomposable_of_validDecompBool 3 (by decide) _
      [[0, 1, 5, 2, 4, 3], [1, 2, 0, 3, 5, 4], [2, 3, 1, 4, 0, 5]] (by decide)
  have hRRRR : ConvexDecomposable 6 (mkCode4 Turn.R Turn.R Turn.R Turn.R) :=
    (klein4_mkCode4 Turn.L Turn.L Turn.L Turn.L).1 ▸
      (Obstruction.klein4_decomp_iff 6 _).1.mpr hLLLL
  have hRRRL : ConvexDecomposable 6 (mkCode4 Turn.R Turn.R Turn.R Turn.L) :=
    (klein4_mkCode4 Turn.L Turn.L Turn.L Turn.R).1 ▸
      (Obstruction.klein4_decomp_iff 6 _).1.mpr hLLLR
  have hRLLL : ConvexDecomposable 6 (mkCode4 Turn.R Turn.L Turn.L Turn.L) :=
    (klein4_mkCode4 Turn.L Turn.L Turn.L Turn.R).2.1 ▸
      (Obstruction.klein4_decomp_iff 6 _).2.2.mpr hLLLR
  have hLRRR : ConvexDecomposable 6 (mkCode4 Turn.L Turn.R Turn.R Turn.R) :=
    (klein4_mkCode4 Turn.L Turn.L Turn.L Turn.R).2.2 ▸
      (Obstruction.klein4_decomp_iff 6 _).2.1.mpr hLLLR
  have hRRLL : ConvexDecomposable 6 (mkCode4 Turn.R Turn.R Turn.L Turn.L) :=
    (klein4_mkCode4 Turn.L Turn.L Turn.R Turn.R).1 ▸
      (Obstruction.klein4_decomp_iff 6 _).1.mpr hLLRR
  have hRLRL : ConvexDecomposable 6 (mkCode4 Turn.R Turn.L Turn.R Turn.L) :=
    (klein4_mkCode4 Turn.L Turn.R Turn.L Turn.R).1 ▸
      (Obstruction.klein4_decomp_iff 6 _).1.mpr hLRLR
  have h_llrl_eq : llrlCode 3 = mkCode4 Turn.L Turn.L Turn.R Turn.L := by
    funext ⟨i, hi⟩
    match i with
    | 0 => exact (by decide : llrlCode 3 ⟨0, by decide⟩ = mkCode4 Turn.L Turn.L Turn.R Turn.L ⟨0, by decide⟩)
    | 1 => exact (by decide : llrlCode 3 ⟨1, by decide⟩ = mkCode4 Turn.L Turn.L Turn.R Turn.L ⟨1, by decide⟩)
    | 2 => exact (by decide : llrlCode 3 ⟨2, by decide⟩ = mkCode4 Turn.L Turn.L Turn.R Turn.L ⟨2, by decide⟩)
    | 3 => exact (by decide : llrlCode 3 ⟨3, by decide⟩ = mkCode4 Turn.L Turn.L Turn.R Turn.L ⟨3, by decide⟩)
    | _ + 4 => omega
  rcases boundary_nearZigzag_orbit_not_convexDecomposable 3 (by decide) with
    ⟨hn0, hn1, hn2, hn3⟩
  rw [h_llrl_eq] at hn0 hn1 hn2 hn3
  rw [(klein4_mkCode4 Turn.L Turn.L Turn.R Turn.L).1] at hn1
  rw [(klein4_mkCode4 Turn.L Turn.L Turn.R Turn.L).2.1] at hn2
  rw [(klein4_mkCode4 Turn.L Turn.L Turn.R Turn.L).2.2] at hn3
  have h_lrrl_eq : nearZigzagCode 6 2 = mkCode4 Turn.L Turn.R Turn.R Turn.L := by
    funext ⟨i, hi⟩
    match i with
    | 0 => exact (by decide : nearZigzagCode 6 2 ⟨0, by decide⟩ = mkCode4 Turn.L Turn.R Turn.R Turn.L ⟨0, by decide⟩)
    | 1 => exact (by decide : nearZigzagCode 6 2 ⟨1, by decide⟩ = mkCode4 Turn.L Turn.R Turn.R Turn.L ⟨1, by decide⟩)
    | 2 => exact (by decide : nearZigzagCode 6 2 ⟨2, by decide⟩ = mkCode4 Turn.L Turn.R Turn.R Turn.L ⟨2, by decide⟩)
    | 3 => exact (by decide : nearZigzagCode 6 2 ⟨3, by decide⟩ = mkCode4 Turn.L Turn.R Turn.R Turn.L ⟨3, by decide⟩)
    | _ + 4 => omega
  have hnLRRL : ¬ ConvexDecomposable 6 (mkCode4 Turn.L Turn.R Turn.R Turn.L) :=
    h_lrrl_eq ▸ lrrl_not_convexDecomposable
  have hnRLLR : ¬ ConvexDecomposable 6 (mkCode4 Turn.R Turn.L Turn.L Turn.R) :=
    (klein4_mkCode4 Turn.L Turn.R Turn.R Turn.L).1 ▸
      mt (Obstruction.klein4_decomp_iff 6 _).1.mp hnLRRL
  have hw := eq_mkCode4 w
  rw [turnSwitches_fin4 w, hw]
  cases w ⟨0, by decide⟩ <;> cases w ⟨1, by decide⟩ <;>
    cases w ⟨2, by decide⟩ <;> cases w ⟨3, by decide⟩
  · exact ⟨fun _ => by decide, fun _ => hLLLL⟩
  · exact ⟨fun _ => by decide, fun _ => hLLLR⟩
  · exact ⟨fun h => False.elim (hn0 h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hLLRR⟩
  · exact ⟨fun h => False.elim (hn2 h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hLRLR⟩
  · exact ⟨fun h => False.elim (hnLRRL h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hLRRR⟩
  · exact ⟨fun _ => by decide, fun _ => hRLLL⟩
  · exact ⟨fun h => False.elim (hnRLLR h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hRLRL⟩
  · exact ⟨fun h => False.elim (hn3 h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hRRLL⟩
  · exact ⟨fun h => False.elim (hn1 h), fun h => False.elim (h rfl)⟩
  · exact ⟨fun _ => by decide, fun _ => hRRRL⟩
  · exact ⟨fun _ => by decide, fun _ => hRRRR⟩

private def mk8Run (a : ℕ) (i : Fin 6) : Turn :=
  if i.1 < a then Turn.L else Turn.R

/-- All single-switch / two-run codes `L^a R^(6 - a)` (`0 ≤ a ≤ 6`, including the bipartite
`C-I-C` witness `LLRRRR` at `a = 2`) decompose convex `K_8`. -/
theorem single_switch_convex_decomp_eight (a : ℕ) (ha : a ≤ 6) :
    ConvexDecomposable 8 (twoRunCode a (6 - a) ∘ Fin.cast (twoRun_eight_len a ha)) := by
  change ConvexDecomposable 8 (mk8Run a)
  have h1 : ConvexDecomposable 8 (mk8Run 1) :=
    convexDecomposable_of_validDecompBool 4 (by decide) (mk8Run 1)
      [[0, 1, 6, 2, 7, 5, 4, 3], [2, 3, 0, 4, 1, 7, 6, 5],
       [4, 6, 3, 1, 5, 2, 0, 7], [6, 0, 5, 3, 7, 4, 2, 1]] (by decide)
  have h2 : ConvexDecomposable 8 (mk8Run 2) :=
    convexDecomposable_of_validDecompBool 4 (by decide) (mk8Run 2)
      [[7, 2, 3, 6, 4, 1, 0, 5], [4, 0, 3, 7, 5, 2, 1, 6],
       [1, 5, 6, 2, 0, 7, 4, 3], [2, 4, 5, 3, 1, 7, 6, 0]] (by decide)
  have h3 : ConvexDecomposable 8 (mk8Run 3) :=
    convexDecomposable_of_validDecompBool 4 (by decide) (mk8Run 3)
      [[0, 1, 3, 6, 2, 7, 5, 4], [2, 3, 5, 0, 4, 1, 7, 6],
       [1, 2, 4, 7, 3, 0, 6, 5], [3, 4, 6, 1, 5, 2, 0, 7]] (by decide)
  have h6 : ConvexDecomposable 8 (mk8Run 6) :=
    convexDecomposable_of_validDecompBool 4 (by decide) (mk8Run 6)
      [[3, 6, 7, 1, 2, 4, 5, 0], [6, 1, 3, 4, 7, 0, 2, 5],
       [1, 4, 6, 0, 3, 5, 7, 2], [4, 0, 1, 5, 6, 2, 3, 7]] (by decide)
  have hc6 : compCode (mk8Run 6) = mk8Run 0 := by
    funext ⟨i, hi⟩
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | _ + 6 => omega
  have hrc2 : revCompCode (mk8Run 2) = mk8Run 4 := by
    funext ⟨i, hi⟩
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | _ + 6 => omega
  have hrc1 : revCompCode (mk8Run 1) = mk8Run 5 := by
    funext ⟨i, hi⟩
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | _ + 6 => omega
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc6 ▸ (Obstruction.klein4_decomp_iff 8 (mk8Run 6)).1.mpr h6
  · exact h1
  · exact h2
  · exact h3
  · exact hrc2 ▸ (Obstruction.klein4_decomp_iff 8 (mk8Run 2)).2.1.mpr h2
  · exact hrc1 ▸ (Obstruction.klein4_decomp_iff 8 (mk8Run 1)).2.1.mpr h1
  · exact h6

/-- Strict single-switch specialization (`1 ≤ a ≤ 5`) on convex `K_8`. -/
theorem convex_k8_twoRun_decomposable (a : ℕ) (_ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hlen : 6 = a + (6 - a) := twoRun_eight_len a (Nat.le_trans ha5 (by decide))) :
    ConvexDecomposable 8 (twoRunCode a (6 - a) ∘ Fin.cast hlen) :=
  single_switch_convex_decomp_eight a (Nat.le_trans ha5 (by decide))

end TurningCodes
