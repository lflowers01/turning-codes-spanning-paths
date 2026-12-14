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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TurningCodes

/-- Binary turn direction along a directed spanning path: Left (CCW) or Right (CW). -/
inductive Turn : Type
  | L : Turn
  | R : Turn
  deriving DecidableEq, Repr

/-- Signed twice-area cross product `det(q - p, r - p)` in `ℝ × ℝ`. -/
def orient2D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A point configuration `S : Fin n → ℝ × ℝ` is in general position if its points are distinct
and no three distinct indices are collinear. -/
def InGeneralPosition {n : ℕ} (S : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective S ∧
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → orient2D (S i) (S j) (S k) ≠ 0

/-- Planar turn of an ordered triple `(p, q, r)` in `ℝ × ℝ`. -/
noncomputable def planarTurn (p q r : ℝ × ℝ) : Turn :=
  if 0 < orient2D p q r then Turn.L else Turn.R

/-- Turning code in `{L, R}^(n - 2)` of a directed spanning path `π : Equiv.Perm (Fin n)` on `S`. -/
noncomputable def turningCode {n : ℕ} (S : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)) :
    Fin (n - 2) → Turn :=
  fun i => planarTurn
    (S (π ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩))
    (S (π ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩))
    (S (π ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩))

/-- `S : Fin n → ℝ × ℝ` is in strictly convex counterclockwise position if it is in general
position and every strictly increasing index triple `a < b < c` is oriented counterclockwise. -/
def InConvexCCWPosition {n : ℕ} (S : Fin n → ℝ × ℝ) : Prop :=
  InGeneralPosition S ∧
  ∀ a b c : Fin n, a < b → b < c → 0 < orient2D (S a) (S b) (S c)

/-- Combinatorial CCW cyclic turn on `Fin n` (`0, 1, ..., n - 1` in counterclockwise order). -/
def convexTurn {n : ℕ} (a b c : Fin n) : Turn :=
  if ((b.1 + n - a.1) % n) < ((c.1 + n - a.1) % n) then Turn.L else Turn.R

/-- Combinatorial turning code of `π : Equiv.Perm (Fin n)` on a convex CCW `n`-gon. -/
def convexTurningCode {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n - 2) → Turn :=
  fun i => convexTurn
    (π ⟨i.1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n))⟩)
    (π ⟨i.1 + 1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 2 < n)⟩)
    (π ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩)

/-- Undirected edge set of a spanning path `π : Equiv.Perm (Fin n)` inside `K_n`. -/
def pathEdges {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin (n - 1))).image fun i =>
    s(π ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < n)⟩,
      π ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)

/-- A turning code `w` covers `K_n[S]` if every undirected edge `{u, v}` (`u ≠ v`) belongs to
at least one spanning path on `S` with turning code `w`. -/
def CoversCompleteGraph {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) : Prop :=
  InGeneralPosition S ∧
  ∀ u v : Fin n, u ≠ v → ∃ π : Equiv.Perm (Fin n), turningCode S π = w ∧ s(u, v) ∈ pathEdges π

/-- Combinatorial convex `K_n` decomposition into `n / 2` edge-disjoint spanning paths all
realizing turning code `w`. -/
def ConvexDecomposable (n : ℕ) (w : Fin (n - 2) → Turn) : Prop :=
  0 < n ∧ Even n ∧ ∃ P : Fin (n / 2) → Equiv.Perm (Fin n),
    (∀ j, convexTurningCode (P j) = w) ∧
    (Pairwise fun j₁ j₂ => Disjoint (pathEdges (P j₁)) (pathEdges (P j₂))) ∧
    (∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j))

/-- Geometric `K_n[S]` decomposition on a general-position point set `S : Fin n → ℝ × ℝ` into
`n / 2` edge-disjoint spanning paths all realizing turning code `w`. -/
def GPDecomposable {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) : Prop :=
  0 < n ∧ Even n ∧ InGeneralPosition S ∧ ∃ P : Fin (n / 2) → Equiv.Perm (Fin n),
    (∀ j, turningCode S (P j) = w) ∧
    (Pairwise fun j₁ j₂ => Disjoint (pathEdges (P j₁)) (pathEdges (P j₂))) ∧
    (∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j))

/-- Canonical parabola point set `i ↦ (i, i^2)` in strictly convex CCW position for every `n`. -/
def parabolaSet (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  ((i.1 : ℝ), (i.1 : ℝ) ^ 2)

/-- Flip `L ↔ R`. -/
def flipTurn : Turn → Turn
  | Turn.L => Turn.R
  | Turn.R => Turn.L

/-- Word complement `w̃` flipping `L ↔ R` pointwise. -/
def compCode {k : ℕ} (w : Fin k → Turn) : Fin k → Turn :=
  fun i => flipTurn (w i)

/-- Pure word reversal `w^rev`. -/
def revCode {k : ℕ} (w : Fin k → Turn) : Fin k → Turn :=
  fun i => w ⟨k - 1 - i.1,
    Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) i.1) (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩

/-- Reverse-complement (mirror code `w̄`), induced by reversing a directed spanning path. -/
def revCompCode {k : ℕ} (w : Fin k → Turn) : Fin k → Turn :=
  fun i => flipTurn (w ⟨k - 1 - i.1,
    Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) i.1) (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩)

/-- Alternating `L`-zigzag code `LRLR...` of length `n - 2`. -/
def zigzagCode (n : ℕ) : Fin (n - 2) → Turn :=
  fun i => if i.1 % 2 = 0 then Turn.L else Turn.R

/-- All-left code `LL...L` of length `n - 2`. -/
def allLeftCode (n : ℕ) : Fin (n - 2) → Turn :=
  fun _ => Turn.L

/-- Single-switch two-run code `L^a R^b` of length `a + b`. -/
def twoRunCode (a b : ℕ) : Fin (a + b) → Turn :=
  fun i => if i.1 < a then Turn.L else Turn.R

lemma twoRun_balanced_len (m : ℕ) (hm : 2 ≤ m) : 2 * m - 2 = (m - 1) + (m - 1) := by
  have hk : (m - 2) + 2 = m := Nat.sub_add_cancel hm
  rw [← hk]
  change (2 * (m - 2) + 2 + 2) - 2 = (m - 2 + 1) + (m - 2 + 1)
  rw [Nat.add_sub_cancel, Nat.two_mul (m - 2)]
  exact congrArg Nat.succ (Nat.add_right_comm (m - 2) (m - 2) 1)

lemma twoRun_odd_len₁ (q : ℕ) (hq : 1 ≤ q) :
    2 * (2 * q + 1) - 2 = (2 * q + 1) + (2 * q + 1 - 2) := by
  have hk : (q - 1) + 1 = q := Nat.sub_add_cancel hq
  rw [← hk]
  change (2 * (2 * (q - 1) + 1) + 2 + 2) - 2 = (2 * (q - 1) + 3) + (2 * (q - 1) + 1)
  rw [Nat.add_sub_cancel, Nat.two_mul (2 * (q - 1) + 1),
    Nat.add_right_comm (2 * (q - 1) + 1) (2 * (q - 1) + 1) 2]

lemma twoRun_odd_len₂ (q : ℕ) (hq : 1 ≤ q) :
    2 * (2 * q + 1) - 2 = (2 * q + 1 - 2) + (2 * q + 1) := by
  rw [Nat.add_comm (2 * q + 1 - 2) (2 * q + 1)]
  exact twoRun_odd_len₁ q hq


/-- Boundary near-zigzag code `LL(RL)^(m-2)` of length `2m - 2`. -/
def llrlCode (m : ℕ) : Fin (2 * m - 2) → Turn :=
  fun i => if i.1 = 0 then Turn.L else if i.1 % 2 = 1 then Turn.L else Turn.R

open Classical in
/-- Number of directed spanning paths on a convex `n`-gon realizing turning code `w`. -/
noncomputable def convexFreq (n : ℕ) (w : Fin (n - 2) → Turn) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => convexTurningCode π = w)).card

/-- Single-equal-pair near-zigzag code of length `n - 2` with equal pair at index `k - 1, k`. -/
def nearZigzagCode (n k : ℕ) : Fin (n - 2) → Turn :=
  fun i => if i.1 < k then (if i.1 % 2 = 0 then Turn.L else Turn.R)
           else (if i.1 % 2 = 1 then Turn.L else Turn.R)

/-- Number of adjacent letter switches `w i != w (i + 1)` along `w : Fin k → Turn`. -/
def turnSwitches {k : ℕ} (w : Fin k → Turn) : ℕ :=
  ((Finset.univ : Finset (Fin (k - 1))).filter fun i =>
    w ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2 : i.1 + 1 < k)⟩ !=
      w ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).card

abbrev switches {k : ℕ} (w : Fin k → Turn) : ℕ := turnSwitches w

lemma twoRun_eight_len (a : ℕ) (ha : a ≤ 6) : 6 = a + (6 - a) :=
  (Nat.add_sub_of_le ha).symm

open Classical in
/-- Number of directed spanning paths on `S` realizing turning code `w`. -/
noncomputable def gpFreq {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => turningCode S π = w)).card

/-- Signed `ℤ` encoding `L ↦ 1`, `R ↦ -1` for Walsh-Fourier expansion. -/
def turnZ : Turn → ℤ
  | Turn.L => 1
  | Turn.R => -1

/-- Unnormalized Walsh-Fourier coefficient `∑_π ∏_{i ∈ I} turnZ (turningCode S π i)`. -/
noncomputable def walshCoeff {n : ℕ} (S : Fin n → ℝ × ℝ) (I : Finset (Fin (n - 2))) : ℤ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i ∈ I, turnZ (turningCode S π i)

def ccCycSub (n b a : ℕ) : ℕ := (b + n - a) % n

def chordLen {n : ℕ} (u v : Fin n) : ℕ :=
  min (ccCycSub n v.1 u.1) (ccCycSub n u.1 v.1)

def HasChord {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∃ i : Fin (n - 1),
    chordLen (π ⟨i.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2)⟩)
             (π ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) = d

def ConvexOrbitCover (n : ℕ) (w : Fin (n - 2) → Turn) (K : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ K) (Seed : Fin m → Equiv.Perm (Fin n)),
    (∀ r, convexTurningCode (Seed r) = w) ∧
    (∀ d, 1 ≤ d → d ≤ n / 2 → ∃ r, HasChord (Seed r) d)

def ConvexCoveredBy (n : ℕ) (w : Fin (n - 2) → Turn) (M : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ M) (P : Fin m → Equiv.Perm (Fin n)),
    (∀ j, convexTurningCode (P j) = w) ∧
    (∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j))

def GPCoveredBy {n : ℕ} (S : Fin n → ℝ × ℝ) (w : Fin (n - 2) → Turn) (M : ℕ) : Prop :=
  InGeneralPosition S ∧
  ∃ (m : ℕ) (_ : m ≤ M) (P : Fin m → Equiv.Perm (Fin n)),
    (∀ j, turningCode S (P j) = w) ∧
    (∀ u v : Fin n, u ≠ v → ∃ j, s(u, v) ∈ pathEdges (P j))

lemma peelIteTrue {α : Type*} {p : Prop} [inst : Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

lemma peelIteFalse {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

lemma peelDiteTrue {α : Type*} {p : Prop} [inst : Decidable p] (hp : p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = a hp := by
  cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hp)

lemma peelDiteFalse {α : Type*} {p : Prop} [inst : Decidable p] (hp : ¬ p)
    (a : p → α) (b : ¬ p → α) : (if h : p then a h else b h) = b hp := by
  cases inst with | isTrue h => exact False.elim (hp h) | isFalse _ => rfl

/-- Left-endpoint tracker `a_t` of the active interval `[a_t, b_t]` during full-circle peeling. -/
def peelLo {m : ℕ} (u : Fin m → Turn) : ℕ → ℕ
  | 0 => 1
  | t + 1 => peelLo u t + (if h : t < m then (if u ⟨t, h⟩ = Turn.L then 1 else 0) else 0)

@[simp] lemma peelLo_zero {m : ℕ} (u : Fin m → Turn) : peelLo u 0 = 1 := rfl

lemma peelLo_succ {m : ℕ} (u : Fin m → Turn) (t : ℕ) :
    peelLo u (t + 1) =
      peelLo u t + (if h : t < m then (if u ⟨t, h⟩ = Turn.L then 1 else 0) else 0) := rfl

lemma peelLo_bounds {m : ℕ} (u : Fin m → Turn) (t : ℕ) :
    1 ≤ peelLo u t ∧ peelLo u t ≤ t + 1 := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    rw [peelLo_succ]
    have hd : (if h : t < m then (if u ⟨t, h⟩ = Turn.L then 1 else 0) else 0) ≤ 1 := by
      by_cases h : t < m
      · rw [peelDiteTrue h]
        by_cases hu : u ⟨t, h⟩ = Turn.L
        · rw [peelIteTrue hu]
        · rw [peelIteFalse hu]; exact Nat.zero_le 1
      · rw [peelDiteFalse h]; exact Nat.zero_le 1
    exact ⟨Nat.le_trans ih.1 (Nat.le_add_right _ _), Nat.add_le_add ih.2 hd⟩

lemma peelLo_interval_mono {m : ℕ} (u : Fin m → Turn) {t s : ℕ} (hts : t ≤ s) (hs : s ≤ m) :
    peelLo u t ≤ peelLo u s ∧ peelLo u s + (m - s) ≤ peelLo u t + (m - t) := by
  induction s, hts using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ s _ ih =>
    rcases ih (Nat.le_of_succ_le hs) with ⟨h1, h2⟩
    have hlt : s < m := hs
    rw [peelLo_succ, peelDiteTrue hlt]
    have hstep1 : peelLo u t ≤ peelLo u s + (if u ⟨s, hlt⟩ = Turn.L then 1 else 0) :=
      Nat.le_trans h1 (Nat.le_add_right _ _)
    have hd : (if u ⟨s, hlt⟩ = Turn.L then 1 else 0) ≤ 1 := by
      by_cases hu : u ⟨s, hlt⟩ = Turn.L
      · rw [peelIteTrue hu]
      · rw [peelIteFalse hu]; exact Nat.zero_le 1
    have hsub : 1 + (m - (s + 1)) = m - s := by
      rw [Nat.add_comm 1 (m - (s + 1)), ← Nat.sub_sub m s 1,
        Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.add_comm s 1 ▸ hs))]
    have hstep2 :
        peelLo u s + (if u ⟨s, hlt⟩ = Turn.L then 1 else 0) + (m - (s + 1)) ≤
          peelLo u t + (m - t) :=
      calc peelLo u s + (if u ⟨s, hlt⟩ = Turn.L then 1 else 0) + (m - (s + 1))
        _ ≤ peelLo u s + 1 + (m - (s + 1)) :=
            Nat.add_le_add_right (Nat.add_le_add_left hd _) _
        _ = peelLo u s + (1 + (m - (s + 1))) := Nat.add_assoc _ _ _
        _ = peelLo u s + (m - s) := congrArg (peelLo u s + ·) hsub
        _ ≤ peelLo u t + (m - t) := h2
    exact ⟨hstep1, hstep2⟩

/-- Vertex value visited at step `k` (`0 ≤ k < n`) by full-circle peeling starting at `0`. -/
def peelVal (n : ℕ) (w : Fin (n - 2) → Turn) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if hk : k - 1 < n - 2 then
    if w ⟨k - 1, hk⟩ = Turn.L then peelLo w (k - 1)
    else peelLo w (k - 1) + (n - 2 - (k - 1))
  else peelLo w (n - 2)

lemma peelVal_lt {n : ℕ} (w : Fin (n - 2) → Turn) {k : ℕ} (hk : k < n) :
    peelVal n w k < n := by
  unfold peelVal
  by_cases hk0 : k = 0
  · rw [peelIteTrue hk0]
    exact hk0 ▸ hk
  · rw [peelIteFalse hk0]
    by_cases hk1 : k - 1 < n - 2
    · rw [peelDiteTrue hk1]
      have hb := (peelLo_bounds w (k - 1)).2
      have hn2 : 2 ≤ n := by
        cases n with
        | zero => exact False.elim (Nat.not_lt_zero _ hk1)
        | succ n1 =>
          cases n1 with
          | zero => exact False.elim (Nat.not_lt_zero _ hk1)
          | succ n2 => exact Nat.le_add_left 2 n2
      have hsum : (k - 1 + 1) + (n - 2 - (k - 1)) = n - 1 := by
        rw [Nat.add_right_comm (k - 1) 1 (n - 2 - (k - 1)),
          Nat.add_sub_of_le (Nat.le_of_lt hk1),
          ← Nat.sub_add_comm hn2]
        rfl
      have hlt_n : (k - 1 + 1) + (n - 2 - (k - 1)) < n := by
        rw [hsum]
        exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) Nat.one_pos
      by_cases hw : w ⟨k - 1, hk1⟩ = Turn.L
      · rw [peelIteTrue hw]
        exact Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.le_add_right _ _)) hlt_n
      · rw [peelIteFalse hw]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hb _) hlt_n
    · rw [peelDiteFalse hk1]
      have hb := (peelLo_bounds w (n - 2)).2
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hk)
      | succ n1 =>
        cases n1 with
        | zero =>
          have hk_zero : k = 0 := Nat.lt_one_iff.mp hk
          exact False.elim (hk0 hk_zero)
        | succ n2 =>
          exact Nat.lt_of_le_of_lt hb (Nat.lt_succ_self (n2 + 1))

lemma peelVal_pos {n : ℕ} (w : Fin (n - 2) → Turn) {k : ℕ} (hk0 : 0 < k) :
    1 ≤ peelVal n w k := by
  unfold peelVal
  rw [peelIteFalse (Nat.ne_of_gt hk0)]
  by_cases hk1 : k - 1 < n - 2
  · rw [peelDiteTrue hk1]
    have hb := (peelLo_bounds w (k - 1)).1
    by_cases hw : w ⟨k - 1, hk1⟩ = Turn.L
    · rw [peelIteTrue hw]; exact hb
    · rw [peelIteFalse hw]; exact Nat.le_trans hb (Nat.le_add_right _ _)
  · rw [peelDiteFalse hk1]; exact (peelLo_bounds w (n - 2)).1

lemma peelVal_mem_subinterval {n : ℕ} (w : Fin (n - 2) → Turn) {t k : ℕ}
    (ht : t < n - 2) (htk : t + 1 < k) (hk : k < n) :
    peelLo w (t + 1) ≤ peelVal n w k ∧
    peelVal n w k ≤ peelLo w (t + 1) + (n - 2 - (t + 1)) := by
  let _ := hk
  unfold peelVal
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le (t + 1)) htk)
  rw [peelIteFalse hk0]
  have htk1 : t + 1 ≤ k - 1 := Nat.le_sub_of_add_le htk
  by_cases hk1 : k - 1 < n - 2
  · rw [peelDiteTrue hk1]
    rcases peelLo_interval_mono w htk1 (Nat.le_of_lt hk1) with ⟨hm1, hm2⟩
    by_cases hw : w ⟨k - 1, hk1⟩ = Turn.L
    · rw [peelIteTrue hw]
      exact ⟨hm1, Nat.le_trans (Nat.le_add_right _ (n - 2 - (k - 1))) hm2⟩
    · rw [peelIteFalse hw]
      exact ⟨Nat.le_trans hm1 (Nat.le_add_right _ _), hm2⟩
  · rw [peelDiteFalse hk1]
    rcases peelLo_interval_mono w (t := t + 1) (s := n - 2) ht le_rfl with ⟨hm1, hm2⟩
    rw [Nat.sub_self, Nat.add_zero] at hm2
    exact ⟨hm1, hm2⟩

/-- Full-circle peeling map `Fin n → Fin n` for any `n` and `w : Fin (n - 2) → Turn`. -/
def peelFun (n : ℕ) (w : Fin (n - 2) → Turn) (k : Fin n) : Fin n :=
  ⟨peelVal n w k.1, peelVal_lt w k.2⟩

theorem peelFun_injective (n : ℕ) (w : Fin (n - 2) → Turn) :
    Function.Injective (peelFun n w) := by
  have hlt_ne : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i < j → peelVal n w i ≠ peelVal n w j := by
    intro i j _ hj hij
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : peelVal n w 0 = 0 := rfl
      have hpos : 1 ≤ peelVal n w j := peelVal_pos w hij
      intro heq
      rw [h0] at heq
      rw [← heq] at hpos
      exact Nat.not_succ_le_zero 0 hpos
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hij1 : (i - 1) + 1 < j := (Nat.sub_add_cancel hi1).symm ▸ hij
      have ht : i - 1 < n - 2 := by
        have hij2 : (i - 1) + 2 ≤ j := hij1
        exact Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt hij2 hj)
      rcases peelVal_mem_subinterval w ht hij1 hj with ⟨hlo, hhi⟩
      have hstep : peelLo w ((i - 1) + 1) =
          peelLo w (i - 1) + (if w ⟨i - 1, ht⟩ = Turn.L then 1 else 0) := by
        rw [peelLo_succ, peelDiteTrue ht]
      have hvi : peelVal n w i =
          if w ⟨i - 1, ht⟩ = Turn.L then peelLo w (i - 1)
          else peelLo w (i - 1) + (n - 2 - (i - 1)) := by
        unfold peelVal; rw [peelIteFalse hi0, peelDiteTrue ht]
      by_cases hw : w ⟨i - 1, ht⟩ = Turn.L
      · rw [peelIteTrue hw] at hstep hvi
        intro heq
        have hle : peelLo w (i - 1) + 1 ≤ peelLo w (i - 1) := by
          rw [← hstep, ← hvi, heq]; exact hlo
        exact Nat.not_succ_le_self (peelLo w (i - 1)) hle
      · have hstep0 : peelLo w ((i - 1) + 1) = peelLo w (i - 1) := by
          rw [hstep, peelIteFalse hw, Nat.add_zero]
        rw [peelIteFalse hw] at hvi
        have hsub : (n - 2 - ((i - 1) + 1)) + 1 = n - 2 - (i - 1) := by
          rw [← Nat.sub_sub (n - 2) (i - 1) 1,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero (Nat.sub_ne_zero_of_lt ht))]
        intro heq
        have hle :
            peelLo w (i - 1) + (n - 2 - ((i - 1) + 1)) + 1 ≤
              peelLo w (i - 1) + (n - 2 - ((i - 1) + 1)) := by
          have hlhs :
              peelLo w (i - 1) + (n - 2 - ((i - 1) + 1)) + 1 =
                peelLo w (i - 1) + (n - 2 - (i - 1)) := by
            rw [Nat.add_assoc, hsub]
          rw [hlhs, ← hvi, heq]
          rw [hstep0] at hhi
          exact hhi
        exact Nat.not_succ_le_self _ hle
  intro a b hab
  have hval : peelVal n w a.1 = peelVal n w b.1 := congrArg Fin.val hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact False.elim (hlt_ne a.2 b.2 hlt hval)
  · exact Fin.ext heq
  · exact False.elim (hlt_ne b.2 a.2 hgt hval.symm)

/-- Full-circle peeling permutation `peelPerm n w : Equiv.Perm (Fin n)` starting at `0`. -/
noncomputable def peelPerm (n : ℕ) (w : Fin (n - 2) → Turn) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (peelFun n w)
    ((Fintype.bijective_iff_injective_and_card (peelFun n w)).mpr ⟨peelFun_injective n w, rfl⟩)

@[simp]
lemma peelPerm_apply (n : ℕ) (w : Fin (n - 2) → Turn) (k : Fin n) :
    peelPerm n w k = peelFun n w k := rfl

lemma peel_sw_lt₂ {n d : ℕ} (_hn : 3 ≤ n) (hd2 : d ≤ n / 2) (hd : 2 ≤ d) : d - 1 < n - 2 := by
  have hd1 : 1 ≤ d := Nat.le_of_succ_le hd
  have hdd : d + d ≤ n :=
    (Nat.mul_two d) ▸ Nat.le_trans (Nat.mul_le_mul_right 2 hd2) (Nat.div_mul_le_self n 2)
  have hd2_le : d + 2 ≤ n := Nat.le_trans (Nat.add_le_add_left hd d) hdd
  have heq : (d - 1) + 2 = d + 1 := congrArg (· + 1) (Nat.sub_add_cancel hd1)
  exact Nat.lt_sub_of_add_lt (heq ▸ hd2_le)

lemma peel_sw_lt₁ {n d : ℕ} (hn : 3 ≤ n) (hd2 : d ≤ n / 2) (hd : 2 ≤ d) : d - 2 < n - 2 :=
  Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_succ 1) d) (peel_sw_lt₂ hn hd2 hd)

lemma peel_sw_lt₄ {n d : ℕ} (hn : 3 ≤ n) (_hd2 : d ≤ n / 2) (hd : 2 ≤ d) : n - d - 1 < n - 2 :=
  Nat.lt_of_le_of_lt
    (Nat.sub_le_sub_right (Nat.sub_le_sub_left hd n) 1)
    (Nat.sub_lt (Nat.le_sub_of_add_le hn) Nat.one_pos)

lemma peel_sw_lt₃ {n d : ℕ} (hn : 3 ≤ n) (hd2 : d ≤ n / 2) (hd : 2 ≤ d) : n - d - 2 < n - 2 :=
  Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_succ 1) (n - d)) (peel_sw_lt₄ hn hd2 hd)

lemma equalBigram_lt₂ {n : ℕ} (b : Fin (n - 3)) : b.1 + 1 < n - 2 :=
  Nat.lt_sub_of_add_lt (Nat.add_lt_of_lt_sub b.2 : b.1 + 3 < n)

lemma equalBigram_lt₁ {n : ℕ} (b : Fin (n - 3)) : b.1 < n - 2 :=
  Nat.lt_of_succ_lt (equalBigram_lt₂ b)

/-- Finset of equal-bigram positions `b ∈ Fin (n - 3)` where `w b = w (b + 1)`. -/
def equalBigramFinset {n : ℕ} (w : Fin (n - 2) → Turn) : Finset (Fin (n - 3)) :=
  Finset.univ.filter fun b =>
    w ⟨b.1, equalBigram_lt₁ b⟩ = w ⟨b.1 + 1, equalBigram_lt₂ b⟩

theorem orient2D_parabolaSet (n : ℕ) (a b c : Fin n) :
    orient2D (parabolaSet n a) (parabolaSet n b) (parabolaSet n c) =
      ((b.1 : ℝ) - a.1) * ((c.1 : ℝ) - a.1) * ((c.1 : ℝ) - b.1) := by
  sorry

theorem parabolaSet_inConvexCCWPosition (n : ℕ) (hn : 3 ≤ n) :
    InConvexCCWPosition (parabolaSet n) := by
  sorry

theorem turningCode_eq_convexTurningCode_of_convexCCW {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (π : Equiv.Perm (Fin n)) :
    turningCode S π = convexTurningCode π := by
  sorry

theorem convexDecomposable_imp_gpDecomposable {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (w : Fin (n - 2) → Turn) :
    ConvexDecomposable n w → GPDecomposable S w := by
  sorry

theorem klein4_convex_decomp_iff (n : ℕ) (w : Fin (n - 2) → Turn) :
    (ConvexDecomposable n (compCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCompCode w) ↔ ConvexDecomposable n w) ∧
    (ConvexDecomposable n (revCode w) ↔ ConvexDecomposable n w) := by
  sorry

theorem zigzag_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m) (zigzagCode (2 * m)) := by
  sorry

theorem zigzag_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S (zigzagCode (2 * m)) := by
  sorry

theorem allLeft_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m) (allLeftCode (2 * m)) := by
  sorry

theorem allLeft_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S (allLeftCode (2 * m)) := by
  sorry

theorem balanced_two_run_convex_decomp (m : ℕ) (hm : 2 ≤ m) :
    ConvexDecomposable (2 * m)
      (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) := by
  sorry

theorem balanced_two_run_gp_decomp (m : ℕ) (hm : 2 ≤ m)
    (S : Fin (2 * m) → ℝ × ℝ) (hS : InConvexCCWPosition S) :
    GPDecomposable S
      (twoRunCode (m - 1) (m - 1) ∘ Fin.cast (twoRun_balanced_len m hm)) := by
  sorry

theorem piecewise_affine_odd_half_decomp (q : ℕ) (hq : 1 ≤ q) :
    ConvexDecomposable (2 * (2 * q + 1))
      (twoRunCode (2 * q + 1) (2 * q + 1 - 2) ∘ Fin.cast (twoRun_odd_len₁ q hq)) ∧
    ConvexDecomposable (2 * (2 * q + 1))
      (twoRunCode (2 * q + 1 - 2) (2 * q + 1) ∘ Fin.cast (twoRun_odd_len₂ q hq)) := by
  sorry

theorem single_switch_convex_decomp_eight (a : ℕ) (ha : a ≤ 6) :
    ConvexDecomposable 8 (twoRunCode a (6 - a) ∘ Fin.cast (twoRun_eight_len a ha)) := by
  sorry

theorem llrlCode_not_convexDecomposable (m : ℕ) (hm : 3 ≤ m) :
    ¬ ConvexDecomposable (2 * m) (llrlCode m) := by
  sorry

theorem convexFreq_nearZigzagCode (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ n) :
    convexFreq n (nearZigzagCode n k) = n * Nat.choose (n - 2) k := by
  sorry

theorem convexDecomposable_four_all (w : Fin 2 → Turn) : ConvexDecomposable 4 w := by
  sorry

theorem convexDecomposable_six_iff (w : Fin 4 → Turn) :
    ConvexDecomposable 6 w ↔ turnSwitches w ≠ 2 := by
  sorry

open Classical in
theorem universal_pairing_freq_le {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => turningCode S π = w)).card *
      2 ^ ((n - 2) / 2) ≤ n.factorial := by
  sorry

theorem universal_three_block_freq_le {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w * 3 ^ ((n - 2) / 3) ≤ n.factorial := by
  sorry

theorem universal_four_block_freq_le {n : ℕ} (hn : 4 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w * 24 ^ ((n - 2) / 4) ≤ n.factorial * 5 ^ ((n - 2) / 4) := by
  sorry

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
  sorry

theorem gpFreq_revCompCode {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (revCompCode w) := by
  sorry

theorem gpFreq_zigzag_odd_eq_comp (m : ℕ) (hm : 1 ≤ m)
    (S : Fin (2 * m + 1) → ℝ × ℝ) (hS : InGeneralPosition S) :
    gpFreq S (zigzagCode (2 * m + 1)) = gpFreq S (compCode (zigzagCode (2 * m + 1))) := by
  sorry

theorem walshCoeff_odd_eq_zero_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    {S : Fin n → ℝ × ℝ} (hS : InGeneralPosition S)
    {I : Finset (Fin (n - 2))} (hodd : Odd I.card) :
    walshCoeff S I = 0 := by
  sorry

theorem gpFreq_compCode_eq_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (compCode w) := by
  sorry

theorem gpFreq_revCode_eq_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (S : Fin n → ℝ × ℝ) (hS : InGeneralPosition S) (w : Fin (n - 2) → Turn) :
    gpFreq S w = gpFreq S (revCode w) := by
  sorry

theorem exists_gp_eight_zigzag_freq_ne_comp :
    ∃ S : Fin 8 → ℝ × ℝ,
      InGeneralPosition S ∧ gpFreq S (zigzagCode 8) ≠ gpFreq S (compCode (zigzagCode 8)) := by
  sorry

theorem peeling_covers_switch_chords {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2)
    (hcond : d = 1 ∨
      (∃ hd : 2 ≤ d, w ⟨d - 2, peel_sw_lt₁ hn hd2 hd⟩ ≠ w ⟨d - 1, peel_sw_lt₂ hn hd2 hd⟩) ∨
      (∃ hd : 2 ≤ d, w ⟨n - d - 2, peel_sw_lt₃ hn hd2 hd⟩ ≠ w ⟨n - d - 1, peel_sw_lt₄ hn hd2 hd⟩)) :
    HasChord (peelPerm n w) d := by
  sorry

theorem exists_path_with_chord {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → Turn)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2) :
    ∃ π : Equiv.Perm (Fin n), convexTurningCode π = w ∧ HasChord π d := by
  sorry

theorem convexCoveredBy_of_equalBigrams_le {n c : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 2) → Turn) (hc : (equalBigramFinset w).card ≤ c) :
    ConvexCoveredBy n w ((c + 1) * n) := by
  sorry

theorem twoArc_turn_decoupling {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha1b1 : a₁ < b₁) (ha2b1 : a₂ < b₁) (ha2b2 : a₂ < b₂)
    (hne_a : a₁ ≠ a₂) (hne_b : b₁ ≠ b₂) :
    (convexTurn a₁ b₁ a₂ = Turn.L ↔ a₂ < a₁) ∧
    (convexTurn b₁ a₂ b₂ = Turn.L ↔ b₂ < b₁) := by
  sorry

theorem convexCoveredBy_n_log_n (n : ℕ) (hn : 3 ≤ n) (w : Fin (n - 2) → Turn) :
    ConvexCoveredBy n w (84 * n * (Nat.log2 n + 1)) := by
  sorry

theorem gpCoveredBy_convex_n_log_n {n : ℕ} (hn : 3 ≤ n)
    (S : Fin n → ℝ × ℝ) (hS : InConvexCCWPosition S) (w : Fin (n - 2) → Turn) :
    GPCoveredBy S w (84 * n * (Nat.log2 n + 1)) := by
  sorry

end TurningCodes
