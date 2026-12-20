module

public import Mathlib
public import HaggSum
public import CellContact

@[expose] public section

/-!
# The c/h stackings in coordinates: the atoms, the bonds as least distance, and the count of an atom

`HaggSum` proves the Hägg sum rule for a network given by its layers and steps. This module gives the atoms of a c/h
stacking as points of space and proves that the network of `HaggSum` is the network of the pairs of atoms at the least
distance (the bonds), so that the rule is a statement about a set of points.

The atoms. A stacking is a sequence of Hägg signs `e : ℤ → Bool` (`true` = `+`); `e k` is the sign of the slanted bonds
between layers `2k + 1` and `2k + 2`. An atom is a pair `(t, (u, v))`: layer `t`, sideways position `u d₁ + v d₂` in the
plane, where `d₁, d₂, d₃` (`d₁ + d₂ + d₃ = 0`) are the three sideways displacements of a slanted bond, at 120° to each other.
The pair is an atom of the stacking when `u + v ≡ w(t)` modulo 3 (`IsAtom`), `w` the running sum of the Hägg signs
(`CellContact.w`): a vertical bond keeps the position, a slanted bond of sign `+` adds one of `d₁, d₂, d₃`, of sign `−`
one of their opposites.

The coordinates (unit: one third of the bond length). `pos (t, (u, v)) = (√2 (2u - v), √6 v, height t)` with
`height (2k) = 4k`, `height (2k + 1) = 4k + 3`: `|dᵢ|² = 8`, a vertical bond rises `3`, a slanted bond rises `1`, both of
length `3`, the regular tetrahedral arrangement.

* `dist_sq`: the squared distance of two points is the integer `Q = 8 (Δu² - Δu Δv + Δv²) + Δheight²`.
* `nine_le_Q`, `three_le_dist`: two different atoms are at distance at least `3` (`Q ≥ 9`).
* `bond_iff`, `dist_eq_three_iff`: two atoms are at distance exactly `3` if and only if they are joined by a step of the
  network of `HaggSum` (`Step`: one layer up by an element of `HaggSum.U`, or one layer down by an element of
  `HaggSum.V`, for the signs `sig e`).
* `step_atom`: a step from an atom ends at an atom.
* `gwalk_iff`: the walks of `n` steps along bonds from an atom `a0` (`GWalk`) are the walks of `HaggSum.Reach`.
* `shell_ncard`: the number of atoms at bond distance exactly `n` from an atom `a0` (`Shell`) is `HaggSum.total`.
* `coordination_lower`, `coordination_upper`: the Corollary for the points: the count of an atom of layer `0` (lower) or
  `1` (upper) is the count of cubic diamond plus the two products of the numbers of + and − signs.
* `equal_counts_lower`, `equal_counts_upper`, `equal_counts_opposite`: Theorem 2 for the points.

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

set_option linter.unusedSimpArgs false

namespace StackingGeometry

open HaggSum

/-- The Hägg sign of the slanted layer of bonds above the odd layer `t`, as `HaggSum` reads it: `e (t / 2)`. -/
def sig (e : ℤ → Bool) : ℤ → Bool := fun t => e (t / 2)

/-- The height of layer `t` (unit: a third of the bond length): `4k` for the lower atoms of bilayer `k` (`t = 2k`), `4k + 3`
for the upper atoms (`t = 2k + 1`). -/
def height (t : ℤ) : ℤ := 4 * (t / 2) + 3 * (t % 2)

/-- `(t, (u, v))` is an atom of the stacking `e`: `u + v ≡ w(t)` modulo 3. -/
def IsAtom (e : ℤ → Bool) (a : ℤ × ℤ × ℤ) : Prop := (3 : ℤ) ∣ a.2.1 + a.2.2 - CellContact.w e a.1

/-- The squared distance of two points, an integer: `8 (Δu² - Δu Δv + Δv²) + Δheight²`. -/
def Q (a a' : ℤ × ℤ × ℤ) : ℤ :=
  8 * ((a'.2.1 - a.2.1) ^ 2 - (a'.2.1 - a.2.1) * (a'.2.2 - a.2.2) + (a'.2.2 - a.2.2) ^ 2) +
    (height a'.1 - height a.1) ^ 2

/-- The point of space of `(t, (u, v))`: `(√2 (2u - v), √6 v, height t)`. -/
noncomputable def pos (a : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sqrt 2 * (2 * (a.2.1 : ℝ) - a.2.2), Real.sqrt 6 * (a.2.2 : ℝ), (height a.1 : ℝ)]

/-- The squared distance of two points is `Q`. -/
theorem dist_sq (a a' : ℤ × ℤ × ℤ) : dist (pos a) (pos a') ^ 2 = (Q a a' : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, pos, Q]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  linear_combination
    ((2 * (a.2.1 : ℝ) - a.2.2) - (2 * (a'.2.1 : ℝ) - a'.2.2)) ^ 2 * h2 + ((a.2.2 : ℝ) - a'.2.2) ^ 2 * h6

/-- A step of the network of `HaggSum`: one layer up by an element of `U`, or one layer down by an element of `V`. -/
def Step (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  (a'.1 = a.1 + 1 ∧ a'.2 - a.2 ∈ U (sig e) a.1) ∨ (a.1 = a'.1 + 1 ∧ a'.2 - a.2 ∈ V (sig e) a'.1)

theorem w_succ (e : ℤ → Bool) (t : ℤ) :
    CellContact.w e (t + 1) = CellContact.w e t + if t % 2 = 0 then 0 else CellContact.sgn (e (t / 2)) := by
  unfold CellContact.w
  by_cases h : t % 2 = 0
  · have e1 : (t + 1) / 2 = t / 2 := by omega
    rw [e1, ite_eq_left h, add_zero]
  · have e1 : (t + 1) / 2 = t / 2 + 1 := by omega
    rw [e1, ite_eq_right h, CellContact.hagg_succ]

theorem sgn_cases (s : Bool) : (s = true ∧ CellContact.sgn s = 1) ∨ (s = false ∧ CellContact.sgn s = -1) := by
  cases s <;> simp [CellContact.sgn]

theorem norm_zero {x y : ℤ} (h : x ^ 2 - x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  subst hy
  have hx : x = 0 := by nlinarith [sq_nonneg x]
  exact ⟨hx, rfl⟩

theorem norm_one {x y : ℤ} (h : x ^ 2 - x * y + y ^ 2 = 1) :
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = 1) := by
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x - y)]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x - y)]
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (2 * y - x)]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (2 * y - x)]
  interval_cases x <;> interval_cases y <;> simp_all

theorem norm_nonneg (x y : ℤ) : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]

theorem mem_Tri {x : ℤ × ℤ} : x ∈ Tri ↔ x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
  simp [Tri]

theorem mem_negTri {x : ℤ × ℤ} : x ∈ negTri ↔ x = (-1, 0) ∨ x = (0, -1) ∨ x = (1, 1) := by
  simp [negTri]

/-- The steps up from layer `t`, spelled out. -/
theorem mem_U (e : ℤ → Bool) (t : ℤ) (x : ℤ × ℤ) :
    x ∈ U (sig e) t ↔ (t % 2 = 0 ∧ x = 0) ∨ (t % 2 = 1 ∧ e (t / 2) = true ∧ x ∈ Tri) ∨
      (t % 2 = 1 ∧ e (t / 2) = false ∧ x ∈ negTri) := by
  unfold U sig
  by_cases h : t % 2 = 0
  · have h' : ¬ t % 2 = 1 := by omega
    simp [h]
  · have h' : t % 2 = 1 := by omega
    cases hs : e (t / 2) <;> simp [h, h', hs]

/-- The steps down to layer `t`, spelled out. -/
theorem mem_V (e : ℤ → Bool) (t : ℤ) (x : ℤ × ℤ) :
    x ∈ V (sig e) t ↔ (t % 2 = 0 ∧ x = 0) ∨ (t % 2 = 1 ∧ e (t / 2) = true ∧ x ∈ negTri) ∨
      (t % 2 = 1 ∧ e (t / 2) = false ∧ x ∈ Tri) := by
  unfold V sig
  by_cases h : t % 2 = 0
  · have h' : ¬ t % 2 = 1 := by omega
    simp [h]
  · have h' : t % 2 = 1 := by omega
    cases hs : e (t / 2) <;> simp [h, h', hs]

/-- A step up from layer `t`, in the differences of the coordinates. -/
theorem up_iff (e : ℤ → Bool) (t x y : ℤ) :
    ((x, y) : ℤ × ℤ) ∈ U (sig e) t ↔ (t % 2 = 0 ∧ x = 0 ∧ y = 0) ∨
      (t % 2 = 1 ∧ e (t / 2) = true ∧ ((x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = -1))) ∨
      (t % 2 = 1 ∧ e (t / 2) = false ∧ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = 1))) := by
  rw [mem_U, mem_Tri, mem_negTri]
  simp only [Prod.mk.injEq, Prod.mk_eq_zero]

/-- A step down to layer `t`, in the differences of the coordinates. -/
theorem down_iff (e : ℤ → Bool) (t x y : ℤ) :
    ((x, y) : ℤ × ℤ) ∈ V (sig e) t ↔ (t % 2 = 0 ∧ x = 0 ∧ y = 0) ∨
      (t % 2 = 1 ∧ e (t / 2) = true ∧ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = 1))) ∨
      (t % 2 = 1 ∧ e (t / 2) = false ∧ ((x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = -1))) := by
  rw [mem_V, mem_Tri, mem_negTri]
  simp only [Prod.mk.injEq, Prod.mk_eq_zero]

/-- A step, in the coordinates. -/
theorem step_iff (e : ℤ → Bool) (t u v t' u' v' : ℤ) :
    Step e (t, u, v) (t', u', v') ↔
      (t' = t + 1 ∧ ((u' - u, v' - v) : ℤ × ℤ) ∈ U (sig e) t) ∨
      (t = t' + 1 ∧ ((u' - u, v' - v) : ℤ × ℤ) ∈ V (sig e) t') := by
  rfl

/-- **A step from an atom ends at an atom.** -/
theorem step_atom (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (h : Step e a a') : IsAtom e a' := by
  obtain ⟨t, u, v⟩ := a
  obtain ⟨t', u', v'⟩ := a'
  rw [step_iff, up_iff, down_iff] at h
  simp only [IsAtom] at ha ⊢
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hw := w_succ e t
    rcases sgn_cases (e (t / 2)) with ⟨hs, hg⟩ | ⟨hs, hg⟩ <;> rw [hg] at hw <;>
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp_all <;> omega
  · have hw := w_succ e t'
    rcases sgn_cases (e (t' / 2)) with ⟨hs, hg⟩ | ⟨hs, hg⟩ <;> rw [hg] at hw <;>
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp_all <;> omega

/-- A step has squared length `9`. -/
theorem step_Q (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (h : Step e a a') : Q a a' = 9 := by
  obtain ⟨t, u, v⟩ := a
  obtain ⟨t', u', v'⟩ := a'
  rw [step_iff, up_iff, down_iff] at h
  simp only [Q]
  generalize hx : u' - u = x at *
  generalize hy : v' - v = y at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with ⟨h0, rfl, rfl⟩ | ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩
    · have hh : height (t + 1) - height t = 3 := by unfold height; omega
      rw [hh]
      norm_num
    · have hh : height (t + 1) - height t = 1 := by unfold height; omega
      rw [hh]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · have hh : height (t + 1) - height t = 1 := by unfold height; omega
      rw [hh]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases h with ⟨h0, rfl, rfl⟩ | ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩
    · have hh : height t' - height (t' + 1) = -3 := by unfold height; omega
      rw [hh]
      norm_num
    · have hh : height t' - height (t' + 1) = -1 := by unfold height; omega
      rw [hh]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · have hh : height t' - height (t' + 1) = -1 := by unfold height; omega
      rw [hh]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Two atoms at squared distance `9` are joined by a step. -/
theorem Q_step (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') (h : Q a a' = 9) :
    Step e a a' := by
  obtain ⟨t, u, v⟩ := a
  obtain ⟨t', u', v'⟩ := a'
  rw [step_iff, up_iff, down_iff]
  simp only [IsAtom] at ha ha'
  simp only [Q] at h
  generalize hx : u' - u = x at *
  generalize hy : v' - v = y at *
  have hN := norm_nonneg x y
  generalize hH : height t' - height t = H at *
  generalize hNN : x ^ 2 - x * y + y ^ 2 = N at *
  have hH1 : H ≤ 3 := by nlinarith
  have hH2 : -3 ≤ H := by nlinarith
  have hN1 : N ≤ 1 := by nlinarith [sq_nonneg H]
  have hcase : (N = 0 ∧ (H = 3 ∨ H = -3)) ∨ (N = 1 ∧ (H = 1 ∨ H = -1)) := by
    interval_cases H <;> omega
  unfold height at hH
  rcases hcase with ⟨rfl, hH3⟩ | ⟨rfl, hH3⟩
  · obtain ⟨rfl, rfl⟩ := norm_zero hNN
    rcases hH3 with rfl | rfl
    · exact Or.inl ⟨by omega, Or.inl ⟨by omega, rfl, rfl⟩⟩
    · exact Or.inr ⟨by omega, Or.inl ⟨by omega, rfl, rfl⟩⟩
  · have hu := norm_one hNN
    rcases hH3 with rfl | rfl
    · have ht : t' = t + 1 := by omega
      subst ht
      have hodd : t % 2 = 1 := by omega
      have hw := w_succ e t
      rw [ite_eq_right (by omega)] at hw
      refine Or.inl ⟨rfl, Or.inr ?_⟩
      rcases sgn_cases (e (t / 2)) with ⟨hs, hg⟩ | ⟨hs, hg⟩ <;> rw [hg] at hw <;>
        rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
          | (exfalso; omega)
          | (simp [hs, hodd])
    · have ht : t = t' + 1 := by omega
      subst ht
      have hodd : t' % 2 = 1 := by omega
      have hw := w_succ e t'
      rw [ite_eq_right (by omega)] at hw
      refine Or.inr ⟨rfl, Or.inr ?_⟩
      rcases sgn_cases (e (t' / 2)) with ⟨hs, hg⟩ | ⟨hs, hg⟩ <;> rw [hg] at hw <;>
        rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
          | (exfalso; omega)
          | (simp [hs, hodd])

/-- **The bonds are the steps of the network**: two atoms are at squared distance `9` if and only if they are joined by a
step of the network of `HaggSum`. -/
theorem bond_iff (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') :
    Q a a' = 9 ↔ Step e a a' :=
  ⟨Q_step e ha ha', step_Q e⟩

/-- **The bond length is the least distance**: two different atoms are at squared distance at least `9`. -/
theorem nine_le_Q (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') (hne : a ≠ a') :
    9 ≤ Q a a' := by
  obtain ⟨t, u, v⟩ := a
  obtain ⟨t', u', v'⟩ := a'
  by_contra hlt
  simp only [IsAtom] at ha ha'
  simp only [Q] at hlt
  generalize hx : u' - u = x at *
  generalize hy : v' - v = y at *
  have hN := norm_nonneg x y
  generalize hH : height t' - height t = H at *
  generalize hNN : x ^ 2 - x * y + y ^ 2 = N at *
  have hH1 : H ≤ 2 := by nlinarith
  have hH2 : -2 ≤ H := by nlinarith
  have hN1 : N ≤ 1 := by nlinarith [sq_nonneg H]
  have hcase : (N = 0) ∨ (N = 1 ∧ H = 0) := by
    interval_cases H <;> omega
  unfold height at hH
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := norm_zero hNN
    have huu : u' = u := by omega
    have hvv : v' = v := by omega
    subst huu
    subst hvv
    have hw := w_succ e t
    have hw' := w_succ e t'
    rcases sgn_cases (e (t / 2)) with ⟨hs, hg⟩ | ⟨hs, hg⟩ <;> rw [hg] at hw <;>
      rcases sgn_cases (e (t' / 2)) with ⟨hs', hg'⟩ | ⟨hs', hg'⟩ <;> rw [hg'] at hw' <;>
      interval_cases H
    all_goals first
      | (have ht : t' = t := by omega
         subst ht
         exact hne rfl)
      | (have ht : t' = t + 1 := by omega
         subst ht
         split_ifs at hw <;> omega)
      | (have ht : t = t' + 1 := by omega
         subst ht
         split_ifs at hw' <;> omega)
  · have ht : t' = t := by omega
    subst ht
    have hu := norm_one hNN
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Two different atoms are at distance at least `3`, the bond length. -/
theorem three_le_dist (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') (hne : a ≠ a') :
    3 ≤ dist (pos a) (pos a') := by
  have h := nine_le_Q e ha ha' hne
  have h2 : (9 : ℝ) ≤ dist (pos a) (pos a') ^ 2 := by
    rw [dist_sq]
    exact_mod_cast h
  nlinarith [dist_nonneg (x := pos a) (y := pos a')]

/-- Two atoms are at distance exactly `3` if and only if they are joined by a step of the network. -/
theorem dist_eq_three_iff (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') :
    dist (pos a) (pos a') = 3 ↔ Step e a a' := by
  rw [← bond_iff e ha ha']
  constructor
  · intro h
    have h2 : dist (pos a) (pos a') ^ 2 = 9 := by rw [h]; norm_num
    rw [dist_sq] at h2
    exact_mod_cast h2
  · intro h
    have h2 : dist (pos a) (pos a') ^ 2 = 9 := by
      rw [dist_sq]
      exact_mod_cast h
    nlinarith [dist_nonneg (x := pos a) (y := pos a')]

/-! ## Walks along bonds and the count of an atom -/

/-- Walks along bonds: `GWalk e a0 n a` is a walk of `n` steps from the atom `a0` to the atom `a`, every step between two
atoms at distance `3` (squared distance `9`). -/
inductive GWalk (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Prop
  | zero : GWalk e a0 0 a0
  | step {n : ℕ} {a a' : ℤ × ℤ × ℤ} : GWalk e a0 n a → IsAtom e a' → Q a a' = 9 → GWalk e a0 (n + 1) a'

theorem gwalk_atom (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ} {a : ℤ × ℤ × ℤ}
    (h : GWalk e a0 n a) : IsAtom e a := by
  cases h with
  | zero => exact ha0
  | step _ ha _ => exact ha

theorem gwalk_reach (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ} {a : ℤ × ℤ × ℤ}
    (h : GWalk e a0 n a) : HaggSum.Reach (U (sig e)) (V (sig e)) a0.1 n a.1 (a.2 - a0.2) := by
  induction h with
  | zero =>
    rw [sub_self]
    exact HaggSum.Reach.start
  | @step n a a' hw ha' hq ih =>
    have hs := Q_step e (gwalk_atom e ha0 hw) ha' hq
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have r := HaggSum.Reach.up ih h2
      rw [← h1] at r
      have e2 : a.2 - a0.2 + (a'.2 - a.2) = a'.2 - a0.2 := by abel
      rwa [e2] at r
    · rw [h1] at ih
      have r := HaggSum.Reach.down ih h2
      have e2 : a.2 - a0.2 + (a'.2 - a.2) = a'.2 - a0.2 := by abel
      rwa [e2] at r

theorem reach_gwalk (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ} {t : ℤ} {x : ℤ × ℤ}
    (h : HaggSum.Reach (U (sig e)) (V (sig e)) a0.1 n t x) : GWalk e a0 n (t, a0.2 + x) := by
  induction h with
  | start =>
    rw [add_zero]
    exact GWalk.zero
  | @up n t x d hr hd ih =>
    have hs : Step e (t, a0.2 + x) (t + 1, a0.2 + (x + d)) := by
      refine Or.inl ⟨rfl, ?_⟩
      have e2 : a0.2 + (x + d) - (a0.2 + x) = d := by abel
      show a0.2 + (x + d) - (a0.2 + x) ∈ U (sig e) t
      rw [e2]
      exact hd
    exact GWalk.step ih (step_atom e (gwalk_atom e ha0 ih) hs) (step_Q e hs)
  | @down n t x d hr hd ih =>
    have hs : Step e (t + 1, a0.2 + x) (t, a0.2 + (x + d)) := by
      refine Or.inr ⟨rfl, ?_⟩
      have e2 : a0.2 + (x + d) - (a0.2 + x) = d := by abel
      show a0.2 + (x + d) - (a0.2 + x) ∈ V (sig e) t
      rw [e2]
      exact hd
    exact GWalk.step ih (step_atom e (gwalk_atom e ha0 ih) hs) (step_Q e hs)

/-- **The walks along bonds are the walks of `HaggSum`.** -/
theorem gwalk_iff (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (a : ℤ × ℤ × ℤ) :
    GWalk e a0 n a ↔ a.2 - a0.2 ∈ W (U (sig e)) (V (sig e)) a0.1 n a.1 := by
  rw [mem_W_iff]
  constructor
  · exact gwalk_reach e ha0
  · intro h
    have g := reach_gwalk e ha0 h
    have e2 : a0.2 + (a.2 - a0.2) = a.2 := by abel
    rwa [e2] at g

/-- The atoms at bond distance exactly `n` from the atom `a0`: reached by a walk of `n` steps along bonds and by no shorter
walk. -/
def Shell (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {a | GWalk e a0 n a ∧ ∀ j < n, ¬ GWalk e a0 j a}

theorem mem_Shell (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (a : ℤ × ℤ × ℤ) :
    a ∈ Shell e a0 n ↔ a.2 - a0.2 ∈ atDist (sig e) a0.1 n a.1 := by
  simp only [Shell, Set.mem_ofPred_eq, atDist, mem_filter, gwalk_iff e ha0]

/-- The layers at most `n` layers from layer `t0`. -/
def layers (t0 : ℤ) (n : ℕ) : Finset ℤ :=
  insert t0 ((range n).image (fun d : ℕ => t0 + ((d + 1 : ℕ) : ℤ)) ∪ (range n).image (fun d : ℕ => t0 - ((d + 1 : ℕ) : ℤ)))

theorem mem_layers (t0 : ℤ) (n : ℕ) (t : ℤ) : t ∈ layers t0 n ↔ (t - t0).natAbs ≤ n := by
  simp only [layers, mem_insert, mem_union, mem_image, mem_range]
  constructor
  · rintro (rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) <;> omega
  · intro h
    rcases lt_trichotomy t t0 with h1 | h1 | h1
    · exact Or.inr (Or.inr ⟨(t0 - t).toNat - 1, by omega, by omega⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨(t - t0).toNat - 1, by omega, by omega⟩)

theorem sum_layers (t0 : ℤ) (n : ℕ) (f : ℤ → ℕ) :
    ∑ t ∈ layers t0 n, f t =
      f t0 + ∑ d ∈ range n, f (t0 + ((d + 1 : ℕ) : ℤ)) + ∑ d ∈ range n, f (t0 - ((d + 1 : ℕ) : ℤ)) := by
  unfold layers
  rw [Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image, add_assoc]
  · intro x _ y _ h
    have : ((x + 1 : ℕ) : ℤ) = ((y + 1 : ℕ) : ℤ) := by linarith
    omega
  · intro x _ y _ h
    have : ((x + 1 : ℕ) : ℤ) = ((y + 1 : ℕ) : ℤ) := by linarith
    omega
  · refine Finset.disjoint_left.mpr (fun t h1 h2 => ?_)
    obtain ⟨d, _, rfl⟩ := mem_image.mp h1
    obtain ⟨d', _, h⟩ := mem_image.mp h2
    omega
  · simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and]
    constructor <;> intro d _ <;> omega

/-- The atoms at bond distance exactly `n`, as a finite set, layer by layer. -/
def shellFin (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((layers a0.1 n).sigma (fun t => atDist (sig e) a0.1 n t)).image
    (fun s : (Σ _ : ℤ, ℤ × ℤ) => (s.1, a0.2 + s.2))

theorem Shell_eq (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    Shell e a0 n = ↑(shellFin e a0 n) := by
  ext a
  rw [Finset.mem_coe, mem_Shell e ha0]
  constructor
  · intro h
    have hl : a.1 ∈ layers a0.1 n := by
      rw [mem_layers]
      by_contra hc
      rw [rule_none (sig e) a0.1 n a.1 (fun hh => hc hh.1)] at h
      simp at h
    refine mem_image.mpr ⟨⟨a.1, a.2 - a0.2⟩, mem_sigma.mpr ⟨hl, h⟩, ?_⟩
    have e2 : a0.2 + (a.2 - a0.2) = a.2 := by abel
    show (a.1, a0.2 + (a.2 - a0.2)) = a
    rw [e2]
  · intro h
    obtain ⟨⟨t, x⟩, hs, rfl⟩ := mem_image.mp h
    have e2 : a0.2 + x - a0.2 = x := by abel
    show a0.2 + x - a0.2 ∈ atDist (sig e) a0.1 n t
    rw [e2]
    exact (mem_sigma.mp hs).2

/-- **The count of an atom, for the points**: the number of atoms at bond distance exactly `n` from an atom `a0` of the
stacking is `HaggSum.total`, the count of `HaggSum` for the layer of `a0`. -/
theorem shell_ncard (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    (Shell e a0 n).ncard = total (sig e) a0.1 n := by
  rw [Shell_eq e ha0, Set.ncard_coe_finset, shellFin, Finset.card_image_of_injective, Finset.card_sigma, sum_layers]
  · rfl
  · rintro ⟨t, x⟩ ⟨t', x'⟩ h
    have h1 : t = t' := congrArg Prod.fst h
    have h2 : a0.2 + x = a0.2 + x' := congrArg Prod.snd h
    subst h1
    rw [add_left_cancel h2]

/-- Cubic diamond: every Hägg sign `+`. -/
def cubic : ℤ → Bool := fun _ => true

theorem sig_cubic : sig cubic = diamond := rfl

/-- **The Corollary for the points, a lower atom** (layer `0`): the count at distance `n` is the count of cubic diamond plus
the products of the numbers of + and − signs of the first `⌊n/2⌋` slanted crossings going up and the first `⌈n/2⌉` going down. -/
theorem coordination_lower (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 = 0)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = 0) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (sig e) (n / 2) + Fd (sig e) ((n + 1) / 2) := by
  rw [shell_ncard e ha0, shell_ncard cubic hb0, h0, g0, sig_cubic, corollary_lower]

/-- **The Corollary for the points, an upper atom** (layer `1`). -/
theorem coordination_upper (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 = 1)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = 1) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (sig e) ((n + 1) / 2) + Fd (sig e) (n / 2) := by
  rw [shell_ncard e ha0, shell_ncard cubic hb0, h0, g0, sig_cubic, corollary_upper]

/-- **Theorem 2 for the points, two lower atoms** (each in layer `0` of its stacking): the same number of atoms at every
bond distance if and only if the running sums of the Hägg signs have equal absolute values at every prefix length, going up
and going down. -/
theorem equal_counts_lower (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 = 0) (h0' : a0'.1 = 0) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (sig e) k).natAbs = (wU (sig e') k).natAbs) ∧ (∀ k, (wD (sig e) k).natAbs = (wD (sig e') k).natAbs) := by
  rw [← theorem2_lower]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard e ha0, shell_ncard e' ha0', h0, h0']

/-- **Theorem 2 for the points, two upper atoms** (each in layer `1` of its stacking). -/
theorem equal_counts_upper (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 = 1) (h0' : a0'.1 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (sig e) k).natAbs = (wU (sig e') k).natAbs) ∧ (∀ k, (wD (sig e) k).natAbs = (wD (sig e') k).natAbs) := by
  rw [← theorem2_upper]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard e ha0, shell_ncard e' ha0', h0, h0']

/-- **Theorem 2 for the points, a lower and an upper atom**: up and down exchanged. -/
theorem equal_counts_opposite (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 = 0) (h0' : a0'.1 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (sig e) k).natAbs = (wD (sig e') k).natAbs) ∧ (∀ k, (wD (sig e) k).natAbs = (wU (sig e') k).natAbs) := by
  rw [← theorem2_opposite]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard e ha0, shell_ncard e' ha0', h0, h0']

end StackingGeometry
