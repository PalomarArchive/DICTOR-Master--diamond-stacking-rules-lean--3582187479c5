module

public import Mathlib
public import HaggCount
public import CellContact
public import CellContactLaw
public import StackingGeometry

@[expose] public section

/-!
# The cells of the atoms: what "touching" is, and what the neighbour rule says

`CellContact` and `CellContactLaw` count walks in a network given by its steps (`CellContact.Bond`, and the six neighbours in
the layer). This module states, for the points of `StackingGeometry`, what it is for the cells of two atoms to touch, states
the neighbour rule (Theorem 3 of the rule paper) as one proposition, and proves that under it the walks from cell to touching
cell are the walks of `CellContact`, so that every count of `CellContactLaw` is a count of atoms of space.

* `CellsTouch e a a'`: the two atoms are different and some point of space is equally far from both and strictly farther from
  every other atom of the stacking. For a set of points with a least distance this is the same as: the two Voronoi cells
  share a face (a two-dimensional piece of the plane between the two atoms). That equivalence is not proved here; `CellsTouch`
  is the definition used.
* `bond_touch`: **proved for every stacking**: the cells of two bonded atoms touch (the middle of the bond is the point).
* `ContactStep e a a'`: a step of the network of `CellContact`, between atoms in coordinates: to one of the six neighbours
  in the layer, or along a `CellContact.Bond` of kind `(p, q)` by an element of `S Tri negTri p q`.
* `contact_atom`: a step from an atom ends at an atom.
* `NeighbourRule e`: the proposition "from every atom, the cells touch exactly along the steps of the network".
  **Proved in Lean for every stacking** in `NeighbourRule.Rule` (`StackingGeometry.neighbour_rule`), from a covering bound and
  sixteen local certificates; an exact computation of 384 cells (not included in this entry) was its first check.
* `cwalk_iff`, `touch_ball`, `touch_ball_ncard`, `touch_count`: under `NeighbourRule e`, the atoms within `n` steps from cell
  to touching cell of an atom `a0` are the atoms of `CellContact.Ball`, moved to `a0`; their number is the sum of hexagon
  counts of `CellContactLaw.ball_count`.

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

namespace StackingGeometry

open HaggCount CellContact

/-- The cells of the atoms `a`, `a'` touch: the atoms are different atoms of the stacking and some point is equally far from
both and strictly farther from every other atom. -/
def CellsTouch (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  IsAtom e a ∧ IsAtom e a' ∧ a ≠ a' ∧
    ∃ p : EuclideanSpace ℝ (Fin 3), dist p (pos a) = dist p (pos a') ∧
      ∀ b, IsAtom e b → b ≠ a → b ≠ a' → dist p (pos a) < dist p (pos b)

/-- **The cells of two bonded atoms touch**, in every stacking: the middle of the bond is at distance `3/2` from its two
ends and farther from every other atom, since every other atom is at distance at least `3` from both ends. -/
theorem bond_touch (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') (h : Step e a a') :
    CellsTouch e a a' := by
  have hd : dist (pos a) (pos a') = 3 := (dist_eq_three_iff e ha ha').mpr h
  have hne : a ≠ a' := by
    rintro rfl
    rw [dist_self] at hd
    norm_num at hd
  refine ⟨ha, ha', hne, midpoint ℝ (pos a) (pos a'), ?_, ?_⟩
  · rw [dist_midpoint_left, dist_midpoint_right]
  · intro b hb hba hba'
    have h1 := three_le_dist e hb ha hba
    have h2 := three_le_dist e hb ha' hba'
    have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (pos b) (pos a) (pos a')
    have hm : dist (midpoint ℝ (pos a) (pos a')) (pos a) = 3 / 2 := by
      rw [dist_midpoint_left, hd]
      norm_num
    rw [hm, dist_comm (midpoint ℝ (pos a) (pos a')) (pos b)]
    rw [hd] at hap
    have hpos : 0 ≤ dist (pos b) (midpoint ℝ (pos a) (pos a')) := dist_nonneg
    nlinarith

/-- A step of the network of `CellContact` between two points in coordinates: to one of the six neighbours in the layer, or
along a bond of the network of kind `(p, q)` by an element of `S Tri negTri p q`. -/
def ContactStep (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  (a'.1 = a.1 ∧ a'.2 - a.2 ∈ Hx ∧ a'.2 - a.2 ≠ 0) ∨
    ∃ p q, Bond e a.1 a'.1 p q ∧ a'.2 - a.2 ∈ S Tri negTri p q

/-- **The neighbour rule** (Theorem 3 of the rule paper), as a proposition: from every atom of the stacking, the cells touch
exactly along the steps of the network. Proved for every `e` in `NeighbourRule.Rule` (`StackingGeometry.neighbour_rule`). -/
def NeighbourRule (e : ℤ → Bool) : Prop :=
  ∀ a a', IsAtom e a → (CellsTouch e a a' ↔ ContactStep e a a')

theorem mink_Tri_sum (p : ℕ) {x : ℤ × ℤ} (h : x ∈ mink Tri p) : (3 : ℤ) ∣ x.1 + x.2 - p := by
  induction p generalizing x with
  | zero =>
    rw [mink_zero, Finset.mem_zero] at h
    subst h
    simp
  | succ p ih =>
    rw [mink_succ] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp h
    have := ih hy
    rw [mem_Tri] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega

theorem mink_negTri_sum (q : ℕ) {x : ℤ × ℤ} (h : x ∈ mink negTri q) : (3 : ℤ) ∣ x.1 + x.2 + q := by
  induction q generalizing x with
  | zero =>
    rw [mink_zero, Finset.mem_zero] at h
    subst h
    simp
  | succ q ih =>
    rw [mink_succ] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp h
    have := ih hy
    rw [mem_negTri] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega

/-- The sideways class of an element of `S Tri negTri p q`: `u + v ≡ p - q` modulo 3. -/
theorem S_sum (p q : ℕ) {x : ℤ × ℤ} (h : x ∈ S Tri negTri p q) : (3 : ℤ) ∣ x.1 + x.2 - (p - q) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp h
  have h1 := mink_Tri_sum p hy
  have h2 := mink_negTri_sum q hz
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- **A step of the network from an atom ends at an atom.** -/
theorem contact_atom (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (h : ContactStep e a a') : IsAtom e a' := by
  obtain ⟨t, u, v⟩ := a
  obtain ⟨t', u', v'⟩ := a'
  simp only [IsAtom] at ha ⊢
  rcases h with ⟨h1, h2, -⟩ | ⟨p, q, hb, h2⟩
  · have h1' : t' = t := h1
    subst h1'
    rw [← S_one_one] at h2
    have h3 := S_sum 1 1 h2
    simp only [Prod.fst_sub, Prod.snd_sub] at h3
    push_cast at h3
    omega
  · have hw := edge_potential e t t' p q (Or.inr hb)
    have h3 := S_sum p q h2
    simp only [Prod.fst_sub, Prod.snd_sub] at h3
    omega

/-- Walks from cell to touching cell: `CWalk e a0 n a` is a walk of `n` steps from the atom `a0` to the atom `a`, the cells of
consecutive atoms touching. -/
inductive CWalk (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Prop
  | zero : CWalk e a0 0 a0
  | step {n : ℕ} {a a' : ℤ × ℤ × ℤ} : CWalk e a0 n a → CellsTouch e a a' → CWalk e a0 (n + 1) a'

theorem cwalk_atom (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ} {a : ℤ × ℤ × ℤ}
    (h : CWalk e a0 n a) : IsAtom e a := by
  cases h with
  | zero => exact ha0
  | step _ ht => exact ht.2.1

theorem cwalk_walk (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ}
    {a : ℤ × ℤ × ℤ} (h : CWalk e a0 n a) : Walk e a0.1 n a.1 (a.2 - a0.2) := by
  induction h with
  | zero =>
    rw [sub_self]
    exact Walk.zero
  | @step n a a' hw ht ih =>
    have hs := (hR a a' (cwalk_atom e ha0 hw)).mp ht
    have e2 : a.2 - a0.2 + (a'.2 - a.2) = a'.2 - a0.2 := by abel
    rcases hs with ⟨h1, h2, h3⟩ | ⟨p, q, hb, h2⟩
    · have r := Walk.layer ih h2 h3
      rw [e2, ← h1] at r
      exact r
    · have r := Walk.bond ih hb h2
      rw [e2] at r
      exact r

theorem walk_cwalk (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) {n : ℕ} {t : ℤ}
    {x : ℤ × ℤ} (h : Walk e a0.1 n t x) : CWalk e a0 n (t, a0.2 + x) := by
  induction h with
  | zero =>
    rw [add_zero]
    exact CWalk.zero
  | @layer n t x y hw hy hy0 ih =>
    have e2 : a0.2 + (x + y) - (a0.2 + x) = y := by abel
    have hs : ContactStep e (t, a0.2 + x) (t, a0.2 + (x + y)) := by
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · show a0.2 + (x + y) - (a0.2 + x) ∈ Hx
        rw [e2]
        exact hy
      · show a0.2 + (x + y) - (a0.2 + x) ≠ 0
        rw [e2]
        exact hy0
    exact CWalk.step ih ((hR _ _ (cwalk_atom e ha0 ih)).mpr hs)
  | @bond n t t' p q x y hw hb hy ih =>
    have e2 : a0.2 + (x + y) - (a0.2 + x) = y := by abel
    have hs : ContactStep e (t, a0.2 + x) (t', a0.2 + (x + y)) := by
      refine Or.inr ⟨p, q, hb, ?_⟩
      show a0.2 + (x + y) - (a0.2 + x) ∈ S Tri negTri p q
      rw [e2]
      exact hy
    exact CWalk.step ih ((hR _ _ (cwalk_atom e ha0 ih)).mpr hs)

/-- **Under the neighbour rule, the walks from cell to touching cell are the walks of `CellContact`.** -/
theorem cwalk_iff (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ)
    (a : ℤ × ℤ × ℤ) : CWalk e a0 n a ↔ Walk e a0.1 n a.1 (a.2 - a0.2) := by
  constructor
  · exact cwalk_walk e hR ha0
  · intro h
    have g := walk_cwalk e hR ha0 h
    have e2 : a0.2 + (a.2 - a0.2) = a.2 := by abel
    rwa [e2] at g

/-- The atoms within `n` steps from cell to touching cell of the atom `a0`. -/
def TouchBall (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) := {a | ∃ m, m ≤ n ∧ CWalk e a0 m a}

/-- Under the neighbour rule, the atoms within `n` steps of `a0` are the atoms of `CellContact.Ball`, moved to `a0`. -/
theorem touch_ball (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    TouchBall e a0 n = (fun b : ℤ × ℤ × ℤ => (b.1, a0.2 + b.2)) '' Ball e a0.1 n := by
  ext a
  constructor
  · rintro ⟨m, hm, hw⟩
    refine ⟨(a.1, a.2 - a0.2), ⟨m, hm, (cwalk_iff e hR ha0 m a).mp hw⟩, ?_⟩
    have e2 : a0.2 + (a.2 - a0.2) = a.2 := by abel
    show (a.1, a0.2 + (a.2 - a0.2)) = a
    rw [e2]
  · rintro ⟨b, ⟨m, hm, hw⟩, rfl⟩
    refine ⟨m, hm, (cwalk_iff e hR ha0 m _).mpr ?_⟩
    have e2 : a0.2 + b.2 - a0.2 = b.2 := by abel
    show Walk e a0.1 m b.1 (a0.2 + b.2 - a0.2)
    rw [e2]
    exact hw

theorem touch_ball_ncard (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    (TouchBall e a0 n).ncard = (Ball e a0.1 n).ncard := by
  rw [touch_ball e hR ha0]
  refine Set.ncard_image_of_injective _ ?_
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  have h1 : t = t' := congrArg Prod.fst h
  have h2 : a0.2 + x = a0.2 + x' := congrArg Prod.snd h
  subst h1
  rw [add_left_cancel h2]

/-- **Under the neighbour rule, the number of atoms within `n` steps from cell to touching cell** of an atom `a0` is the sum,
over the layers reached, of the hexagon counts `T_{p+q+1} + pq` (`p + q = 2n - cost`, `p - q` the running Hägg sum). -/
theorem touch_count (e : ℤ → Bool) (hR : NeighbourRule e) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    (TouchBall e a0 n).ncard = ∑ t ∈ Lay e a0.1 n,
      ((hexP e a0.1 n t + hexQ e a0.1 n t + 1) * (hexP e a0.1 n t + hexQ e a0.1 n t + 2) / 2 +
        hexP e a0.1 n t * hexQ e a0.1 n t) := by
  rw [touch_ball_ncard e hR ha0, ball_count]

end StackingGeometry
