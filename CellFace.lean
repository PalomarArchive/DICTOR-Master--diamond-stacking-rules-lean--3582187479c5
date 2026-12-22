module

public import Mathlib
public import StackingGeometry
public import CellTouch
public import NeighbourRule.Rule

@[expose] public section

/-!
# The cells of the atoms as Voronoi cells: touching is sharing a two-dimensional face

`CellTouch` says that the cells of two atoms touch (`CellsTouch`) when some point is equally far from both atoms and strictly
farther from every other atom. This module defines the Voronoi cell of an atom and what it is for two cells to share a
two-dimensional face, and proves that the two notions agree for the atoms of every stacking.

* `VCell e a`: the Voronoi cell of the atom `a`, the points of space at least as close to `a` as to every atom of the
  stacking.
* `ShareFace e a a'`: the atoms are different atoms of the stacking and the common part of their two cells has nonempty
  interior relative to the bisector plane of the two atoms (`AffineSubspace.perpBisector`): it contains a disc of that plane.
* `cells_inter_subset`: the common part of two cells lies in the bisector plane.
* `cellsTouch_iff_shareFace`: **`CellsTouch` is equivalent to `ShareFace`**, for every stacking. One way, the points where
  exactly these two atoms are nearest form a relatively open part of the bisector plane (only finitely many atoms lie near a
  point, `near_finite`). The other way, the centre of a disc of the face is such a point: if a third atom `b` were as near to
  it, the distance to `b` minus the distance to `a` (squared) would be an affine function, nonnegative on the disc and zero
  at its centre, hence zero on the disc, which puts `b` on the line of the two atoms at `a` or at `a'`.
* `neighbour_rule_face`: **Theorem 3 in the face form**: from every atom, the cells share a two-dimensional face exactly along
  the steps of the cell-contact network.
* `face_of_bond`: the cells of two bonded atoms share a face.
* `control_face_self`: the clause `a ≠ a'` of `ShareFace` cannot be dropped: the cell of an atom has nonempty interior, so
  without it every cell would share a face with itself.
* `control_face_line`: the cell of an atom shares no face with the cell of the atom two places along a line in its layer
  (the atom between them is nearer to every point equally far from the two).

With Claude (Anthropic).
-/

open Finset

namespace StackingGeometry

open HaggSum CellContact

/-- The Voronoi cell of the atom `a`: the points of space at least as close to `a` as to every atom of the stacking. -/
def VCell (e : ℤ → Bool) (a : ℤ × ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ b, IsAtom e b → dist x (pos a) ≤ dist x (pos b)}

/-- The Voronoi cells of the atoms `a`, `a'` share a two-dimensional face: the atoms are different atoms of the stacking and
the common part of the two cells has nonempty interior relative to the bisector plane of the two atoms. -/
def ShareFace (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  IsAtom e a ∧ IsAtom e a' ∧ a ≠ a' ∧
    (interior (((↑) : AffineSubspace.perpBisector (pos a) (pos a') → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (VCell e a ∩ VCell e a'))).Nonempty

/-- Nonempty interior relative to a plane: a disc of the plane. -/
theorem interior_plane_iff {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))} :
    (interior (((↑) : P → EuclideanSpace ℝ (Fin 3)) ⁻¹' S)).Nonempty ↔
      ∃ x ∈ P, ∃ r > 0, ∀ y ∈ P, dist y x < r → y ∈ S := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    exact ⟨z, z.2, r, hr, fun y hy hyr => hb (show (⟨y, hy⟩ : P) ∈ Metric.ball z r from hyr)⟩
  · rintro ⟨x, hx, r, hr, h⟩
    exact ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy => h y y.2 hy⟩)⟩

/-- **The common part of two cells lies in the bisector plane** of the two atoms. -/
theorem cells_inter_subset (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') :
    VCell e a ∩ VCell e a' ⊆ AffineSubspace.perpBisector (pos a) (pos a') := fun _x hx =>
  AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm (hx.1 a' ha') (hx.2 a ha))

/-- Different atoms are different points. -/
theorem pos_ne (e : ℤ → Bool) {a b : ℤ × ℤ × ℤ} (ha : IsAtom e a) (hb : IsAtom e b) (h : a ≠ b) : pos a ≠ pos b := by
  intro hp
  have := three_le_dist e ha hb h
  rw [hp, dist_self] at this
  norm_num at this

/-- Only finitely many points `pos b` lie within distance `R` of a point of space. -/
theorem near_finite (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) : {b : ℤ × ℤ × ℤ | dist c (pos b) ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((dist c (pos (0, 0, 0)) + R) ^ 2)
  refine ((Set.finite_Icc (-(N : ℤ)) N).prod ((Set.finite_Icc (-(N : ℤ)) N).prod
    (Set.finite_Icc (-(N : ℤ)) N))).subset ?_
  rintro ⟨t, u, v⟩ hb
  simp only [Set.mem_ofPred_eq] at hb
  have h1 : dist (pos (0, 0, 0)) (pos (t, u, v)) ≤ dist c (pos (0, 0, 0)) + R := by
    have := dist_triangle (pos (0, 0, 0)) c (pos (t, u, v))
    rw [dist_comm (pos (0, 0, 0)) c] at this
    linarith
  have h2 := dist_sq (0, 0, 0) (t, u, v)
  have h3 : (Q (0, 0, 0) (t, u, v) : ℝ) ≤ N := by
    rw [← h2]
    have h0 := dist_nonneg (x := pos (0, 0, 0)) (y := pos (t, u, v))
    nlinarith
  have h4 : Q (0, 0, 0) (t, u, v) ≤ N := by exact_mod_cast h3
  have h0 : height 0 = 0 := by simp [height]
  have hq : Q (0, 0, 0) (t, u, v) = 8 * (u ^ 2 - u * v + v ^ 2) + height t ^ 2 := by
    simp only [Q, h0]
    ring
  rw [hq] at h4
  have hu4 : 4 * u ^ 2 ≤ N := by nlinarith [sq_nonneg (u - v), sq_nonneg v, sq_nonneg (height t)]
  have hv4 : 4 * v ^ 2 ≤ N := by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg (height t)]
  have hh : height t ^ 2 ≤ N := by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  have hH : -(N : ℤ) ≤ height t ∧ height t ≤ N :=
    ⟨by nlinarith [Int.le_self_sq (-height t)], by nlinarith [Int.le_self_sq (height t)]⟩
  simp only [height] at hH
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ⟨by nlinarith [Int.le_self_sq (-u)], by nlinarith [Int.le_self_sq u]⟩,
    ⟨by nlinarith [Int.le_self_sq (-v)], by nlinarith [Int.le_self_sq v]⟩⟩

theorem exists_pos_le_finset {α : Type*} (F : Finset α) (g : α → ℝ) (h : ∀ b ∈ F, 0 < g b) :
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ F, r ≤ g b := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact ⟨1, one_pos, by simp [hF]⟩
  · obtain ⟨m, hm, hmin⟩ := F.exists_min_image g hF
    exact ⟨g m, h m hm, hmin⟩

/-- **From touching to a face**: a point equally far from `a` and `a'` and strictly farther from every other atom is the
centre of a disc of the bisector plane inside both cells. -/
theorem face_of_touch (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (h : CellsTouch e a a') : ShareFace e a a' := by
  classical
  obtain ⟨ha, ha', hne, p, hpe, hp⟩ := h
  refine ⟨ha, ha', hne, interior_plane_iff.mpr ?_⟩
  have hfin := near_finite p (dist p (pos a) + 2)
  obtain ⟨g, hg, hgF⟩ := exists_pos_le_finset
    (hfin.toFinset.filter (fun b => IsAtom e b ∧ b ≠ a ∧ b ≠ a')) (fun b => dist p (pos b) - dist p (pos a))
    (by
      intro b hb
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
      have := hp b hb.2.1 hb.2.2.1 hb.2.2.2
      linarith)
  refine ⟨p, AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hpe, min 1 (g / 2), by positivity, ?_⟩
  intro y hy hyr
  have hy1 : dist y p < 1 := lt_of_lt_of_le hyr (min_le_left _ _)
  have hy2 : dist y p < g / 2 := lt_of_lt_of_le hyr (min_le_right _ _)
  have key : ∀ b, IsAtom e b → b ≠ a → b ≠ a' → dist y (pos a) < dist y (pos b) := by
    intro b hb hba hba'
    have t1 := dist_triangle y p (pos a)
    have t2 := dist_triangle p y (pos b)
    rw [dist_comm p y] at t2
    by_cases hbn : dist p (pos b) ≤ dist p (pos a) + 2
    · have hmem : b ∈ hfin.toFinset.filter (fun b => IsAtom e b ∧ b ≠ a ∧ b ≠ a') := by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hbn, hb, hba, hba'⟩
      have := hgF b hmem
      linarith
    · have := not_le.mp hbn
      linarith
  have hya : dist y (pos a) = dist y (pos a') := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hy
  have cell : ∀ b, IsAtom e b → dist y (pos a) ≤ dist y (pos b) := by
    intro b hb
    by_cases hba : b = a
    · rw [hba]
    by_cases hba' : b = a'
    · rw [hba', hya]
    exact (key b hb hba hba').le
  refine ⟨cell, fun b hb => ?_⟩
  rw [← hya]
  exact cell b hb

theorem sq_dist_shift {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x v P : F) (s : ℝ) :
    dist (x + s • v) P ^ 2 = dist x P ^ 2 + 2 * s * inner ℝ (x - P) v + s ^ 2 * ‖v‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, show x + s • v - P = (x - P) + s • v by abel, norm_add_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- No third point is as near to the centre of a disc of the bisector plane of `A`, `A'` on which `A` is never farther than
`B`: the squared distance to `B` minus the squared distance to `A` is affine, nonnegative on the disc and zero at its centre,
so `B` lies on the line `A A'` and is `A` or `A'`. -/
theorem no_tie {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A A' B x : F} {r : ℝ} (hr : 0 < r)
    (hAA' : A ≠ A') (hBA : B ≠ A) (hBA' : B ≠ A') (hxe : dist x A = dist x A') (hxb : dist x A = dist x B)
    (hball : ∀ y, dist y A = dist y A' → dist y x < r → dist y A ≤ dist y B) : False := by
  obtain ⟨d, hd⟩ : ∃ d : F, d = A' - A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : F, c = B - A := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : F, w = x - A := ⟨_, rfl⟩
  have eA' : x - A' = w - d := by rw [hw, hd]; abel
  have eB : x - B = w - c := by rw [hw, hc]; abel
  have eBA' : B - A' = c - d := by rw [hc, hd]; abel
  have h1 : ‖w‖ ^ 2 = ‖w - d‖ ^ 2 := by rw [← eA', hw, ← dist_eq_norm, ← dist_eq_norm, hxe]
  have h2 : ‖w‖ ^ 2 = ‖w - c‖ ^ 2 := by rw [← eB, hw, ← dist_eq_norm, ← dist_eq_norm, hxb]
  rw [norm_sub_sq_real] at h1 h2
  obtain ⟨v, hv⟩ : ∃ v : F, v = inner ℝ d d • c - inner ℝ c d • d := ⟨_, rfl⟩
  have hdv : inner ℝ d v = 0 := by
    rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm c d]
    ring
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, 0 < s ∧ s * ‖v‖ < r := ⟨r / (‖v‖ + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [_root_.norm_nonneg v]⟩
  have shift : ∀ t : ℝ, |t| = s → inner ℝ c v * t ≤ 0 := by
    intro t ht
    have iA' : inner ℝ (x - A) v = inner ℝ (x - A') v := by
      rw [eA', ← hw, inner_sub_left, hdv, sub_zero]
    have iB : inner ℝ (x - B) v = inner ℝ (x - A) v - inner ℝ c v := by
      rw [eB, ← hw, inner_sub_left]
    have hy1 : dist (x + t • v) A = dist (x + t • v) A' := by
      have : dist (x + t • v) A ^ 2 = dist (x + t • v) A' ^ 2 := by
        rw [sq_dist_shift, sq_dist_shift, hxe, iA']
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp this
    have hy2 : dist (x + t • v) x < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ht]
      exact hsv
    have hle := pow_le_pow_left₀ dist_nonneg (hball _ hy1 hy2) 2
    rw [sq_dist_shift, sq_dist_shift, hxb, iB] at hle
    nlinarith
  have hcv : inner ℝ c v = 0 := by
    have p1 := shift s (abs_of_pos hs)
    have p2 := shift (-s) (by rw [abs_neg, abs_of_pos hs])
    have : inner ℝ c v * s = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hs.ne'
  have hvv : inner ℝ v v = 0 := by
    have : inner ℝ v v = inner ℝ (inner ℝ d d • c - inner ℝ c d • d) v := by rw [← hv]
    rw [this, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hcv, hdv]
    ring
  have hvec : inner ℝ d d • c = inner ℝ c d • d := sub_eq_zero.mp (hv ▸ inner_self_eq_zero.mp hvv)
  have e1 : inner ℝ d d * inner ℝ c w = inner ℝ c d * inner ℝ d w := by
    have := congrArg (fun z => inner ℝ z w) hvec
    simpa only [real_inner_smul_left] using this
  have e2 : inner ℝ d d * inner ℝ c c = inner ℝ c d * inner ℝ d c := by
    have := congrArg (fun z => inner ℝ z c) hvec
    simpa only [real_inner_smul_left] using this
  rw [real_inner_comm c d] at e2
  rw [real_inner_comm w c] at e1
  rw [real_inner_comm w d] at e1
  have hDn := real_inner_self_eq_norm_sq d
  have hCn := real_inner_self_eq_norm_sq c
  have hD2 : inner ℝ d d = 2 * inner ℝ w d := by linarith
  have hC2 : inner ℝ c c = 2 * inner ℝ w c := by linarith
  have hD0 : inner ℝ d d ≠ 0 := by
    rw [hd]
    exact inner_self_ne_zero.mpr (sub_ne_zero.mpr hAA'.symm)
  have hC0 : inner ℝ c c ≠ 0 := by
    rw [hc]
    exact inner_self_ne_zero.mpr (sub_ne_zero.mpr hBA)
  have hCD0 : inner ℝ (c - d) (c - d) ≠ 0 := by
    rw [← eBA']
    exact inner_self_ne_zero.mpr (sub_ne_zero.mpr hBA')
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c d] at hCD0
  have hCk : inner ℝ c c = inner ℝ c d := by
    refine mul_left_cancel₀ hD0 ?_
    linear_combination inner ℝ d d * hC2 + 2 * e1 - inner ℝ c d * hD2
  have hk : inner ℝ c d * (inner ℝ d d - inner ℝ c d) = 0 := by
    linear_combination e2 - inner ℝ d d * hCk
  rcases mul_eq_zero.mp hk with h0 | h0
  · exact hC0 (by rw [hCk, h0])
  · exact hCD0 (by linear_combination hCk + h0)

/-- **From a face to touching**: the centre of a disc of the bisector plane inside both cells is equally far from the two
atoms and strictly farther from every other. -/
theorem touch_of_face (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (h : ShareFace e a a') : CellsTouch e a a' := by
  obtain ⟨ha, ha', hne, hint⟩ := h
  obtain ⟨x, hx, r, hr, hball⟩ := interior_plane_iff.mp hint
  have hxe := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hx
  refine ⟨ha, ha', hne, x, hxe, fun b hb hba hba' => ?_⟩
  have hle : dist x (pos a) ≤ dist x (pos b) := (hball x hx (by rw [dist_self]; exact hr)).1 b hb
  refine lt_of_le_of_ne hle (fun heq => no_tie hr (pos_ne e ha ha' hne) (pos_ne e hb ha hba) (pos_ne e hb ha' hba')
    hxe heq ?_)
  intro y hy hyr
  exact (hball y (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hy) hyr).1 b hb

/-- **Touching cells are cells sharing a two-dimensional face**, for the atoms of every stacking. -/
theorem cellsTouch_iff_shareFace (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : CellsTouch e a a' ↔ ShareFace e a a' :=
  ⟨face_of_touch e, touch_of_face e⟩

/-- **The neighbour rule in the face form** (Theorem 3 of the rule paper as worded), for every stacking: from every atom, the
Voronoi cells share a two-dimensional face exactly along the steps of the cell-contact network. -/
theorem neighbour_rule_face (e : ℤ → Bool) :
    ∀ a a', IsAtom e a → (ShareFace e a a' ↔ ContactStep e a a') := fun a a' ha =>
  (cellsTouch_iff_shareFace e a a').symm.trans (neighbour_rule e a a' ha)

/-- The cells of two bonded atoms (at the least distance, `3`) share a two-dimensional face, in every stacking. -/
theorem face_of_bond (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a')
    (h : dist (pos a) (pos a') = 3) : ShareFace e a a' :=
  face_of_touch e (bond_touch e ha ha' ((dist_eq_three_iff e ha ha').mp h))

/-- Control: the clause `a ≠ a'` of `ShareFace` cannot be dropped. The bisector plane of `a` with itself is all of space and
the cell of an atom has nonempty interior, so without the clause every cell would share a face with itself. -/
theorem control_face_self (e : ℤ → Bool) {a : ℤ × ℤ × ℤ} (ha : IsAtom e a) :
    (interior (((↑) : AffineSubspace.perpBisector (pos a) (pos a) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (VCell e a ∩ VCell e a))).Nonempty := by
  have cell : ∀ y, dist y (pos a) < 1 → y ∈ VCell e a := by
    intro y hy b hb
    by_cases hba : b = a
    · rw [hba]
    have h3 := three_le_dist e hb ha hba
    have t := dist_triangle (pos b) y (pos a)
    rw [dist_comm (pos b) y] at t
    linarith
  exact interior_plane_iff.mpr ⟨pos a, AffineSubspace.mem_perpBisector_iff_dist_eq.mpr rfl, 1, one_pos,
    fun y _ hy => ⟨cell y hy, cell y hy⟩⟩

theorem pos_mid (t u v : ℤ) :
    pos (t, u + 1, v + 2) = midpoint ℝ (pos (t, u, v)) (pos (t, u + 2, v + 4)) := by
  ext i
  fin_cases i <;> simp [pos, midpoint_eq_smul_add] <;> ring

/-- Control: the cell of an atom shares no face with the cell of the atom two places along a line in its layer; the atom
between them is nearer to every point equally far from the two. So `ShareFace` does not hold for every pair of atoms. -/
theorem control_face_line (e : ℤ → Bool) {a : ℤ × ℤ × ℤ} (ha : IsAtom e a) : ¬ ShareFace e a (a.1, a.2 + (2, 4)) := by
  intro h
  obtain ⟨-, -, -, p, hpe, hp⟩ := touch_of_face e h
  obtain ⟨t, u, v⟩ := a
  have hb : IsAtom e (t, u + 1, v + 2) := by
    simp only [IsAtom] at ha ⊢
    omega
  have hba : (t, u + 1, v + 2) ≠ (t, u, v) := by simp
  have hbc : (t, u + 1, v + 2) ≠ (t, (u, v) + (2, 4)) := by simp
  have hlt := hp _ hb hba hbc
  have hc2 : IsAtom e (t, u + 2, v + 4) := by
    simp only [IsAtom] at ha ⊢
    omega
  have hne2 : (t, u, v) ≠ (t, u + 2, v + 4) := by simp
  simp only [Prod.mk_add_mk] at hpe
  rw [pos_mid] at hlt
  have hpar := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq p (pos (t, u, v))
    (pos (t, u + 2, v + 4))
  have hAC := dist_pos.mpr (pos_ne e ha hc2 hne2)
  rw [hpe] at hlt hpar
  have hδ := dist_nonneg (x := p) (y := pos (t, u + 2, v + 4))
  generalize dist p (pos (t, u + 2, v + 4)) = δ at hlt hpar hδ
  generalize dist p (midpoint ℝ (pos (t, u, v)) (pos (t, u + 2, v + 4))) = M at hlt hpar
  generalize dist (pos (t, u, v)) (pos (t, u + 2, v + 4)) = L at hAC hpar
  nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < M + δ), mul_pos hAC hAC]

end StackingGeometry
