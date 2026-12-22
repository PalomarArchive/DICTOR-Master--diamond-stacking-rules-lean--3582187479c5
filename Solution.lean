module

public import Mathlib
public import HaggSum
public import CellContact
public import CellContactLaw
public import StackingGeometry
public import CellTouch
public import NeighbourRule.Rule
public import HaggAllAtoms
public import CellContactClosed
public import CellFace

@[expose] public section

/-!
# The Hägg sum rule, the neighbour rule and the cell-contact rule for the c/h stackings (proofs)

The definitions and every theorem of `Challenge.lean` except `ShellLayer`, `seen` and the theorems proved below are those of the library modules imported above
(same names, same texts); `touch_ball_all` is `touch_ball` with the neighbour rule, proved for every stacking; the three `layer_*` theorems carry
`HaggSum.rule_none`, `rule_first`, `rule_later` to the atoms of space, layer by layer; the `*_any` theorems carry the
Corollary and Theorem 2 to atoms of every layer, by renumbering the bilayers (`total_shift`).

With Claude (Anthropic).
-/

namespace StackingGeometry

open HaggSum CellContact

theorem U_shift (σ : ℤ → Bool) (j t : ℤ) : U (fun s => σ (s + 2 * j)) t = U σ (t + 2 * j) := by
  unfold U
  have : (t + 2 * j) % 2 = t % 2 := by omega
  simp only [this]

theorem V_shift (σ : ℤ → Bool) (j t : ℤ) : V (fun s => σ (s + 2 * j)) t = V σ (t + 2 * j) := by
  unfold V
  have : (t + 2 * j) % 2 = t % 2 := by omega
  simp only [this]

theorem W_shift (σ : ℤ → Bool) (j t0 : ℤ) (n : ℕ) : ∀ t : ℤ,
    W (U (fun s => σ (s + 2 * j))) (V (fun s => σ (s + 2 * j))) t0 n t = W (U σ) (V σ) (t0 + 2 * j) n (t + 2 * j) := by
  induction n with
  | zero =>
    intro t
    simp only [W]
    by_cases h : t = t0
    · simp [h]
    · have h2 : ¬ (t + 2 * j = t0 + 2 * j) := by omega
      simp [h, h2]
  | succ m ih =>
    intro t
    simp only [W]
    rw [ih (t - 1), ih (t + 1), U_shift, V_shift]
    have e1 : t - 1 + 2 * j = t + 2 * j - 1 := by ring
    have e2 : t + 1 + 2 * j = t + 2 * j + 1 := by ring
    rw [e1, e2]

theorem atDist_shift (σ : ℤ → Bool) (j t0 : ℤ) (n : ℕ) (t : ℤ) :
    atDist (fun s => σ (s + 2 * j)) t0 n t = atDist σ (t0 + 2 * j) n (t + 2 * j) := by
  unfold atDist
  simp only [W_shift]

theorem total_shift (σ : ℤ → Bool) (j t0 : ℤ) (n : ℕ) :
    total (fun s => σ (s + 2 * j)) t0 n = total σ (t0 + 2 * j) n := by
  unfold total
  simp only [atDist_shift, add_right_comm _ _ (2 * j), sub_add_eq_add_sub]

/-- The Hägg signs as seen from the bilayer of the atom `a0`: the sign sequence renumbered so that `a0` lies in layer `0`
(a lower atom) or layer `1` (an upper atom). -/
def seen (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℤ → Bool := fun t => sig e (t + 2 * (a0.1 / 2))

theorem shell_ncard_seen (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    (Shell e a0 n).ncard = total (seen e a0) (a0.1 % 2) n := by
  rw [shell_ncard e ha0]
  unfold seen
  rw [total_shift]
  congr 1
  omega

/-- **The Corollary (the count of an atom), a lower atom of any layer**: the count at bond distance `n` is the count of the
atom of the same layer in cubic diamond plus the products of the numbers of + and − signs of the first slanted crossings up and down,
read from the atom (`seen`). -/
theorem coordination_lower_any (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 % 2 = 0)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = a0.1) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (seen e a0) (n / 2) + Fd (seen e a0) ((n + 1) / 2) := by
  rw [shell_ncard_seen e ha0, shell_ncard_seen cubic hb0, g0, h0, corollary_lower]
  rfl

/-- **The Corollary, an upper atom of any layer**. -/
theorem coordination_upper_any (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 % 2 = 1)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = a0.1) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (seen e a0) ((n + 1) / 2) + Fd (seen e a0) (n / 2) := by
  rw [shell_ncard_seen e ha0, shell_ncard_seen cubic hb0, g0, h0, corollary_upper]
  rfl

/-- **Theorem 2, two lower atoms of any layers and stackings**: the same number of atoms at every bond distance if and only if
the running sums of the Hägg signs read from the two atoms have equal absolute values at every prefix length,
going up and going down (compared length by length; no single sign is fixed for the whole sequence). -/
theorem equal_counts_lower_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 0) (h0' : a0'.1 % 2 = 0) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) := by
  rw [← theorem2_lower]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard_seen e ha0, shell_ncard_seen e' ha0', h0, h0']

/-- **Theorem 2, two upper atoms of any layers and stackings**. -/
theorem equal_counts_upper_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 1) (h0' : a0'.1 % 2 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) := by
  rw [← theorem2_upper]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard_seen e ha0, shell_ncard_seen e' ha0', h0, h0']

/-- **Theorem 2, a lower and an upper atom**: up and down exchanged. -/
theorem equal_counts_opposite_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 0) (h0' : a0'.1 % 2 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) := by
  rw [← theorem2_opposite]
  refine forall_congr' (fun n => ?_)
  rw [shell_ncard_seen e ha0, shell_ncard_seen e' ha0', h0, h0']


/-- The atoms of layer `t` at bond distance exactly `n` from the atom `a0`. -/
def ShellLayer (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) (t : ℤ) : Set (ℤ × ℤ × ℤ) := {a | a ∈ Shell e a0 n ∧ a.1 = t}

theorem shellLayer_eq (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (t : ℤ) :
    ShellLayer e a0 n t = (fun x : ℤ × ℤ => ((t, a0.2 + x) : ℤ × ℤ × ℤ)) '' ↑(atDist (sig e) a0.1 n t) := by
  ext a
  simp only [ShellLayer, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_Shell e ha0]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨a.2 - a0.2, h, ?_⟩
    ext <;> simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, rfl⟩
    simpa using hx

theorem shellLayer_ncard (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (t : ℤ) :
    (ShellLayer e a0 n t).ncard = (atDist (sig e) a0.1 n t).card := by
  rw [shellLayer_eq e ha0, Set.ncard_image_of_injective _ (fun x y h => by simpa using congrArg Prod.snd h),
    Set.ncard_coe_finset]

/-- **Theorem 1 (the Hägg sum rule), for the points, no atoms**: no atom of layer `t` is at bond distance `n` from `a0`
unless `|t - t0| ≤ n` and `n - |t - t0|` is even (`t0` the layer of `a0`). -/
theorem layer_none (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (t : ℤ)
    (h : ¬((t - a0.1).natAbs ≤ n ∧ (n + (t - a0.1).natAbs) % 2 = 0)) : ShellLayer e a0 n t = ∅ := by
  rw [shellLayer_eq e ha0, rule_none (sig e) a0.1 n t h]
  simp

/-- **Theorem 1, for the points, the first distance**: at `n = |t - t0|` the atoms of layer `t` number `T_{s+1} + ab`,
`a`, `b` the numbers of + and − signs of the slanted crossings between the two layers, `s = a + b`. -/
theorem layer_first (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (t : ℤ) :
    (ShellLayer e a0 (t - a0.1).natAbs t).ncard =
      (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 1) * (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 2) / 2 +
        cntA (sig e) a0.1 t * cntB (sig e) a0.1 t := by
  rw [shellLayer_ncard e ha0]
  exact rule_first (sig e) a0.1 t

/-- **Theorem 1, for the points, later distances**: at `n = |t - t0| + 2m`, `m ≥ 1`, they number `3 (s + 2m)`. -/
theorem layer_later (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (t : ℤ) (m : ℕ) :
    (ShellLayer e a0 ((t - a0.1).natAbs + 2 * (m + 1)) t).ncard =
      3 * (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 2 * (m + 1)) := by
  rw [shellLayer_ncard e ha0]
  exact rule_later (sig e) a0.1 t m

/-- **The cell-contact ball, in every stacking**: the atoms within `n` steps from cell to touching cell of an atom `a0` are the
atoms of `CellContact.Ball` (the walks of the cell-contact network), moved to `a0`. With `CellContact.three_sigma_layer`
this gives their number. -/
theorem touch_ball_all (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    TouchBall e a0 n = (fun b : ℤ × ℤ × ℤ => (b.1, a0.2 + b.2)) '' Ball e a0.1 n :=
  touch_ball e (neighbour_rule e) ha0 n

end StackingGeometry
