module

public import Mathlib

@[expose] public section

/-!
# The Hägg sum rule, the neighbour rule and the cell-contact rule for the c/h stackings (statements)

Statement surface: definitions and theorem statements only, every proof `sorry`; the proofs are in `Solution.lean` (the library
modules `HaggSum`, `CellContact`, `CellContactLaw`, `StackingGeometry`, `CellTouch`, `NeighbourRule`, `HaggAllAtoms`,
`CellContactClosed`, `CellFace`). The definitions are
copied unchanged from the library, in the same namespaces (`ShellLayer` and `seen`: from `Solution.lean`).

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

namespace HaggSum

section Mink

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The Minkowski sum of `n` copies of `A` (`{0}` for `n = 0`). -/
def mink (A : Finset G) : ℕ → Finset G
  | 0 => 0
  | n + 1 => mink A n + A

/-- `p` copies of `A` plus `q` copies of `B`. -/
def S (A B : Finset G) (p q : ℕ) : Finset G := mink A p + mink B q

end Mink

/-- The three slanted bond displacements `d₁, d₂, d₃` (`d₁ + d₂ + d₃ = 0`), in the basis `d₁, d₂`. -/
def Tri : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, -1)}

/-- The opposite triangle `{-d₁, -d₂, -d₃}`. -/
def negTri : Finset (ℤ × ℤ) := {(-1, 0), (0, -1), (1, 1)}

/-- A slanted back-and-forth: the seven-point hexagon. -/
def Hx : Finset (ℤ × ℤ) := Tri + negTri

/-- The number of signs `v` among the first `k` slanted crossings going up. -/
def cU (σ : ℤ → Bool) (v : Bool) (k : ℕ) : ℕ := ∑ i ∈ range k, if σ (2 * (i : ℤ) + 1) = v then 1 else 0

/-- The number of signs `v` among the first `k` slanted crossings going down. -/
def cD (σ : ℤ → Bool) (v : Bool) (k : ℕ) : ℕ := ∑ i ∈ range k, if σ (-(2 * (i : ℤ) + 1)) = v then 1 else 0

/-- `F(k)`: the product of the numbers of + and − signs of the first `k` slanted crossings going up. -/
def Fu (σ : ℤ → Bool) (k : ℕ) : ℕ := cU σ true k * cU σ false k

/-- `G(k)`: the product of the numbers of + and − signs of the first `k` slanted crossings going down. -/
def Fd (σ : ℤ → Bool) (k : ℕ) : ℕ := cD σ true k * cD σ false k

/-- The running sum `wₖ` of the first `k` Hägg signs going up (`+1` for `+`, `-1` for `-`). -/
def wU (σ : ℤ → Bool) (k : ℕ) : ℤ := ∑ i ∈ range k, if σ (2 * (i : ℤ) + 1) = true then 1 else -1

/-- The running sum `vₖ` of the first `k` Hägg signs going down. -/
def wD (σ : ℤ → Bool) (k : ℕ) : ℤ := ∑ i ∈ range k, if σ (-(2 * (i : ℤ) + 1)) = true then 1 else -1

/-- The number of slanted layers of bonds `j` with `lo ≤ j < hi` (`j` odd) of Hägg sign `v`. -/
def cnt (σ : ℤ → Bool) (v : Bool) (lo hi : ℤ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun j => j % 2 = 1 ∧ σ j = v)).card

/-- The slanted crossings between `t0` and `t` that add `Tri`, in the direction from `t0` to `t`: the `+` layers going up,
the `-` layers going down. -/
def cntA (σ : ℤ → Bool) (t0 t : ℤ) : ℕ := cnt σ true t0 t + cnt σ false t t0

/-- The slanted crossings between `t0` and `t` that add `negTri`. -/
def cntB (σ : ℤ → Bool) (t0 t : ℤ) : ℕ := cnt σ false t0 t + cnt σ true t t0

end HaggSum

namespace CellContact

open HaggSum

/-- The kind `(upA s, upB s)` of the slanted bonds of Hägg sign `s`, going up: `(1, 0)` (the set `Tri`) for `+`. -/
def upA (s : Bool) : ℕ := if s then 1 else 0

/-- See `upA`: `(0, 1)` (the set `negTri`) for `−`. -/
def upB (s : Bool) : ℕ := if s then 0 else 1

/-- The steps of the cell-contact network that leave the layer (bilayer `k`: lower atoms in layer `2k`, upper atoms in layer
`2k + 1`; `e k` the Hägg sign between layers `2k + 1` and `2k + 2`; letter `k` is c when `e k = e (k - 1)`, h otherwise). -/
inductive Bond (e : ℤ → Bool) : ℤ → ℤ → ℕ → ℕ → Prop
  | vertUp (k : ℤ) : Bond e (2 * k) (2 * k + 1) 0 0
  | vertDn (k : ℤ) : Bond e (2 * k + 1) (2 * k) 0 0
  | bondUp (k : ℤ) : Bond e (2 * k + 1) (2 * k + 2) (upA (e k)) (upB (e k))
  | bondDn (k : ℤ) : Bond e (2 * k + 2) (2 * k + 1) (upB (e k)) (upA (e k))
  | cLowUp (k : ℤ) (h : e k = e (k - 1)) : Bond e (2 * k) (2 * k + 2) (upA (e k)) (upB (e k))
  | cLowDn (k : ℤ) (h : e k = e (k - 1)) : Bond e (2 * k + 2) (2 * k) (upB (e k)) (upA (e k))
  | cUppUp (k : ℤ) (h : e k = e (k - 1)) : Bond e (2 * k - 1) (2 * k + 1) (upA (e k)) (upB (e k))
  | cUppDn (k : ℤ) (h : e k = e (k - 1)) : Bond e (2 * k + 1) (2 * k - 1) (upB (e k)) (upA (e k))
  | hUp (k : ℤ) (h : e k ≠ e (k - 1)) : Bond e (2 * k - 1) (2 * k + 2) 0 0
  | hDn (k : ℤ) (h : e k ≠ e (k - 1)) : Bond e (2 * k + 2) (2 * k - 1) 0 0

/-- Walks in the cell-contact network: `Walk e t0 n t x` is a walk of `n` steps from the atom at `0` of layer `t0` to the atom
at `x` of layer `t`. In the layer a step goes to one of the six neighbours (the non-zero elements of `Hx`). -/
inductive Walk (e : ℤ → Bool) (t0 : ℤ) : ℕ → ℤ → ℤ × ℤ → Prop
  | zero : Walk e t0 0 t0 0
  | layer {n : ℕ} {t : ℤ} {x y : ℤ × ℤ} : Walk e t0 n t x → y ∈ Hx → y ≠ 0 → Walk e t0 (n + 1) t (x + y)
  | bond {n : ℕ} {t t' : ℤ} {a b : ℕ} {x y : ℤ × ℤ} :
      Walk e t0 n t x → Bond e t t' a b → y ∈ S Tri negTri a b → Walk e t0 (n + 1) t' (x + y)

/-- The atom at `x` of layer `t` is within `n` steps of the atom at `0` of layer `t0`. -/
def Within (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : ℤ × ℤ) : Prop := ∃ m, m ≤ n ∧ Walk e t0 m t x

/-- The Hägg sign as `±1`. -/
def sgn (s : Bool) : ℤ := if s then 1 else -1

/-- The running sum of the Hägg signs: `hagg e k` is the signed number of slanted crossings from bilayer `0` to bilayer `k`. -/
def hagg (e : ℤ → Bool) (k : ℤ) : ℤ :=
  if 0 ≤ k then ∑ i ∈ range k.toNat, sgn (e i) else -∑ i ∈ range (-k).toNat, sgn (e (-1 - i))

/-- The potential of layer `t`: the signed number of slanted crossings (lower and upper atoms of a bilayer: the same). -/
def w (e : ℤ → Bool) (t : ℤ) : ℤ := hagg e (t / 2)

/-- The atoms of a stacking: the atom at `x` of layer `t` is the pair `(t, x)`. `Ball e t0 n`: the atoms within `n` contact
steps of the atom at `0` of layer `t0`. -/
def Ball (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) := {a | Within e t0 n a.1 a.2}

/-- The 3 sigma law with the two numbers under `∃`: for every stacking, start and layer there are `d` and `κ` such that
the layer is reached exactly from step `d` on, and from then on the atoms within `n` steps are the hexagon `S Tri negTri p q`
with `p + q = 2n - κ` and `p - q = w t - w t0` (the signed Hägg potential difference between the start layer and layer `t`);
its number of atoms, `T_{p+q+1} + pq`, uses both. -/
theorem three_sigma_layer (e : ℤ → Bool) (t0 t : ℤ) :
    ∃ d κ : ℕ, ∀ n : ℕ,
      (n < d → ∀ x, ¬ Within e t0 n t x) ∧
      (d ≤ n → ∃ p q, p + q + κ = 2 * n ∧ (p : ℤ) - q = w e t - w e t0 ∧
        {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧
        Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q) := by
  sorry

end CellContact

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

/-- Walks along bonds: `GWalk e a0 n a` is a walk of `n` steps from the atom `a0` to the atom `a`, every step between two
atoms at distance `3` (squared distance `9`). -/
inductive GWalk (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Prop
  | zero : GWalk e a0 0 a0
  | step {n : ℕ} {a a' : ℤ × ℤ × ℤ} : GWalk e a0 n a → IsAtom e a' → Q a a' = 9 → GWalk e a0 (n + 1) a'

/-- The atoms at bond distance exactly `n` from the atom `a0`: reached by a walk of `n` steps along bonds and by no shorter
walk. -/
def Shell (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {a | GWalk e a0 n a ∧ ∀ j < n, ¬ GWalk e a0 j a}

/-- Cubic diamond: every Hägg sign `+`. -/
def cubic : ℤ → Bool := fun _ => true

/-- The atoms of layer `t` at bond distance exactly `n` from the atom `a0`. -/
def ShellLayer (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) (t : ℤ) : Set (ℤ × ℤ × ℤ) := {a | a ∈ Shell e a0 n ∧ a.1 = t}

/-- The Hägg signs as seen from the bilayer of the atom `a0`: the sign sequence renumbered so that `a0` lies in layer `0`
(a lower atom) or layer `1` (an upper atom). -/
def seen (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℤ → Bool := fun t => sig e (t + 2 * (a0.1 / 2))

/-- The squared distance of two points is `Q`. -/
theorem dist_sq (a a' : ℤ × ℤ × ℤ) : dist (pos a) (pos a') ^ 2 = (Q a a' : ℝ) := by
  sorry

/-- Two different atoms are at distance at least `3`, the bond length. -/
theorem three_le_dist (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') (hne : a ≠ a') :
    3 ≤ dist (pos a) (pos a') := by
  sorry

/-- **Theorem 1 (the Hägg sum rule), for the points, no atoms**: no atom of layer `t` is at bond distance `n` from `a0`
unless `|t - t0| ≤ n` and `n - |t - t0|` is even (`t0` the layer of `a0`). -/
theorem layer_none (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) (t : ℤ)
    (h : ¬((t - a0.1).natAbs ≤ n ∧ (n + (t - a0.1).natAbs) % 2 = 0)) : ShellLayer e a0 n t = ∅ := by
  sorry

/-- **Theorem 1, for the points, the first distance**: at `n = |t - t0|` the atoms of layer `t` number `T_{s+1} + ab`,
`a`, `b` the numbers of + and − signs of the slanted crossings between the two layers, `s = a + b`. -/
theorem layer_first (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (t : ℤ) :
    (ShellLayer e a0 (t - a0.1).natAbs t).ncard =
      (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 1) * (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 2) / 2 +
        cntA (sig e) a0.1 t * cntB (sig e) a0.1 t := by
  sorry

/-- **Theorem 1, for the points, later distances**: at `n = |t - t0| + 2m`, `m ≥ 1`, they number `3 (s + 2m)`. -/
theorem layer_later (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (t : ℤ) (m : ℕ) :
    (ShellLayer e a0 ((t - a0.1).natAbs + 2 * (m + 1)) t).ncard =
      3 * (cntA (sig e) a0.1 t + cntB (sig e) a0.1 t + 2 * (m + 1)) := by
  sorry

/-- **The Corollary (the count of an atom), a lower atom of any layer**: the count at bond distance `n` is the count of the
atom of the same layer in cubic diamond plus the products of the numbers of + and − signs of the first slanted crossings up and down,
read from the atom (`seen`). -/
theorem coordination_lower_any (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 % 2 = 0)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = a0.1) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (seen e a0) (n / 2) + Fd (seen e a0) ((n + 1) / 2) := by
  sorry

/-- **The Corollary, an upper atom of any layer**. -/
theorem coordination_upper_any (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (h0 : a0.1 % 2 = 1)
    {b0 : ℤ × ℤ × ℤ} (hb0 : IsAtom cubic b0) (g0 : b0.1 = a0.1) (n : ℕ) :
    (Shell e a0 n).ncard = (Shell cubic b0 n).ncard + Fu (seen e a0) ((n + 1) / 2) + Fd (seen e a0) (n / 2) := by
  sorry

/-- **Theorem 2, two lower atoms of any layers and stackings**: the same number of atoms at every bond distance if and only if
the running sums of the Hägg signs read from the two atoms have equal absolute values at every prefix length,
going up and going down (compared length by length; no single sign is fixed for the whole sequence). -/
theorem equal_counts_lower_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 0) (h0' : a0'.1 % 2 = 0) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) := by
  sorry

/-- **Theorem 2, two upper atoms of any layers and stackings**. -/
theorem equal_counts_upper_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 1) (h0' : a0'.1 % 2 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) := by
  sorry

/-- **Theorem 2, a lower and an upper atom**: the same, with the absolute running sums compared at every prefix length
and the directions exchanged (up of the one against down of the other). -/
theorem equal_counts_opposite_any (e e' : ℤ → Bool) {a0 a0' : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (ha0' : IsAtom e' a0')
    (h0 : a0.1 % 2 = 0) (h0' : a0'.1 % 2 = 1) :
    (∀ n, (Shell e a0 n).ncard = (Shell e' a0' n).ncard) ↔
      (∀ k, (wU (seen e a0) k).natAbs = (wD (seen e' a0') k).natAbs) ∧
        (∀ k, (wD (seen e a0) k).natAbs = (wU (seen e' a0') k).natAbs) := by
  sorry

end StackingGeometry

namespace StackingGeometry

open HaggSum CellContact

/-- The cells of the atoms `a`, `a'` touch: the atoms are different atoms of the stacking and some point is equally far from
both and strictly farther from every other atom. -/
def CellsTouch (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  IsAtom e a ∧ IsAtom e a' ∧ a ≠ a' ∧
    ∃ p : EuclideanSpace ℝ (Fin 3), dist p (pos a) = dist p (pos a') ∧
      ∀ b, IsAtom e b → b ≠ a → b ≠ a' → dist p (pos a) < dist p (pos b)

/-- A step of the network of `CellContact` between two points in coordinates: to one of the six neighbours in the layer, or
along a bond of the network of kind `(p, q)` by an element of `S Tri negTri p q`. -/
def ContactStep (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  (a'.1 = a.1 ∧ a'.2 - a.2 ∈ Hx ∧ a'.2 - a.2 ≠ 0) ∨
    ∃ p q, Bond e a.1 a'.1 p q ∧ a'.2 - a.2 ∈ S Tri negTri p q

/-- **The neighbour rule** (Theorem 3 of the rule paper), as a proposition: from every atom of the stacking, the cells touch
exactly along the steps of the network. Proved for every `e` in `NeighbourRule.Rule` (`StackingGeometry.neighbour_rule`). -/
def NeighbourRule (e : ℤ → Bool) : Prop :=
  ∀ a a', IsAtom e a → (CellsTouch e a a' ↔ ContactStep e a a')

/-- Walks from cell to touching cell: `CWalk e a0 n a` is a walk of `n` steps from the atom `a0` to the atom `a`, the cells of
consecutive atoms touching. -/
inductive CWalk (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Prop
  | zero : CWalk e a0 0 a0
  | step {n : ℕ} {a a' : ℤ × ℤ × ℤ} : CWalk e a0 n a → CellsTouch e a a' → CWalk e a0 (n + 1) a'

/-- The atoms within `n` steps from cell to touching cell of the atom `a0`. -/
def TouchBall (e : ℤ → Bool) (a0 : ℤ × ℤ × ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) := {a | ∃ m, m ≤ n ∧ CWalk e a0 m a}

/-- **The neighbour rule**, for every stacking: from every atom, the cells touch exactly along the steps of the network. -/
theorem neighbour_rule (e : ℤ → Bool) : NeighbourRule e := by
  sorry

/-- **The cell-contact ball, in every stacking**: the atoms within `n` steps from cell to touching cell of an atom `a0` are the
atoms of `CellContact.Ball` (the walks of the cell-contact network), moved to `a0`. With `CellContact.three_sigma_layer`
this gives their number. -/
theorem touch_ball_all (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) (n : ℕ) :
    TouchBall e a0 n = (fun b : ℤ × ℤ × ℤ => (b.1, a0.2 + b.2)) '' Ball e a0.1 n := by
  sorry

/-- The Voronoi cell of the atom `a`: the points of space at least as close to `a` as to every atom of the stacking. -/
def VCell (e : ℤ → Bool) (a : ℤ × ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ b, IsAtom e b → dist x (pos a) ≤ dist x (pos b)}

/-- The Voronoi cells of the atoms `a`, `a'` share a two-dimensional face: the atoms are different atoms of the stacking and
the common part of the two cells has nonempty interior relative to the bisector plane of the two atoms. -/
def ShareFace (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : Prop :=
  IsAtom e a ∧ IsAtom e a' ∧ a ≠ a' ∧
    (interior (((↑) : AffineSubspace.perpBisector (pos a) (pos a') → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (VCell e a ∩ VCell e a'))).Nonempty

/-- **The common part of two cells lies in the bisector plane** of the two atoms. -/
theorem cells_inter_subset (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a') :
    VCell e a ∩ VCell e a' ⊆ AffineSubspace.perpBisector (pos a) (pos a') := by
  sorry

/-- **Touching cells are cells sharing a two-dimensional face**, for the atoms of every stacking. -/
theorem cellsTouch_iff_shareFace (e : ℤ → Bool) (a a' : ℤ × ℤ × ℤ) : CellsTouch e a a' ↔ ShareFace e a a' := by
  sorry

/-- **The neighbour rule in the face form** (Theorem 3 of the rule paper as worded), for every stacking: from every atom, the
Voronoi cells share a two-dimensional face exactly along the steps of the cell-contact network. -/
theorem neighbour_rule_face (e : ℤ → Bool) :
    ∀ a a', IsAtom e a → (ShareFace e a a' ↔ ContactStep e a a') := by
  sorry

/-- The cells of two bonded atoms (at the least distance, `3`) share a two-dimensional face, in every stacking. -/
theorem face_of_bond (e : ℤ → Bool) {a a' : ℤ × ℤ × ℤ} (ha : IsAtom e a) (ha' : IsAtom e a')
    (h : dist (pos a) (pos a') = 3) : ShareFace e a a' := by
  sorry

/-- Control: the clause `a ≠ a'` of `ShareFace` cannot be dropped. The bisector plane of `a` with itself is all of space and
the cell of an atom has nonempty interior, so without the clause every cell would share a face with itself. -/
theorem control_face_self (e : ℤ → Bool) {a : ℤ × ℤ × ℤ} (ha : IsAtom e a) :
    (interior (((↑) : AffineSubspace.perpBisector (pos a) (pos a) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (VCell e a ∩ VCell e a))).Nonempty := by
  sorry

/-- Control: the cell of an atom shares no face with the cell of the atom two places along a line in its layer; the atom
between them is nearer to every point equally far from the two. So `ShareFace` does not hold for every pair of atoms. -/
theorem control_face_line (e : ℤ → Bool) {a : ℤ × ℤ × ℤ} (ha : IsAtom e a) : ¬ ShareFace e a (a.1, a.2 + (2, 4)) := by
  sorry

end StackingGeometry

namespace HaggAllAtoms

/-! ## The atoms' sequences fix the stacking

A stacking as its Hägg word `s : ℤ → ℤ` (signs `±1`, periodic) with a running sum `S`; by Theorem 2 the coordination
sequence of the atom at layer `i` gives exactly its up-sums `W S i` and down-sums `V S i`. `D S` is the set of all these
sequences, over all atoms. -/

/-- A Hägg word: signs ±1, periodic with some positive period. -/
def IsWord (s : ℤ → ℤ) : Prop :=
  (∀ j, s j = 1 ∨ s j = -1) ∧ ∃ n : ℤ, 0 < n ∧ ∀ j, s (j + n) = s j

/-- `S` is a running sum of `s`. -/
def IsRunSum (s S : ℤ → ℤ) : Prop := ∀ j, S (j + 1) - S j = s (j + 1)

/-- Up-sums of the atom at layer `i`. -/
def W (S : ℤ → ℤ) (i : ℤ) (k : ℕ) : ℤ := |S (i + k) - S i|

/-- Down-sums of the atom at layer `i`. -/
def V (S : ℤ → ℤ) (i : ℤ) (k : ℕ) : ℤ := |S i - S (i - k)|

/-- The data: the set of all atoms' sequences, up and down. -/
def D (S : ℤ → ℤ) : Set (ℕ → ℤ) := {f | ∃ i, f = W S i ∨ f = V S i}

/-- **The atoms' sequences fix the stacking.** All atoms' sequences together (as a set) fix the stacking up to shift,
turning over and changing every sign, whatever the two periods. -/
theorem atoms_fix_polytype {s t S T : ℤ → ℤ} (hs : IsWord s) (ht : IsWord t)
    (hS : IsRunSum s S) (hT : IsRunSum t T) (hD : D S = D T) :
    ∃ c : ℤ, ∃ ε ∈ ({1, -1} : Set ℤ),
      (∀ j, t j = ε * s (c + j)) ∨ (∀ j, t j = ε * s (c - j)) := by
  sorry

/-- **Control**: the variant without the sign change (ε = 1 only) is false: the words `+++…` (3C) and `−−−…` have the
same data, but neither is a shift or a turning-over of the other. -/
theorem control_no_sign_change : ¬ ∀ s t S T : ℤ → ℤ, IsWord s → IsWord t →
    IsRunSum s S → IsRunSum t T → D S = D T →
    ∃ c : ℤ, (∀ j, t j = s (c + j)) ∨ (∀ j, t j = s (c - j)) := by
  sorry

end HaggAllAtoms

namespace CellContact

/-! ## The cell-contact sequences of 3C, 2H, 4H and 6H in closed form

The Hägg signs of four periodic stackings and the closed forms. Bilayer `k` has its lower atoms in layer `2k` and its upper
atoms in layer `2k + 1`; in 4H the bilayers with `k` odd are the h bilayers, in 6H those with `k ≡ 2 (mod 3)`. -/

/-- The Hägg signs of cubic diamond (3C): every sign `+`. -/
def e3C : ℤ → Bool := fun _ => true

/-- The Hägg signs of lonsdaleite (2H): `+` and `−` in turn. -/
def e2H : ℤ → Bool := fun k => decide (k % 2 = 0)

/-- The Hägg signs of 4H. -/
def e4H : ℤ → Bool := fun k => decide ((k + 1) % 4 < 2)

/-- The Hägg signs of 6H. -/
def e6H : ℤ → Bool := fun k => decide ((k + 1) % 6 < 3)

/-- The closed form of the cell-contact sequence of the atoms of the h bilayers of 4H, times 4: a quadratic in the distance `n` for each residue of `n` modulo 4. -/
def form_hex4H (n : ℕ) : ℤ :=
    if n % 4 = 0 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 20
    else if n % 4 = 1 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 19
    else if n % 4 = 2 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 12
    else 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 19

/-- The closed form of the cell-contact sequence of the atoms of the c bilayers of 4H, times 4: a quadratic in the distance `n` for each residue of `n` modulo 4. -/
def form_cub4H (n : ℕ) : ℤ :=
    if n % 4 = 0 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 20
    else if n % 4 = 1 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 23
    else if n % 4 = 2 then 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 20
    else 63 * (n : ℤ) ^ 2 + (-30) * (n : ℤ) + 23

/-- The closed form of the cell-contact sequence of 6H, lower atoms of the first c bilayer and upper atoms of the second, times 3: a quadratic in the distance `n` for each residue of `n` modulo 6. -/
def form_a6H (n : ℕ) : ℤ :=
    if n % 6 = 0 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + 15
    else if n % 6 = 1 then 52 * (n : ℤ) ^ 2 + (-26) * (n : ℤ) + 16
    else if n % 6 = 2 then 52 * (n : ℤ) ^ 2 + (-22) * (n : ℤ) + 10
    else if n % 6 = 3 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + 9
    else if n % 6 = 4 then 52 * (n : ℤ) ^ 2 + (-26) * (n : ℤ) + 13
    else 52 * (n : ℤ) ^ 2 + (-22) * (n : ℤ) + 13

/-- The closed form of the cell-contact sequence of 6H, upper atoms of the first c bilayer and lower atoms of the second, times 3: a quadratic in the distance `n` for each residue of `n` modulo 6. -/
def form_b6H (n : ℕ) : ℤ :=
    if n % 6 = 0 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + 15
    else if n % 6 = 1 then 52 * (n : ℤ) ^ 2 + (-20) * (n : ℤ) + 16
    else if n % 6 = 2 then 52 * (n : ℤ) ^ 2 + (-28) * (n : ℤ) + 22
    else if n % 6 = 3 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + 15
    else if n % 6 = 4 then 52 * (n : ℤ) ^ 2 + (-20) * (n : ℤ) + 16
    else 52 * (n : ℤ) ^ 2 + (-28) * (n : ℤ) + 22

/-- The closed form of the cell-contact sequence of the atoms of the h bilayers of 6H, times 3: a quadratic in the distance `n` for each residue of `n` modulo 6. -/
def form_h6H (n : ℕ) : ℤ :=
    if n % 6 = 0 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + 15
    else if n % 6 = 1 then 52 * (n : ℤ) ^ 2 + (-26) * (n : ℤ) + 13
    else if n % 6 = 2 then 52 * (n : ℤ) ^ 2 + (-22) * (n : ℤ) + 1
    else if n % 6 = 3 then 52 * (n : ℤ) ^ 2 + (-24) * (n : ℤ) + (-3)
    else if n % 6 = 4 then 52 * (n : ℤ) ^ 2 + (-26) * (n : ℤ) + 4
    else 52 * (n : ℤ) ^ 2 + (-22) * (n : ℤ) + 10

end CellContact

namespace StackingGeometry

open CellContact

/-- **Cubic diamond**: from every atom, `20 n² − 10 n + 6` atoms at distance `n ≥ 1` from cell to touching cell. -/
theorem touch_count_3C {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e3C a0) (n : ℕ) :
    ((TouchBall e3C a0 (n + 1) \ TouchBall e3C a0 n).ncard : ℤ) = 20 * ((n : ℤ) + 1) ^ 2 - 10 * ((n : ℤ) + 1) + 6 := by
  sorry

/-- **Lonsdaleite**: from every atom, `12 n² − 6 n + 5` atoms at distance `n ≥ 1` from cell to touching cell. -/
theorem touch_count_2H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e2H a0) (n : ℕ) :
    ((TouchBall e2H a0 (n + 1) \ TouchBall e2H a0 n).ncard : ℤ) = 12 * ((n : ℤ) + 1) ^ 2 - 6 * ((n : ℤ) + 1) + 5 := by
  sorry

/-- Control: with the constant `7` the formula of cubic diamond is false. -/
theorem control_3C {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e3C a0) :
    ¬ ∀ n : ℕ, ((TouchBall e3C a0 (n + 1) \ TouchBall e3C a0 n).ncard : ℤ) =
      20 * ((n : ℤ) + 1) ^ 2 - 10 * ((n : ℤ) + 1) + 7 := by
  sorry

/-- Control: with the constant `6` the formula of lonsdaleite is false. -/
theorem control_2H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e2H a0) :
    ¬ ∀ n : ℕ, ((TouchBall e2H a0 (n + 1) \ TouchBall e2H a0 n).ncard : ℤ) =
      12 * ((n : ℤ) + 1) ^ 2 - 6 * ((n : ℤ) + 1) + 6 := by
  sorry

/-- The atom itself is the one atom at distance `0`. -/
theorem touch_count_zero (e : ℤ → Bool) {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e a0) : (TouchBall e a0 0).ncard = 1 := by
  sorry

/-- **4H, atoms of the h bilayers** (layers `≡ 2, 3 (mod 4)`): `4 a(n) = 63 n² − 30 n + c`, `c = 20, 19, 12, 19` for
`n ≡ 0, 1, 2, 3 (mod 4)`, at every distance `n ≥ 1` from cell to touching cell. -/
theorem touch_count_hex4H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e4H a0) (h : a0.1 % 4 = 2 ∨ a0.1 % 4 = 3) (n : ℕ) :
    4 * ((TouchBall e4H a0 (n + 1) \ TouchBall e4H a0 n).ncard : ℤ) = form_hex4H (n + 1) := by
  sorry

/-- **4H, atoms of the c bilayers** (layers `≡ 0, 1 (mod 4)`): `4 a(n) = 63 n² − 30 n + c`, `c = 20` for `n` even and `23`
for `n` odd, at every distance `n ≥ 1`. -/
theorem touch_count_cub4H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e4H a0) (h : a0.1 % 4 = 0 ∨ a0.1 % 4 = 1) (n : ℕ) :
    4 * ((TouchBall e4H a0 (n + 1) \ TouchBall e4H a0 n).ncard : ℤ) = form_cub4H (n + 1) := by
  sorry

/-- **6H, lower atoms of the first c bilayer and upper atoms of the second** (layers `≡ 0, 3 (mod 6)`): `3 a(n)` is the
quadratic `form_a6H n`, at every distance `n ≥ 1`. -/
theorem touch_count_a6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 0 ∨ a0.1 % 6 = 3) (n : ℕ) :
    3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_a6H (n + 1) := by
  sorry

/-- **6H, upper atoms of the first c bilayer and lower atoms of the second** (layers `≡ 1, 2 (mod 6)`): `3 a(n)` is the
quadratic `form_b6H n`, at every distance `n ≥ 1`. -/
theorem touch_count_b6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 1 ∨ a0.1 % 6 = 2) (n : ℕ) :
    3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_b6H (n + 1) := by
  sorry

/-- **6H, atoms of the h bilayers** (layers `≡ 4, 5 (mod 6)`): `3 a(n)` is the quadratic `form_h6H n`, at every distance
`n ≥ 6` (stated at `n + 1`, `n ≥ 5`). -/
theorem touch_count_h6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 4 ∨ a0.1 % 6 = 5) (n : ℕ) (hn : 5 ≤ n) :
    3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_h6H (n + 1) := by
  sorry

/-- 6H, atoms of the h bilayers: the counts at the distances `1` to `5`. -/
theorem touch_start_h6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 4 ∨ a0.1 % 6 = 5) :
    (TouchBall e6H a0 1 \ TouchBall e6H a0 0).ncard = 13 ∧ (TouchBall e6H a0 2 \ TouchBall e6H a0 1).ncard = 54 ∧
    (TouchBall e6H a0 3 \ TouchBall e6H a0 2).ncard = 130 ∧ (TouchBall e6H a0 4 \ TouchBall e6H a0 3).ncard = 245 ∧
    (TouchBall e6H a0 5 \ TouchBall e6H a0 4).ncard = 401 := by
  sorry

/-- Control: the atoms of the h bilayers of 4H do not have the form of the atoms of the c bilayers. -/
theorem control_hex4H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e4H a0) (h : a0.1 % 4 = 2 ∨ a0.1 % 4 = 3) :
    ¬ ∀ n : ℕ, 4 * ((TouchBall e4H a0 (n + 1) \ TouchBall e4H a0 n).ncard : ℤ) = form_cub4H (n + 1) := by
  sorry

/-- Control: the atoms of the c bilayers of 4H do not have the form of the atoms of the h bilayers. -/
theorem control_cub4H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e4H a0) (h : a0.1 % 4 = 0 ∨ a0.1 % 4 = 1) :
    ¬ ∀ n : ℕ, 4 * ((TouchBall e4H a0 (n + 1) \ TouchBall e4H a0 n).ncard : ℤ) = form_hex4H (n + 1) := by
  sorry

/-- Control: the first kind of atoms of 6H does not have the form of the second. -/
theorem control_a6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 0 ∨ a0.1 % 6 = 3) :
    ¬ ∀ n : ℕ, 3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_b6H (n + 1) := by
  sorry

/-- Control: the second kind of atoms of 6H does not have the form of the first. -/
theorem control_b6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 1 ∨ a0.1 % 6 = 2) :
    ¬ ∀ n : ℕ, 3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_a6H (n + 1) := by
  sorry

/-- Control: the atoms of the h bilayers of 6H do not have the form of the first kind, also from distance 6 on. -/
theorem control_h6H {a0 : ℤ × ℤ × ℤ} (ha0 : IsAtom e6H a0) (h : a0.1 % 6 = 4 ∨ a0.1 % 6 = 5) :
    ¬ ∀ n : ℕ, 5 ≤ n → 3 * ((TouchBall e6H a0 (n + 1) \ TouchBall e6H a0 n).ncard : ℤ) = form_a6H (n + 1) := by
  sorry

end StackingGeometry
