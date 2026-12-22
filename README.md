# The Hägg Sum Rule, the Neighbour Rule and the Cell-Contact Rule for the c/h Stackings, in Lean

A Lean 4 / Mathlib formalisation of **Theorems 1 to 4 and the Corollary of DICTO's paper The Hägg Sum (Paper #138)** on the tetrahedral (diamond-type)
c/h stackings, with the answer to the question its last line left open (the sequences of all atoms fix the stacking) (*The Hägg Sum: A Counting Rule for the Coordination Sequences of the Atoms and Their Cells in Every Stacking of Diamond*, DICTO, Paper #138, 2026, DICTO DOI: 10.5281/zenodo.25442871; see `formalization.yaml`).

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code); see `formalization.yaml`, section
`automation`.

## The result

A c/h stacking is given by a sign sequence `e : ℤ → Bool`, infinite in both directions (the Hägg signs of the slanted bonds).
Its atoms are explicit points of space (`StackingGeometry.pos`); two different atoms are at least the bond length `3` apart
(`three_le_dist`), and the integer form `Q` used by the walks is the squared distance (`dist_sq`).

* **Theorem 1, the Hägg sum rule** (`layer_none`, `layer_first`, `layer_later`). The atoms of layer `t` at bond distance
  exactly `n` from an atom of layer `t0`: none unless `n = |t - t0| + 2m`; `T_{s+1} + ab` at `m = 0` and `3 (s + 2m)` at
  `m ≥ 1`, where `a`, `b` are the numbers of `+` and `−` slanted crossings between the two layers (their Hägg sum is `|a − b|`), `s = a + b`.
* **Corollary** (`coordination_lower_any`, `coordination_upper_any`). The count of an atom is cubic diamond's plus the products of
  the numbers of + and − signs up and down.
* **Theorem 2** (`equal_counts_lower_any`, `equal_counts_upper_any`, `equal_counts_opposite_any`). Two atoms count alike at every
  distance if and only if their running Hägg sums, read from each atom (`seen`), have equal absolute values at every prefix length (compared length by length, so no single sign
  relates the whole sequences; up and down exchanged for a lower and an upper atom). Both hold for atoms of every layer.
* **Theorem 3, the neighbour rule** (`neighbour_rule`, `neighbour_rule_face`). In every stacking the Voronoi cells of two atoms touch (some point is
  equally far from both and strictly farther from every other atom, `CellsTouch`) exactly along the steps of the cell-contact network
  (`ContactStep`: the six neighbours in the layer, or a `Bond` of the network). Touching is the same as sharing a two-dimensional
  face (`cellsTouch_iff_shareFace`): `VCell e a` is the Voronoi cell of `a` (the points at least as close to `a` as to every
  atom), and `ShareFace e a a'` says that the common part of the two cells has nonempty interior relative to the bisector plane
  of the two atoms (`AffineSubspace.perpBisector`), the common part always lying in that plane (`cells_inter_subset`); so
  `neighbour_rule_face` states Theorem 3 as worded: two cells share a face exactly along the steps of the network. Also
  `face_of_bond` (bonded atoms share a face) and two controls: `control_face_self` (without the clause `a ≠ a'` every cell
  would share a face with itself) and `control_face_line` (an atom and the atom two places along a line in its layer share no
  face).
* **Theorem 4, the cell-contact rule** (`three_sigma_layer`, `touch_ball_all`). In every stacking, for every start and layer
  `t` there are `d`, `κ` such that layer `t` is reached exactly from step `d` on, and from then on its atoms within `n` steps
  are the hexagon `S Tri negTri p q` with `p + q = 2n − κ`, `p − q = w(t) − w(t0)`, with `T_{p+q+1} + pq` atoms (the 3σ law: `d` and `κ` fix when the layer is
  reached and `p + q`; the Hägg potential difference fixes `p − q`, so layers with the same `d`, `κ` can have different counts);
  and the atoms within `n` steps from cell to touching cell of space are exactly these.
* **The sequences of all atoms fix the stacking** (`HaggAllAtoms.atoms_fix_polytype`). A periodic stacking is its Hägg word
  `s` (signs `±1`) with a running sum `S`; by Theorem 2 the coordination sequence of the atom at layer `i` gives exactly its
  up-sums `|S(i+k) − S(i)|` and down-sums `|S(i) − S(i−k)|`. If two stackings, of any periods, have the same set of these
  sequences over all their atoms, then one word is the other shifted, possibly turned over, possibly with every sign changed.
  The control `control_no_sign_change` shows that the sign change cannot be dropped: `+++…` and `−−−…` have the same data.
* **The cell-contact sequences of 3C, 2H, 4H and 6H in closed form** (`touch_count_3C`, `touch_count_2H`, `touch_count_hex4H`,
  `touch_count_cub4H`, `touch_count_a6H`, `touch_count_b6H`, `touch_count_h6H`, `touch_start_h6H`, `touch_count_zero`). The number
  `a(n)` of atoms at distance exactly `n` from cell to touching cell of an atom (`a(0) = 1`): cubic diamond `20n² − 10n + 6`
  (the form the paper states as checked for `1 ≤ n ≤ 200` and not proved there); lonsdaleite `12n² − 6n + 5`; 4H, atoms of the
  h bilayers `4a(n) = 63n² − 30n + c`, `c = 20, 19, 12, 19` for `n ≡ 0, 1, 2, 3 (mod 4)`, atoms of the c bilayers the same with
  `c = 20` (`n` even), `23` (`n` odd); 6H, three kinds of atoms, `3a(n)` a quadratic on each residue class modulo 6 (`form_a6H`,
  `form_b6H`, `form_h6H`), all for every `n ≥ 1`, except the atoms of the h bilayers of 6H, where the form holds for `n ≥ 6`
  and the counts at the distances 1 to 5 are 13, 54, 130, 245, 401. Controls: `control_3C`, `control_2H` (another constant
  fails), `control_hex4H`, `control_cub4H`, `control_a6H`, `control_b6H`, `control_h6H` (the form of another kind of atom of
  the same stacking fails).

## Correspondence with the paper

| Rule paper | Lean (`Challenge.lean`) |
|---|---|
| Theorem 1 | `StackingGeometry.layer_none`, `layer_first`, `layer_later` |
| Corollary | `StackingGeometry.coordination_lower_any`, `coordination_upper_any` |
| Theorem 2 | `StackingGeometry.equal_counts_lower_any`, `equal_counts_upper_any`, `equal_counts_opposite_any` |
| The atoms in space | `StackingGeometry.dist_sq`, `three_le_dist` |
| Theorem 3 | `StackingGeometry.neighbour_rule`; in the face form `neighbour_rule_face`, with `cellsTouch_iff_shareFace`, `cells_inter_subset`, `face_of_bond`, `control_face_self`, `control_face_line` |
| Theorem 4 | `CellContact.three_sigma_layer`, `StackingGeometry.touch_ball_all` |
| Last line (all atoms' sequences) | `HaggAllAtoms.atoms_fix_polytype`, `control_no_sign_change` |
| Section 6 (cross-checks), cell contacts of cubic diamond (20n² − 10n + 6), and the same for 2H, 4H, 6H | `StackingGeometry.touch_count_3C`, `touch_count_2H`, `touch_count_hex4H`, `touch_count_cub4H`, `touch_count_a6H`, `touch_count_b6H`, `touch_count_h6H`, `touch_start_h6H`, `touch_count_zero`, and the seven `control_*` |

Not among the compared statements: the numbers of neighbours (16, 14, 13 or 11) and their dependence on three letters in Theorem 3 (not stated in Lean; they are read off the constructors of `Bond`); the summed count of Theorem 4 over the layers (in the library: `CellContact.ball_count`, `count_succ`, `StackingGeometry.touch_count_all`); Corollary 2 and the A401417 statements (in the library: `HaggOEIS`); Proposition 5 (in the library: `CellContact.ball_total`, `count_eq_of_sums`). Open, as in Section 5 of the paper: the exact condition, in the letters of the stackings, for two cell-contact sequences to coincide; in the arrival sums it is `CellContact.count_eq_iff` (library, not compared).

## Proof account

Library modules (all in this repository): `HaggSum` (Minkowski sums of triangles, the hexagon count, walks in a layered
network, Theorems 1, 2 and the Corollary for the network), `HaggOEIS` (in the library and built, but not imported by `Solution.lean` and not among the compared theorems: Corollary 2 for the layered network of `HaggSum`, the count of an atom of layer 0 or 1 in closed form for any sign sequence and n ≥ 1, in the form first published by Ryu Keonwoo; cubic diamond in closed form for n ≥ 1; for the atom of OEIS A401417 the conjectured recurrence for n ≥ 15, the first 15 terms and the generating-function numerator, proved; these are not carried to the points of space), `StackingGeometry` (the atoms as points; bonds are the pairs at the least distance; the counts carried to space), `CellContact` and `CellContactLaw` (the cell-contact network, its walk sets and
the 3σ law with a certificate built for every stacking), `CellTouch` (cells that touch; the neighbour rule as a proposition;
under it the walks from cell to touching cell are the network's), `NeighbourRule` (the proof of the neighbour rule: every
point of space is within squared distance `41/4` of an atom, so only atoms at squared distance at most `41` can share a face;
these lie in six layers fixed by three signs, which leaves sixteen local cases, each decided by explicit witness points and
Farkas refutations on at most three places, checked by `norm_num` and `linarith`; the case files are written by `scripts/nr_cert.py`), `HaggAllAtoms` (the
sequences of all atoms fix the stacking: a component is chosen from the data alone, one that never returns to 0 or one that
reaches the largest value of all the data; such a component never changes sign, so its differences read off the word; the
running sum drifts (some atom never returns to 0) or is bounded (an atom at a lowest or highest point reaches the range),
so such a component exists; two readings of one component are then joined by periodicity), `CellContactClosed` (the closed forms: the step of the table of arrival steps and costs commutes with adding constants (`next_shift`), so for a periodic word the table is periodic up to added constants (`run_periodic`); the layers first reached at each step, their costs and Hägg sums are then explicit, and `CellContactLaw.four_count_succ` gives the count as a quadratic on each residue class; cubic diamond and lonsdaleite are written by hand in `CellContactClosed/Base.lean`; for 4H and 6H the tables and layer lists were found by a script and written out as Lean text in `CellContactClosed/H4.lean`, `H6a.lean`, `H6b.lean`, `H6h.lean`, where `omega`, `ring` and `rfl` check every line), `CellFace` (Voronoi cells and faces: near a point lie only finitely many
atoms (`near_finite`), so a point where exactly the two atoms are nearest is the centre of a disc of the bisector plane inside
both cells; conversely, at the centre of such a disc a third atom as near would make the difference of squared distances, an
affine function nonnegative on the disc and zero at its centre, vanish on the disc, which puts the third atom at one of the two
(`no_tie`)). `Challenge.lean` copies the
library definitions unchanged in the same namespaces; `Solution.lean` imports the library (with `HaggAllAtoms`, `CellContactClosed` and `CellFace`) and adds `ShellLayer`, `seen`, the
three `layer_*` theorems, the `*_any` theorems (renumbering the bilayers, `total_shift`) and `touch_ball_all`.

## Checking

`lake build`, then `scripts/verify-comparator.sh` (Lean's kernel and the toolchain's independent kernels NanoDa and con-ron).
Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry` or `native_decide` in any module; no `decide` in the proofs of the compared theorems (the modules imported by `Solution.lean`), except in `CellContactClosed/H4.lean`, `H6a.lean`, `H6b.lean`, `H6h.lean`, where the kernel tactic `decide` checks the first rows of the tables (closed finite statements). `HaggOEIS`, which `Solution.lean` does not import, uses the kernel tactic `decide` on five closed finite statements.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code); the paper is CC BY-SA 4.0.
