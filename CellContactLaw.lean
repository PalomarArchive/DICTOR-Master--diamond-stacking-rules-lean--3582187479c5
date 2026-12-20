module

public import Mathlib
public import HaggSum
public import CellContact

@[expose] public section

/-!
# The 3 sigma law for every c/h stacking, and the cell-contact count

`CellContact` proves the 3 sigma law of the cell-contact network from a certificate `(d, κ)`. This module builds the
certificate for every sign sequence `e : ℤ → Bool` and every starting layer, so that the law holds with no hypothesis, and
then counts.

Part 1 (the layer graph). `G c t t' g`: the layers `t`, `t'` are joined by a step of cost `g` (cost = 2 − size); `c k` says
that letter `k` is c. `Cert c t0 d κ`: the pair `(d, κ)` is a certificate for the start `t0`:
`d t0 = κ t0 = 0`, every step changes `d` by at most `1` and `κ` by at most its cost, and every layer other than the start has
one step into it with equality in both.

Part 2 (the table). The pair is built bilayer by bilayer (`next`, `run`), upward from the start and downward. The
differences of the three values `(d, κ)` at the upper atoms of bilayer `k - 1` and the two layers of bilayer `k` take ten
forms (`Good`); `good_next`: the ten forms are closed under a step; `facts_next`: in each of them every step into the next
bilayer satisfies the conditions of a certificate.

Part 3. `cert_zero`: the certificate for the start in layer `0`; `exists_cert`: for every start, by shifting the bilayers
and by the mirror image `t ↦ 1 - t`. `arrive e t0 t`, `cost e t0 t`: the two functions, defined outright.

Part 4 (the 3 sigma law, no hypothesis). `three_sigma`: for every `e`, `t0`, `n`, `t`: no atom of layer `t` is within
`n < arrive e t0 t` steps, and for `n ≥ arrive e t0 t` the atoms of layer `t` within `n` steps are the hexagon
`S Tri negTri p q` with `p + q = 2n - cost e t0 t` and `p - q = w e t - w e t0`. `arrive_iff`: `arrive e t0 t ≤ n` exactly
when some atom of layer `t` is within `n` steps. `three_sigma_layer`: the same with the two numbers under `∃`.

Part 5 (the count). An atom is a pair `(t, x)`, layer and sideways position; `Ball e t0 n` is the set of atoms within `n`
contact steps of the atom at `0` of layer `t0`. `ball_count`: its number is the sum, over the layers reached (`Lay`), of the
hexagon counts `T_{p+q+1} + pq`. `ball_total` (Proposition 5 of the rule paper):
`4 B(n) = 4 (3n² + 3n + 1) N(n) - 12 n K(n) + Q(n)`. `count_succ` (the corollary of Theorem 4): the number of atoms at contact
distance exactly `n + 1` is the sum of the hexagon counts of the layers first reached at step `n + 1` (`New`) and of
`3 (2(n + 1) - cost)` over the layers reached before.

Part 6 (Proposition 5, the criterion). `ball_eq_of_sums`, `count_eq_of_sums`: two atoms with the same three sums at every
arrival step have the same cell-contact sequence.

Part 7 (the exact condition in the sums). `four_count_succ`: four times the count at distance `n + 1` is `arrivalForm`, an
expression in the sums `Nm`, `Km`, `Qm` of the arrival steps up to `n + 1`. `count_eq_iff`: two atoms have the same
cell-contact sequence if and only if their arrival forms agree at every step. (A condition on the letters of the two words
that is equivalent to this is not known.)

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

set_option linter.unusedSimpArgs false

namespace CellContact

open HaggSum

/-! ## Part 1: the layer graph and certificates -/

/-- The steps of the layer graph going up, with their costs (cost = 2 − size): vertical bond `2`, slanted bond `1`,
c-steps `1` (letter `k` = c), h-step `2` (letter `k` = h). -/
def G0 (c : ℤ → Bool) (t t' : ℤ) (g : ℕ) : Prop :=
  ∃ k : ℤ,
    (t = 2 * k ∧ t' = 2 * k + 1 ∧ g = 2) ∨
    (t = 2 * k + 1 ∧ t' = 2 * (k + 1) ∧ g = 1) ∨
    (c k = true ∧ t = 2 * k ∧ t' = 2 * (k + 1) ∧ g = 1) ∨
    (c k = true ∧ t = 2 * (k - 1) + 1 ∧ t' = 2 * k + 1 ∧ g = 1) ∨
    (c k = false ∧ t = 2 * (k - 1) + 1 ∧ t' = 2 * (k + 1) ∧ g = 2)

/-- The steps of the layer graph, in both directions. -/
def G (c : ℤ → Bool) (t t' : ℤ) (g : ℕ) : Prop := G0 c t t' g ∨ G0 c t' t g

theorem G_symm {c : ℤ → Bool} {t t' : ℤ} {g : ℕ} (h : G c t t' g) : G c t' t g := h.symm

/-- A certificate for the start `t0`. -/
def Cert (c : ℤ → Bool) (t0 : ℤ) (d κ : ℤ → ℕ) : Prop :=
  d t0 = 0 ∧ κ t0 = 0 ∧
  (∀ t t' g, G c t t' g → d t' ≤ d t + 1 ∧ κ t' ≤ κ t + g) ∧
  (∀ t, t ≠ t0 → ∃ t' g, G c t' t g ∧ d t = d t' + 1 ∧ κ t = κ t' + g)

/-- Shifting the bilayers by `j`. -/
theorem G0_shift (c : ℤ → Bool) (j : ℤ) {t t' : ℤ} {g : ℕ} (h : G0 c t t' g) :
    G0 (fun i => c (i + j)) (t - 2 * j) (t' - 2 * j) g := by
  obtain ⟨k, h⟩ := h
  refine ⟨k - j, ?_⟩
  have e : k - j + j = k := by ring
  simp only [e]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact Or.inl ⟨by omega, by omega, h3⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, by omega, by omega, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, by omega, by omega, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, by omega, by omega, h3⟩)))

/-- The mirror image `t ↦ 1 - t` (lower and upper atoms exchanged, the word reversed) carries the layer graph to itself. -/
theorem G0_mirror (c : ℤ → Bool) {t t' : ℤ} {g : ℕ} (h : G0 c t t' g) :
    G0 (fun i => c (-i)) (1 - t') (1 - t) g := by
  obtain ⟨k, h⟩ := h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨-k, Or.inl ⟨by omega, by omega, h3⟩⟩
  · exact ⟨-k - 1, Or.inr (Or.inl ⟨by omega, by omega, h3⟩)⟩
  · refine ⟨-k, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, by omega, by omega, h3⟩)))⟩
    simpa using h0
  · refine ⟨-k, Or.inr (Or.inr (Or.inl ⟨?_, by omega, by omega, h3⟩))⟩
    simpa using h0
  · refine ⟨-k, Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, by omega, by omega, h3⟩)))⟩
    simpa using h0

theorem G_shift (c : ℤ → Bool) (j : ℤ) {t t' : ℤ} {g : ℕ} (h : G c t t' g) :
    G (fun i => c (i + j)) (t - 2 * j) (t' - 2 * j) g :=
  h.imp (G0_shift c j) (G0_shift c j)

theorem G_mirror (c : ℤ → Bool) {t t' : ℤ} {g : ℕ} (h : G c t t' g) :
    G (fun i => c (-i)) (1 - t) (1 - t') g :=
  h.symm.imp (G0_mirror c) (G0_mirror c)

/-- A certificate of the shifted word gives one of the word. -/
theorem Cert_shift (c : ℤ → Bool) (j t0 : ℤ) (d κ : ℤ → ℕ)
    (h : Cert (fun i => c (i + j)) (t0 - 2 * j) d κ) :
    Cert c t0 (fun t => d (t - 2 * j)) (fun t => κ (t - 2 * j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun t t' g hg => h3 _ _ g (G_shift c j hg), fun t ht => ?_⟩
  obtain ⟨t', g, hg, e1, e2⟩ := h4 (t - 2 * j) (by omega)
  refine ⟨t' + 2 * j, g, ?_, ?_, ?_⟩
  · have hs := G_shift (fun i => c (i + j)) (-j) hg
    have e : (fun i => (fun i => c (i + j)) (i + -j)) = c := by
      funext i
      show c (i + -j + j) = c i
      congr 1
      ring
    rw [e] at hs
    have e3 : t' - 2 * -j = t' + 2 * j := by ring
    have e4 : t - 2 * j - 2 * -j = t := by ring
    rwa [e3, e4] at hs
  · have e5 : t' + 2 * j - 2 * j = t' := by ring
    simp only [e5]
    exact e1
  · have e5 : t' + 2 * j - 2 * j = t' := by ring
    simp only [e5]
    exact e2

/-- A certificate of the mirror image gives one of the word. -/
theorem Cert_mirror (c : ℤ → Bool) (t0 : ℤ) (d κ : ℤ → ℕ)
    (h : Cert (fun i => c (-i)) (1 - t0) d κ) :
    Cert c t0 (fun t => d (1 - t)) (fun t => κ (1 - t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun t t' g hg => h3 _ _ g (G_mirror c hg), fun t ht => ?_⟩
  obtain ⟨t', g, hg, e1, e2⟩ := h4 (1 - t) (by omega)
  refine ⟨1 - t', g, ?_, ?_, ?_⟩
  · have hs := G_mirror (fun i => c (-i)) hg
    have e : (fun i => (fun i => c (-i)) (-i)) = c := by
      funext i
      show c (- -i) = c i
      rw [neg_neg]
    rw [e] at hs
    have e4 : 1 - (1 - t) = t := by ring
    rwa [e4] at hs
  · have e5 : 1 - (1 - t') = t' := by ring
    simp only [e5]
    exact e1
  · have e5 : 1 - (1 - t') = t' := by ring
    simp only [e5]
    exact e2

/-! ## Part 2: the table -/

/-- The values `(d, κ)` at three consecutive layers: `x` the upper atoms of bilayer `k - 1`, `y` the lower and `z` the upper
atoms of bilayer `k`. -/
structure St where
  x1 : ℕ
  x2 : ℕ
  y1 : ℕ
  y2 : ℕ
  z1 : ℕ
  z2 : ℕ

/-- `d` at the lower atoms of bilayer `k + 1` (`l`: letter `k` is c). -/
def nL1 (s : St) (l : Bool) : ℕ := if l then min (s.z1 + 1) (s.y1 + 1) else min (s.z1 + 1) (s.x1 + 1)

/-- `κ` at the lower atoms of bilayer `k + 1`. -/
def nL2 (s : St) (l : Bool) : ℕ := if l then min (s.z2 + 1) (s.y2 + 1) else min (s.z2 + 1) (s.x2 + 2)

/-- `d` at the upper atoms of bilayer `k + 1` (`l2`: letter `k + 1` is c). -/
def nU1 (s : St) (l l2 : Bool) : ℕ := if l2 then min (nL1 s l + 1) (s.z1 + 1) else nL1 s l + 1

/-- `κ` at the upper atoms of bilayer `k + 1`. -/
def nU2 (s : St) (l l2 : Bool) : ℕ := if l2 then min (nL2 s l + 2) (s.z2 + 1) else nL2 s l + 2

/-- One bilayer up. -/
def next (s : St) (l l2 : Bool) : St := ⟨s.z1, s.z2, nL1 s l, nL2 s l, nU1 s l l2, nU2 s l l2⟩

/-- The ten forms of the differences (with the letter of the bilayer). -/
def Good (l : Bool) (s : St) : Prop :=
  (l = true ∧ s.x1 + 1 = s.y1 ∧ s.x2 + 1 = s.y2 ∧ s.z1 = s.y1 ∧ s.z2 = s.y2) ∨
  (l = true ∧ s.x1 = s.y1 ∧ s.x2 + 1 = s.y2 ∧ s.z1 + 1 = s.y1 ∧ s.z2 + 2 = s.y2) ∨
  (l = true ∧ s.x1 = s.y1 ∧ s.x2 + 1 = s.y2 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2) ∨
  (l = true ∧ s.x1 = s.y1 ∧ s.x2 = s.y2 + 1 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2) ∨
  (l = true ∧ s.x1 = s.y1 + 1 ∧ s.x2 = s.y2 + 1 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2) ∨
  (l = false ∧ s.x1 + 1 = s.y1 ∧ s.x2 + 1 = s.y2 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2) ∨
  (l = false ∧ s.x1 = s.y1 ∧ s.x2 + 1 = s.y2 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2) ∨
  (l = false ∧ s.x1 = s.y1 ∧ s.x2 = s.y2 + 1 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2) ∨
  (l = false ∧ s.x1 = s.y1 + 1 ∧ s.x2 = s.y2 + 1 ∧ s.z1 + 1 = s.y1 ∧ s.z2 + 2 = s.y2) ∨
  (l = false ∧ s.x1 = s.y1 + 1 ∧ s.x2 = s.y2 + 1 ∧ s.z1 = s.y1 + 1 ∧ s.z2 = s.y2 + 2)

/-- The ten forms are closed under a step (the 20 transitions). -/
theorem good_next (l l2 : Bool) (s : St) (h : Good l s) : Good l2 (next s l l2) := by
  obtain ⟨x1, x2, y1, y2, z1, z2⟩ := s
  simp only [Good] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, h1, h2, h3, h4⟩ := h <;>
    cases l2 <;> simp only [Good, next, nL1, nL2, nU1, nU2] <;> simp <;> omega

/-- The conditions of a certificate on the steps into the next bilayer. `x`, `y`, `z` as in `St`; `L`, `U` the values at the
lower and upper atoms of the next bilayer; `l`, `l2`: the letters of the bilayer and of the next are c. -/
def Facts (l l2 : Bool) (x1 x2 y1 y2 z1 z2 L1 L2 U1 U2 : ℕ) : Prop :=
  (L1 ≤ z1 + 1 ∧ L2 ≤ z2 + 1 ∧ z1 ≤ L1 + 1 ∧ z2 ≤ L2 + 1) ∧
  (l = true → L1 ≤ y1 + 1 ∧ L2 ≤ y2 + 1 ∧ y1 ≤ L1 + 1 ∧ y2 ≤ L2 + 1) ∧
  (l = false → L1 ≤ x1 + 1 ∧ L2 ≤ x2 + 2 ∧ x1 ≤ L1 + 1 ∧ x2 ≤ L2 + 2) ∧
  (U1 ≤ L1 + 1 ∧ U2 ≤ L2 + 2 ∧ L1 ≤ U1 + 1 ∧ L2 ≤ U2 + 2) ∧
  (l2 = true → U1 ≤ z1 + 1 ∧ U2 ≤ z2 + 1 ∧ z1 ≤ U1 + 1 ∧ z2 ≤ U2 + 1) ∧
  ((L1 = z1 + 1 ∧ L2 = z2 + 1) ∨ (l = true ∧ L1 = y1 + 1 ∧ L2 = y2 + 1) ∨ (l = false ∧ L1 = x1 + 1 ∧ L2 = x2 + 2)) ∧
  ((U1 = L1 + 1 ∧ U2 = L2 + 2) ∨ (l2 = true ∧ U1 = z1 + 1 ∧ U2 = z2 + 1))

/-- In each of the ten forms, every step into the next bilayer satisfies the conditions. -/
theorem facts_next (l l2 : Bool) (s : St) (h : Good l s) :
    Facts l l2 s.x1 s.x2 s.y1 s.y2 s.z1 s.z2 (next s l l2).y1 (next s l l2).y2 (next s l l2).z1 (next s l l2).z2 := by
  obtain ⟨x1, x2, y1, y2, z1, z2⟩ := s
  simp only [Good] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, h1, h2, h3, h4⟩ := h <;>
    cases l2 <;> simp only [Facts, next, nL1, nL2, nU1, nU2] <;> simp <;> omega

/-- The values bilayer by bilayer along a word `u : ℕ → Bool` from a first state. -/
def run (u : ℕ → Bool) (s0 : St) : ℕ → St
  | 0 => s0
  | n + 1 => next (run u s0 n) (u n) (u (n + 1))

theorem run_good (u : ℕ → Bool) (s0 : St) (h0 : Good (u 0) s0) (n : ℕ) : Good (u n) (run u s0 n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact good_next _ _ _ ih

theorem run_x1 (u : ℕ → Bool) (s0 : St) (n : ℕ) : (run u s0 (n + 1)).x1 = (run u s0 n).z1 := rfl

theorem run_x2 (u : ℕ → Bool) (s0 : St) (n : ℕ) : (run u s0 (n + 1)).x2 = (run u s0 n).z2 := rfl

theorem run_facts (u : ℕ → Bool) (s0 : St) (h0 : Good (u 0) s0) (n : ℕ) :
    Facts (u n) (u (n + 1)) (run u s0 n).x1 (run u s0 n).x2 (run u s0 n).y1 (run u s0 n).y2 (run u s0 n).z1
      (run u s0 n).z2 (run u s0 (n + 1)).y1 (run u s0 (n + 1)).y2 (run u s0 (n + 1)).z1 (run u s0 (n + 1)).z2 :=
  facts_next _ _ _ (run_good u s0 h0 n)

/-! ## Part 3: the certificate of every stacking -/

/-- The first state going up from the lower atoms of bilayer `0`. -/
def A0 : St := ⟨1, 1, 0, 0, 1, 2⟩

/-- The first state going down from the lower atoms of bilayer `0`, read in the mirror image (`l`: letter `0` is c). -/
def B0 (l : Bool) : St := ⟨if l then 1 else 2, if l then 1 else 3, 1, 2, 0, 0⟩

theorem good_A0 (l : Bool) : Good l A0 := by
  cases l <;> simp [Good, A0]

theorem good_B0 (l : Bool) : Good l (B0 l) := by
  cases l <;> simp [Good, B0]

/-- Going up from layer `0`. -/
def runA (c : ℤ → Bool) : ℕ → St := run (fun n => c (n : ℤ)) A0

/-- Going down from layer `0` (the mirror image going up). -/
def runB (c : ℤ → Bool) : ℕ → St := run (fun n => c (-(n : ℤ))) (B0 (c 0))

/-- `d` at the lower atoms of bilayer `k`, start in layer `0`. -/
def dL (c : ℤ → Bool) (k : ℤ) : ℕ := if 0 ≤ k then (runA c k.toNat).y1 else (runB c (-k).toNat).z1

/-- `κ` at the lower atoms of bilayer `k`, start in layer `0`. -/
def kL (c : ℤ → Bool) (k : ℤ) : ℕ := if 0 ≤ k then (runA c k.toNat).y2 else (runB c (-k).toNat).z2

/-- `d` at the upper atoms of bilayer `k`, start in layer `0`. -/
def dU (c : ℤ → Bool) (k : ℤ) : ℕ := if 0 ≤ k then (runA c k.toNat).z1 else (runB c (-k).toNat).y1

/-- `κ` at the upper atoms of bilayer `k`, start in layer `0`. -/
def kU (c : ℤ → Bool) (k : ℤ) : ℕ := if 0 ≤ k then (runA c k.toNat).z2 else (runB c (-k).toNat).y2

/-- Fewest steps to layer `t` from layer `0`. -/
def d0 (c : ℤ → Bool) (t : ℤ) : ℕ := if t % 2 = 0 then dL c (t / 2) else dU c (t / 2)

/-- Least cost to layer `t` from layer `0`. -/
def k0 (c : ℤ → Bool) (t : ℤ) : ℕ := if t % 2 = 0 then kL c (t / 2) else kU c (t / 2)

theorem d0_L (c : ℤ → Bool) (k : ℤ) : d0 c (2 * k) = dL c k := by
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  simp [d0, h1, h2]

theorem d0_U (c : ℤ → Bool) (k : ℤ) : d0 c (2 * k + 1) = dU c k := by
  have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [d0, h1, h2]

theorem k0_L (c : ℤ → Bool) (k : ℤ) : k0 c (2 * k) = kL c k := by
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  simp [k0, h1, h2]

theorem k0_U (c : ℤ → Bool) (k : ℤ) : k0 c (2 * k + 1) = kU c k := by
  have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [k0, h1, h2]

theorem dL_nat (c : ℤ → Bool) (n : ℕ) : dL c (n : ℤ) = (runA c n).y1 := by simp [dL]

theorem kL_nat (c : ℤ → Bool) (n : ℕ) : kL c (n : ℤ) = (runA c n).y2 := by simp [kL]

theorem dU_nat (c : ℤ → Bool) (n : ℕ) : dU c (n : ℤ) = (runA c n).z1 := by simp [dU]

theorem kU_nat (c : ℤ → Bool) (n : ℕ) : kU c (n : ℤ) = (runA c n).z2 := by simp [kU]

theorem dL_neg (c : ℤ → Bool) (n : ℕ) : dL c (-(n : ℤ)) = (runB c n).z1 := by
  cases n with
  | zero => simp [dL, runA, runB, run, A0, B0]
  | succ m =>
    have h : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
    simp only [dL, ite_eq_right h, neg_neg, Int.toNat_natCast]

theorem kL_neg (c : ℤ → Bool) (n : ℕ) : kL c (-(n : ℤ)) = (runB c n).z2 := by
  cases n with
  | zero => simp [kL, runA, runB, run, A0, B0]
  | succ m =>
    have h : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
    simp only [kL, ite_eq_right h, neg_neg, Int.toNat_natCast]

theorem dU_neg (c : ℤ → Bool) (n : ℕ) : dU c (-(n : ℤ)) = (runB c n).y1 := by
  cases n with
  | zero => simp [dU, runA, runB, run, A0, B0]
  | succ m =>
    have h : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
    simp only [dU, ite_eq_right h, neg_neg, Int.toNat_natCast]

theorem kU_neg (c : ℤ → Bool) (n : ℕ) : kU c (-(n : ℤ)) = (runB c n).y2 := by
  cases n with
  | zero => simp [kU, runA, runB, run, A0, B0]
  | succ m =>
    have h : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
    simp only [kU, ite_eq_right h, neg_neg, Int.toNat_natCast]

/-- The two halves agree where they meet: the upper atoms of bilayer `-1`. -/
theorem dkU_neg_one (c : ℤ → Bool) : dU c (-1) = 1 ∧ kU c (-1) = 1 := by
  have h1 := dU_neg c 1
  have h2 := kU_neg c 1
  simp only [Nat.cast_one] at h1 h2
  rw [h1, h2]
  cases h : c 0 <;> simp [runB, run, next, nL1, nL2, B0, h]

/-- The two halves agree where they meet: the lower atoms of bilayer `1`. -/
theorem dkL_one (c : ℤ → Bool) : dL c 1 = (B0 (c 0)).x1 ∧ kL c 1 = (B0 (c 0)).x2 := by
  have h1 := dL_nat c 1
  have h2 := kL_nat c 1
  simp only [Nat.cast_one] at h1 h2
  rw [h1, h2]
  cases h : c 0 <;> simp [runA, run, next, nL1, nL2, A0, B0, h]

theorem xA (c : ℤ → Bool) (n : ℕ) :
    dU c ((n : ℤ) - 1) = (runA c n).x1 ∧ kU c ((n : ℤ) - 1) = (runA c n).x2 := by
  cases n with
  | zero =>
    have h := dkU_neg_one c
    simpa [runA, run, A0] using h
  | succ m =>
    have e : (((m + 1 : ℕ) : ℤ)) - 1 = (m : ℤ) := by push_cast; ring
    rw [e, dU_nat, kU_nat]
    exact ⟨rfl, rfl⟩

theorem xB (c : ℤ → Bool) (n : ℕ) :
    dL c (-(n : ℤ) + 1) = (runB c n).x1 ∧ kL c (-(n : ℤ) + 1) = (runB c n).x2 := by
  cases n with
  | zero =>
    have h := dkL_one c
    simpa [runB, run] using h
  | succ m =>
    have e : -(((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by push_cast; ring
    rw [e, dL_neg, kL_neg]
    exact ⟨rfl, rfl⟩

/-- The conditions on the steps into bilayer `k + 1`, `k ≥ 0`. -/
theorem up_facts (c : ℤ → Bool) (k : ℤ) (hk : 0 ≤ k) :
    Facts (c k) (c (k + 1)) (dU c (k - 1)) (kU c (k - 1)) (dL c k) (kL c k) (dU c k) (kU c k)
      (dL c (k + 1)) (kL c (k + 1)) (dU c (k + 1)) (kU c (k + 1)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have h := run_facts (fun n => c (n : ℤ)) A0 (good_A0 _) n
  have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, (xA c n).1, (xA c n).2, dL_nat, kL_nat, dU_nat, kU_nat, dL_nat, kL_nat, dU_nat, kU_nat]
  exact h

/-- The conditions on the steps into bilayer `m - 1`, `m ≤ 0` (the mirror image of `up_facts`). -/
theorem down_facts (c : ℤ → Bool) (m : ℤ) (hm : m ≤ 0) :
    Facts (c m) (c (m - 1)) (dL c (m + 1)) (kL c (m + 1)) (dU c m) (kU c m) (dL c m) (kL c m)
      (dU c (m - 1)) (kU c (m - 1)) (dL c (m - 1)) (kL c (m - 1)) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
  obtain rfl : m = -(n : ℤ) := by omega
  have h0 : Good ((fun n : ℕ => c (-(n : ℤ))) 0) (B0 (c 0)) := by
    simpa using good_B0 (c 0)
  have h := run_facts (fun n => c (-(n : ℤ))) (B0 (c 0)) h0 n
  have e : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, (xB c n).1, (xB c n).2, dU_neg, kU_neg, dL_neg, kL_neg, dU_neg, kU_neg, dL_neg, kL_neg]
  exact h

theorem dk_zero (c : ℤ → Bool) : dL c 0 = 0 ∧ kL c 0 = 0 ∧ dU c 0 = 1 ∧ kU c 0 = 2 := by
  simp [dL, kL, dU, kU, runA, run, A0]

/-- Every step changes `d0` by at most `1` and `k0` by at most its cost (both directions). -/
theorem lip_zero (c : ℤ → Bool) {t t' : ℤ} {g : ℕ} (h : G0 c t t' g) :
    (d0 c t' ≤ d0 c t + 1 ∧ k0 c t' ≤ k0 c t + g) ∧ (d0 c t ≤ d0 c t' + 1 ∧ k0 c t ≤ k0 c t' + g) := by
  obtain ⟨k, h⟩ := h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
  · -- the vertical bond of bilayer k
    simp only [d0_L, d0_U, k0_L, k0_U]
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have h := down_facts c (k + 1) (by omega)
      rw [show k + 1 - 1 = k by ring] at h
      obtain ⟨-, -, -, h4, -⟩ := h
      omega
    · subst hk
      have := dk_zero c
      omega
    · have h := up_facts c (k - 1) (by omega)
      rw [show k - 1 + 1 = k by ring] at h
      obtain ⟨-, -, -, h4, -⟩ := h
      omega
  · -- the slanted bond above bilayer k
    simp only [d0_L, d0_U, k0_L, k0_U]
    rcases lt_or_ge k 0 with hk | hk
    · have h := down_facts c (k + 1) (by omega)
      rw [show k + 1 - 1 = k by ring] at h
      obtain ⟨h1, -⟩ := h
      omega
    · obtain ⟨h1, -⟩ := up_facts c k hk
      omega
  · -- the c-step between the lower atoms of bilayers k, k + 1
    simp only [d0_L, d0_U, k0_L, k0_U]
    rcases lt_or_ge k 0 with hk | hk
    · have h := down_facts c (k + 1) (by omega)
      rw [show k + 1 - 1 = k by ring] at h
      obtain ⟨-, -, -, -, h5, -⟩ := h
      have := h5 h0
      omega
    · obtain ⟨-, h2, -⟩ := up_facts c k hk
      have := h2 h0
      omega
  · -- the c-step between the upper atoms of bilayers k - 1, k
    simp only [d0_L, d0_U, k0_L, k0_U]
    rcases lt_or_ge 0 k with hk | hk
    · have h := up_facts c (k - 1) (by omega)
      rw [show k - 1 + 1 = k by ring] at h
      obtain ⟨-, -, -, -, h5, -⟩ := h
      have := h5 h0
      omega
    · obtain ⟨-, h2, -⟩ := down_facts c k hk
      have := h2 h0
      omega
  · -- the h-step from the upper atoms of bilayer k - 1 to the lower atoms of bilayer k + 1
    simp only [d0_L, d0_U, k0_L, k0_U]
    rcases lt_or_ge k 0 with hk | hk
    · obtain ⟨-, -, h3, -⟩ := down_facts c k (by omega)
      have := h3 h0
      omega
    · obtain ⟨-, -, h3, -⟩ := up_facts c k hk
      have := h3 h0
      omega

/-- **The certificate for the start in layer `0`** (a lower atom), for every word. -/
theorem cert_zero (c : ℤ → Bool) : Cert c 0 (d0 c) (k0 c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := d0_L c 0
    rw [mul_zero] at h
    rw [h, (dk_zero c).1]
  · have h := k0_L c 0
    rw [mul_zero] at h
    rw [h, (dk_zero c).2.1]
  · intro t t' g h
    rcases h with h | h
    · exact (lip_zero c h).1
    · exact (lip_zero c h).2
  · intro t ht
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' t
    · -- the lower atoms of bilayer k, k ≠ 0
      rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hk | hk
      · have h := down_facts c (k + 1) (by omega)
        rw [show k + 1 - 1 = k by ring] at h
        obtain ⟨-, -, -, -, -, -, h7⟩ := h
        rcases h7 with ⟨e1, e2⟩ | ⟨hc, e1, e2⟩
        · exact ⟨2 * k + 1, 2, Or.inr ⟨k, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k + 1), 1, Or.inr ⟨k, Or.inr (Or.inr (Or.inl ⟨hc, rfl, rfl, rfl⟩))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
      · have h := up_facts c (k - 1) (by omega)
        rw [show k - 1 + 1 = k by ring] at h
        obtain ⟨-, -, -, -, -, h6, -⟩ := h
        rcases h6 with ⟨e1, e2⟩ | ⟨hc, e1, e2⟩ | ⟨hc, e1, e2⟩
        · exact ⟨2 * (k - 1) + 1, 1, Or.inl ⟨k - 1, Or.inr (Or.inl ⟨rfl, by ring, rfl⟩)⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k - 1), 1, Or.inl ⟨k - 1, Or.inr (Or.inr (Or.inl ⟨hc, rfl, by ring, rfl⟩))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k - 1 - 1) + 1, 2,
            Or.inl ⟨k - 1, Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, rfl, by ring, rfl⟩)))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
    · -- the upper atoms of bilayer k
      rcases lt_trichotomy k 0 with hk | hk | hk
      · have h := down_facts c (k + 1) (by omega)
        rw [show k + 1 - 1 = k by ring] at h
        obtain ⟨-, -, -, -, -, h6, -⟩ := h
        rcases h6 with ⟨e1, e2⟩ | ⟨hc, e1, e2⟩ | ⟨hc, e1, e2⟩
        · exact ⟨2 * (k + 1), 1, Or.inr ⟨k, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k + 1) + 1, 1, Or.inr ⟨k + 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, by ring, rfl, rfl⟩)))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k + 1 + 1), 2,
            Or.inr ⟨k + 1, Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, by ring, rfl, rfl⟩)))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
      · subst hk
        have := dk_zero c
        exact ⟨2 * 0, 2, Or.inl ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
      · have h := up_facts c (k - 1) (by omega)
        rw [show k - 1 + 1 = k by ring] at h
        obtain ⟨-, -, -, -, -, -, h7⟩ := h
        rcases h7 with ⟨e1, e2⟩ | ⟨hc, e1, e2⟩
        · exact ⟨2 * k, 2, Or.inl ⟨k, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩
        · exact ⟨2 * (k - 1) + 1, 1, Or.inl ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, rfl, rfl, rfl⟩)))⟩,
            by simp only [d0_L, d0_U, k0_L, k0_U]; omega⟩

/-- Fewest steps to layer `t` from layer `t0`, in the word `c` (`c k`: letter `k` is c). For a lower atom (`t0` even) the
bilayers are shifted to put it in layer `0`; for an upper atom the mirror image is taken first. -/
def arriveC (c : ℤ → Bool) (t0 t : ℤ) : ℕ :=
  if t0 % 2 = 0 then d0 (fun i => c (i + t0 / 2)) (t - t0) else d0 (fun i => c (t0 / 2 - i)) (t0 - t)

/-- Least cost (cost = 2 − size, summed over the steps) of a walk to layer `t` from layer `t0`, in the word `c`. -/
def costC (c : ℤ → Bool) (t0 t : ℤ) : ℕ :=
  if t0 % 2 = 0 then k0 (fun i => c (i + t0 / 2)) (t - t0) else k0 (fun i => c (t0 / 2 - i)) (t0 - t)

/-- **The certificate of every word and every start.** -/
theorem cert_all (c : ℤ → Bool) (t0 : ℤ) : Cert c t0 (arriveC c t0) (costC c t0) := by
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' t0
  · have h := Cert_shift c j (2 * j) _ _ (by rw [sub_self]; exact cert_zero (fun i => c (i + j)))
    have h1 : (2 * j) % 2 = 0 := by omega
    have h2 : (2 * j) / 2 = j := by omega
    have ed : arriveC c (2 * j) = fun t => d0 (fun i => c (i + j)) (t - 2 * j) := by
      funext t
      simp [arriveC, h1, h2]
    have ek : costC c (2 * j) = fun t => k0 (fun i => c (i + j)) (t - 2 * j) := by
      funext t
      simp [costC, h1, h2]
    rw [ed, ek]
    exact h
  · have hz := cert_zero (fun i => (fun i => c (-i)) (i + -j))
    have hs := Cert_shift (fun i => c (-i)) (-j) (1 - (2 * j + 1)) _ _
      (by rw [show 1 - (2 * j + 1) - 2 * -j = 0 by ring]; exact hz)
    have h := Cert_mirror c (2 * j + 1) _ _ hs
    have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have ec : (fun i => (fun i => c (-i)) (i + -j)) = fun i => c (j - i) := by
      funext i
      show c (-(i + -j)) = c (j - i)
      congr 1
      ring
    have ed : arriveC c (2 * j + 1) = fun t => d0 (fun i => (fun i => c (-i)) (i + -j)) (1 - t - 2 * -j) := by
      funext t
      rw [ec]
      simp only [arriveC, ite_eq_right h1, h2]
      congr 1
      ring
    have ek : costC c (2 * j + 1) = fun t => k0 (fun i => (fun i => c (-i)) (i + -j)) (1 - t - 2 * -j) := by
      funext t
      rw [ec]
      simp only [costC, ite_eq_right h1, h2]
      congr 1
      ring
    rw [ed, ek]
    exact h

/-! ## Part 4: the 3 sigma law of every stacking -/

/-- Letter `k` of the stacking with Hägg signs `e` is c (the sign is kept), not h (the sign turns). -/
def isC (e : ℤ → Bool) (k : ℤ) : Bool := decide (e k = e (k - 1))

/-- Fewest steps from an atom of layer `t0` to layer `t` in the cell-contact network of the stacking `e`. -/
def arrive (e : ℤ → Bool) (t0 t : ℤ) : ℕ := arriveC (isC e) t0 t

/-- Least cost of a walk from an atom of layer `t0` to layer `t` (cost of a step = 2 − size). -/
def cost (e : ℤ → Bool) (t0 t : ℤ) : ℕ := costC (isC e) t0 t

/-- A step of the network that leaves the layer is a step of the layer graph, cost = 2 − size. -/
theorem bond_G (e : ℤ → Bool) {t t' : ℤ} {a b : ℕ} (h : Bond e t t' a b) :
    ∃ g, G (isC e) t t' g ∧ a + b + g = 2 := by
  cases h with
  | vertUp k => exact ⟨2, Or.inl ⟨k, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  | vertDn k => exact ⟨2, Or.inr ⟨k, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  | bondUp k =>
    exact ⟨1, Or.inl ⟨k, Or.inr (Or.inl ⟨rfl, by ring, rfl⟩)⟩, by have := up_size (e k); omega⟩
  | bondDn k =>
    exact ⟨1, Or.inr ⟨k, Or.inr (Or.inl ⟨rfl, by ring, rfl⟩)⟩, by have := up_size (e k); omega⟩
  | cLowUp k h =>
    exact ⟨1, Or.inl ⟨k, Or.inr (Or.inr (Or.inl ⟨by simp [isC, h], rfl, by ring, rfl⟩))⟩,
      by have := up_size (e k); omega⟩
  | cLowDn k h =>
    exact ⟨1, Or.inr ⟨k, Or.inr (Or.inr (Or.inl ⟨by simp [isC, h], rfl, by ring, rfl⟩))⟩,
      by have := up_size (e k); omega⟩
  | cUppUp k h =>
    exact ⟨1, Or.inl ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [isC, h], by ring, rfl, rfl⟩)))⟩,
      by have := up_size (e k); omega⟩
  | cUppDn k h =>
    exact ⟨1, Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [isC, h], by ring, rfl, rfl⟩)))⟩,
      by have := up_size (e k); omega⟩
  | hUp k h =>
    exact ⟨2, Or.inl ⟨k, Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [isC, h], by ring, by ring, rfl⟩)))⟩, rfl⟩
  | hDn k h =>
    exact ⟨2, Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [isC, h], by ring, by ring, rfl⟩)))⟩, rfl⟩

/-- A step of the layer graph is a step of the network, size = 2 − cost. -/
theorem G_bond (e : ℤ → Bool) {t t' : ℤ} {g : ℕ} (h : G (isC e) t t' g) :
    ∃ a b, Bond e t t' a b ∧ a + b + g = 2 := by
  rcases h with ⟨k, h⟩ | ⟨k, h⟩
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
    · exact ⟨0, 0, Bond.vertUp k, rfl⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨_, _, Bond.bondUp k, by have := up_size (e k); omega⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨_, _, Bond.cLowUp k (by simpa [isC] using h0), by have := up_size (e k); omega⟩
    · rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring]
      exact ⟨_, _, Bond.cUppUp k (by simpa [isC] using h0), by have := up_size (e k); omega⟩
    · rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨0, 0, Bond.hUp k (by simpa [isC] using h0), rfl⟩
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
    · exact ⟨0, 0, Bond.vertDn k, rfl⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨_, _, Bond.bondDn k, by have := up_size (e k); omega⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨_, _, Bond.cLowDn k (by simpa [isC] using h0), by have := up_size (e k); omega⟩
    · rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring]
      exact ⟨_, _, Bond.cUppDn k (by simpa [isC] using h0), by have := up_size (e k); omega⟩
    · rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨0, 0, Bond.hDn k (by simpa [isC] using h0), rfl⟩

/-- **The certificate exists for every stacking and every start**: `arrive`, `cost` satisfy the three hypotheses of
`CellContact.ball_of_certificate`. -/
theorem certificate (e : ℤ → Bool) (t0 : ℤ) :
    arrive e t0 t0 = 0 ∧ cost e t0 t0 = 0 ∧
    (∀ t t' a b, Edge e t t' a b → arrive e t0 t' ≤ arrive e t0 t + 1) ∧
    (∀ t t' a b, Edge e t t' a b → cost e t0 t' + (a + b) ≤ cost e t0 t + 2) ∧
    (∀ t, t ≠ t0 → ∃ t' a b, Edge e t' t a b ∧ arrive e t0 t = arrive e t0 t' + 1 ∧
      cost e t0 t + (a + b) = cost e t0 t' + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := cert_all (isC e) t0
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro t t' a b h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact Nat.le_succ _
    · obtain ⟨g, hg, -⟩ := bond_G e h
      exact (h3 t t' g hg).1
  · intro t t' a b h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact le_rfl
    · obtain ⟨g, hg, hs⟩ := bond_G e h
      have := (h3 t t' g hg).2
      unfold cost
      omega
  · intro t ht
    obtain ⟨t', g, hg, e1, e2⟩ := h4 t ht
    obtain ⟨a, b, hb, hs⟩ := G_bond e hg
    refine ⟨t', a, b, Or.inr hb, e1, ?_⟩
    unfold cost
    omega

/-- **The 3 sigma law, for every c/h stacking, every start and every layer, with no hypothesis.** No atom of layer `t` is
within `n < arrive e t0 t` steps of the atom at `0` of layer `t0`; for `n ≥ arrive e t0 t` the atoms of layer `t` within `n`
steps are the hexagon `S Tri negTri p q` with `p + q = 2n - cost e t0 t` and `p - q = w e t - w e t0`, and their number is
`T_{p+q+1} + pq`. -/
theorem three_sigma (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) :
    (n < arrive e t0 t → ∀ x, ¬ Within e t0 n t x) ∧
    (arrive e t0 t ≤ n → ∃ p q, p + q + cost e t0 t = 2 * n ∧ (p : ℤ) - q = w e t - w e t0 ∧
      {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧
      Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := certificate e t0
  exact ball_of_certificate e (arrive e t0) (cost e t0) t0 h1 h2 h3 h4 h5 n t

/-- `arrive e t0 t ≤ n` exactly when some atom of layer `t` is within `n` steps: `arrive` is the number of steps at which the
layer is first reached. -/
theorem arrive_iff (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) :
    arrive e t0 t ≤ n ↔ ∃ x, Within e t0 n t x := by
  have h := three_sigma e t0 n t
  constructor
  · intro hn
    obtain ⟨p, q, -, -, hset, -⟩ := h.2 hn
    have hne : (S Tri negTri p q).Nonempty := by
      rw [← Finset.card_pos]
      have h2 := two_mul_card_S p q
      have h3 : 0 < (p + q + 1) * (p + q + 2) := by positivity
      omega
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    have : x ∈ {x | Within e t0 n t x} := by
      rw [hset]
      exact hx
    exact this
  · rintro ⟨x, hx⟩
    by_contra hlt
    exact h.1 (by omega) x hx

/-- The 3 sigma law with the two numbers under `∃`: for every stacking, start and layer there are `d` and `κ` such that
the layer is reached exactly from step `d` on, and from then on the atoms within `n` steps are the hexagon `S Tri negTri p q`
with `p + q = 2n - κ` and `p - q = w t - w t0` (the signed Hägg potential difference between the start layer and layer `t`);
its number of atoms, `T_{p+q+1} + pq`, uses both. -/
theorem three_sigma_layer (e : ℤ → Bool) (t0 t : ℤ) :
    ∃ d κ : ℕ, ∀ n : ℕ,
      (n < d → ∀ x, ¬ Within e t0 n t x) ∧
      (d ≤ n → ∃ p q, p + q + κ = 2 * n ∧ (p : ℤ) - q = w e t - w e t0 ∧
        {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧
        Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q) :=
  ⟨arrive e t0 t, cost e t0 t, fun n => three_sigma e t0 n t⟩

/-! ## Part 5: the count of the atoms within `n` contact steps -/

theorem edge_span (e : ℤ → Bool) {t t' : ℤ} {a b : ℕ} (h : Edge e t t' a b) : t' ≤ t + 3 ∧ t ≤ t' + 3 := by
  rcases h with ⟨rfl, -, -⟩ | h
  · omega
  · cases h <;> omega

theorem path_span (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path (Edge e) t0 n t p q) :
    t ≤ t0 + 3 * n ∧ t0 ≤ t + 3 * n := by
  induction h with
  | zero => simp
  | step _ he ih =>
    have := edge_span e he
    push_cast
    omega

/-- A layer reached within `n` steps is at most `3n` layers away. -/
theorem arrive_span (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} (h : arrive e t0 t ≤ n) :
    t0 - 3 * n ≤ t ∧ t ≤ t0 + 3 * n := by
  obtain ⟨x, hx⟩ := (arrive_iff e t0 n t).mp h
  obtain ⟨p, q, hp, -⟩ := (reach_iff Tri negTri (Edge e) t0 n t x).mp ((within_iff e t0 n t x).mp hx)
  have := path_span e t0 hp
  omega

/-- The layers reached within `n` steps. -/
def Lay (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Finset ℤ :=
  (Icc (t0 - 3 * n) (t0 + 3 * n)).filter (fun t => arrive e t0 t ≤ n)

/-- The layers first reached at step `m`. -/
def New (e : ℤ → Bool) (t0 : ℤ) (m : ℕ) : Finset ℤ :=
  (Icc (t0 - 3 * m) (t0 + 3 * m)).filter (fun t => arrive e t0 t = m)

theorem mem_Lay (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : t ∈ Lay e t0 n ↔ arrive e t0 t ≤ n := by
  simp only [Lay, mem_filter, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨arrive_span e t0 h, h⟩⟩

theorem mem_New (e : ℤ → Bool) (t0 : ℤ) (m : ℕ) (t : ℤ) : t ∈ New e t0 m ↔ arrive e t0 t = m := by
  simp only [New, mem_filter, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨arrive_span e t0 (le_of_eq h), h⟩⟩

/-- The side `p` of the hexagon of layer `t` at step `n`: `p + q = 2n - cost`, `p - q = w e t - w e t0`. -/
def hexP (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : ℕ :=
  (((2 * n - cost e t0 t : ℕ) : ℤ) + (w e t - w e t0)).toNat / 2

/-- The side `q` of the hexagon of layer `t` at step `n`. -/
def hexQ (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : ℕ :=
  (((2 * n - cost e t0 t : ℕ) : ℤ) - (w e t - w e t0)).toNat / 2

theorem hex_spec (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : arrive e t0 t ≤ n) :
    hexP e t0 n t + hexQ e t0 n t + cost e t0 t = 2 * n ∧
    (hexP e t0 n t : ℤ) - hexQ e t0 n t = w e t - w e t0 ∧
    {x | Within e t0 n t x} = ↑(S Tri negTri (hexP e t0 n t) (hexQ e t0 n t)) := by
  obtain ⟨p, q, h1, h2, h3, -⟩ := (three_sigma e t0 n t).2 h
  have hp : hexP e t0 n t = p := by
    unfold hexP
    omega
  have hq : hexQ e t0 n t = q := by
    unfold hexQ
    omega
  rw [hp, hq]
  exact ⟨h1, h2, h3⟩

/-- The atoms of layer `t` within `n` steps, as a finite set. -/
def ballLayer (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : Finset (ℤ × ℤ) :=
  if arrive e t0 t ≤ n then S Tri negTri (hexP e t0 n t) (hexQ e t0 n t) else ∅

theorem mem_ballLayer (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : ℤ × ℤ) :
    x ∈ ballLayer e t0 n t ↔ Within e t0 n t x := by
  unfold ballLayer
  by_cases h : arrive e t0 t ≤ n
  · rw [ite_eq_left h]
    have h3 := (hex_spec e t0 n t h).2.2
    constructor
    · intro hx
      have : x ∈ {x | Within e t0 n t x} := by
        rw [h3]
        exact hx
      exact this
    · intro hx
      have : x ∈ {x | Within e t0 n t x} := hx
      rw [h3] at this
      exact this
  · rw [ite_eq_right h]
    constructor
    · intro hx
      simp at hx
    · intro hx
      exact absurd hx ((three_sigma e t0 n t).1 (by omega) x)

theorem card_ballLayer (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : arrive e t0 t ≤ n) :
    (ballLayer e t0 n t).card =
      (hexP e t0 n t + hexQ e t0 n t + 1) * (hexP e t0 n t + hexQ e t0 n t + 2) / 2 + hexP e t0 n t * hexQ e t0 n t := by
  unfold ballLayer
  rw [ite_eq_left h, card_S]

/-- The atoms of a stacking: the atom at `x` of layer `t` is the pair `(t, x)`. `Ball e t0 n`: the atoms within `n` contact
steps of the atom at `0` of layer `t0`. -/
def Ball (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Set (ℤ × ℤ × ℤ) := {a | Within e t0 n a.1 a.2}

/-- The same as a finite set, layer by layer. -/
def ballFin (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Lay e t0 n).sigma (fun t => ballLayer e t0 n t)).map (Equiv.sigmaEquivProd ℤ (ℤ × ℤ)).toEmbedding

theorem Ball_eq (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Ball e t0 n = ↑(ballFin e t0 n) := by
  ext ⟨t, x⟩
  rw [Finset.mem_coe]
  constructor
  · intro h
    have hw : Within e t0 n t x := h
    exact Finset.mem_map.mpr ⟨⟨t, x⟩,
      Finset.mem_sigma.mpr ⟨(mem_Lay e t0 n t).mpr ((arrive_iff e t0 n t).mpr ⟨x, hw⟩),
        (mem_ballLayer e t0 n t x).mpr hw⟩, rfl⟩
  · intro h
    obtain ⟨⟨t', x'⟩, hs, heq⟩ := Finset.mem_map.mp h
    have h1 : t' = t := congrArg Prod.fst heq
    have h2 : x' = x := congrArg Prod.snd heq
    subst h1
    subst h2
    exact (mem_ballLayer e t0 n t' x').mp (Finset.mem_sigma.mp hs).2

theorem Ball_finite (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : (Ball e t0 n).Finite := by
  rw [Ball_eq]
  exact Finset.finite_toSet _

theorem Ball_mono (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Ball e t0 n ⊆ Ball e t0 (n + 1) :=
  fun a ha => within_mono e t0 (Nat.le_succ n) a.1 a.2 ha

theorem ncard_Ball (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    (Ball e t0 n).ncard = ∑ t ∈ Lay e t0 n, (ballLayer e t0 n t).card := by
  rw [Ball_eq, Set.ncard_coe_finset, ballFin, Finset.card_map, Finset.card_sigma]

/-- **The number of atoms within `n` contact steps**: the sum over the layers reached of the hexagon counts
`T_{p+q+1} + pq`, `p + q = 2n - cost`, `p - q = w e t - w e t0`. -/
theorem ball_count (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    (Ball e t0 n).ncard = ∑ t ∈ Lay e t0 n,
      ((hexP e t0 n t + hexQ e t0 n t + 1) * (hexP e t0 n t + hexQ e t0 n t + 2) / 2 + hexP e t0 n t * hexQ e t0 n t) := by
  rw [ncard_Ball]
  exact Finset.sum_congr rfl (fun t ht => card_ballLayer e t0 n t ((mem_Lay e t0 n t).mp ht))

/-- The hexagon count of a layer in `n`, the cost `κ` and the Hägg sum `w`:
`4 · count = 4 (3n² + 3n + 1) - 12 n κ + 3 κ (κ - 2) - w²`. -/
theorem four_card_ballLayer (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : arrive e t0 t ≤ n) :
    4 * ((ballLayer e t0 n t).card : ℤ) =
      4 * (3 * (n : ℤ) ^ 2 + 3 * n + 1) - 12 * n * (cost e t0 t : ℤ) +
        (3 * (cost e t0 t : ℤ) * ((cost e t0 t : ℤ) - 2) - (w e t - w e t0) ^ 2) := by
  obtain ⟨h1, h2, -⟩ := hex_spec e t0 n t h
  have hc : (ballLayer e t0 n t).card = (S Tri negTri (hexP e t0 n t) (hexQ e t0 n t)).card := by
    unfold ballLayer
    rw [ite_eq_left h]
  have h3 := two_mul_card_S (hexP e t0 n t) (hexQ e t0 n t)
  rw [hc, ← h2]
  generalize hexP e t0 n t = P at *
  generalize hexQ e t0 n t = Q at *
  generalize cost e t0 t = κ at *
  generalize (S Tri negTri P Q).card = C at *
  have h1' : (P : ℤ) + Q + κ = 2 * n := by exact_mod_cast h1
  have h3' : (2 : ℤ) * C = ((P : ℤ) + Q + 1) * ((P : ℤ) + Q + 2) + 2 * ((P : ℤ) * Q) := by exact_mod_cast h3
  linear_combination 2 * h3' + (6 * (n : ℤ) + 3 * ((P : ℤ) + Q) - 3 * κ + 6) * h1'

/-- **Proposition 5, the formula.** `B(n) = (3n² + 3n + 1) N(n) - 3n K(n) + Q(n)/4` (stated times 4): over the layers reached
within `n` steps, `N` is their number, `K` the sum of the costs and `Q` the sum of `3κ(κ - 2) - w²`. -/
theorem ball_total (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    4 * ((Ball e t0 n).ncard : ℤ) =
      4 * (3 * (n : ℤ) ^ 2 + 3 * n + 1) * ((Lay e t0 n).card : ℤ) - 12 * n * ∑ t ∈ Lay e t0 n, (cost e t0 t : ℤ) +
        ∑ t ∈ Lay e t0 n, (3 * (cost e t0 t : ℤ) * ((cost e t0 t : ℤ) - 2) - (w e t - w e t0) ^ 2) := by
  rw [ncard_Ball]
  push_cast
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun t ht => four_card_ballLayer e t0 n t ((mem_Lay e t0 n t).mp ht)),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
  simp only [nsmul_eq_mul]
  ring

/-- The layers reached within `n + 1` steps: those first reached at step `n + 1` and those reached within `n` steps. -/
theorem Lay_succ (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Lay e t0 (n + 1) = New e t0 (n + 1) ∪ Lay e t0 n := by
  ext t
  rw [mem_union, mem_Lay, mem_New, mem_Lay]
  omega

theorem disjoint_New_Lay (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : Disjoint (New e t0 (n + 1)) (Lay e t0 n) := by
  refine Finset.disjoint_left.mpr (fun t h1 h2 => ?_)
  rw [mem_New] at h1
  rw [mem_Lay] at h2
  omega

/-- A layer already reached gains `3 (2 (n + 1) - cost)` atoms at step `n + 1`. -/
theorem card_ballLayer_succ (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : arrive e t0 t ≤ n) :
    (ballLayer e t0 (n + 1) t).card = (ballLayer e t0 n t).card + 3 * (2 * (n + 1) - cost e t0 t) := by
  obtain ⟨h1, h2, -⟩ := hex_spec e t0 n t h
  obtain ⟨g1, g2, -⟩ := hex_spec e t0 (n + 1) t (by omega)
  have hp : hexP e t0 (n + 1) t = hexP e t0 n t + 1 := by omega
  have hq : hexQ e t0 (n + 1) t = hexQ e t0 n t + 1 := by omega
  unfold ballLayer
  rw [ite_eq_left h, ite_eq_left (show arrive e t0 t ≤ n + 1 by omega), hp, hq, card_S_succ_succ]
  congr 2
  omega

/-- **The cell-contact count** (the corollary of Theorem 4): the number of atoms at contact distance exactly `n + 1` is the
sum of the hexagon counts `T_{p+q+1} + pq` of the layers first reached at step `n + 1` (`p + q = 2(n + 1) - cost`,
`p - q = w e t - w e t0`) and of `3 (2 (n + 1) - cost)` over the layers reached before. -/
theorem count_succ (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    (Ball e t0 (n + 1) \ Ball e t0 n).ncard =
      ∑ t ∈ New e t0 (n + 1),
        ((hexP e t0 (n + 1) t + hexQ e t0 (n + 1) t + 1) * (hexP e t0 (n + 1) t + hexQ e t0 (n + 1) t + 2) / 2 +
          hexP e t0 (n + 1) t * hexQ e t0 (n + 1) t) +
      ∑ t ∈ Lay e t0 n, 3 * (2 * (n + 1) - cost e t0 t) := by
  have hd := Set.ncard_sdiff_add_ncard_of_subset (Ball_mono e t0 n) (Ball_finite e t0 (n + 1))
  have h1 : (Ball e t0 (n + 1)).ncard =
      ∑ t ∈ New e t0 (n + 1), (ballLayer e t0 (n + 1) t).card + ∑ t ∈ Lay e t0 n, (ballLayer e t0 (n + 1) t).card := by
    rw [ncard_Ball, Lay_succ, Finset.sum_union (disjoint_New_Lay e t0 n)]
  have h2 : ∑ t ∈ Lay e t0 n, (ballLayer e t0 (n + 1) t).card =
      ∑ t ∈ Lay e t0 n, (ballLayer e t0 n t).card + ∑ t ∈ Lay e t0 n, 3 * (2 * (n + 1) - cost e t0 t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t ht => card_ballLayer_succ e t0 n t ((mem_Lay e t0 n t).mp ht))
  have h3 : ∑ t ∈ New e t0 (n + 1), (ballLayer e t0 (n + 1) t).card =
      ∑ t ∈ New e t0 (n + 1),
        ((hexP e t0 (n + 1) t + hexQ e t0 (n + 1) t + 1) * (hexP e t0 (n + 1) t + hexQ e t0 (n + 1) t + 2) / 2 +
          hexP e t0 (n + 1) t * hexQ e t0 (n + 1) t) :=
    Finset.sum_congr rfl (fun t ht => card_ballLayer e t0 (n + 1) t (le_of_eq ((mem_New e t0 (n + 1) t).mp ht)))
  have h4 := ncard_Ball e t0 n
  omega

/-- The only atom within `0` steps is the starting atom. -/
theorem ncard_Ball_zero (e : ℤ → Bool) (t0 : ℤ) : (Ball e t0 0).ncard = 1 := by
  have h : Ball e t0 0 = {(t0, 0)} := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨m, hm, hw⟩
      obtain rfl : m = 0 := by omega
      cases hw
      rfl
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨0, le_rfl, Walk.zero⟩
  rw [h, Set.ncard_singleton]

/-! ## Part 6: when two atoms touch alike (Proposition 5, the sufficient criterion) -/

theorem sum_Lay (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (f : ℤ → ℤ) :
    ∑ t ∈ Lay e t0 n, f t = ∑ m ∈ range (n + 1), ∑ t ∈ New e t0 m, f t := by
  induction n with
  | zero =>
    have h : Lay e t0 0 = New e t0 0 := by
      ext t
      rw [mem_Lay, mem_New]
      omega
    simp [h]
  | succ n ih =>
    rw [Lay_succ, Finset.sum_union (disjoint_New_Lay e t0 n), ih, Finset.sum_range_succ _ (n + 1)]
    ring

/-- **Proposition 5, the criterion.** If at every arrival step `m` two atoms have the same number of layers first reached,
the same sum of their costs and the same sum of `3κ(κ - 2) - w²`, then they have the same number of atoms within `n` contact
steps for every `n`. -/
theorem ball_eq_of_sums (e e' : ℤ → Bool) (t0 t0' : ℤ)
    (hN : ∀ m, (New e t0 m).card = (New e' t0' m).card)
    (hK : ∀ m, ∑ t ∈ New e t0 m, (cost e t0 t : ℤ) = ∑ t ∈ New e' t0' m, (cost e' t0' t : ℤ))
    (hQ : ∀ m, ∑ t ∈ New e t0 m, (3 * (cost e t0 t : ℤ) * ((cost e t0 t : ℤ) - 2) - (w e t - w e t0) ^ 2) =
      ∑ t ∈ New e' t0' m, (3 * (cost e' t0' t : ℤ) * ((cost e' t0' t : ℤ) - 2) - (w e' t - w e' t0') ^ 2))
    (n : ℕ) : (Ball e t0 n).ncard = (Ball e' t0' n).ncard := by
  have h1 := ball_total e t0 n
  have h2 := ball_total e' t0' n
  have cN : ∀ (e : ℤ → Bool) (t0 : ℤ), ((Lay e t0 n).card : ℤ) = ∑ t ∈ Lay e t0 n, (1 : ℤ) := fun e t0 => by simp
  have cN' : ∀ (e : ℤ → Bool) (t0 : ℤ) (m : ℕ), ∑ t ∈ New e t0 m, (1 : ℤ) = ((New e t0 m).card : ℤ) :=
    fun e t0 m => by simp
  rw [cN, sum_Lay, sum_Lay, sum_Lay] at h1 h2
  simp only [cN'] at h1 h2
  simp only [hN, hK, hQ] at h1
  have : (4 : ℤ) * ((Ball e t0 n).ncard : ℤ) = 4 * ((Ball e' t0' n).ncard : ℤ) := by rw [h1, h2]
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) this)

/-- The same criterion for the cell-contact sequences: the same number of atoms at every contact distance. -/
theorem count_eq_of_sums (e e' : ℤ → Bool) (t0 t0' : ℤ)
    (hN : ∀ m, (New e t0 m).card = (New e' t0' m).card)
    (hK : ∀ m, ∑ t ∈ New e t0 m, (cost e t0 t : ℤ) = ∑ t ∈ New e' t0' m, (cost e' t0' t : ℤ))
    (hQ : ∀ m, ∑ t ∈ New e t0 m, (3 * (cost e t0 t : ℤ) * ((cost e t0 t : ℤ) - 2) - (w e t - w e t0) ^ 2) =
      ∑ t ∈ New e' t0' m, (3 * (cost e' t0' t : ℤ) * ((cost e' t0' t : ℤ) - 2) - (w e' t - w e' t0') ^ 2))
    (n : ℕ) : (Ball e t0 (n + 1) \ Ball e t0 n).ncard = (Ball e' t0' (n + 1) \ Ball e' t0' n).ncard := by
  have a1 := Set.ncard_sdiff_add_ncard_of_subset (Ball_mono e t0 n) (Ball_finite e t0 (n + 1))
  have a2 := Set.ncard_sdiff_add_ncard_of_subset (Ball_mono e' t0' n) (Ball_finite e' t0' (n + 1))
  have b1 := ball_eq_of_sums e e' t0 t0' hN hK hQ n
  have b2 := ball_eq_of_sums e e' t0 t0' hN hK hQ (n + 1)
  omega

/-! ## Part 7: the exact condition in the sums of the arrival steps -/

/-- The number of layers first reached at step `m`. -/
def Nm (e : ℤ → Bool) (t0 : ℤ) (m : ℕ) : ℤ := ((New e t0 m).card : ℤ)

/-- The sum of the costs of the layers first reached at step `m`. -/
def Km (e : ℤ → Bool) (t0 : ℤ) (m : ℕ) : ℤ := ∑ t ∈ New e t0 m, (cost e t0 t : ℤ)

/-- The sum of `3κ(κ - 2) - w²` over the layers first reached at step `m`. -/
def Qm (e : ℤ → Bool) (t0 : ℤ) (m : ℕ) : ℤ :=
  ∑ t ∈ New e t0 m, (3 * (cost e t0 t : ℤ) * ((cost e t0 t : ℤ) - 2) - (w e t - w e t0) ^ 2)

/-- Proposition 5 in the sums of the arrival steps. -/
theorem ball_total_arrival (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    4 * ((Ball e t0 n).ncard : ℤ) =
      4 * (3 * (n : ℤ) ^ 2 + 3 * n + 1) * ∑ m ∈ range (n + 1), Nm e t0 m - 12 * n * ∑ m ∈ range (n + 1), Km e t0 m +
        ∑ m ∈ range (n + 1), Qm e t0 m := by
  have h1 := ball_total e t0 n
  have cN : ((Lay e t0 n).card : ℤ) = ∑ t ∈ Lay e t0 n, (1 : ℤ) := by simp
  rw [cN, sum_Lay, sum_Lay, sum_Lay] at h1
  rw [h1]
  simp [Nm, Km, Qm]

/-- The number of atoms at contact distance exactly `n + 1`, times 4, written in the sums of the arrival steps:
the layers first reached at step `n + 1` give `4 (3(n+1)² + 3(n+1) + 1) N - 12 (n+1) K + Q`, the layers reached before give
`24 (n+1)` each, less `12` times their costs. -/
def arrivalForm (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) : ℤ :=
  4 * (3 * ((n : ℤ) + 1) ^ 2 + 3 * ((n : ℤ) + 1) + 1) * Nm e t0 (n + 1) - 12 * ((n : ℤ) + 1) * Km e t0 (n + 1) +
    Qm e t0 (n + 1) + 24 * ((n : ℤ) + 1) * ∑ m ∈ range (n + 1), Nm e t0 m - 12 * ∑ m ∈ range (n + 1), Km e t0 m

/-- **The cell-contact count in the sums of the arrival steps.** -/
theorem four_count_succ (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    4 * ((Ball e t0 (n + 1) \ Ball e t0 n).ncard : ℤ) = arrivalForm e t0 n := by
  have hd := Set.ncard_sdiff_add_ncard_of_subset (Ball_mono e t0 n) (Ball_finite e t0 (n + 1))
  have hd' : ((Ball e t0 (n + 1) \ Ball e t0 n).ncard : ℤ) + ((Ball e t0 n).ncard : ℤ) =
      ((Ball e t0 (n + 1)).ncard : ℤ) := by exact_mod_cast hd
  have h1 := ball_total_arrival e t0 (n + 1)
  have h2 := ball_total_arrival e t0 n
  rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)] at h1
  push_cast at h1
  unfold arrivalForm
  linear_combination 4 * hd' + h1 - h2

/-- **When two atoms touch alike: the exact condition in the sums of the arrival steps.** Two atoms (of the same or of
different stackings) have the same number of atoms at every contact distance if and only if their arrival forms agree at
every step. Equal sums at every arrival step (`count_eq_of_sums`) is the special case in which every term agrees. -/
theorem count_eq_iff (e e' : ℤ → Bool) (t0 t0' : ℤ) :
    (∀ n, (Ball e t0 (n + 1) \ Ball e t0 n).ncard = (Ball e' t0' (n + 1) \ Ball e' t0' n).ncard) ↔
      ∀ n, arrivalForm e t0 n = arrivalForm e' t0' n := by
  refine forall_congr' (fun n => ?_)
  rw [← four_count_succ, ← four_count_succ]
  constructor
  · intro h
    rw [h]
  · intro h
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h)

end CellContact
