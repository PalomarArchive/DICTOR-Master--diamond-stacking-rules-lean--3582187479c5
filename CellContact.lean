module

public import Mathlib
public import HaggCount

@[expose] public section

/-!
# The cell-contact rule: walks in the network of touching atom cells of the c/h stackings

Two atoms of a tetrahedral (diamond-type) c/h stacking are joined when their Voronoi cells share a face. This module takes the
network in its combinatorial form and proves the walk sets and the count. The mechanism is the one of `HaggCount` (Conway and
Sloane's hexagon count, Low-dimensional lattices VII, 1997, §4), with steps of three sizes.

**The network and the cells.** Here the network is a definition (`Bond`), as the bond network is in `HaggCount`. That it is
the network of touching cells, for every c/h word, is proved in Lean in `NeighbourRule.Rule` (`StackingGeometry.neighbour_rule`,
the proposition `NeighbourRule` of `CellTouch`); an exact computation of 384 cells (not included in this entry)
was its first check.

Layers. Bilayer `k` has its lower atoms in layer `2k` and its upper atoms in layer `2k + 1`. `e k` is the Hägg sign of the
slanted bonds between layers `2k + 1` and `2k + 2`; letter `k` is h when `e k ≠ e (k - 1)` and c when they are equal. Sideways
positions are in `ℤ × ℤ`, in the coordinates of `HaggCount.Tri`. A step from layer `t` to layer `t'` of kind `(a, b)` adds any
element of `S Tri negTri a b`; its size is `a + b`.

Part 1 (any commutative group, any two finite sets `A`, `B`, any layer network `E`).
* `reach_iff`: the points of layer `t` reached by walks of `n` steps are the union of the sets `S A B p q` over the layer
  paths (`Path`) of `n` steps to `t`, `(p, q)` the sum of the kinds.
* `walk_set`: if the kinds come from a potential (`w t' - w t = a - b` on every step) and `0 ∈ A + B`, that union is the one
  set `S A B p q` of a path of the largest size `p + q`; `p - q = w t - w t0` (`path_potential`).
* `exists_max_path`: a path of the largest size exists (sizes of steps at most 2).
* `sigma_law`: if staying in the layer is a step of kind `(1, 1)`, and `d`, `κ` satisfy (a) `d t' ≤ d t + 1` and
  `κ t' ≤ κ t + (2 - size)` on every step, (b) every layer other than the start has a step into it with equality in both,
  then layer `t` is reached exactly when `d t ≤ n`, and the largest size is then `2n - κ t`.

Part 2 (the c/h stackings).
* `Bond`: the steps that leave the layer: vertical bond `(0, 0)`, slanted bond `(1, 0)` or `(0, 1)`, the c-steps
  `2k → 2k + 2` and `2k - 1 → 2k + 1` (letter `k` = c, the kind of the slanted bond), the h-step `2k - 1 ↔ 2k + 2`
  (letter `k` = h, `(0, 0)`). `Walk`: walks in the network (in the layer: the six non-zero elements of `Hx`).
  `Within e t0 n t x`: the atom at `x` of layer `t` is within `n` steps of the atom at `0` of layer `t0`.
* `within_iff`: `Within` is `Reach` for the network `Edge` in which staying in place is allowed.
* `edge_potential`: `w e t` (the signed number of slanted crossings, running sum of the Hägg signs) is a potential.
* `ball_eq`, `ball_card`, `ball_four_card`: the atoms of layer `t` within `n` steps are the hexagon `S Tri negTri p q`,
  `p + q = s` the largest size of a walk of `n` steps to `t`, `p - q = w t - w t0`; their number is
  `T_{s+1} + pq = T_{s+1} + (s² - w²)/4`.
* `ball_cases`: for every `e`, `t0`, `n`, `t`: no atom of layer `t` is within `n` steps, or the statement above holds.
* `shell_card`: the atoms of layer `t` at distance exactly `n + 1` number the difference of the two hexagon counts.
* `ball_of_certificate`: with `d`, `κ` as in `sigma_law`, the hexagon of layer `t` has `p + q = 2n - κ t` for every `n ≥ d t`.
  (That such `d`, `κ` exist for every c/h stacking is proved in Lean in `CellContactLaw`, `exists_cert`; the table was first
  checked by script `cc_sigma_law.py`.)

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

namespace CellContact

open HaggCount

/-! ## Part 1: layer networks with steps of several kinds -/

section General

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem S_add (A B : Finset G) (p q a b : ℕ) : S A B (p + a) (q + b) = S A B p q + S A B a b := by
  unfold S
  rw [mink_add, mink_add]
  abel

theorem S_subset_add (A B : Finset G) (h0 : (0 : G) ∈ A + B) (p q k : ℕ) :
    S A B p q ⊆ S A B (p + k) (q + k) := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact ih.trans (S_subset_succ A B h0 (p + k) (q + k))

theorem zero_mem_S_zero (A B : Finset G) : (0 : G) ∈ S A B 0 0 := by
  simp [S]

theorem eq_zero_of_mem_S_zero (A B : Finset G) {x : G} (h : x ∈ S A B 0 0) : x = 0 := by
  simpa [S] using h

/-- The layer paths: `Path E t0 n t p q` is a sequence of `n` steps of the network `E` from layer `t0` to layer `t`, the kinds
of its steps adding up to `(p, q)`. `E t t' a b`: there is a step of kind `(a, b)` from layer `t` to layer `t'`. -/
inductive Path (E : ℤ → ℤ → ℕ → ℕ → Prop) (t0 : ℤ) : ℕ → ℤ → ℕ → ℕ → Prop
  | zero : Path E t0 0 t0 0 0
  | step {n : ℕ} {t t' : ℤ} {p q a b : ℕ} :
      Path E t0 n t p q → E t t' a b → Path E t0 (n + 1) t' (p + a) (q + b)

/-- The walks: a step of kind `(a, b)` adds any element of `S A B a b`. `Reach A B E t0 n t x`: some walk of `n` steps from
the origin of layer `t0` ends at `x` in layer `t`. -/
inductive Reach (A B : Finset G) (E : ℤ → ℤ → ℕ → ℕ → Prop) (t0 : ℤ) : ℕ → ℤ → G → Prop
  | zero : Reach A B E t0 0 t0 0
  | step {n : ℕ} {t t' : ℤ} {a b : ℕ} {x y : G} :
      Reach A B E t0 n t x → E t t' a b → y ∈ S A B a b → Reach A B E t0 (n + 1) t' (x + y)

/-- The reached points are the union of the Minkowski sums of the layer paths. -/
theorem reach_iff (A B : Finset G) (E : ℤ → ℤ → ℕ → ℕ → Prop) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : G) :
    Reach A B E t0 n t x ↔ ∃ p q, Path E t0 n t p q ∧ x ∈ S A B p q := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, 0, Path.zero, zero_mem_S_zero A B⟩
    | step _ he hy ih =>
      obtain ⟨p, q, hp, hx⟩ := ih
      exact ⟨_, _, Path.step hp he, by rw [S_add]; exact Finset.add_mem_add hx hy⟩
  · rintro ⟨p, q, hp, hx⟩
    induction hp generalizing x with
    | zero =>
      rw [eq_zero_of_mem_S_zero A B hx]
      exact Reach.zero
    | step _ he ih =>
      rw [S_add] at hx
      obtain ⟨x1, hx1, y, hy, rfl⟩ := Finset.mem_add.mp hx
      exact Reach.step (ih x1 hx1) he hy

/-- With a potential, every path to layer `t` has the same `p - q`. -/
theorem path_potential (E : ℤ → ℤ → ℕ → ℕ → Prop) (w : ℤ → ℤ)
    (hw : ∀ t t' a b, E t t' a b → w t' - w t = (a : ℤ) - b) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ}
    (h : Path E t0 n t p q) : (p : ℤ) - q = w t - w t0 := by
  induction h with
  | zero => simp
  | step _ he ih =>
    have := hw _ _ _ _ he
    push_cast
    linarith

/-- **The walk set.** With a potential and `0 ∈ A + B`, the points of layer `t` reached in `n` steps are the one set
`S A B p q` of a path of the largest size. -/
theorem walk_set (A B : Finset G) (h0 : (0 : G) ∈ A + B) (E : ℤ → ℤ → ℕ → ℕ → Prop) (w : ℤ → ℤ)
    (hw : ∀ t t' a b, E t t' a b → w t' - w t = (a : ℤ) - b) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ}
    (hP : Path E t0 n t p q) (hmax : ∀ p' q', Path E t0 n t p' q' → p' + q' ≤ p + q) (x : G) :
    Reach A B E t0 n t x ↔ x ∈ S A B p q := by
  rw [reach_iff]
  constructor
  · rintro ⟨p', q', hP', hx⟩
    have h1 := path_potential E w hw t0 hP
    have h2 := path_potential E w hw t0 hP'
    have h3 := hmax p' q' hP'
    have hp : p = p' + (p - p') := by omega
    have hq : q = q' + (p - p') := by omega
    rw [hp, hq]
    exact S_subset_add A B h0 p' q' (p - p') hx
  · intro hx
    exact ⟨p, q, hP, hx⟩

theorem path_size_le (E : ℤ → ℤ → ℕ → ℕ → Prop) (hsz : ∀ t t' a b, E t t' a b → a + b ≤ 2) (t0 : ℤ)
    {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path E t0 n t p q) : p + q ≤ 2 * n := by
  induction h with
  | zero => simp
  | step _ he ih =>
    have := hsz _ _ _ _ he
    omega

/-- A path of the largest size exists as soon as one path exists. -/
theorem exists_max_path (E : ℤ → ℤ → ℕ → ℕ → Prop) (hsz : ∀ t t' a b, E t t' a b → a + b ≤ 2) (t0 : ℤ)
    {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path E t0 n t p q) :
    ∃ p' q', Path E t0 n t p' q' ∧ ∀ p'' q'', Path E t0 n t p'' q'' → p'' + q'' ≤ p' + q' := by
  classical
  let P : ℕ → Prop := fun s => ∃ p' q', Path E t0 n t p' q' ∧ p' + q' = s
  have hP : P (p + q) := ⟨p, q, h, rfl⟩
  have hle := path_size_le E hsz t0 h
  obtain ⟨p', q', hp', hs⟩ := Nat.findGreatest_spec (P := P) hle hP
  refine ⟨p', q', hp', fun p'' q'' h'' => ?_⟩
  rw [hs]
  exact Nat.le_findGreatest (path_size_le E hsz t0 h'') ⟨p'', q'', h'', rfl⟩

theorem path_cost (E : ℤ → ℤ → ℕ → ℕ → Prop) (κ : ℤ → ℕ)
    (hκ : ∀ t t' a b, E t t' a b → κ t' + (a + b) ≤ κ t + 2) (t0 : ℤ) (hκ0 : κ t0 = 0)
    {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path E t0 n t p q) : p + q + κ t ≤ 2 * n := by
  induction h with
  | zero => simp [hκ0]
  | step _ he ih =>
    have := hκ _ _ _ _ he
    omega

theorem path_steps (E : ℤ → ℤ → ℕ → ℕ → Prop) (d : ℤ → ℕ)
    (hd : ∀ t t' a b, E t t' a b → d t' ≤ d t + 1) (t0 : ℤ) (hd0 : d t0 = 0)
    {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path E t0 n t p q) : d t ≤ n := by
  induction h with
  | zero => simp [hd0]
  | step _ he ih =>
    have := hd _ _ _ _ he
    omega

theorem path_pad (E : ℤ → ℤ → ℕ → ℕ → Prop) (hlazy : ∀ t, E t t 1 1) (t0 : ℤ)
    {n : ℕ} {t : ℤ} {p q : ℕ} (h : Path E t0 n t p q) (m : ℕ) : Path E t0 (n + m) t (p + m) (q + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    show Path E t0 (n + m + 1) t (p + m + 1) (q + m + 1)
    exact Path.step ih (hlazy t)

/-- From (b): a path of `d t` steps and cost `κ t` (size `2 d t - κ t`). -/
theorem cert_path (E : ℤ → ℤ → ℕ → ℕ → Prop) (d κ : ℤ → ℕ) (t0 : ℤ) (hd0 : d t0 = 0) (hκ0 : κ t0 = 0)
    (hb : ∀ t, t ≠ t0 → ∃ t' a b, E t' t a b ∧ d t = d t' + 1 ∧ κ t + (a + b) = κ t' + 2) :
    ∀ m t, d t = m → ∃ p q, Path E t0 m t p q ∧ p + q + κ t = 2 * m := by
  intro m
  induction m with
  | zero =>
    intro t ht
    by_cases h : t = t0
    · subst h
      exact ⟨0, 0, Path.zero, by simp [hκ0]⟩
    · obtain ⟨t', a, b, _, h1, _⟩ := hb t h
      omega
  | succ m ih =>
    intro t ht
    have h : t ≠ t0 := by
      rintro rfl
      omega
    obtain ⟨t', a, b, he, h1, h2⟩ := hb t h
    obtain ⟨p, q, hp, hpq⟩ := ih t' (by omega)
    exact ⟨p + a, q + b, Path.step hp he, by omega⟩

/-- **The 3 sigma law, general step.** `d`, `κ` with (a) and (b): layer `t` is reached in `n` steps exactly when `d t ≤ n`,
and then the largest size of a path of `n` steps to `t` is `2n - κ t`. -/
theorem sigma_law (E : ℤ → ℤ → ℕ → ℕ → Prop) (hlazy : ∀ t, E t t 1 1) (d κ : ℤ → ℕ) (t0 : ℤ)
    (hd0 : d t0 = 0) (hκ0 : κ t0 = 0)
    (hd : ∀ t t' a b, E t t' a b → d t' ≤ d t + 1)
    (hκ : ∀ t t' a b, E t t' a b → κ t' + (a + b) ≤ κ t + 2)
    (hb : ∀ t, t ≠ t0 → ∃ t' a b, E t' t a b ∧ d t = d t' + 1 ∧ κ t + (a + b) = κ t' + 2)
    (n : ℕ) (t : ℤ) :
    ((∃ p q, Path E t0 n t p q) → d t ≤ n) ∧
    (d t ≤ n → ∃ p q, Path E t0 n t p q ∧ p + q + κ t = 2 * n ∧
      ∀ p' q', Path E t0 n t p' q' → p' + q' ≤ p + q) := by
  constructor
  · rintro ⟨p, q, h⟩
    exact path_steps E d hd t0 hd0 h
  · intro hn
    obtain ⟨p, q, hp, hpq⟩ := cert_path E d κ t0 hd0 hκ0 hb (d t) t rfl
    have h := path_pad E hlazy t0 hp (n - d t)
    have e : d t + (n - d t) = n := by omega
    rw [e] at h
    refine ⟨_, _, h, by omega, fun p' q' h' => ?_⟩
    have := path_cost E κ hκ t0 hκ0 h'
    omega

end General

/-! ## Part 2: the cell-contact network of the c/h stackings -/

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

/-- The network with staying in the layer (kind `(1, 1)`: the six neighbours in the layer and the atom itself). -/
def Edge (e : ℤ → Bool) (t t' : ℤ) (a b : ℕ) : Prop := (t' = t ∧ a = 1 ∧ b = 1) ∨ Bond e t t' a b

/-- Walks in the cell-contact network: `Walk e t0 n t x` is a walk of `n` steps from the atom at `0` of layer `t0` to the atom
at `x` of layer `t`. In the layer a step goes to one of the six neighbours (the non-zero elements of `Hx`). -/
inductive Walk (e : ℤ → Bool) (t0 : ℤ) : ℕ → ℤ → ℤ × ℤ → Prop
  | zero : Walk e t0 0 t0 0
  | layer {n : ℕ} {t : ℤ} {x y : ℤ × ℤ} : Walk e t0 n t x → y ∈ Hx → y ≠ 0 → Walk e t0 (n + 1) t (x + y)
  | bond {n : ℕ} {t t' : ℤ} {a b : ℕ} {x y : ℤ × ℤ} :
      Walk e t0 n t x → Bond e t t' a b → y ∈ S Tri negTri a b → Walk e t0 (n + 1) t' (x + y)

/-- The atom at `x` of layer `t` is within `n` steps of the atom at `0` of layer `t0`. -/
def Within (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : ℤ × ℤ) : Prop := ∃ m, m ≤ n ∧ Walk e t0 m t x

theorem S_one_one : S Tri negTri 1 1 = Hx := by
  show mink Tri 0 + Tri + (mink negTri 0 + negTri) = Tri + negTri
  simp

theorem zero_mem_S_one_one : (0 : ℤ × ℤ) ∈ S Tri negTri 1 1 := by
  rw [S_one_one]
  exact zero_mem_Tri_add_negTri

theorem walk_reach (e : ℤ → Bool) (t0 : ℤ) {m : ℕ} {t : ℤ} {x : ℤ × ℤ} (h : Walk e t0 m t x) :
    Reach Tri negTri (Edge e) t0 m t x := by
  induction h with
  | zero => exact Reach.zero
  | layer _ hy _ ih => exact Reach.step ih (Or.inl ⟨rfl, rfl, rfl⟩) (by rw [S_one_one]; exact hy)
  | bond _ hb hy ih => exact Reach.step ih (Or.inr hb) hy

theorem reach_pad (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} {x : ℤ × ℤ}
    (h : Reach Tri negTri (Edge e) t0 n t x) (k : ℕ) : Reach Tri negTri (Edge e) t0 (n + k) t x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have h1 := Reach.step ih (Or.inl ⟨rfl, rfl, rfl⟩) zero_mem_S_one_one
    rw [add_zero] at h1
    exact h1

/-- Within `n` steps = reached by a walk of exactly `n` steps in which staying in place is allowed. -/
theorem within_iff (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : ℤ × ℤ) :
    Within e t0 n t x ↔ Reach Tri negTri (Edge e) t0 n t x := by
  constructor
  · rintro ⟨m, hm, hw⟩
    have h := reach_pad e t0 (walk_reach e t0 hw) (n - m)
    have e' : m + (n - m) = n := by omega
    rwa [e'] at h
  · intro h
    induction h with
    | zero => exact ⟨0, le_rfl, Walk.zero⟩
    | @step n t t' a b x y _ he hy ih =>
      obtain ⟨m, hm, hw⟩ := ih
      rcases he with ⟨rfl, rfl, rfl⟩ | hb
      · by_cases hy0 : y = 0
        · subst hy0
          rw [add_zero]
          exact ⟨m, by omega, hw⟩
        · rw [S_one_one] at hy
          exact ⟨m + 1, by omega, Walk.layer hw hy hy0⟩
      · exact ⟨m + 1, by omega, Walk.bond hw hb hy⟩

theorem within_mono (e : ℤ → Bool) (t0 : ℤ) {n n' : ℕ} (h : n ≤ n') (t : ℤ) (x : ℤ × ℤ)
    (hx : Within e t0 n t x) : Within e t0 n' t x := by
  obtain ⟨m, hm, hw⟩ := hx
  exact ⟨m, by omega, hw⟩

/-- The Hägg sign as `±1`. -/
def sgn (s : Bool) : ℤ := if s then 1 else -1

/-- The running sum of the Hägg signs: `hagg e k` is the signed number of slanted crossings from bilayer `0` to bilayer `k`. -/
def hagg (e : ℤ → Bool) (k : ℤ) : ℤ :=
  if 0 ≤ k then ∑ i ∈ range k.toNat, sgn (e i) else -∑ i ∈ range (-k).toNat, sgn (e (-1 - i))

theorem hagg_succ (e : ℤ → Bool) (k : ℤ) : hagg e (k + 1) = hagg e k + sgn (e k) := by
  unfold hagg
  by_cases hk : 0 ≤ k
  · have h1 : 0 ≤ k + 1 := by omega
    have h2 : (k + 1).toNat = k.toNat + 1 := by omega
    have h3 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    rw [ite_eq_left h1, ite_eq_left hk, h2, Finset.sum_range_succ, h3]
  · by_cases hk1 : k = -1
    · subst hk1
      simp
    · have h1 : ¬ 0 ≤ k + 1 := by omega
      have h2 : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      have h3 : (-1 : ℤ) - (((-(k + 1)).toNat : ℕ) : ℤ) = k := by omega
      rw [ite_eq_right h1, ite_eq_right hk, h2, Finset.sum_range_succ, h3]
      ring

theorem hagg_pred (e : ℤ → Bool) (k : ℤ) : hagg e k = hagg e (k - 1) + sgn (e (k - 1)) := by
  have h := hagg_succ e (k - 1)
  rwa [sub_add_cancel] at h

/-- The potential of layer `t`: the signed number of slanted crossings (lower and upper atoms of a bilayer: the same). -/
def w (e : ℤ → Bool) (t : ℤ) : ℤ := hagg e (t / 2)

theorem up_sgn (s : Bool) : (upA s : ℤ) - (upB s : ℤ) = sgn s := by
  cases s <;> simp [upA, upB, sgn]

theorem up_size (s : Bool) : upA s + upB s = 1 := by
  cases s <;> simp [upA, upB]

theorem sgn_ne {s s' : Bool} (h : s ≠ s') : sgn s + sgn s' = 0 := by
  cases s <;> cases s' <;> simp [sgn] at *

theorem div_a (k : ℤ) : (2 * k) / 2 = k := by omega
theorem div_b (k : ℤ) : (2 * k + 1) / 2 = k := by omega
theorem div_c (k : ℤ) : (2 * k + 2) / 2 = k + 1 := by omega
theorem div_d (k : ℤ) : (2 * k - 1) / 2 = k - 1 := by omega

/-- `w` is a potential of the network: every step of kind `(a, b)` changes it by `a - b`. -/
theorem edge_potential (e : ℤ → Bool) :
    ∀ t t' a b, Edge e t t' a b → w e t' - w e t = (a : ℤ) - b := by
  intro t t' a b h
  rcases h with ⟨rfl, rfl, rfl⟩ | h
  · simp
  · unfold w
    cases h with
    | vertUp k => rw [div_a, div_b]; simp
    | vertDn k => rw [div_a, div_b]; simp
    | bondUp k =>
      rw [div_b, div_c]
      have h1 := hagg_succ e k
      have h2 := up_sgn (e k)
      linarith
    | bondDn k =>
      rw [div_b, div_c]
      have h1 := hagg_succ e k
      have h2 := up_sgn (e k)
      linarith
    | cLowUp k h =>
      rw [div_a, div_c]
      have h1 := hagg_succ e k
      have h2 := up_sgn (e k)
      linarith
    | cLowDn k h =>
      rw [div_a, div_c]
      have h1 := hagg_succ e k
      have h2 := up_sgn (e k)
      linarith
    | cUppUp k h =>
      rw [div_b, div_d]
      have h1 := hagg_pred e k
      have h2 := up_sgn (e k)
      rw [← h] at h1
      linarith
    | cUppDn k h =>
      rw [div_b, div_d]
      have h1 := hagg_pred e k
      have h2 := up_sgn (e k)
      rw [← h] at h1
      linarith
    | hUp k h =>
      rw [div_c, div_d]
      have h1 := hagg_succ e k
      have h2 := hagg_pred e k
      have h3 := sgn_ne h
      push_cast
      linarith
    | hDn k h =>
      rw [div_c, div_d]
      have h1 := hagg_succ e k
      have h2 := hagg_pred e k
      have h3 := sgn_ne h
      push_cast
      linarith

theorem edge_size (e : ℤ → Bool) : ∀ t t' a b, Edge e t t' a b → a + b ≤ 2 := by
  intro t t' a b h
  rcases h with ⟨rfl, rfl, rfl⟩ | h
  · omega
  · cases h <;> first | omega | (have := up_size (e ‹ℤ›); omega)

theorem edge_lazy (e : ℤ → Bool) (t : ℤ) : Edge e t t 1 1 := Or.inl ⟨rfl, rfl, rfl⟩

/-- **The walk set of the cell-contact network.** The atoms of layer `t` within `n` steps are the hexagon `S Tri negTri p q`
of a layer path of the largest size; `p - q` is the signed number of slanted crossings from `t0` to `t`. -/
theorem ball_eq (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ} (hP : Path (Edge e) t0 n t p q)
    (hmax : ∀ p' q', Path (Edge e) t0 n t p' q' → p' + q' ≤ p + q) :
    {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧ (p : ℤ) - q = w e t - w e t0 := by
  refine ⟨?_, path_potential (Edge e) (w e) (edge_potential e) t0 hP⟩
  ext x
  rw [Set.mem_ofPred_eq, within_iff, Finset.mem_coe]
  exact walk_set Tri negTri zero_mem_Tri_add_negTri (Edge e) (w e) (edge_potential e) t0 hP hmax x

/-- **The count**: `T_{s+1} + pq` atoms of layer `t` within `n` steps (`s = p + q`). -/
theorem ball_card (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ} (hP : Path (Edge e) t0 n t p q)
    (hmax : ∀ p' q', Path (Edge e) t0 n t p' q' → p' + q' ≤ p + q) :
    Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q := by
  rw [(ball_eq e t0 hP hmax).1, Set.ncard_coe_finset, card_S]

/-- The count in the size `s = p + q` and the potential difference `w`: `4 · count = 2 (s + 1)(s + 2) + s² - w²`, that is
`count = T_{s+1} + (s² - w²)/4`. -/
theorem ball_four_card (e : ℤ → Bool) (t0 : ℤ) {n : ℕ} {t : ℤ} {p q : ℕ} (hP : Path (Edge e) t0 n t p q)
    (hmax : ∀ p' q', Path (Edge e) t0 n t p' q' → p' + q' ≤ p + q) :
    4 * (Set.ncard {x | Within e t0 n t x} : ℤ) =
      2 * ((p + q : ℕ) + 1) * ((p + q : ℕ) + 2) + ((p + q : ℕ) : ℤ) ^ 2 - (w e t - w e t0) ^ 2 := by
  rw [(ball_eq e t0 hP hmax).1, Set.ncard_coe_finset, ← (ball_eq e t0 hP hmax).2]
  have h := two_mul_card_S p q
  have h' : (2 : ℤ) * ((S Tri negTri p q).card : ℤ) = ((p : ℤ) + q + 1) * ((p : ℤ) + q + 2) + 2 * ((p : ℤ) * q) := by
    exact_mod_cast h
  push_cast
  nlinarith [h']

/-- For every stacking, start, `n` and layer: no atom of the layer is within `n` steps, or the atoms within `n` steps are the
hexagon of the largest size. -/
theorem ball_cases (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) :
    (∀ x, ¬ Within e t0 n t x) ∨
    ∃ p q, Path (Edge e) t0 n t p q ∧ (∀ p' q', Path (Edge e) t0 n t p' q' → p' + q' ≤ p + q) ∧
      {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧ (p : ℤ) - q = w e t - w e t0 ∧
      Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q := by
  by_cases h : ∃ x, Within e t0 n t x
  · right
    obtain ⟨x, hx⟩ := h
    obtain ⟨p, q, hp, _⟩ := (reach_iff Tri negTri (Edge e) t0 n t x).mp ((within_iff e t0 n t x).mp hx)
    obtain ⟨p', q', hp', hmax⟩ := exists_max_path (Edge e) (edge_size e) t0 hp
    exact ⟨p', q', hp', hmax, (ball_eq e t0 hp' hmax).1, (ball_eq e t0 hp' hmax).2, ball_card e t0 hp' hmax⟩
  · left
    intro x hx
    exact h ⟨x, hx⟩

theorem ball_finite (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : {x | Within e t0 n t x}.Finite := by
  rcases ball_cases e t0 n t with h | ⟨p, q, _, _, h, _⟩
  · have : {x | Within e t0 n t x} = ∅ := by
      ext x
      simpa using h x
    rw [this]
    exact Set.finite_empty
  · rw [h]
    exact Finset.finite_toSet _

/-- The atoms of layer `t` at distance exactly `n + 1`: the difference of the counts within `n + 1` and within `n` steps. -/
theorem shell_card (e : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) :
    Set.ncard ({x | Within e t0 (n + 1) t x} \ {x | Within e t0 n t x}) =
      Set.ncard {x | Within e t0 (n + 1) t x} - Set.ncard {x | Within e t0 n t x} := by
  have hsub : {x | Within e t0 n t x} ⊆ {x | Within e t0 (n + 1) t x} :=
    fun x hx => within_mono e t0 (Nat.le_succ n) t x hx
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub (ball_finite e t0 (n + 1) t)
  omega

/-- **The 3 sigma law for a stacking with a certificate.** `d`, `κ` as in `sigma_law` (for the c/h stackings: fewest steps and
least cost, cost `2 - size`): no atom of layer `t` is within `n < d t` steps, and for `n ≥ d t` the atoms within `n` steps are
the hexagon with `p + q = 2n - κ t`. -/
theorem ball_of_certificate (e : ℤ → Bool) (d κ : ℤ → ℕ) (t0 : ℤ) (hd0 : d t0 = 0) (hκ0 : κ t0 = 0)
    (hd : ∀ t t' a b, Edge e t t' a b → d t' ≤ d t + 1)
    (hκ : ∀ t t' a b, Edge e t t' a b → κ t' + (a + b) ≤ κ t + 2)
    (hb : ∀ t, t ≠ t0 → ∃ t' a b, Edge e t' t a b ∧ d t = d t' + 1 ∧ κ t + (a + b) = κ t' + 2)
    (n : ℕ) (t : ℤ) :
    (n < d t → ∀ x, ¬ Within e t0 n t x) ∧
    (d t ≤ n → ∃ p q, p + q + κ t = 2 * n ∧ (p : ℤ) - q = w e t - w e t0 ∧
      {x | Within e t0 n t x} = ↑(S Tri negTri p q) ∧
      Set.ncard {x | Within e t0 n t x} = (p + q + 1) * (p + q + 2) / 2 + p * q) := by
  have hs := sigma_law (Edge e) (edge_lazy e) d κ t0 hd0 hκ0 hd hκ hb n t
  constructor
  · intro hn x hx
    obtain ⟨p, q, hp, _⟩ := (reach_iff Tri negTri (Edge e) t0 n t x).mp ((within_iff e t0 n t x).mp hx)
    have := hs.1 ⟨p, q, hp⟩
    omega
  · intro hn
    obtain ⟨p, q, hp, hpq, hmax⟩ := hs.2 hn
    exact ⟨p, q, hpq, (ball_eq e t0 hp hmax).2, (ball_eq e t0 hp hmax).1, ball_card e t0 hp hmax⟩

end CellContact
