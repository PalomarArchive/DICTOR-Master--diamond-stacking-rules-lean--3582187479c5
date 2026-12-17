module

public import Mathlib

@[expose] public section

/-!
# The Hägg sum rule: walks in a layered network and the hexagon count (rule paper, Lemmas 1, 2 and Theorem 1)

The mechanism is Conway and Sloane's for close-packed sphere stackings (Low-dimensional lattices VII, 1997, §4: the hexagon
count `T_{a+b+1} + ab`); here it is set up for the tetrahedral (diamond-type) networks of the c/h stackings. "Hägg sum" is
DICTO's name for the size of the sum of the Hägg signs (+1, −1) of the slanted crossings between two layers; with the number
of crossings it fixes the numbers of + and − signs up to their order.

Part 1 (any commutative group). `mink A n` is the Minkowski sum of `n` copies of a finite set `A`, and
`S A B p q = mink A p + mink B q`.
* `S_subset_succ` (Lemma 1, nesting): if `0 ∈ A + B` then `S A B p q ⊆ S A B (p + 1) (q + 1)`.

Part 2 (Lemma 2, the count). `T0 = {(0,0), (1,0), (0,1)}` and `T0' = {(0,0), (-1,0), (0,-1)}` in `ℤ × ℤ`.
* `S0_eq_hex`: `S T0 T0' p q` is exactly the set of integer points of the hexagon
  `-q ≤ u ≤ p`, `-q ≤ v ≤ p`, `-q ≤ u + v ≤ p`.
* `two_mul_card_hex`: that hexagon has `T_{p+q+1} + pq` points (stated doubled, without division).
* `two_mul_card_S_image`: the same count for the image of the two triangles under any injective additive map followed by
  any two translations, hence for every triangle with independent edge vectors in any commutative group and its opposite.
* `card_S`: for `Tri = {d₁, d₂, d₃} = {(1,0), (0,1), (-1,-1)}` (`d₁ + d₂ + d₃ = 0`) and `negTri = -Tri`:
  `|S Tri negTri p q| = (p + q + 1)(p + q + 2)/2 + pq`; `card_shell`: `|S (p+1) (q+1) \ S p q| = 3 (p + q + 2)`.

Part 3 (Theorem 1, any commutative group). Layers are indexed by `t : ℤ`; a step up from layer `t` to `t + 1` adds an element
of `U t`, a step down from `t + 1` to `t` adds an element of `V t`. `W U V t0 n t` is the set of displacements of the ends of
all walks of `n` steps from the origin of layer `t0` that end in layer `t` (`mem_W_iff`: the same as the inductive `Reach`).
* `W_empty`: empty unless `|t - t0| ≤ n` and `n - |t - t0|` is even.
* `W_main`: if every layer of bonds has `U t + V t = {0}` (vertical) or `= H` (slanted), `0 ∈ H`, and every layer of atoms
  is next to a slanted layer of bonds, then for `n = |t - t0| + 2m`: `W n t = P t + mink H m`, `P t` the set reached by the
  monotone walks.
* `W_first`: the points of layer `t` first reached at step `n = |t - t0| + 2(m + 1)` are `(P t + m'H) \ (P t + mH)`, `m' = m + 1`.

Part 4 (the c/h stackings). `σ t` is the Hägg sign of the slanted layer of bonds above the odd layer `t`; even layers of
bonds are vertical. `cntA σ t0 t`, `cntB σ t0 t`: the numbers of slanted crossings between `t0` and `t` that add `Tri`, `negTri`
(the numbers of + and − signs between the two layers, read in the direction from `t0` to `t`; their difference in size is the
Hägg sum).
* `W_stack`: `W n t = S Tri negTri (a + m) (b + m)` for `n = |t - t0| + 2m`.
* `rule_none`, `rule_first`, `rule_later` (Theorem 1): the number of atoms of layer `t` at distance `n` from an atom of
  layer `t0` is `0` unless `n = |t - t0| + 2m`; it is `(s + 1)(s + 2)/2 + ab` for `m = 0` and `3 (s + 2m)` for `m ≥ 1`
  (`s = a + b`).

Part 5 (Corollary and Theorem 2). `total σ t0 n` is the count of an atom of layer `t0` at distance `n`, summed over the layers;
`diamond` is the stacking with every sign `+`. Sign sequences are functions `σ : ℤ → Bool`, infinite in both directions; a
lower atom is put in layer `0`, an upper atom in layer `1`.
* `corollary`: `S(n) = D(n) + a⁺b⁺ + a⁻b⁻` for an atom of any layer; `corollary_lower`, `corollary_upper`: the same with
  the products `F`, `G` of the numbers of + and − signs of the first `⌊n/2⌋`, `⌈n/2⌉` slanted crossings; `diamond_total`: `D` is the same
  for a lower and an upper atom.
* `theorem2_lower`, `theorem2_upper` (Theorem 2, same side): the same count at every distance if and only if
  `|wₖ| = |w′ₖ|` and `|vₖ| = |v′ₖ|` for every `k`; `theorem2_opposite` (a lower and an upper atom): if and only if
  `|wₖ| = |v′ₖ|` and `|vₖ| = |w′ₖ|` for every `k`. `wₖ`, `vₖ`: the running sums of the Hägg signs going up and down.

With Claude (Anthropic).
-/

open Finset
open scoped Pointwise

namespace HaggSum

/-! ## Part 1: Minkowski sums of copies of a finite set -/

section Mink

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The Minkowski sum of `n` copies of `A` (`{0}` for `n = 0`). -/
def mink (A : Finset G) : ℕ → Finset G
  | 0 => 0
  | n + 1 => mink A n + A

@[simp] theorem mink_zero (A : Finset G) : mink A 0 = 0 := rfl

theorem mink_succ (A : Finset G) (n : ℕ) : mink A (n + 1) = mink A n + A := rfl

theorem mink_add (A : Finset G) (m n : ℕ) : mink A (m + n) = mink A m + mink A n := by
  induction n with
  | zero => simp
  | succ k ih => rw [← add_assoc, mink_succ, ih, mink_succ, add_assoc]

theorem mink_add_distrib (A B : Finset G) (m : ℕ) : mink (A + B) m = mink A m + mink B m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [mink_succ, mink_succ, mink_succ, ih]
    abel

/-- `p` copies of `A` plus `q` copies of `B`. -/
def S (A B : Finset G) (p q : ℕ) : Finset G := mink A p + mink B q

theorem S_succ_left (A B : Finset G) (p q : ℕ) : S A B (p + 1) q = S A B p q + A := by
  unfold S
  rw [mink_succ]
  abel

theorem S_succ_right (A B : Finset G) (p q : ℕ) : S A B p (q + 1) = S A B p q + B := by
  unfold S
  rw [mink_succ]
  abel

theorem S_add_mink (A B : Finset G) (p q m : ℕ) :
    S A B p q + mink (A + B) m = S A B (p + m) (q + m) := by
  unfold S
  rw [mink_add_distrib, mink_add, mink_add]
  abel

theorem subset_add_of_zero_mem {H : Finset G} (h0 : (0 : G) ∈ H) (X : Finset G) : X ⊆ X + H := by
  intro x hx
  have h := Finset.add_mem_add hx h0
  rwa [add_zero] at h

theorem mink_subset_add {H : Finset G} (h0 : (0 : G) ∈ H) (m k : ℕ) : mink H m ⊆ mink H (m + k) := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [← add_assoc, mink_succ]
    exact ih.trans (subset_add_of_zero_mem h0 _)

/-- **Lemma 1 (nesting).** -/
theorem S_subset_succ (A B : Finset G) (h0 : (0 : G) ∈ A + B) (p q : ℕ) :
    S A B p q ⊆ S A B (p + 1) (q + 1) := by
  have h := subset_add_of_zero_mem h0 (S A B p q)
  have e : S A B p q + (A + B) = S A B (p + 1) (q + 1) := by
    unfold S
    rw [mink_succ, mink_succ]
    abel
  rwa [e] at h

theorem absorb {H X : Finset G} (h0 : (0 : G) ∈ H) (hX : X = 0 ∨ X = H) (Q : Finset G) (m : ℕ) :
    Q + mink H m + X ⊆ Q + mink H (m + 1) := by
  rcases hX with rfl | rfl
  · rw [add_zero]
    exact Finset.add_subset_add_left (subset_add_of_zero_mem h0 _)
  · rw [add_assoc]
    exact subset_rfl

end Mink

/-! ## Part 2: the hexagon count (Lemma 2) -/

/-- The standard triangle. -/
def T0 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

/-- The opposite of the standard triangle. -/
def T0' : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1)}

/-- The integer points of the triangle `0 ≤ u`, `0 ≤ v`, `u + v ≤ p`. -/
def simplex (p : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (0 : ℤ) p) ×ˢ (Icc (0 : ℤ) p)).filter (fun z => z.1 + z.2 ≤ p)

theorem mem_simplex {p : ℕ} {z : ℤ × ℤ} : z ∈ simplex p ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ p := by
  simp only [simplex, mem_filter, mem_product, mem_Icc]
  omega

/-- The integer points of the triangle `u ≤ 0`, `v ≤ 0`, `-q ≤ u + v`. -/
def nsimplex (q : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(q : ℤ)) 0) ×ˢ (Icc (-(q : ℤ)) 0)).filter (fun z => -(q : ℤ) ≤ z.1 + z.2)

theorem mem_nsimplex {q : ℕ} {z : ℤ × ℤ} :
    z ∈ nsimplex q ↔ z.1 ≤ 0 ∧ z.2 ≤ 0 ∧ -(q : ℤ) ≤ z.1 + z.2 := by
  simp only [nsimplex, mem_filter, mem_product, mem_Icc]
  omega

theorem mink_T0 (p : ℕ) : mink T0 p = simplex p := by
  induction p with
  | zero =>
    ext z
    rw [mink_zero, Finset.mem_zero, mem_simplex]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext (by show z.1 = 0; omega) (by show z.2 = 0; omega)
  | succ k ih =>
    rw [mink_succ, ih]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      rw [mem_simplex] at hx ⊢
      have hy' : (y.1 = 0 ∧ y.2 = 0) ∨ (y.1 = 1 ∧ y.2 = 0) ∨ (y.1 = 0 ∧ y.2 = 1) := by
        simp only [T0, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      omega
    · intro hz
      rw [mem_simplex] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      push_cast at h3
      by_cases h : z.1 + z.2 ≤ k
      · exact Finset.mem_add.mpr ⟨z, mem_simplex.mpr ⟨h1, h2, h⟩, (0, 0), by simp [T0], by simp⟩
      · by_cases hu : 1 ≤ z.1
        · exact Finset.mem_add.mpr ⟨(z.1 - 1, z.2),
            mem_simplex.mpr ⟨by show 0 ≤ z.1 - 1; omega, h2, by show z.1 - 1 + z.2 ≤ k; omega⟩,
            (1, 0), by simp [T0], by ext <;> simp⟩
        · exact Finset.mem_add.mpr ⟨(z.1, z.2 - 1),
            mem_simplex.mpr ⟨h1, by show 0 ≤ z.2 - 1; omega, by show z.1 + (z.2 - 1) ≤ k; omega⟩,
            (0, 1), by simp [T0], by ext <;> simp⟩

theorem mink_T0' (q : ℕ) : mink T0' q = nsimplex q := by
  induction q with
  | zero =>
    ext z
    rw [mink_zero, Finset.mem_zero, mem_nsimplex]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext (by show z.1 = 0; omega) (by show z.2 = 0; omega)
  | succ k ih =>
    rw [mink_succ, ih]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      rw [mem_nsimplex] at hx ⊢
      have hy' : (y.1 = 0 ∧ y.2 = 0) ∨ (y.1 = -1 ∧ y.2 = 0) ∨ (y.1 = 0 ∧ y.2 = -1) := by
        simp only [T0', mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      omega
    · intro hz
      rw [mem_nsimplex] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      push_cast at h3
      by_cases h : -(k : ℤ) ≤ z.1 + z.2
      · exact Finset.mem_add.mpr ⟨z, mem_nsimplex.mpr ⟨h1, h2, h⟩, (0, 0), by simp [T0'], by simp⟩
      · by_cases hu : z.1 ≤ -1
        · exact Finset.mem_add.mpr ⟨(z.1 + 1, z.2),
            mem_nsimplex.mpr ⟨by show z.1 + 1 ≤ 0; omega, h2, by show -(k : ℤ) ≤ z.1 + 1 + z.2; omega⟩,
            (-1, 0), by simp [T0'], by ext <;> simp⟩
        · exact Finset.mem_add.mpr ⟨(z.1, z.2 + 1),
            mem_nsimplex.mpr ⟨h1, by show z.2 + 1 ≤ 0; omega, by show -(k : ℤ) ≤ z.1 + (z.2 + 1); omega⟩,
            (0, -1), by simp [T0'], by ext <;> simp⟩

/-- The integer points of the hexagon `-q ≤ u ≤ p`, `-q ≤ v ≤ p`, `-q ≤ u + v ≤ p` (sides `p, q, p, q, p, q`). -/
def hex (p q : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(q : ℤ)) p) ×ˢ (Icc (-(q : ℤ)) p)).filter (fun z => -(q : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p)

theorem mem_hex {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ hex p q ↔ -(q : ℤ) ≤ z.1 ∧ z.1 ≤ p ∧ -(q : ℤ) ≤ z.2 ∧ z.2 ≤ p ∧ -(q : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p := by
  simp only [hex, mem_filter, mem_product, mem_Icc]
  omega

/-- Every point of the hexagon is a point of the triangle plus a point of the opposite triangle, and conversely. -/
theorem simplex_add_nsimplex (p q : ℕ) : simplex p + nsimplex q = hex p q := by
  ext z
  rw [mem_hex]
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [mem_simplex] at hx
    rw [mem_nsimplex] at hy
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rcases le_total 0 z.1 with hu | hu <;> rcases le_total 0 z.2 with hv | hv
    · exact Finset.mem_add.mpr ⟨z, mem_simplex.mpr ⟨hu, hv, h6⟩, 0,
        mem_nsimplex.mpr ⟨by show (0 : ℤ) ≤ 0; omega, by show (0 : ℤ) ≤ 0; omega,
          by show -(q : ℤ) ≤ 0 + 0; omega⟩, add_zero z⟩
    · exact Finset.mem_add.mpr ⟨(z.1, 0),
        mem_simplex.mpr ⟨hu, by show (0 : ℤ) ≤ 0; omega, by show z.1 + 0 ≤ p; omega⟩, (0, z.2),
        mem_nsimplex.mpr ⟨by show (0 : ℤ) ≤ 0; omega, hv, by show -(q : ℤ) ≤ 0 + z.2; omega⟩,
        by ext <;> simp⟩
    · exact Finset.mem_add.mpr ⟨(0, z.2),
        mem_simplex.mpr ⟨by show (0 : ℤ) ≤ 0; omega, hv, by show 0 + z.2 ≤ p; omega⟩, (z.1, 0),
        mem_nsimplex.mpr ⟨hu, by show (0 : ℤ) ≤ 0; omega, by show -(q : ℤ) ≤ z.1 + 0; omega⟩,
        by ext <;> simp⟩
    · exact Finset.mem_add.mpr ⟨0,
        mem_simplex.mpr ⟨by show (0 : ℤ) ≤ 0; omega, by show (0 : ℤ) ≤ 0; omega,
          by show (0 : ℤ) + 0 ≤ p; omega⟩, z, mem_nsimplex.mpr ⟨hu, hv, h5⟩, zero_add z⟩

theorem S0_eq_hex (p q : ℕ) : S T0 T0' p q = hex p q := by
  unfold S
  rw [mink_T0, mink_T0', simplex_add_nsimplex]

/-- The part of the hexagon with `u ≥ 0`, column by column. -/
def hexA (p q : ℕ) : Finset (ℤ × ℤ) :=
  ((range (p + 1)).sigma (fun i => range (p + q + 1 - i))).image
    (fun s : (Σ _ : ℕ, ℕ) => ((s.1 : ℤ), (s.2 : ℤ) - q))

/-- The part of the hexagon with `u < 0`, column by column. -/
def hexB (p q : ℕ) : Finset (ℤ × ℤ) :=
  ((range q).sigma (fun i => range (p + q - i))).image
    (fun s : (Σ _ : ℕ, ℕ) => (-1 - (s.1 : ℤ), (p : ℤ) - (s.2 : ℤ)))

theorem mem_hexA {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ hexA p q ↔ 0 ≤ z.1 ∧ z.1 ≤ p ∧ -(q : ℤ) ≤ z.2 ∧ z.1 + z.2 ≤ p := by
  constructor
  · intro hz
    obtain ⟨⟨i, j⟩, hs, rfl⟩ := mem_image.mp hz
    simp only [mem_sigma, mem_range] at hs
    obtain ⟨hi, hj⟩ := hs
    show 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ p ∧ -(q : ℤ) ≤ (j : ℤ) - q ∧ (i : ℤ) + ((j : ℤ) - q) ≤ p
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ z.2 + q by omega)
    have hi' : i < p + 1 := by omega
    have hj' : j < p + q + 1 - i := by omega
    refine mem_image.mpr ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_range.mpr hi', mem_range.mpr hj'⟩, ?_⟩
    exact Prod.ext (by show (i : ℤ) = z.1; omega) (by show (j : ℤ) - q = z.2; omega)

theorem mem_hexB {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ hexB p q ↔ -(q : ℤ) ≤ z.1 ∧ z.1 ≤ -1 ∧ z.2 ≤ p ∧ -(q : ℤ) ≤ z.1 + z.2 := by
  constructor
  · intro hz
    obtain ⟨⟨i, j⟩, hs, rfl⟩ := mem_image.mp hz
    simp only [mem_sigma, mem_range] at hs
    obtain ⟨hi, hj⟩ := hs
    show -(q : ℤ) ≤ -1 - (i : ℤ) ∧ -1 - (i : ℤ) ≤ -1 ∧ (p : ℤ) - (j : ℤ) ≤ p ∧
      -(q : ℤ) ≤ -1 - (i : ℤ) + ((p : ℤ) - (j : ℤ))
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -1 - z.1 by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ p - z.2 by omega)
    have hi' : i < q := by omega
    have hj' : j < p + q - i := by omega
    refine mem_image.mpr ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_range.mpr hi', mem_range.mpr hj'⟩, ?_⟩
    exact Prod.ext (by show -1 - (i : ℤ) = z.1; omega) (by show (p : ℤ) - (j : ℤ) = z.2; omega)

theorem hex_eq_union (p q : ℕ) : hex p q = hexA p q ∪ hexB p q := by
  ext z
  rw [mem_hex, mem_union, mem_hexA, mem_hexB]
  omega

theorem disjoint_hexA_hexB (p q : ℕ) : Disjoint (hexA p q) (hexB p q) := by
  refine Finset.disjoint_left.mpr (fun z ha hb => ?_)
  rw [mem_hexA] at ha
  rw [mem_hexB] at hb
  omega

theorem card_hexA (p q : ℕ) : (hexA p q).card = ∑ i ∈ range (p + 1), (p + q + 1 - i) := by
  unfold hexA
  rw [card_image_of_injective, card_sigma]
  · simp
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : a = c := by omega
    have e2 : b = d := by omega
    subst e1
    subst e2
    rfl

theorem card_hexB (p q : ℕ) : (hexB p q).card = ∑ i ∈ range q, (p + q - i) := by
  unfold hexB
  rw [card_image_of_injective, card_sigma]
  · simp
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : a = c := by omega
    have e2 : b = d := by omega
    subst e1
    subst e2
    rfl

theorem sum_sub_add_sum (m n : ℕ) (h : n ≤ m + 1) :
    ∑ i ∈ range n, (m - i) + ∑ i ∈ range n, i = n * m := by
  have e : ∀ i ∈ range n, (m - i) + i = m := fun i hi => by
    have := mem_range.mp hi
    omega
  rw [← sum_add_distrib, sum_congr rfl e, sum_const, card_range, smul_eq_mul]

theorem two_mul_sum_range (n : ℕ) : 2 * ∑ i ∈ range n, i + 2 * n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    nlinarith [ih]

/-- **Lemma 2, the count**: the hexagon has `T_{p+q+1} + pq` points (doubled). -/
theorem two_mul_card_hex (p q : ℕ) :
    2 * (hex p q).card = (p + q + 1) * (p + q + 2) + 2 * (p * q) := by
  rw [hex_eq_union, card_union_of_disjoint (disjoint_hexA_hexB p q), card_hexA, card_hexB]
  have hA := sum_sub_add_sum (p + q + 1) (p + 1) (by omega)
  have hB := sum_sub_add_sum (p + q) q (by omega)
  have g1 := two_mul_sum_range (p + 1)
  have g2 := two_mul_sum_range q
  nlinarith [hA, hB, g1, g2]

section Transport

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem image_add_image (φ : ℤ × ℤ →+ G) (a b : G) (X Y : Finset (ℤ × ℤ)) :
    X.image (fun z => a + φ z) + Y.image (fun z => b + φ z) = (X + Y).image (fun z => (a + b) + φ z) := by
  ext g
  constructor
  · intro hg
    obtain ⟨g1, h1, g2, h2, rfl⟩ := Finset.mem_add.mp hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
    refine mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
    show a + b + φ (x + y) = a + φ x + (b + φ y)
    rw [map_add]
    abel
  · intro hg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    refine Finset.mem_add.mpr ⟨_, mem_image.mpr ⟨x, hx, rfl⟩, _, mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    show a + φ x + (b + φ y) = a + b + φ (x + y)
    rw [map_add]
    abel

theorem mink_image (φ : ℤ × ℤ →+ G) (v : G) (X : Finset (ℤ × ℤ)) (n : ℕ) :
    mink (X.image (fun z => v + φ z)) n = (mink X n).image (fun z => n • v + φ z) := by
  induction n with
  | zero =>
    ext g
    simp only [mink_zero, Finset.mem_zero, mem_image]
    constructor
    · rintro rfl
      exact ⟨0, rfl, by simp⟩
    · rintro ⟨z, rfl, rfl⟩
      simp
  | succ k ih =>
    rw [mink_succ, ih, image_add_image, mink_succ, succ_nsmul]

theorem S_image (φ : ℤ × ℤ →+ G) (v w : G) (p q : ℕ) :
    S (T0.image (fun z => v + φ z)) (T0'.image (fun z => w + φ z)) p q =
      (S T0 T0' p q).image (fun z => (p • v + q • w) + φ z) := by
  unfold S
  rw [mink_image, mink_image, image_add_image]

/-- **Lemma 2 in any commutative group**: a triangle `{v, v + e₁, v + e₂}` with independent edge vectors (the image of the
standard triangle under an injective additive map, translated) and any translate of its opposite. -/
theorem two_mul_card_S_image (φ : ℤ × ℤ →+ G) (hφ : Function.Injective φ) (v w : G) (p q : ℕ) :
    2 * (S (T0.image (fun z => v + φ z)) (T0'.image (fun z => w + φ z)) p q).card =
      (p + q + 1) * (p + q + 2) + 2 * (p * q) := by
  rw [S_image, card_image_of_injective, S0_eq_hex, two_mul_card_hex]
  intro x y h
  have h' : (p • v + q • w) + φ x = (p • v + q • w) + φ y := h
  exact hφ (add_left_cancel h')

end Transport

/-- The three slanted bond displacements `d₁, d₂, d₃` (`d₁ + d₂ + d₃ = 0`), in the basis `d₁, d₂`. -/
def Tri : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, -1)}

/-- The opposite triangle `{-d₁, -d₂, -d₃}`. -/
def negTri : Finset (ℤ × ℤ) := {(-1, 0), (0, -1), (1, 1)}

theorem negTri_eq_neg : negTri = -Tri := by
  ext ⟨x, y⟩
  simp [negTri, Tri]

/-- The edge map: `(u, v) ↦ u (d₁ - d₃) + v (d₂ - d₃)`. -/
def φ0 : ℤ × ℤ →+ ℤ × ℤ where
  toFun z := (2 * z.1 + z.2, z.1 + 2 * z.2)
  map_zero' := by simp
  map_add' x y := Prod.ext
    (by show 2 * (x.1 + y.1) + (x.2 + y.2) = (2 * x.1 + x.2) + (2 * y.1 + y.2); ring)
    (by show (x.1 + y.1) + 2 * (x.2 + y.2) = (x.1 + 2 * x.2) + (y.1 + 2 * y.2); ring)

theorem φ0_injective : Function.Injective φ0 := by
  intro x y h
  have h1 : 2 * x.1 + x.2 = 2 * y.1 + y.2 := congrArg Prod.fst h
  have h2 : x.1 + 2 * x.2 = y.1 + 2 * y.2 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

theorem Tri_eq : Tri = T0.image (fun z => ((-1, -1) : ℤ × ℤ) + φ0 z) := by
  ext ⟨x, y⟩
  simp only [Tri, T0, φ0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro (h | h | h) <;> simp_all
  · rintro ⟨z, (rfl | rfl | rfl), h⟩ <;> simp_all <;> omega

theorem negTri_eq : negTri = T0'.image (fun z => ((1, 1) : ℤ × ℤ) + φ0 z) := by
  ext ⟨x, y⟩
  simp only [negTri, T0', φ0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro (h | h | h) <;> simp_all
  · rintro ⟨z, (rfl | rfl | rfl), h⟩ <;> simp_all <;> omega

theorem zero_mem_Tri_add_negTri : (0 : ℤ × ℤ) ∈ Tri + negTri :=
  Finset.mem_add.mpr ⟨(1, 0), by simp [Tri], (-1, 0), by simp [negTri], by simp⟩

theorem two_mul_card_S (p q : ℕ) :
    2 * (S Tri negTri p q).card = (p + q + 1) * (p + q + 2) + 2 * (p * q) := by
  rw [Tri_eq, negTri_eq]
  exact two_mul_card_S_image φ0 φ0_injective _ _ p q

/-- **Lemma 2**: `|S(p, q)| = T_{p+q+1} + pq`. -/
theorem card_S (p q : ℕ) : (S Tri negTri p q).card = (p + q + 1) * (p + q + 2) / 2 + p * q := by
  have h := two_mul_card_S p q
  omega

theorem card_S_succ_succ (p q : ℕ) :
    (S Tri negTri (p + 1) (q + 1)).card = (S Tri negTri p q).card + 3 * (p + q + 2) := by
  have h1 := two_mul_card_S (p + 1) (q + 1)
  have h2 := two_mul_card_S p q
  nlinarith [h1, h2]

/-- The shell between two nested hexagons. -/
theorem card_shell (p q : ℕ) :
    (S Tri negTri (p + 1) (q + 1) \ S Tri negTri p q).card = 3 * (p + q + 2) := by
  have hsub := S_subset_succ Tri negTri zero_mem_Tri_add_negTri p q
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hs := card_S_succ_succ p q
  omega

/-! ## Part 3: walks in a layered network -/

section Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The displacements of the ends of the walks of `n` steps from the origin of layer `t0` that end in layer `t`. A step up
from layer `s` to `s + 1` adds an element of `U s`; a step down from `s + 1` to `s` adds an element of `V s`. -/
def W (U V : ℤ → Finset G) (t0 : ℤ) : ℕ → ℤ → Finset G
  | 0, t => if t = t0 then 0 else ∅
  | n + 1, t => (W U V t0 n (t - 1) + U (t - 1)) ∪ (W U V t0 n (t + 1) + V t)

/-- Walks, step by step: `Reach U V t0 n t x` says a walk of `n` steps from the origin of layer `t0` ends in layer `t`
with displacement `x`. -/
inductive Reach (U V : ℤ → Finset G) (t0 : ℤ) : ℕ → ℤ → G → Prop
  | start : Reach U V t0 0 t0 0
  | up {n : ℕ} {t : ℤ} {x d : G} : Reach U V t0 n t x → d ∈ U t → Reach U V t0 (n + 1) (t + 1) (x + d)
  | down {n : ℕ} {t : ℤ} {x d : G} : Reach U V t0 n (t + 1) x → d ∈ V t → Reach U V t0 (n + 1) t (x + d)

theorem reach_of_mem_W (U V : ℤ → Finset G) (t0 : ℤ) :
    ∀ (n : ℕ) (t : ℤ) (x : G), x ∈ W U V t0 n t → Reach U V t0 n t x := by
  intro n
  induction n with
  | zero =>
    intro t x hx
    by_cases h : t = t0
    · subst h
      simp only [W, ite_true, Finset.mem_zero] at hx
      subst hx
      exact Reach.start
    · simp [W, h] at hx
  | succ k ih =>
    intro t x hx
    rw [W, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, d, hd, rfl⟩ := Finset.mem_add.mp hx
      have r := Reach.up (ih _ _ hy) hd
      rwa [sub_add_cancel] at r
    · obtain ⟨y, hy, d, hd, rfl⟩ := Finset.mem_add.mp hx
      exact Reach.down (ih _ _ hy) hd

theorem mem_W_of_reach (U V : ℤ → Finset G) (t0 : ℤ) {n : ℕ} {t : ℤ} {x : G}
    (r : Reach U V t0 n t x) : x ∈ W U V t0 n t := by
  induction r with
  | start => simp [W]
  | up r hd ih =>
    rw [W, add_sub_cancel_right]
    exact mem_union_left _ (Finset.add_mem_add ih hd)
  | down r hd ih =>
    rw [W]
    exact mem_union_right _ (Finset.add_mem_add ih hd)

theorem mem_W_iff (U V : ℤ → Finset G) (t0 : ℤ) (n : ℕ) (t : ℤ) (x : G) :
    x ∈ W U V t0 n t ↔ Reach U V t0 n t x :=
  ⟨reach_of_mem_W U V t0 n t x, mem_W_of_reach U V t0⟩

/-- No walk of `n` steps ends in layer `t` unless `|t - t0| ≤ n` and `n - |t - t0|` is even. -/
theorem W_empty (U V : ℤ → Finset G) (t0 : ℤ) :
    ∀ (n : ℕ) (t : ℤ), ¬((t - t0).natAbs ≤ n ∧ (n + (t - t0).natAbs) % 2 = 0) → W U V t0 n t = ∅ := by
  intro n
  induction n with
  | zero =>
    intro t h
    have ht : t ≠ t0 := by
      intro e
      apply h
      omega
    simp [W, ht]
  | succ k ih =>
    intro t h
    have h1 := ih (t - 1) (by omega)
    have h2 := ih (t + 1) (by omega)
    simp [W, h1, h2]

/-- **Theorem 1, the walk sets.** Each layer of bonds is vertical (`U t + V t = {0}`) or slanted (`U t + V t = H`), `0 ∈ H`,
every layer of atoms is next to a slanted layer of bonds, and `P t` is the set reached by the monotone walks. Then the walks
of `|t - t0| + 2m` steps reach exactly `P t + mH`. -/
theorem W_main (U V : ℤ → Finset G) (t0 : ℤ) (H : Finset G) (P : ℤ → Finset G)
    (hH0 : (0 : G) ∈ H)
    (hUV : ∀ t, U t + V t = 0 ∨ U t + V t = H)
    (hslant : ∀ t, U (t - 1) + V (t - 1) = H ∨ U t + V t = H)
    (hP0 : P t0 = 0)
    (hPu : ∀ t, t0 ≤ t → P (t + 1) = P t + U t)
    (hPd : ∀ t, t ≤ t0 → P (t - 1) = P t + V (t - 1)) :
    ∀ (n : ℕ) (t : ℤ) (m : ℕ), n = (t - t0).natAbs + 2 * m → W U V t0 n t = P t + mink H m := by
  intro n
  induction n with
  | zero =>
    intro t m h
    have ht : t = t0 := by omega
    have hm : m = 0 := by omega
    rw [ht, hm, hP0]
    simp [W]
  | succ k ih =>
    intro t m h
    rw [W]
    rcases lt_trichotomy t t0 with hlt | heq | hgt
    · -- below the starting layer: the last step down is the main term
      have e2 : W U V t0 k (t + 1) = P (t + 1) + mink H m := ih (t + 1) m (by omega)
      have eP : P t = P (t + 1) + V t := by
        have hp := hPd (t + 1) (by omega)
        rwa [add_sub_cancel_right] at hp
      have sub1 : W U V t0 k (t - 1) + U (t - 1) ⊆ P t + mink H m := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · rw [W_empty U V t0 k (t - 1) (by omega)]
          simp
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [ih (t - 1) m' (by omega), hPd t (le_of_lt hlt)]
          have e : P t + V (t - 1) + mink H m' + U (t - 1) = P t + mink H m' + (U (t - 1) + V (t - 1)) := by
            abel
          rw [e]
          exact absorb hH0 (hUV (t - 1)) (P t) m'
      have e2' : W U V t0 k (t + 1) + V t = P t + mink H m := by
        rw [e2, eP]
        abel
      rw [e2']
      exact Finset.union_eq_right.mpr sub1
    · -- the starting layer: one of the two neighbouring layers of bonds is slanted
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hP0' : P t = 0 := by rw [heq]; exact hP0
      have e1 : W U V t0 k (t - 1) = P (t - 1) + mink H m' := ih (t - 1) m' (by omega)
      have e2 : W U V t0 k (t + 1) = P (t + 1) + mink H m' := ih (t + 1) m' (by omega)
      have a1 : P (t - 1) + mink H m' + U (t - 1) = mink H m' + (U (t - 1) + V (t - 1)) := by
        rw [hPd t (le_of_eq heq), hP0']
        abel
      have a2 : P (t + 1) + mink H m' + V t = mink H m' + (U t + V t) := by
        rw [hPu t (le_of_eq heq.symm), hP0']
        abel
      rw [e1, e2, a1, a2, hP0', zero_add, mink_succ]
      have s0 : mink H m' ⊆ mink H m' + H := subset_add_of_zero_mem hH0 _
      rcases hslant t with h1 | h2
      · rw [h1]
        rcases hUV t with h0 | h0
        · rw [h0, add_zero]
          exact Finset.union_eq_left.mpr s0
        · rw [h0]
          exact Finset.union_self _
      · rw [h2]
        rcases hUV (t - 1) with h0 | h0
        · rw [h0, add_zero]
          exact Finset.union_eq_right.mpr s0
        · rw [h0]
          exact Finset.union_self _
    · -- above the starting layer: the last step up is the main term
      have e1 : W U V t0 k (t - 1) = P (t - 1) + mink H m := ih (t - 1) m (by omega)
      have eP : P t = P (t - 1) + U (t - 1) := by
        have hp := hPu (t - 1) (by omega)
        rwa [sub_add_cancel] at hp
      have sub2 : W U V t0 k (t + 1) + V t ⊆ P t + mink H m := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · rw [W_empty U V t0 k (t + 1) (by omega)]
          simp
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [ih (t + 1) m' (by omega), hPu t (le_of_lt hgt)]
          have e : P t + U t + mink H m' + V t = P t + mink H m' + (U t + V t) := by
            abel
          rw [e]
          exact absorb hH0 (hUV t) (P t) m'
      have e1' : W U V t0 k (t - 1) + U (t - 1) = P t + mink H m := by
        rw [e1, eP]
        abel
      rw [e1']
      exact Finset.union_eq_left.mpr sub2

/-- The points of layer `t` first reached at step `|t - t0| + 2(m + 1)`: a hexagon-type shell. -/
theorem W_first (U V : ℤ → Finset G) (t0 : ℤ) (H : Finset G) (P : ℤ → Finset G)
    (hH0 : (0 : G) ∈ H)
    (hUV : ∀ t, U t + V t = 0 ∨ U t + V t = H)
    (hslant : ∀ t, U (t - 1) + V (t - 1) = H ∨ U t + V t = H)
    (hP0 : P t0 = 0)
    (hPu : ∀ t, t0 ≤ t → P (t + 1) = P t + U t)
    (hPd : ∀ t, t ≤ t0 → P (t - 1) = P t + V (t - 1)) (t : ℤ) (m : ℕ) :
    (W U V t0 ((t - t0).natAbs + 2 * (m + 1)) t).filter
        (fun x => ∀ j < (t - t0).natAbs + 2 * (m + 1), x ∉ W U V t0 j t) =
      (P t + mink H (m + 1)) \ (P t + mink H m) := by
  have main := W_main U V t0 H P hH0 hUV hslant hP0 hPu hPd
  ext x
  rw [mem_filter, mem_sdiff, main _ t (m + 1) rfl]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun hx' => hall ((t - t0).natAbs + 2 * m) (by omega) ?_⟩
    rw [main _ t m rfl]
    exact hx'
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, fun j hj hxj => hnot ?_⟩
    by_cases c : (t - t0).natAbs ≤ j ∧ (j + (t - t0).natAbs) % 2 = 0
    · obtain ⟨m'', hm''⟩ : ∃ m'', j = (t - t0).natAbs + 2 * m'' :=
        ⟨(j - (t - t0).natAbs) / 2, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, m = m'' + e := ⟨m - m'', by omega⟩
      rw [main j t m'' hm''] at hxj
      exact Finset.add_subset_add_left (mink_subset_add hH0 m'' e) hxj
    · rw [W_empty U V t0 j t c] at hxj
      simp at hxj

end Walk

/-! ## Part 4: the c/h stackings -/

/-- The steps up from layer `t`: vertical for even `t`; for odd `t` the triangle, or its opposite, by the Hägg sign `σ t`. -/
def U (σ : ℤ → Bool) (t : ℤ) : Finset (ℤ × ℤ) :=
  if t % 2 = 0 then 0 else if σ t = true then Tri else negTri

/-- The steps down to layer `t` from `t + 1`: the opposites of the steps up. -/
def V (σ : ℤ → Bool) (t : ℤ) : Finset (ℤ × ℤ) :=
  if t % 2 = 0 then 0 else if σ t = true then negTri else Tri

theorem V_eq_neg_U (σ : ℤ → Bool) (t : ℤ) : V σ t = -U σ t := by
  unfold U V
  by_cases h : t % 2 = 0
  · simp [h]
  · cases hs : σ t <;> simp [h, negTri_eq_neg]

/-- A slanted back-and-forth: the seven-point hexagon. -/
def Hx : Finset (ℤ × ℤ) := Tri + negTri

theorem UV_even (σ : ℤ → Bool) (t : ℤ) (h : t % 2 = 0) : U σ t + V σ t = 0 := by
  simp [U, V, h]

theorem UV_odd (σ : ℤ → Bool) (t : ℤ) (h : ¬t % 2 = 0) : U σ t + V σ t = Hx := by
  unfold U V Hx
  simp only [h, ↓reduceIte]
  cases hs : σ t
  · simp [add_comm]
  · simp

theorem UV_cases (σ : ℤ → Bool) (t : ℤ) : U σ t + V σ t = 0 ∨ U σ t + V σ t = Hx := by
  by_cases h : t % 2 = 0
  · exact Or.inl (UV_even σ t h)
  · exact Or.inr (UV_odd σ t h)

/-- Every atom is next to a slanted layer of bonds: an upper atom (odd `t`) above it, a lower atom (even `t`) below it. -/
theorem UV_slant (σ : ℤ → Bool) (t : ℤ) : U σ (t - 1) + V σ (t - 1) = Hx ∨ U σ t + V σ t = Hx := by
  by_cases h : t % 2 = 0
  · exact Or.inl (UV_odd σ (t - 1) (by omega))
  · exact Or.inr (UV_odd σ t h)

/-- The number of slanted layers of bonds `j` with `lo ≤ j < hi` (`j` odd) of Hägg sign `v`. -/
def cnt (σ : ℤ → Bool) (v : Bool) (lo hi : ℤ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun j => j % 2 = 1 ∧ σ j = v)).card

theorem cnt_empty (σ : ℤ → Bool) (v : Bool) (lo hi : ℤ) (h : hi ≤ lo) : cnt σ v lo hi = 0 := by
  unfold cnt
  rw [Finset.Ico_eq_empty (by omega)]
  rfl

theorem cnt_succ (σ : ℤ → Bool) (v : Bool) (lo hi : ℤ) (h : lo ≤ hi) :
    cnt σ v lo (hi + 1) = cnt σ v lo hi + if hi % 2 = 1 ∧ σ hi = v then 1 else 0 := by
  have e : Finset.Ico lo (hi + 1) = insert hi (Finset.Ico lo hi) := by
    ext j
    simp only [Finset.mem_Ico, mem_insert]
    omega
  unfold cnt
  rw [e, filter_insert]
  split_ifs with c
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_pred (σ : ℤ → Bool) (v : Bool) (lo hi : ℤ) (h : lo ≤ hi) :
    cnt σ v (lo - 1) hi = cnt σ v lo hi + if (lo - 1) % 2 = 1 ∧ σ (lo - 1) = v then 1 else 0 := by
  have e : Finset.Ico (lo - 1) hi = insert (lo - 1) (Finset.Ico lo hi) := by
    ext j
    simp only [Finset.mem_Ico, mem_insert]
    omega
  unfold cnt
  rw [e, filter_insert]
  split_ifs with c
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The slanted crossings between `t0` and `t` that add `Tri`, in the direction from `t0` to `t`: the `+` layers going up,
the `-` layers going down. -/
def cntA (σ : ℤ → Bool) (t0 t : ℤ) : ℕ := cnt σ true t0 t + cnt σ false t t0

/-- The slanted crossings between `t0` and `t` that add `negTri`. -/
def cntB (σ : ℤ → Bool) (t0 t : ℤ) : ℕ := cnt σ false t0 t + cnt σ true t t0

theorem cntA_succ (σ : ℤ → Bool) (t0 t : ℤ) (h : t0 ≤ t) :
    cntA σ t0 (t + 1) = cntA σ t0 t + if t % 2 = 1 ∧ σ t = true then 1 else 0 := by
  unfold cntA
  rw [cnt_succ σ true t0 t h, cnt_empty σ false (t + 1) t0 (by omega), cnt_empty σ false t t0 h]
  ring

theorem cntB_succ (σ : ℤ → Bool) (t0 t : ℤ) (h : t0 ≤ t) :
    cntB σ t0 (t + 1) = cntB σ t0 t + if t % 2 = 1 ∧ σ t = false then 1 else 0 := by
  unfold cntB
  rw [cnt_succ σ false t0 t h, cnt_empty σ true (t + 1) t0 (by omega), cnt_empty σ true t t0 h]
  ring

theorem cntA_pred (σ : ℤ → Bool) (t0 t : ℤ) (h : t ≤ t0) :
    cntA σ t0 (t - 1) = cntA σ t0 t + if (t - 1) % 2 = 1 ∧ σ (t - 1) = false then 1 else 0 := by
  unfold cntA
  rw [cnt_pred σ false t t0 h, cnt_empty σ true t0 (t - 1) (by omega), cnt_empty σ true t0 t h]
  ring

theorem cntB_pred (σ : ℤ → Bool) (t0 t : ℤ) (h : t ≤ t0) :
    cntB σ t0 (t - 1) = cntB σ t0 t + if (t - 1) % 2 = 1 ∧ σ (t - 1) = true then 1 else 0 := by
  unfold cntB
  rw [cnt_pred σ true t t0 h, cnt_empty σ false t0 (t - 1) (by omega), cnt_empty σ false t0 t h]
  ring

/-- The set reached by the monotone walks from layer `t0` to layer `t`. -/
def P (σ : ℤ → Bool) (t0 t : ℤ) : Finset (ℤ × ℤ) := S Tri negTri (cntA σ t0 t) (cntB σ t0 t)

theorem P_zero (σ : ℤ → Bool) (t0 : ℤ) : P σ t0 t0 = 0 := by
  unfold P cntA cntB
  rw [cnt_empty σ true t0 t0 le_rfl, cnt_empty σ false t0 t0 le_rfl]
  simp [S]

theorem P_up (σ : ℤ → Bool) (t0 : ℤ) : ∀ t, t0 ≤ t → P σ t0 (t + 1) = P σ t0 t + U σ t := by
  intro t ht
  unfold P
  rw [cntA_succ σ t0 t ht, cntB_succ σ t0 t ht]
  by_cases he : t % 2 = 0
  · simp [U, he]
  · have ho : t % 2 = 1 := by omega
    unfold U
    simp only [he, ↓reduceIte]
    cases hs : σ t
    · simp [ho, S_succ_right]
    · simp [ho, S_succ_left]

theorem P_down (σ : ℤ → Bool) (t0 : ℤ) : ∀ t, t ≤ t0 → P σ t0 (t - 1) = P σ t0 t + V σ (t - 1) := by
  intro t ht
  unfold P
  rw [cntA_pred σ t0 t ht, cntB_pred σ t0 t ht]
  by_cases he : (t - 1) % 2 = 0
  · simp [V, he]
  · have ho : (t - 1) % 2 = 1 := by omega
    unfold V
    simp only [he, ↓reduceIte]
    cases hs : σ (t - 1)
    · simp [ho, S_succ_left]
    · simp [ho, S_succ_right]

/-- **Theorem 1, the walk sets of a stacking**: the walks of `|t - t0| + 2m` steps from an atom of layer `t0` reach in layer `t`
exactly the set `S(a + m, b + m)`, `a`, `b` the numbers of + and − signs between the two layers. -/
theorem W_stack (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (m : ℕ) (h : n = (t - t0).natAbs + 2 * m) :
    W (U σ) (V σ) t0 n t = S Tri negTri (cntA σ t0 t + m) (cntB σ t0 t + m) := by
  rw [W_main (U σ) (V σ) t0 Hx (P σ t0) zero_mem_Tri_add_negTri (UV_cases σ) (UV_slant σ) (P_zero σ t0)
    (P_up σ t0) (P_down σ t0) n t m h]
  unfold P Hx
  rw [S_add_mink]

/-- The atoms of layer `t` at distance exactly `n` from the atom at the origin of layer `t0`: reached by a walk of `n` steps
and by no shorter walk. -/
def atDist (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) : Finset (ℤ × ℤ) :=
  (W (U σ) (V σ) t0 n t).filter (fun x => ∀ j < n, x ∉ W (U σ) (V σ) t0 j t)

/-- **Theorem 1**: no atom of layer `t` at distance `n` unless `n = |t - t0| + 2m`. -/
theorem rule_none (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ)
    (h : ¬((t - t0).natAbs ≤ n ∧ (n + (t - t0).natAbs) % 2 = 0)) : atDist σ t0 n t = ∅ := by
  unfold atDist
  rw [W_empty (U σ) (V σ) t0 n t h]
  rfl

/-- **Theorem 1**, `n = |t - t0|`: the count is `T_{s+1} + ab`, `s = a + b`. -/
theorem rule_first (σ : ℤ → Bool) (t0 t : ℤ) :
    (atDist σ t0 (t - t0).natAbs t).card =
      (cntA σ t0 t + cntB σ t0 t + 1) * (cntA σ t0 t + cntB σ t0 t + 2) / 2 + cntA σ t0 t * cntB σ t0 t := by
  unfold atDist
  rw [filter_true_of_mem (fun x _ j hj => by simp [W_empty (U σ) (V σ) t0 j t (by omega)]),
    W_stack σ t0 _ t 0 (by omega), card_S]
  simp

/-- **Theorem 1**, `n = |t - t0| + 2m`, `m ≥ 1`: the count is `3 (s + 2m)`, whatever the split. -/
theorem rule_later (σ : ℤ → Bool) (t0 t : ℤ) (m : ℕ) :
    (atDist σ t0 ((t - t0).natAbs + 2 * (m + 1)) t).card =
      3 * (cntA σ t0 t + cntB σ t0 t + 2 * (m + 1)) := by
  unfold atDist
  rw [W_first (U σ) (V σ) t0 Hx (P σ t0) zero_mem_Tri_add_negTri (UV_cases σ) (UV_slant σ) (P_zero σ t0)
    (P_up σ t0) (P_down σ t0) t m]
  unfold P Hx
  rw [S_add_mink, S_add_mink]
  have hsub : S Tri negTri (cntA σ t0 t + m) (cntB σ t0 t + m) ⊆
      S Tri negTri (cntA σ t0 t + (m + 1)) (cntB σ t0 t + (m + 1)) :=
    S_subset_succ Tri negTri zero_mem_Tri_add_negTri _ _
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hs : (S Tri negTri (cntA σ t0 t + (m + 1)) (cntB σ t0 t + (m + 1))).card =
      (S Tri negTri (cntA σ t0 t + m) (cntB σ t0 t + m)).card +
        3 * (cntA σ t0 t + m + (cntB σ t0 t + m) + 2) :=
    card_S_succ_succ _ _
  omega

/-! ## Part 5: the count of an atom (Corollary) and when two atoms count alike (Theorem 2) -/

/-- Cubic diamond: every Hägg sign `+`. -/
def diamond : ℤ → Bool := fun _ => true

theorem card_first (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : n = (t - t0).natAbs) :
    (atDist σ t0 n t).card =
      (cntA σ t0 t + cntB σ t0 t + 1) * (cntA σ t0 t + cntB σ t0 t + 2) / 2 + cntA σ t0 t * cntB σ t0 t := by
  subst h
  exact rule_first σ t0 t

theorem card_later (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (m : ℕ) (h : n = (t - t0).natAbs + 2 * (m + 1)) :
    (atDist σ t0 n t).card = 3 * (cntA σ t0 t + cntB σ t0 t + 2 * (m + 1)) := by
  subst h
  exact rule_later σ t0 t m

/-- The number of slanted layers of bonds `j` with `lo ≤ j < hi`. -/
def oddc (lo hi : ℤ) : ℕ := ((Finset.Ico lo hi).filter (fun j => j % 2 = 1)).card

theorem cnt_add (σ : ℤ → Bool) (lo hi : ℤ) : cnt σ true lo hi + cnt σ false lo hi = oddc lo hi := by
  unfold cnt oddc
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  cases hs : σ j <;> by_cases h : j % 2 = 1 <;> simp [h]

/-- The number `s = a + b` of slanted crossings between two layers does not depend on the signs. -/
theorem cntA_add_cntB (σ : ℤ → Bool) (t0 t : ℤ) : cntA σ t0 t + cntB σ t0 t = oddc t0 t + oddc t t0 := by
  have h1 := cnt_add σ t0 t
  have h2 := cnt_add σ t t0
  unfold cntA cntB
  omega

theorem cnt_diamond_false (lo hi : ℤ) : cnt diamond false lo hi = 0 := by
  simp [cnt, diamond]

/-- In cubic diamond every product of the numbers of + and − signs is zero. -/
theorem diamond_prod (t0 t : ℤ) : cntA diamond t0 t * cntB diamond t0 t = 0 := by
  unfold cntA cntB
  rw [cnt_diamond_false, cnt_diamond_false]
  rcases le_total t0 t with h | h
  · rw [cnt_empty diamond true t t0 h]
    simp
  · rw [cnt_empty diamond true t0 t h]
    simp

theorem cntA_self (σ : ℤ → Bool) (t : ℤ) : cntA σ t t = 0 := by
  unfold cntA
  simp [cnt_empty σ true t t le_rfl, cnt_empty σ false t t le_rfl]

theorem cntB_self (σ : ℤ → Bool) (t : ℤ) : cntB σ t t = 0 := by
  unfold cntB
  simp [cnt_empty σ true t t le_rfl, cnt_empty σ false t t le_rfl]

/-- A layer short of the end: the same number of atoms as in cubic diamond. -/
theorem layer_same (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : (t - t0).natAbs ≠ n) :
    (atDist σ t0 n t).card = (atDist diamond t0 n t).card := by
  have hs : cntA σ t0 t + cntB σ t0 t = cntA diamond t0 t + cntB diamond t0 t := by
    rw [cntA_add_cntB, cntA_add_cntB]
  by_cases c : (t - t0).natAbs ≤ n ∧ (n + (t - t0).natAbs) % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = (t - t0).natAbs + 2 * (m + 1) :=
      ⟨(n - (t - t0).natAbs) / 2 - 1, by omega⟩
    rw [card_later σ t0 n t m hm, card_later diamond t0 n t m hm, hs]
  · rw [rule_none σ t0 n t c, rule_none diamond t0 n t c]

/-- The end layer: the number of atoms of cubic diamond plus the product of the numbers of + and − signs. -/
theorem layer_end (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) (t : ℤ) (h : (t - t0).natAbs = n) :
    (atDist σ t0 n t).card = (atDist diamond t0 n t).card + cntA σ t0 t * cntB σ t0 t := by
  have hs : cntA σ t0 t + cntB σ t0 t = cntA diamond t0 t + cntB diamond t0 t := by
    rw [cntA_add_cntB, cntA_add_cntB]
  rw [card_first σ t0 n t h.symm, card_first diamond t0 n t h.symm, diamond_prod, hs, add_zero]

/-- The number of atoms of a layer is fixed by its distance in layers, the number of slanted crossings and the product of the
numbers of + and − signs. -/
theorem layer_det (σ σ' : ℤ → Bool) (t0 t0' : ℤ) (n : ℕ) (t t' : ℤ)
    (hd : (t - t0).natAbs = (t' - t0').natAbs)
    (hs : cntA σ t0 t + cntB σ t0 t = cntA σ' t0' t' + cntB σ' t0' t')
    (hp : cntA σ t0 t * cntB σ t0 t = cntA σ' t0' t' * cntB σ' t0' t') :
    (atDist σ t0 n t).card = (atDist σ' t0' n t').card := by
  by_cases c : (t - t0).natAbs ≤ n ∧ (n + (t - t0).natAbs) % 2 = 0
  · by_cases e : n = (t - t0).natAbs
    · rw [card_first σ t0 n t e, card_first σ' t0' n t' (by omega), hs, hp]
    · obtain ⟨m, hm⟩ : ∃ m, n = (t - t0).natAbs + 2 * (m + 1) :=
        ⟨(n - (t - t0).natAbs) / 2 - 1, by omega⟩
      rw [card_later σ t0 n t m hm, card_later σ' t0' n t' m (by omega), hs]
  · rw [rule_none σ t0 n t c, rule_none σ' t0' n t' (by rw [← hd]; exact c)]

/-- The count of an atom of layer `t0` at distance `n`: its own layer and the layers `t0 + d`, `t0 - d` for `1 ≤ d ≤ n`
(farther layers hold no atom at distance `n`, `rule_none`). -/
def total (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) : ℕ :=
  (atDist σ t0 n t0).card + ∑ d ∈ range n, (atDist σ t0 n (t0 + ((d + 1 : ℕ) : ℤ))).card +
    ∑ d ∈ range n, (atDist σ t0 n (t0 - ((d + 1 : ℕ) : ℤ))).card

/-- **Corollary (the count of an atom)**: `S(n) = D(n) + a⁺b⁺ + a⁻b⁻`, for an atom of any layer `t0` (even: a lower atom,
first bond up vertical; odd: an upper atom, first bond up slanted). `D(n)` is the count of the same atom in cubic diamond. -/
theorem corollary (σ : ℤ → Bool) (t0 : ℤ) (n : ℕ) :
    total σ t0 n = total diamond t0 n + cntA σ t0 (t0 + (n : ℤ)) * cntB σ t0 (t0 + (n : ℤ)) +
      cntA σ t0 (t0 - (n : ℤ)) * cntB σ t0 (t0 - (n : ℤ)) := by
  cases n with
  | zero =>
    have h := layer_end σ t0 0 t0 (by omega)
    unfold total
    simp only [range_zero, sum_empty, add_zero]
    rw [h]
    simp [cntA_self]
  | succ m =>
    unfold total
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    have h0 := layer_same σ t0 (m + 1) t0 (by omega)
    have hU : ∑ d ∈ range m, (atDist σ t0 (m + 1) (t0 + ((d + 1 : ℕ) : ℤ))).card =
        ∑ d ∈ range m, (atDist diamond t0 (m + 1) (t0 + ((d + 1 : ℕ) : ℤ))).card :=
      sum_congr rfl (fun d hd => layer_same σ t0 (m + 1) _ (by have := mem_range.mp hd; omega))
    have hD : ∑ d ∈ range m, (atDist σ t0 (m + 1) (t0 - ((d + 1 : ℕ) : ℤ))).card =
        ∑ d ∈ range m, (atDist diamond t0 (m + 1) (t0 - ((d + 1 : ℕ) : ℤ))).card :=
      sum_congr rfl (fun d hd => layer_same σ t0 (m + 1) _ (by have := mem_range.mp hd; omega))
    have eU := layer_end σ t0 (m + 1) (t0 + ((m + 1 : ℕ) : ℤ)) (by omega)
    have eD := layer_end σ t0 (m + 1) (t0 - ((m + 1 : ℕ) : ℤ)) (by omega)
    rw [h0, hU, hD, eU, eD]
    ring

/-! ### The sign sequences of an atom

Signs are a function `σ : ℤ → Bool` (`true` = `+`), infinite in both directions, read on the odd indices. A lower atom is put in
layer `0`, an upper atom in layer `1`; for both, the `k`-th slanted crossing going up is the layer of bonds `2k - 1` and the
`k`-th going down is `-(2k - 1)`. -/

/-- The number of signs `v` among the first `k` slanted crossings going up. -/
def cU (σ : ℤ → Bool) (v : Bool) (k : ℕ) : ℕ := ∑ i ∈ range k, if σ (2 * (i : ℤ) + 1) = v then 1 else 0

/-- The number of signs `v` among the first `k` slanted crossings going down. -/
def cD (σ : ℤ → Bool) (v : Bool) (k : ℕ) : ℕ := ∑ i ∈ range k, if σ (-(2 * (i : ℤ) + 1)) = v then 1 else 0

theorem cU_add (σ : ℤ → Bool) (k : ℕ) : cU σ true k + cU σ false k = k := by
  unfold cU
  rw [← sum_add_distrib]
  have h : ∀ i ∈ range k, ((if σ (2 * (i : ℤ) + 1) = true then 1 else 0) +
      (if σ (2 * (i : ℤ) + 1) = false then 1 else 0) : ℕ) = 1 := fun i _ => by
    cases σ (2 * (i : ℤ) + 1) <;> simp
  rw [sum_congr rfl h]
  simp

theorem cD_add (σ : ℤ → Bool) (k : ℕ) : cD σ true k + cD σ false k = k := by
  unfold cD
  rw [← sum_add_distrib]
  have h : ∀ i ∈ range k, ((if σ (-(2 * (i : ℤ) + 1)) = true then 1 else 0) +
      (if σ (-(2 * (i : ℤ) + 1)) = false then 1 else 0) : ℕ) = 1 := fun i _ => by
    cases σ (-(2 * (i : ℤ) + 1)) <;> simp
  rw [sum_congr rfl h]
  simp

theorem cnt_up0 (σ : ℤ → Bool) (v : Bool) (n : ℕ) : cnt σ v 0 (n : ℤ) = cU σ v (n / 2) := by
  induction n with
  | zero => simpa [cU] using cnt_empty σ v 0 0 le_rfl
  | succ n ih =>
    have h := cnt_succ σ v 0 (n : ℤ) (by omega)
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [e, h, ih]
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
    · have e1 : n / 2 = j := by omega
      have e2 : (n + 1) / 2 = j := by omega
      have hne : ¬((n : ℤ) % 2 = 1) := by omega
      rw [e1, e2]
      simp [hne]
    · have e1 : n / 2 = j := by omega
      have e2 : (n + 1) / 2 = j + 1 := by omega
      have hodd : (n : ℤ) % 2 = 1 := by omega
      have hc : (n : ℤ) = 2 * (j : ℤ) + 1 := by omega
      rw [e1, e2, cU, cU, sum_range_succ, ← hc]
      simp [hodd]

theorem cnt_down0 (σ : ℤ → Bool) (v : Bool) (n : ℕ) : cnt σ v (-(n : ℤ)) 0 = cD σ v ((n + 1) / 2) := by
  induction n with
  | zero => simpa [cD] using cnt_empty σ v 0 0 le_rfl
  | succ n ih =>
    have h := cnt_pred σ v (-(n : ℤ)) 0 (by omega)
    have e : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
    rw [e, h, ih]
    generalize hx : -(n : ℤ) - 1 = x
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
    · have e1 : (n + 1) / 2 = j := by omega
      have e2 : (n + 1 + 1) / 2 = j + 1 := by omega
      have hodd : x % 2 = 1 := by omega
      have hc : x = -(2 * (j : ℤ) + 1) := by omega
      rw [e1, e2, cD, cD, sum_range_succ, ← hc]
      simp [hodd]
    · have e1 : (n + 1) / 2 = j + 1 := by omega
      have e2 : (n + 1 + 1) / 2 = j + 1 := by omega
      have hne : ¬(x % 2 = 1) := by omega
      rw [e1, e2]
      simp [hne]

theorem cnt_up1 (σ : ℤ → Bool) (v : Bool) (n : ℕ) : cnt σ v 1 (1 + (n : ℤ)) = cU σ v ((n + 1) / 2) := by
  have h := cnt_pred σ v 1 (1 + (n : ℤ)) (by omega)
  have e : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
  simp at h
  rw [← h, ← e, cnt_up0]

theorem cnt_down1 (σ : ℤ → Bool) (v : Bool) (n : ℕ) : cnt σ v (1 - (n : ℤ)) 1 = cD σ v (n / 2) := by
  cases n with
  | zero => simpa [cD] using cnt_empty σ v 1 1 le_rfl
  | succ m =>
    have h := cnt_succ σ v (-(m : ℤ)) 0 (by omega)
    have e : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by omega
    simp at h
    rw [e, h, cnt_down0]

theorem cntA_up0 (σ : ℤ → Bool) (n : ℕ) : cntA σ 0 (n : ℤ) = cU σ true (n / 2) := by
  have h1 := cnt_up0 σ true n
  have h2 := cnt_empty σ false (n : ℤ) 0 (by omega)
  unfold cntA
  omega

theorem cntB_up0 (σ : ℤ → Bool) (n : ℕ) : cntB σ 0 (n : ℤ) = cU σ false (n / 2) := by
  have h1 := cnt_up0 σ false n
  have h2 := cnt_empty σ true (n : ℤ) 0 (by omega)
  unfold cntB
  omega

theorem cntA_down0 (σ : ℤ → Bool) (n : ℕ) : cntA σ 0 (-(n : ℤ)) = cD σ false ((n + 1) / 2) := by
  have h1 := cnt_down0 σ false n
  have h2 := cnt_empty σ true 0 (-(n : ℤ)) (by omega)
  unfold cntA
  omega

theorem cntB_down0 (σ : ℤ → Bool) (n : ℕ) : cntB σ 0 (-(n : ℤ)) = cD σ true ((n + 1) / 2) := by
  have h1 := cnt_down0 σ true n
  have h2 := cnt_empty σ false 0 (-(n : ℤ)) (by omega)
  unfold cntB
  omega

theorem cntA_up1 (σ : ℤ → Bool) (n : ℕ) : cntA σ 1 (1 + (n : ℤ)) = cU σ true ((n + 1) / 2) := by
  have h1 := cnt_up1 σ true n
  have h2 := cnt_empty σ false (1 + (n : ℤ)) 1 (by omega)
  unfold cntA
  omega

theorem cntB_up1 (σ : ℤ → Bool) (n : ℕ) : cntB σ 1 (1 + (n : ℤ)) = cU σ false ((n + 1) / 2) := by
  have h1 := cnt_up1 σ false n
  have h2 := cnt_empty σ true (1 + (n : ℤ)) 1 (by omega)
  unfold cntB
  omega

theorem cntA_down1 (σ : ℤ → Bool) (n : ℕ) : cntA σ 1 (1 - (n : ℤ)) = cD σ false (n / 2) := by
  have h1 := cnt_down1 σ false n
  have h2 := cnt_empty σ true 1 (1 - (n : ℤ)) (by omega)
  unfold cntA
  omega

theorem cntB_down1 (σ : ℤ → Bool) (n : ℕ) : cntB σ 1 (1 - (n : ℤ)) = cD σ true (n / 2) := by
  have h1 := cnt_down1 σ true n
  have h2 := cnt_empty σ false 1 (1 - (n : ℤ)) (by omega)
  unfold cntB
  omega

/-- `F(k)`: the product of the numbers of + and − signs of the first `k` slanted crossings going up. -/
def Fu (σ : ℤ → Bool) (k : ℕ) : ℕ := cU σ true k * cU σ false k

/-- `G(k)`: the product of the numbers of + and − signs of the first `k` slanted crossings going down. -/
def Fd (σ : ℤ → Bool) (k : ℕ) : ℕ := cD σ true k * cD σ false k

theorem Fu_zero (σ : ℤ → Bool) : Fu σ 0 = 0 := by simp [Fu, cU]

theorem Fd_zero (σ : ℤ → Bool) : Fd σ 0 = 0 := by simp [Fd, cD]

/-- **Corollary, a lower atom** (layer `0`): `S(n) = D(n) + F(⌊n/2⌋) + G(⌈n/2⌉)`. -/
theorem corollary_lower (σ : ℤ → Bool) (n : ℕ) :
    total σ 0 n = total diamond 0 n + Fu σ (n / 2) + Fd σ ((n + 1) / 2) := by
  have h := corollary σ 0 n
  rw [zero_add, zero_sub, cntA_up0, cntB_up0, cntA_down0, cntB_down0] at h
  rw [h]
  unfold Fu Fd
  ring

/-- **Corollary, an upper atom** (layer `1`): `S(n) = D(n) + F(⌈n/2⌉) + G(⌊n/2⌋)`. -/
theorem corollary_upper (σ : ℤ → Bool) (n : ℕ) :
    total σ 1 n = total diamond 1 n + Fu σ ((n + 1) / 2) + Fd σ (n / 2) := by
  have h := corollary σ 1 n
  rw [cntA_up1, cntB_up1, cntA_down1, cntB_down1] at h
  rw [h]
  unfold Fu Fd
  ring

/-- In cubic diamond a lower and an upper atom have the same count. -/
theorem diamond_total (n : ℕ) : total diamond 0 n = total diamond 1 n := by
  have h0 : (atDist diamond 0 n 0).card = (atDist diamond 1 n 1).card :=
    layer_det diamond diamond 0 1 n 0 1 (by omega)
      (by rw [cntA_self, cntB_self, cntA_self, cntB_self]) (by rw [diamond_prod, diamond_prod])
  have hU : ∀ d : ℕ, (atDist diamond 0 n (0 + ((d + 1 : ℕ) : ℤ))).card =
      (atDist diamond 1 n (1 - ((d + 1 : ℕ) : ℤ))).card := fun d =>
    layer_det diamond diamond 0 1 n _ _ (by omega)
      (by
        rw [zero_add, cntA_up0, cntB_up0, cntA_down1, cntB_down1]
        have a := cU_add diamond ((d + 1) / 2)
        have b := cD_add diamond ((d + 1) / 2)
        omega)
      (by rw [diamond_prod, diamond_prod])
  have hD : ∀ d : ℕ, (atDist diamond 0 n (0 - ((d + 1 : ℕ) : ℤ))).card =
      (atDist diamond 1 n (1 + ((d + 1 : ℕ) : ℤ))).card := fun d =>
    layer_det diamond diamond 0 1 n _ _ (by omega)
      (by
        rw [zero_sub, cntA_down0, cntB_down0, cntA_up1, cntB_up1]
        have a := cU_add diamond ((d + 1 + 1) / 2)
        have b := cD_add diamond ((d + 1 + 1) / 2)
        omega)
      (by rw [diamond_prod, diamond_prod])
  unfold total
  rw [h0, sum_congr rfl (fun d _ => hU d), sum_congr rfl (fun d _ => hD d)]
  ring

/-- The interleaving: the sums `F(⌊n/2⌋) + G(⌈n/2⌉)` for all `n` determine `F` and `G`. -/
theorem interleave (F G F' G' : ℕ → ℕ) (h0 : F 0 = F' 0) :
    (∀ n, F (n / 2) + G ((n + 1) / 2) = F' (n / 2) + G' ((n + 1) / 2)) ↔
      (∀ k, F k = F' k) ∧ (∀ k, G k = G' k) := by
  constructor
  · intro h
    have key : ∀ k, F k = F' k ∧ G k = G' k := by
      intro k
      induction k with
      | zero =>
        have h00 : F 0 + G 0 = F' 0 + G' 0 := h 0
        exact ⟨h0, by omega⟩
      | succ k ih =>
        have h1 := h (2 * k + 1)
        have h2 := h (2 * k + 2)
        have e1 : (2 * k + 1) / 2 = k := by omega
        have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have e3 : (2 * k + 2) / 2 = k + 1 := by omega
        have e4 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
        rw [e1, e2] at h1
        rw [e3, e4] at h2
        exact ⟨by omega, by omega⟩
    exact ⟨fun k => (key k).1, fun k => (key k).2⟩
  · rintro ⟨hF, hG⟩ n
    rw [hF, hG]

theorem count_eq_lower_iff (σ σ' : ℤ → Bool) :
    (∀ n, total σ 0 n = total σ' 0 n) ↔ (∀ k, Fu σ k = Fu σ' k) ∧ (∀ k, Fd σ k = Fd σ' k) := by
  rw [← interleave (Fu σ) (Fd σ) (Fu σ') (Fd σ') (by rw [Fu_zero, Fu_zero])]
  refine forall_congr' (fun n => ?_)
  rw [corollary_lower σ n, corollary_lower σ' n]
  omega

theorem count_eq_upper_iff (σ σ' : ℤ → Bool) :
    (∀ n, total σ 1 n = total σ' 1 n) ↔ (∀ k, Fu σ k = Fu σ' k) ∧ (∀ k, Fd σ k = Fd σ' k) := by
  rw [and_comm, ← interleave (Fd σ) (Fu σ) (Fd σ') (Fu σ') (by rw [Fd_zero, Fd_zero])]
  refine forall_congr' (fun n => ?_)
  rw [corollary_upper σ n, corollary_upper σ' n]
  omega

theorem count_eq_opposite_iff (σ σ' : ℤ → Bool) :
    (∀ n, total σ 0 n = total σ' 1 n) ↔ (∀ k, Fu σ k = Fd σ' k) ∧ (∀ k, Fd σ k = Fu σ' k) := by
  rw [← interleave (Fu σ) (Fd σ) (Fd σ') (Fu σ') (by rw [Fu_zero, Fd_zero])]
  refine forall_congr' (fun n => ?_)
  rw [corollary_lower σ n, corollary_upper σ' n, diamond_total n]
  omega

/-- The running sum `wₖ` of the first `k` Hägg signs going up (`+1` for `+`, `-1` for `-`). -/
def wU (σ : ℤ → Bool) (k : ℕ) : ℤ := ∑ i ∈ range k, if σ (2 * (i : ℤ) + 1) = true then 1 else -1

/-- The running sum `vₖ` of the first `k` Hägg signs going down. -/
def wD (σ : ℤ → Bool) (k : ℕ) : ℤ := ∑ i ∈ range k, if σ (-(2 * (i : ℤ) + 1)) = true then 1 else -1

theorem wU_eq (σ : ℤ → Bool) (k : ℕ) : wU σ k = (cU σ true k : ℤ) - (cU σ false k : ℤ) := by
  induction k with
  | zero => simp [wU, cU]
  | succ k ih =>
    have e1 : wU σ (k + 1) = wU σ k + (if σ (2 * (k : ℤ) + 1) = true then 1 else -1) := by
      unfold wU
      rw [sum_range_succ]
    have e2 : ∀ v, cU σ v (k + 1) = cU σ v k + (if σ (2 * (k : ℤ) + 1) = v then 1 else 0) := fun v => by
      unfold cU
      rw [sum_range_succ]
    rw [e1, e2 true, e2 false, ih]
    cases σ (2 * (k : ℤ) + 1) <;> simp <;> omega

theorem wD_eq (σ : ℤ → Bool) (k : ℕ) : wD σ k = (cD σ true k : ℤ) - (cD σ false k : ℤ) := by
  induction k with
  | zero => simp [wD, cD]
  | succ k ih =>
    have e1 : wD σ (k + 1) = wD σ k + (if σ (-(2 * (k : ℤ) + 1)) = true then 1 else -1) := by
      unfold wD
      rw [sum_range_succ]
    have e2 : ∀ v, cD σ v (k + 1) = cD σ v k + (if σ (-(2 * (k : ℤ) + 1)) = v then 1 else 0) := fun v => by
      unfold cD
      rw [sum_range_succ]
    rw [e1, e2 true, e2 false, ih]
    cases σ (-(2 * (k : ℤ) + 1)) <;> simp <;> omega

/-- Two splits of the same number have the same product exactly when their differences agree up to sign. -/
theorem prod_eq_iff (a b c d : ℕ) (h : a + b = c + d) :
    a * b = c * d ↔ ((a : ℤ) - b).natAbs = ((c : ℤ) - d).natAbs := by
  constructor
  · intro hp
    have h' : (a : ℤ) + b = c + d := by exact_mod_cast h
    have hp' : (a : ℤ) * b = c * d := by exact_mod_cast hp
    have hz : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by linear_combination (a : ℤ) * h' - hp'
    rcases mul_eq_zero.mp hz with h1 | h1 <;> omega
  · intro hn
    rcases Int.natAbs_eq_natAbs_iff.mp hn with h1 | h1
    · have ea : a = c := by omega
      have eb : b = d := by omega
      rw [ea, eb]
    · have ea : a = d := by omega
      have eb : b = c := by omega
      rw [ea, eb, Nat.mul_comm]

theorem Fu_eq_iff (σ σ' : ℤ → Bool) (k : ℕ) : Fu σ k = Fu σ' k ↔ (wU σ k).natAbs = (wU σ' k).natAbs := by
  rw [wU_eq, wU_eq]
  unfold Fu
  exact prod_eq_iff _ _ _ _ (by rw [cU_add, cU_add])

theorem Fd_eq_iff (σ σ' : ℤ → Bool) (k : ℕ) : Fd σ k = Fd σ' k ↔ (wD σ k).natAbs = (wD σ' k).natAbs := by
  rw [wD_eq, wD_eq]
  unfold Fd
  exact prod_eq_iff _ _ _ _ (by rw [cD_add, cD_add])

theorem Fu_eq_Fd_iff (σ σ' : ℤ → Bool) (k : ℕ) : Fu σ k = Fd σ' k ↔ (wU σ k).natAbs = (wD σ' k).natAbs := by
  rw [wU_eq, wD_eq]
  unfold Fu Fd
  exact prod_eq_iff _ _ _ _ (by rw [cU_add, cD_add])

theorem Fd_eq_Fu_iff (σ σ' : ℤ → Bool) (k : ℕ) : Fd σ k = Fu σ' k ↔ (wD σ k).natAbs = (wU σ' k).natAbs := by
  rw [wD_eq, wU_eq]
  unfold Fu Fd
  exact prod_eq_iff _ _ _ _ (by rw [cD_add, cU_add])

/-- **Theorem 2, two lower atoms**: the same count at every distance if and only if `|wₖ| = |w′ₖ|` and `|vₖ| = |v′ₖ|` for
every `k`. -/
theorem theorem2_lower (σ σ' : ℤ → Bool) :
    (∀ n, total σ 0 n = total σ' 0 n) ↔
      (∀ k, (wU σ k).natAbs = (wU σ' k).natAbs) ∧ (∀ k, (wD σ k).natAbs = (wD σ' k).natAbs) := by
  rw [count_eq_lower_iff]
  simp only [Fu_eq_iff, Fd_eq_iff]

/-- **Theorem 2, two upper atoms**: the same condition. -/
theorem theorem2_upper (σ σ' : ℤ → Bool) :
    (∀ n, total σ 1 n = total σ' 1 n) ↔
      (∀ k, (wU σ k).natAbs = (wU σ' k).natAbs) ∧ (∀ k, (wD σ k).natAbs = (wD σ' k).natAbs) := by
  rw [count_eq_upper_iff]
  simp only [Fu_eq_iff, Fd_eq_iff]

/-- **Theorem 2, a lower and an upper atom**: the same count at every distance if and only if `|wₖ| = |v′ₖ|` and
`|vₖ| = |w′ₖ|` for every `k` (up and down exchanged). -/
theorem theorem2_opposite (σ σ' : ℤ → Bool) :
    (∀ n, total σ 0 n = total σ' 1 n) ↔
      (∀ k, (wU σ k).natAbs = (wD σ' k).natAbs) ∧ (∀ k, (wD σ k).natAbs = (wU σ' k).natAbs) := by
  rw [count_eq_opposite_iff]
  simp only [Fu_eq_Fd_iff, Fd_eq_Fu_iff]

end HaggSum
