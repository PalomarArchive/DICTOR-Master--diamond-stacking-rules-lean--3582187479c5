module

public import HaggSum

@[expose] public section

/-!
# The Hägg sum rule settles the coordination formulas of the polytype entries

The count of cubic diamond in closed form (`diamond_closed`: `4 D(n) = 10 n² + 8 - 2 (n mod 2)` for `n ≥ 1`), from Theorem 1
summed over the layers. With the Corollary (`corollary_lower`, `corollary_upper`) it gives the count of any atom of any
stacking in closed form.

With Claude (Anthropic).
-/

open Finset

namespace HaggSum

/-- the count of one layer at distance `e` with `s` slanted crossings, in cubic diamond, at distance `n` -/
def cl (n e s : ℕ) : ℕ :=
  if n < e then 0 else if (n - e) % 2 = 1 then 0 else if e = n then (s + 1) * (s + 2) / 2 else 3 * (s + (n - e))

/-- the count of the atom's own layer -/
def ownc (n : ℕ) : ℕ := if n = 0 then 1 else if n % 2 = 1 then 0 else 3 * n

theorem cntS_up0 (σ : ℤ → Bool) (n : ℕ) : cntA σ 0 (n : ℤ) + cntB σ 0 (n : ℤ) = n / 2 := by
  rw [cntA_up0, cntB_up0, cU_add]

theorem cntS_down0 (σ : ℤ → Bool) (n : ℕ) : cntA σ 0 (-(n : ℤ)) + cntB σ 0 (-(n : ℤ)) = (n + 1) / 2 := by
  rw [cntA_down0, cntB_down0, add_comm, cD_add]

/-- one layer of cubic diamond, by Theorem 1 -/
theorem layer_cl (t : ℤ) (n : ℕ) (s : ℕ) (hs : cntA diamond 0 t + cntB diamond 0 t = s) (ht : t ≠ 0) :
    (atDist diamond 0 n t).card = cl n t.natAbs s := by
  have hp : cntA diamond 0 t * cntB diamond 0 t = 0 := diamond_prod 0 t
  have ha : (t - 0).natAbs = t.natAbs := by simp
  unfold cl
  by_cases h1 : n < t.natAbs
  · rw [if_pos h1, rule_none diamond 0 n t (by omega)]; rfl
  by_cases h2 : (n - t.natAbs) % 2 = 1
  · rw [if_neg h1, if_pos h2, rule_none diamond 0 n t (by omega)]; rfl
  rw [if_neg h1, if_neg h2]
  by_cases h3 : t.natAbs = n
  · rw [if_pos h3, card_first diamond 0 n t (by omega), hp, hs, add_zero]
  · rw [if_neg h3]
    obtain ⟨m, hm⟩ : ∃ m, n = (t - 0).natAbs + 2 * (m + 1) := ⟨(n - t.natAbs) / 2 - 1, by omega⟩
    rw [card_later diamond 0 n t m hm, hs]; omega

theorem own_cl (n : ℕ) : (atDist diamond 0 n 0).card = ownc n := by
  unfold ownc
  by_cases h0 : n = 0
  · subst h0; rw [if_pos rfl, card_first diamond 0 0 0 (by simp), cntA_self, cntB_self]
  rw [if_neg h0]
  by_cases h1 : n % 2 = 1
  · rw [if_pos h1, rule_none diamond 0 n 0 (by omega)]; rfl
  rw [if_neg h1]
  obtain ⟨m, hm⟩ : ∃ m, n = ((0 : ℤ) - 0).natAbs + 2 * (m + 1) := ⟨n / 2 - 1, by simp; omega⟩
  rw [card_later diamond 0 n 0 m hm, cntA_self, cntB_self]; simp at hm; omega

/-- **cubic diamond, layer by layer** -/
theorem diamond_layers (n : ℕ) : total diamond 0 n =
    ownc n + ∑ d ∈ range n, cl n (d + 1) ((d + 1) / 2) + ∑ d ∈ range n, cl n (d + 1) ((d + 1 + 1) / 2) := by
  unfold total
  rw [own_cl]
  congr 1; congr 1
  · refine sum_congr rfl fun d _ => ?_
    rw [layer_cl _ n ((d + 1) / 2) (by rw [zero_add]; exact cntS_up0 diamond (d + 1)) (by omega)]
    congr 1; omega
  · refine sum_congr rfl fun d _ => ?_
    rw [layer_cl _ n ((d + 1 + 1) / 2) (by rw [zero_sub]; exact cntS_down0 diamond (d + 1)) (by omega)]
    congr 1

/-- `T k = (k + 1)(k + 2)/2` -/
def Tn (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2

theorem Tn_succ (k : ℕ) : Tn (k + 1) = Tn k + (k + 2) := by
  unfold Tn
  rw [show (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + (k + 2) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]

theorem cl_eq_Tn (n s : ℕ) : cl n n s = Tn s := by simp [cl, Tn]

/-- one layer, two steps later -/
theorem cl_step (n d s : ℕ) (hd : d < n) :
    (cl (n + 2) (d + 1) s : ℤ) = cl n (d + 1) s + (if 0 < n - (d + 1) ∧ (n - (d + 1)) % 2 = 0 then 6 else 0) +
      (if d + 1 = n then 3 * ((s : ℤ) + 2) - Tn s else 0) := by
  unfold cl Tn
  generalize (s + 1) * (s + 2) / 2 = T
  split_ifs <;> push_cast <;> omega

theorem even_count (n : ℕ) :
    ∑ j ∈ range n, (if 0 < j ∧ j % 2 = 0 then (6 : ℤ) else 0) = 6 * (((n - 1) / 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    split_ifs with h <;> push_cast <;> omega

/-- a layer sum, two steps later -/
theorem sum_step (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ range (n + 2), (cl (n + 2) (d + 1) (f (d + 1)) : ℤ)) =
      ∑ d ∈ range n, (cl n (d + 1) (f (d + 1)) : ℤ) + 6 * (((n - 1) / 2 : ℕ) : ℤ) +
        (3 * ((f n : ℤ) + 2) - Tn (f n)) + Tn (f (n + 2)) := by
  rw [sum_range_succ, sum_range_succ]
  have h1 : cl (n + 2) (n + 1) (f (n + 1)) = 0 := by unfold cl; split_ifs <;> omega
  have h2 : cl (n + 2) (n + 1 + 1) (f (n + 1 + 1)) = Tn (f (n + 2)) := cl_eq_Tn _ _
  rw [h1, h2, sum_congr rfl (fun d hd => cl_step n d (f (d + 1)) (mem_range.mp hd)), sum_add_distrib, sum_add_distrib]
  have e1 : ∑ d ∈ range n, (if 0 < n - (d + 1) ∧ (n - (d + 1)) % 2 = 0 then (6 : ℤ) else 0) =
      ∑ j ∈ range n, (if 0 < j ∧ j % 2 = 0 then (6 : ℤ) else 0) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show n - (n - 1 - j + 1) = j by omega]
  have e2 : ∑ d ∈ range n, (if d + 1 = n then 3 * ((f (d + 1) : ℤ) + 2) - Tn (f (d + 1)) else 0) =
      3 * ((f n : ℤ) + 2) - Tn (f n) := by
    rw [sum_eq_single (n - 1)]
    · rw [if_pos (by omega), show n - 1 + 1 = n by omega]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [e1, even_count, e2]; push_cast; ring

/-- **cubic diamond, two steps later**: `D(n + 2) = D(n) + 10 (n + 1)` for `n ≥ 1` -/
theorem diamond_step (n : ℕ) (hn : 1 ≤ n) :
    (total diamond 0 (n + 2) : ℤ) = total diamond 0 n + 10 * ((n : ℤ) + 1) := by
  rw [diamond_layers, diamond_layers]
  push_cast
  have hu := sum_step (fun e => e / 2) n hn
  have hd := sum_step (fun e => (e + 1) / 2) n hn
  beta_reduce at hu hd
  rw [hu, hd]
  have t1 : Tn ((n + 2) / 2) = Tn (n / 2) + (n / 2 + 2) := by rw [show (n + 2) / 2 = n / 2 + 1 by omega, Tn_succ]
  have t2 : Tn ((n + 2 + 1) / 2) = Tn ((n + 1) / 2) + ((n + 1) / 2 + 2) := by
    rw [show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, Tn_succ]
  have t1' : (Tn ((n + 2) / 2) : ℤ) = Tn (n / 2) + ((n / 2 : ℕ) : ℤ) + 2 := by rw [t1]; push_cast; ring
  have t2' : (Tn ((n + 2 + 1) / 2) : ℤ) = Tn ((n + 1) / 2) + (((n + 1) / 2 : ℕ) : ℤ) + 2 := by rw [t2]; push_cast; ring
  have hk : (n / 2 : ℕ) + (n + 1) / 2 = n := by omega
  have hk' : ((n / 2 : ℕ) : ℤ) + (((n + 1) / 2 : ℕ) : ℤ) = n := by exact_mod_cast hk
  have hodd : ((n - 1) / 2 : ℕ) = if n % 2 = 1 then (n - 1) / 2 else (n - 2) / 2 := by split_ifs <;> omega
  rw [t1', t2']
  unfold ownc
  rcases Nat.even_or_odd n with ⟨k, hk2⟩ | ⟨k, hk2⟩
  · have e1 : n / 2 = k := by omega
    have e2 : (n + 1) / 2 = k := by omega
    have e3 : (n - 1) / 2 = k - 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e1, e2, e3, show n + 2 = 2 * (k + 1) by omega]
    push_cast [show 1 ≤ k by omega]; rw [hk2]; push_cast; ring
  · have e1 : n / 2 = k := by omega
    have e2 : (n + 1) / 2 = k + 1 := by omega
    have e3 : (n - 1) / 2 = k := by omega
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), e1, e2, e3]
    rw [hk2]; push_cast; ring

/-- **cubic diamond in closed form** (A008253): `4 D(n) = 10 n² + 8 - 2 (n mod 2)` for `n ≥ 1` -/
theorem diamond_closed (n : ℕ) (hn : 1 ≤ n) :
    4 * (total diamond 0 n : ℤ) = 10 * (n : ℤ) ^ 2 + 8 - 2 * ((n % 2 : ℕ) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h
    · subst h; rw [diamond_layers]; simp [ownc, cl, sum_range_succ]
    · subst h; rw [diamond_layers]; simp [ownc, cl, sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [diamond_step m (by omega)]
      have := ih m (by omega) (by omega)
      rw [show (m + 2) % 2 = m % 2 by omega]
      push_cast at this ⊢; linear_combination this

/-! ## Every atom of every stacking in closed form -/

theorem four_Fu (σ : ℤ → Bool) (k : ℕ) : 4 * (Fu σ k : ℤ) = (k : ℤ) ^ 2 - wU σ k ^ 2 := by
  have h := cU_add σ k
  rw [wU_eq]; unfold Fu; push_cast
  have h' : ((cU σ true k : ℕ) : ℤ) + (cU σ false k : ℤ) = k := by exact_mod_cast h
  rw [← h']; ring

theorem four_Fd (σ : ℤ → Bool) (k : ℕ) : 4 * (Fd σ k : ℤ) = (k : ℤ) ^ 2 - wD σ k ^ 2 := by
  have h := cD_add σ k
  rw [wD_eq]; unfold Fd; push_cast
  have h' : ((cD σ true k : ℕ) : ℤ) + (cD σ false k : ℤ) = k := by exact_mod_cast h
  rw [← h']; ring

theorem sq_halves (n : ℕ) : 4 * (((n / 2 : ℕ) : ℤ) ^ 2 + (((n + 1) / 2 : ℕ) : ℤ) ^ 2) = 2 * (n : ℤ) ^ 2 + 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n / 2 = k by omega, show (n + 1) / 2 = k by omega, show n % 2 = 0 by omega, hk]; push_cast; ring
  · rw [show n / 2 = k by omega, show (n + 1) / 2 = k + 1 by omega, show n % 2 = 1 by omega, hk]; push_cast; ring

/-- **the count of a lower atom of any stacking in closed form** (`n ≥ 1`, `L = ⌊n/2⌋`, `R = ⌈n/2⌉`, `w`, `v` the running
Hägg sums up and down): `4 S(n) = 12 n² − 3 (L² + R²) + 8 − w_L² − v_R²`; the same formula as Ryu Keonwoo's (2026) -/
theorem count_closed_lower (σ : ℤ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    4 * (total σ 0 n : ℤ) = 12 * (n : ℤ) ^ 2 - 3 * (((n / 2 : ℕ) : ℤ) ^ 2 + (((n + 1) / 2 : ℕ) : ℤ) ^ 2) + 8 -
      wU σ (n / 2) ^ 2 - wD σ ((n + 1) / 2) ^ 2 := by
  rw [corollary_lower, Nat.cast_add, Nat.cast_add]
  have hD := diamond_closed n hn; have hu := four_Fu σ (n / 2); have hd := four_Fd σ ((n + 1) / 2); have hs := sq_halves n
  linear_combination hD + hu + hd + hs

/-- the same for an upper atom, up and down exchanged -/
theorem count_closed_upper (σ : ℤ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    4 * (total σ 1 n : ℤ) = 12 * (n : ℤ) ^ 2 - 3 * (((n / 2 : ℕ) : ℤ) ^ 2 + (((n + 1) / 2 : ℕ) : ℤ) ^ 2) + 8 -
      wU σ ((n + 1) / 2) ^ 2 - wD σ (n / 2) ^ 2 := by
  rw [corollary_upper, ← diamond_total, Nat.cast_add, Nat.cast_add]
  have hD := diamond_closed n hn; have hu := four_Fu σ ((n + 1) / 2); have hd := four_Fd σ (n / 2); have hs := sq_halves n
  linear_combination hD + hu + hd + hs

/-! ## A401417 (6H, ABCACB): its generating function, conjectured on the OEIS, proved -/

/-- a sum of six consecutive values of a function of period 6 -/
theorem sum_six_shift (f : ℕ → ℕ) (hf : ∀ i, f (i + 6) = f i) (k : ℕ) :
    ∑ j ∈ range 6, f (k + j) = ∑ j ∈ range 6, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    simp only [sum_range_succ, sum_range_zero]
    rw [show k + 1 + 5 = k + 6 by ring, hf k]
    simp only [show ∀ j, k + 1 + j = k + (j + 1) from fun j => by ring]
    ring

/-- the Hägg signs of 6H seen from a lower atom of the bilayer the OEIS entry A401417 names (layer `0`): going up
`+ − − − + +`, going down `+ + − − − +`, repeated (the signs `+ + + − − −` of ABCACB read from bilayer 2) -/
def sigma6 (t : ℤ) : Bool := decide (((t - 1) / 2 + 2) % 6 < 3)

theorem sigma6_up (i : ℕ) : sigma6 (2 * (i : ℤ) + 1) = decide ((i + 2) % 6 < 3) := by
  unfold sigma6; exact decide_eq_decide.mpr (by omega)

theorem sigma6_down (i : ℕ) : sigma6 (-(2 * (i : ℤ) + 1)) = decide ((i + 1) % 6 < 3) := by
  unfold sigma6; exact decide_eq_decide.mpr (by omega)

theorem cU6 (v : Bool) (k : ℕ) : cU sigma6 v (k + 6) = cU sigma6 v k + cU sigma6 v 6 := by
  unfold cU
  rw [sum_range_add]
  congr 1
  simp only [sigma6_up]
  have := sum_six_shift (fun i => if decide ((i + 2) % 6 < 3) = v then 1 else 0) (fun i => by simp [Nat.add_mod]) k
  simpa using this

theorem cD6 (v : Bool) (k : ℕ) : cD sigma6 v (k + 6) = cD sigma6 v k + cD sigma6 v 6 := by
  unfold cD
  rw [sum_range_add]
  congr 1
  simp only [sigma6_down]
  have := sum_six_shift (fun i => if decide ((i + 1) % 6 < 3) = v then 1 else 0) (fun i => by simp [Nat.add_mod]) k
  simpa using this

/-- the numbers of + signs among the first `6q + r` crossings, up and down -/
def uT (r : ℕ) : ℕ := if r = 0 then 0 else if r ≤ 4 then 1 else 2
def dT (r : ℕ) : ℕ := if r ≤ 1 then r else 2

theorem cU6_true (q r : ℕ) (hr : r < 6) : cU sigma6 true (6 * q + r) = 3 * q + uT r := by
  induction q with
  | zero =>
    simp only [mul_zero, zero_add]
    interval_cases r <;> simp only [cU, sigma6_up, uT] <;> decide
  | succ q ih =>
    rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by ring, cU6, ih]
    have : cU sigma6 true 6 = 3 := by simp only [cU, sigma6_up]; decide
    rw [this]; ring

theorem cD6_true (q r : ℕ) (hr : r < 6) : cD sigma6 true (6 * q + r) = 3 * q + dT r := by
  induction q with
  | zero =>
    simp only [mul_zero, zero_add]
    interval_cases r <;> simp only [cD, sigma6_down, dT] <;> decide
  | succ q ih =>
    rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by ring, cD6, ih]
    have : cD sigma6 true 6 = 3 := by simp only [cD, sigma6_down]; decide
    rw [this]; ring

theorem Fu6 (q r : ℕ) (hr : r < 6) : (Fu sigma6 (6 * q + r) : ℤ) = (3 * q + uT r) * (3 * q + r - uT r) := by
  have h1 := cU6_true q r hr
  have h2 := cU_add sigma6 (6 * q + r)
  have hu : uT r ≤ r := by unfold uT; split_ifs <;> omega
  unfold Fu
  rw [show cU sigma6 false (6 * q + r) = 3 * q + r - uT r by omega, h1]
  push_cast [show uT r ≤ 3 * q + r from by omega]; ring

theorem Fd6 (q r : ℕ) (hr : r < 6) : (Fd sigma6 (6 * q + r) : ℤ) = (3 * q + dT r) * (3 * q + r - dT r) := by
  have h1 := cD6_true q r hr
  have h2 := cD_add sigma6 (6 * q + r)
  have hu : dT r ≤ r := by unfold dT; split_ifs <;> omega
  unfold Fd
  rw [show cD sigma6 false (6 * q + r) = 3 * q + r - dT r by omega, h1]
  push_cast [show dT r ≤ 3 * q + r from by omega]; ring

/-- the count of the A401417 atom -/
def a401417 (n : ℕ) : ℕ := total sigma6 0 n

/-- **A401417 in closed form**, from the Corollary and cubic diamond: for `n = 12 m + ρ`, `n ≥ 1` -/
theorem a401417_closed (m ρ : ℕ) (hρ : ρ < 12) (hn : 1 ≤ 12 * m + ρ) :
    4 * (a401417 (12 * m + ρ) : ℤ) = 10 * ((12 * m + ρ : ℕ) : ℤ) ^ 2 + 8 - 2 * ((ρ % 2 : ℕ) : ℤ) +
      4 * ((3 * m + uT (ρ / 2)) * (3 * m + (ρ / 2 : ℕ) - uT (ρ / 2)) +
        (3 * m + dT ((ρ + 1) / 2 % 6) + (if ρ = 11 then 3 else 0)) *
          (3 * m + ((ρ + 1) / 2 % 6 : ℕ) - dT ((ρ + 1) / 2 % 6) + (if ρ = 11 then 3 else 0))) := by
  have e1 : (12 * m + ρ) / 2 = 6 * m + ρ / 2 := by omega
  have e2 : (12 * m + ρ + 1) / 2 = 6 * (m + if ρ = 11 then 1 else 0) + (ρ + 1) / 2 % 6 := by split_ifs <;> omega
  have hD := diamond_closed (12 * m + ρ) hn
  rw [show (12 * m + ρ) % 2 = ρ % 2 by omega] at hD
  unfold a401417
  rw [corollary_lower, e1, e2]
  push_cast
  rw [Fu6 m (ρ / 2) (by omega), Fd6 _ ((ρ + 1) / 2 % 6) (by omega)]
  by_cases h11 : ρ = 11
  · subst h11; norm_num [dT, uT] at hD ⊢; linear_combination hD
  · simp only [if_neg h11]; push_cast at hD ⊢; linear_combination hD

/-- **A401417, the recurrence** (the denominator `(1 - x)² (1 - x¹²)` of its conjectured generating function) -/
theorem a401417_rec (n : ℕ) (hn : 15 ≤ n) :
    (a401417 n : ℤ) = 2 * a401417 (n - 1) - a401417 (n - 2) + a401417 (n - 12) - 2 * a401417 (n - 13) + a401417 (n - 14) := by
  obtain ⟨m, ρ, hρ, rfl⟩ : ∃ m ρ, ρ < 12 ∧ n = 12 * m + ρ + 14 :=
    ⟨(n - 14) / 12, (n - 14) % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  have hm : 1 ≤ 12 * m + ρ := by omega
  interval_cases ρ
  · -- ρ = 0
    have h0 := a401417_closed (m + 1) 2 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 1 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 0 (by norm_num) (by omega)
    have h12 := a401417_closed m 2 (by norm_num) (by omega)
    have h13 := a401417_closed m 1 (by norm_num) (by omega)
    have h14 := a401417_closed m 0 (by norm_num) (by omega)
    rw [show 12 * m + 0 + 14 - 1 = 12 * (m + 1) + 1 by omega, show 12 * m + 0 + 14 - 2 = 12 * (m + 1) + 0 by omega, show 12 * m + 0 + 14 - 12 = 12 * m + 2 by omega, show 12 * m + 0 + 14 - 13 = 12 * m + 1 by omega, show 12 * m + 0 + 14 - 14 = 12 * m + 0 by omega, show 12 * m + 0 + 14 = 12 * (m + 1) + 2 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 1
    have h0 := a401417_closed (m + 1) 3 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 2 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 1 (by norm_num) (by omega)
    have h12 := a401417_closed m 3 (by norm_num) (by omega)
    have h13 := a401417_closed m 2 (by norm_num) (by omega)
    have h14 := a401417_closed m 1 (by norm_num) (by omega)
    rw [show 12 * m + 1 + 14 - 1 = 12 * (m + 1) + 2 by omega, show 12 * m + 1 + 14 - 2 = 12 * (m + 1) + 1 by omega, show 12 * m + 1 + 14 - 12 = 12 * m + 3 by omega, show 12 * m + 1 + 14 - 13 = 12 * m + 2 by omega, show 12 * m + 1 + 14 - 14 = 12 * m + 1 by omega, show 12 * m + 1 + 14 = 12 * (m + 1) + 3 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 2
    have h0 := a401417_closed (m + 1) 4 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 3 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 2 (by norm_num) (by omega)
    have h12 := a401417_closed m 4 (by norm_num) (by omega)
    have h13 := a401417_closed m 3 (by norm_num) (by omega)
    have h14 := a401417_closed m 2 (by norm_num) (by omega)
    rw [show 12 * m + 2 + 14 - 1 = 12 * (m + 1) + 3 by omega, show 12 * m + 2 + 14 - 2 = 12 * (m + 1) + 2 by omega, show 12 * m + 2 + 14 - 12 = 12 * m + 4 by omega, show 12 * m + 2 + 14 - 13 = 12 * m + 3 by omega, show 12 * m + 2 + 14 - 14 = 12 * m + 2 by omega, show 12 * m + 2 + 14 = 12 * (m + 1) + 4 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 3
    have h0 := a401417_closed (m + 1) 5 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 4 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 3 (by norm_num) (by omega)
    have h12 := a401417_closed m 5 (by norm_num) (by omega)
    have h13 := a401417_closed m 4 (by norm_num) (by omega)
    have h14 := a401417_closed m 3 (by norm_num) (by omega)
    rw [show 12 * m + 3 + 14 - 1 = 12 * (m + 1) + 4 by omega, show 12 * m + 3 + 14 - 2 = 12 * (m + 1) + 3 by omega, show 12 * m + 3 + 14 - 12 = 12 * m + 5 by omega, show 12 * m + 3 + 14 - 13 = 12 * m + 4 by omega, show 12 * m + 3 + 14 - 14 = 12 * m + 3 by omega, show 12 * m + 3 + 14 = 12 * (m + 1) + 5 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 4
    have h0 := a401417_closed (m + 1) 6 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 5 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 4 (by norm_num) (by omega)
    have h12 := a401417_closed m 6 (by norm_num) (by omega)
    have h13 := a401417_closed m 5 (by norm_num) (by omega)
    have h14 := a401417_closed m 4 (by norm_num) (by omega)
    rw [show 12 * m + 4 + 14 - 1 = 12 * (m + 1) + 5 by omega, show 12 * m + 4 + 14 - 2 = 12 * (m + 1) + 4 by omega, show 12 * m + 4 + 14 - 12 = 12 * m + 6 by omega, show 12 * m + 4 + 14 - 13 = 12 * m + 5 by omega, show 12 * m + 4 + 14 - 14 = 12 * m + 4 by omega, show 12 * m + 4 + 14 = 12 * (m + 1) + 6 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 5
    have h0 := a401417_closed (m + 1) 7 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 6 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 5 (by norm_num) (by omega)
    have h12 := a401417_closed m 7 (by norm_num) (by omega)
    have h13 := a401417_closed m 6 (by norm_num) (by omega)
    have h14 := a401417_closed m 5 (by norm_num) (by omega)
    rw [show 12 * m + 5 + 14 - 1 = 12 * (m + 1) + 6 by omega, show 12 * m + 5 + 14 - 2 = 12 * (m + 1) + 5 by omega, show 12 * m + 5 + 14 - 12 = 12 * m + 7 by omega, show 12 * m + 5 + 14 - 13 = 12 * m + 6 by omega, show 12 * m + 5 + 14 - 14 = 12 * m + 5 by omega, show 12 * m + 5 + 14 = 12 * (m + 1) + 7 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 6
    have h0 := a401417_closed (m + 1) 8 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 7 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 6 (by norm_num) (by omega)
    have h12 := a401417_closed m 8 (by norm_num) (by omega)
    have h13 := a401417_closed m 7 (by norm_num) (by omega)
    have h14 := a401417_closed m 6 (by norm_num) (by omega)
    rw [show 12 * m + 6 + 14 - 1 = 12 * (m + 1) + 7 by omega, show 12 * m + 6 + 14 - 2 = 12 * (m + 1) + 6 by omega, show 12 * m + 6 + 14 - 12 = 12 * m + 8 by omega, show 12 * m + 6 + 14 - 13 = 12 * m + 7 by omega, show 12 * m + 6 + 14 - 14 = 12 * m + 6 by omega, show 12 * m + 6 + 14 = 12 * (m + 1) + 8 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 7
    have h0 := a401417_closed (m + 1) 9 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 8 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 7 (by norm_num) (by omega)
    have h12 := a401417_closed m 9 (by norm_num) (by omega)
    have h13 := a401417_closed m 8 (by norm_num) (by omega)
    have h14 := a401417_closed m 7 (by norm_num) (by omega)
    rw [show 12 * m + 7 + 14 - 1 = 12 * (m + 1) + 8 by omega, show 12 * m + 7 + 14 - 2 = 12 * (m + 1) + 7 by omega, show 12 * m + 7 + 14 - 12 = 12 * m + 9 by omega, show 12 * m + 7 + 14 - 13 = 12 * m + 8 by omega, show 12 * m + 7 + 14 - 14 = 12 * m + 7 by omega, show 12 * m + 7 + 14 = 12 * (m + 1) + 9 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 8
    have h0 := a401417_closed (m + 1) 10 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 9 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 8 (by norm_num) (by omega)
    have h12 := a401417_closed m 10 (by norm_num) (by omega)
    have h13 := a401417_closed m 9 (by norm_num) (by omega)
    have h14 := a401417_closed m 8 (by norm_num) (by omega)
    rw [show 12 * m + 8 + 14 - 1 = 12 * (m + 1) + 9 by omega, show 12 * m + 8 + 14 - 2 = 12 * (m + 1) + 8 by omega, show 12 * m + 8 + 14 - 12 = 12 * m + 10 by omega, show 12 * m + 8 + 14 - 13 = 12 * m + 9 by omega, show 12 * m + 8 + 14 - 14 = 12 * m + 8 by omega, show 12 * m + 8 + 14 = 12 * (m + 1) + 10 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 9
    have h0 := a401417_closed (m + 1) 11 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 10 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 9 (by norm_num) (by omega)
    have h12 := a401417_closed m 11 (by norm_num) (by omega)
    have h13 := a401417_closed m 10 (by norm_num) (by omega)
    have h14 := a401417_closed m 9 (by norm_num) (by omega)
    rw [show 12 * m + 9 + 14 - 1 = 12 * (m + 1) + 10 by omega, show 12 * m + 9 + 14 - 2 = 12 * (m + 1) + 9 by omega, show 12 * m + 9 + 14 - 12 = 12 * m + 11 by omega, show 12 * m + 9 + 14 - 13 = 12 * m + 10 by omega, show 12 * m + 9 + 14 - 14 = 12 * m + 9 by omega, show 12 * m + 9 + 14 = 12 * (m + 1) + 11 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 10
    have h0 := a401417_closed (m + 2) 0 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 1) 11 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 10 (by norm_num) (by omega)
    have h12 := a401417_closed (m + 1) 0 (by norm_num) (by omega)
    have h13 := a401417_closed m 11 (by norm_num) (by omega)
    have h14 := a401417_closed m 10 (by norm_num) (by omega)
    rw [show 12 * m + 10 + 14 - 1 = 12 * (m + 1) + 11 by omega, show 12 * m + 10 + 14 - 2 = 12 * (m + 1) + 10 by omega, show 12 * m + 10 + 14 - 12 = 12 * (m + 1) + 0 by omega, show 12 * m + 10 + 14 - 13 = 12 * m + 11 by omega, show 12 * m + 10 + 14 - 14 = 12 * m + 10 by omega, show 12 * m + 10 + 14 = 12 * (m + 2) + 0 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith
  · -- ρ = 11
    have h0 := a401417_closed (m + 2) 1 (by norm_num) (by omega)
    have h1 := a401417_closed (m + 2) 0 (by norm_num) (by omega)
    have h2 := a401417_closed (m + 1) 11 (by norm_num) (by omega)
    have h12 := a401417_closed (m + 1) 1 (by norm_num) (by omega)
    have h13 := a401417_closed (m + 1) 0 (by norm_num) (by omega)
    have h14 := a401417_closed m 11 (by norm_num) (by omega)
    rw [show 12 * m + 11 + 14 - 1 = 12 * (m + 2) + 0 by omega, show 12 * m + 11 + 14 - 2 = 12 * (m + 1) + 11 by omega, show 12 * m + 11 + 14 - 12 = 12 * (m + 1) + 1 by omega, show 12 * m + 11 + 14 - 13 = 12 * (m + 1) + 0 by omega, show 12 * m + 11 + 14 - 14 = 12 * m + 11 by omega, show 12 * m + 11 + 14 = 12 * (m + 2) + 1 by omega]
    norm_num [uT, dT] at h0 h1 h2 h12 h13 h14 ⊢
    linarith


/-- the first 15 terms (the OEIS data of A401417 begins with them) -/
def a401417_data : List ℤ := [1, 4, 12, 24, 43, 67, 96, 130, 169, 213, 264, 319, 380, 445, 516]

theorem a401417_zero : a401417 0 = 1 := by
  unfold a401417; rw [corollary_lower, diamond_layers]; simp [ownc, Fu, Fd, cU, cD]

set_option maxRecDepth 20000 in
theorem a401417_val (n : ℕ) (hn : n < 15) : (a401417 n : ℤ) = a401417_data.getD n 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [a401417_zero]; rfl
  · rcases Nat.lt_or_ge n 12 with h' | h'
    · have hc := a401417_closed 0 n (by omega) (by omega)
      rw [show 12 * 0 + n = n by omega] at hc
      generalize (a401417 n : ℤ) = x at hc ⊢
      interval_cases n <;> norm_num [uT, dT, a401417_data] at hc ⊢ <;> linarith
    · have hc := a401417_closed 1 (n - 12) (by omega) (by omega)
      rw [show 12 * 1 + (n - 12) = n by omega] at hc
      generalize (a401417 n : ℤ) = x at hc ⊢
      interval_cases n <;> norm_num [uT, dT, a401417_data] at hc ⊢ <;> linarith

/-- the numerator and the denominator of the conjectured generating function of A401417 (OEIS):
`(1 + 2x + 5x² + 4x³ + 7x⁴ + 5x⁵ + 5x⁶ + 5x⁷ + 5x⁸ + 5x⁹ + 7x¹⁰ + 4x¹¹ + 5x¹² + 2x¹³ + x¹⁴) / ((1 - x)² (1 - x¹²))` -/
def gfNum : List ℤ := [1, 2, 5, 4, 7, 5, 5, 5, 5, 5, 7, 4, 5, 2, 1]
def gfDen : List ℤ := [1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1]

/-- the numerator check: `(1 - x)² (1 - x¹²)` times the first 15 terms gives the numerator (exact arithmetic) -/
theorem a401417_numerator : ∀ n < 15,
    ∑ j ∈ range (n + 1), gfDen.getD j 0 * a401417_data.getD (n - j) 0 = gfNum.getD n 0 := by decide

/-- **A401417, its generating function** (conjectured on the OEIS as "Empirical g.f."): `a401417_val` (the first 15 terms),
`a401417_numerator` and `a401417_rec` (every later coefficient of `(1 - x)² (1 - x¹²) · ∑ a(n) xⁿ` is `0`) together say that
`∑ a(n) xⁿ` is the stated rational function; here the coefficient statement in one place -/
theorem a401417_gf (n : ℕ) (hn : 15 ≤ n) :
    (a401417 n : ℤ) - 2 * a401417 (n - 1) + a401417 (n - 2) - a401417 (n - 12) + 2 * a401417 (n - 13) - a401417 (n - 14) = 0 := by
  have := a401417_rec n hn; linarith

end HaggSum
