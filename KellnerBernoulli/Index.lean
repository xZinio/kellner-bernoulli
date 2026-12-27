import KellnerBernoulli.Criterion

/-!
# The integral index (Sections 7 and 8 of the paper)

* `Witness m k p`: `s_p(m) ≥ p`, and `p` divides none of `m, m + 1, …, m + k - 1`;
* `intCoeffs_iff_no_witness`: the criterion (7.1);
* `witness_small` (Lemma 14), `witness_large_iff` (Lemma 15), `intCoeffs_near_iff` (Theorem 16);
* `integralIndex n` is `a(n)` (OEIS A366189), and `integralIndex_le_iff`: `a(n) ≤ k ↔ B_n^{(k)} ∈ ℤ[x]`;
* `intCoeffs_of_le_gap`, `not_intCoeffs_gap`: Theorem 10;
* `integralIndex_le_sqrt`, `integralIndex_sq_sub_one`, `integralIndex_least`, `intCoeffs_of_le_sq_add`,
  `intCoeffs_sq_add_iff`: Corollary 11 (note `⌈√(n+2)⌉ - 1 = ⌊√(n+1)⌋`);
* `maxRem n` is `M(n)`, and `maxRem_lt_integralIndex`, `integralIndex_eq_maxRem`: Corollary 17;
* `le_integralIndex_of_mul`: Corollary 18;
* `intCoeffs_family`, `integralIndex_family`: Theorem 19;
* `intCoeffs_sq_iff`: Lemma 21.
-/

namespace KellnerBernoulli

open Polynomial

/-- `p` is a *witness* for `(m, k)`: `s_p(m) ≥ p`, and `p` divides none of `m, m + 1, …, m + k - 1`. -/
def Witness (m k p : ℕ) : Prop := p ≤ digitSum p m ∧ ∀ i < k, ¬ p ∣ m + i

theorem prime_dvd_descFactorial_iff {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n + 1) :
    p ∣ n.descFactorial k ↔ ∃ i < k, p ∣ n + 1 - k + i := by
  rw [Nat.descFactorial_eq_prod_range]
  constructor
  · intro h
    obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    rw [Finset.mem_range] at hj
    exact ⟨k - 1 - j, by omega, by rwa [show n + 1 - k + (k - 1 - j) = n - j by omega]⟩
  · rintro ⟨i, hi, hd⟩
    have := Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr (show k - 1 - i < k by omega))
    rw [show n - (k - 1 - i) = n + 1 - k + i by omega] at this
    exact hd.trans this

/-- The criterion (7.1): for `1 ≤ k ≤ n`, `B_n^{(k)}(x) ∈ ℤ[x]` iff there is no witness for
`(n - k + 1, k)`. -/
theorem intCoeffs_iff_no_witness {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    IntCoeffs (derivative^[k] (bernoulli n)) ↔ ∀ p, p.Prime → ¬ Witness (n - k + 1) k p := by
  rw [intCoeffs_iterate_derivative_iff' n k hk1 hk]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [prime_dvd_descFactorial_iff hp (by omega), show n + 1 - k = n - k + 1 by omega]
  constructor
  · rintro (⟨i, hi, hd⟩ | h) ⟨h1, h2⟩
    · exact h2 i hi hd
    · omega
  · intro h
    by_cases hd : ∃ i < k, p ∣ n - k + 1 + i
    · exact Or.inl hd
    · right
      by_contra hs
      exact h ⟨by omega, fun i hi hpi => hd ⟨i, hi, hpi⟩⟩

/-- `p` divides `m + (p - m % p)`. -/
theorem dvd_add_sub_mod (m : ℕ) {p : ℕ} (hp : 0 < p) : p ∣ m + (p - m % p) := by
  have h1 := Nat.mod_lt m hp
  have h2 := Nat.div_add_mod m p
  exact ⟨m / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- If `p` is a witness for `(m, k)`, then `p ∤ m`, and the least `j` with `p ∣ m + j` is at least `k`. -/
theorem Witness.le {m k p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hw : Witness m k p) :
    k ≤ p - m % p ∧ 0 < m % p := by
  have hp2 := hp.two_le
  have h1 := Nat.mod_lt m (show 0 < p by omega)
  have hr0 : 0 < m % p := by
    rcases Nat.eq_zero_or_pos (m % p) with h | h
    · exact absurd (by simpa using Nat.dvd_of_mod_eq_zero h) (hw.2 0 (by omega))
    · exact h
  refine ⟨?_, hr0⟩
  by_contra hlt
  exact hw.2 (p - m % p) (by omega) (dvd_add_sub_mod m (by omega))

/-- Lemma 14: if a prime `p ≤ √m` is a witness for `(m, k)`, then `m > 2k(k+1)`. -/
theorem witness_small {m k p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpm : p * p ≤ m)
    (hw : Witness m k p) : 2 * k * (k + 1) < m := by
  have hp2 := hp.two_le
  obtain ⟨hj, hr0⟩ := hw.le hp hk
  have hr := Nat.mod_lt m (show 0 < p by omega)
  have hkp : k + 1 ≤ p := by omega
  by_cases h2 : 2 * (p * p) ≤ m
  · nlinarith
  · -- `m = p² + b p + d` with `b = ⌊m/p⌋ mod p`, `d = m mod p`
    have hq : m / p / p = 1 := by
      rw [Nat.div_div_eq_div_mul]
      have : 1 ≤ m / (p * p) := (Nat.one_le_div_iff (by positivity)).mpr hpm
      have : m / (p * p) < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hs := hw.1
    rw [digitSum_eq hp2, digitSum_eq hp2 (m / p), hq,
      digitSum_of_lt hp2 (show 1 < p by omega)] at hs
    have e1 := Nat.div_add_mod m p
    have e2 := Nat.div_add_mod (m / p) p
    rw [hq] at e2
    have hb := Nat.mod_lt (m / p) (show 0 < p by omega)
    -- `b ≥ k - 1`
    have hbk : k ≤ (m / p) % p + 1 := by omega
    have : p * (p + k - 1) < m := by
      have : m = p * (p * 1 + (m / p) % p) + m % p := by rw [e2]; omega
      rw [this]
      have : p * (p + k - 1) ≤ p * (p * 1 + (m / p) % p) := Nat.mul_le_mul_left p (by omega)
      omega
    have : (k + 1) * (2 * k) ≤ p * (p + k - 1) := Nat.mul_le_mul hkp (by omega)
    nlinarith

/-- Lemma 15: a prime `p > √m` is a witness for `(m, k)` iff `m + k ≤ c p < m + c` for some `c`. -/
theorem witness_large_iff {m k p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : m < p * p) :
    Witness m k p ↔ ∃ c, m + k ≤ c * p ∧ c * p < m + c := by
  have hp2 := hp.two_le
  have hds : digitSum p m = m / p + m % p := digitSum_of_lt_sq hp2 (by rw [pow_two]; exact hm)
  have e1 := Nat.div_add_mod m p
  have hr := Nat.mod_lt m (show 0 < p by omega)
  constructor
  · intro hw
    obtain ⟨hj, hr0⟩ := hw.le hp hk
    have hs := hw.1
    rw [hds] at hs
    refine ⟨m / p + 1, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  · rintro ⟨c, h1, h2⟩
    have hcp : c ≤ p := by
      by_contra hc
      have : (p + 1) * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
      have : (p + 1) * (p - 1) ≤ c * (p - 1) := Nat.mul_le_mul_right (p - 1) (by omega)
      have e3 : c * (p - 1) + c = c * p := by
        rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
      have e4 : (p + 1) * (p - 1) + 1 = p * p := by
        cases p with
        | zero => omega
        | succ q => simp only [Nat.add_sub_cancel]; ring
      omega
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at h1; omega
      · exact h
    -- `m = (c - 1) p + (p - j)` with `j = c p - m`
    have e2 : (c - 1) * p + p = c * p := by
      rw [← Nat.succ_mul, show (c - 1).succ = c by omega]
    have hdiv : m / p = c - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm] at e2 ⊢; omega
      · rw [show c - 1 + 1 = c by omega]; omega
    refine ⟨?_, fun i hi hd => ?_⟩
    · rw [hds, hdiv]
      rw [hdiv, Nat.mul_comm] at e1
      omega
    · have hsum : m + i + (c * p - m - i) = c * p := by omega
      have hd2 : p ∣ c * p - m - i := by
        have := (Nat.dvd_add_right hd).mp (hsum ▸ (Dvd.intro_left c rfl : p ∣ c * p))
        exact this
      have := Nat.le_of_dvd (by omega) hd2
      omega

/-- Theorem 16: for `1 ≤ k ≤ n` with `m = n - k + 1 ≤ 2k(k+1)`, `B_n^{(k)}(x) ∈ ℤ[x]` iff there are no
`c` and prime `p > √m` with `n < c p ≤ n + c - k`. -/
theorem intCoeffs_near_iff {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hm : n - k + 1 ≤ 2 * k * (k + 1)) :
    IntCoeffs (derivative^[k] (bernoulli n)) ↔
      ∀ c p, p.Prime → n - k + 1 < p * p → ¬ (n < c * p ∧ c * p ≤ n + c - k) := by
  rw [intCoeffs_iff_no_witness hk1 hk]
  constructor
  · rintro h c p hp hpm ⟨h1, h2⟩
    exact h p hp ((witness_large_iff hp hk1 hpm).mpr ⟨c, by omega, by omega⟩)
  · intro h p hp hw
    by_cases hpm : p * p ≤ n - k + 1
    · have := witness_small hp hk1 hpm hw
      omega
    · obtain ⟨c, h1, h2⟩ := (witness_large_iff hp hk1 (by omega)).mp hw
      exact h c p hp (by omega) ⟨by omega, by omega⟩

/-! ## The integral index -/

/-- The derivative of a polynomial with integral coefficients has integral coefficients. -/
theorem intCoeffs_derivative {P : ℚ[X]} (h : IntCoeffs P) : IntCoeffs (Polynomial.derivative P) := by
  rw [intCoeffs_iff_mem_lifts] at h ⊢
  obtain ⟨Q, rfl⟩ := (Polynomial.mem_lifts _).mp h
  exact (Polynomial.mem_lifts _).mpr ⟨Polynomial.derivative Q, (Polynomial.derivative_map Q _).symm⟩

/-- `S_k ⊂ S_l` for `k ≤ l`. -/
theorem intCoeffs_iterate_derivative_mono {n k l : ℕ} (hkl : k ≤ l)
    (h : IntCoeffs (derivative^[k] (bernoulli n))) : IntCoeffs (derivative^[l] (bernoulli n)) := by
  induction hkl with
  | refl => exact h
  | step _ ih => rw [Function.iterate_succ_apply']; exact intCoeffs_derivative ih

theorem exists_intCoeffs (n : ℕ) : ∃ k, 1 ≤ k ∧ IntCoeffs (derivative^[k] (bernoulli n)) :=
  ⟨n + 1, by omega, intCoeffs_iterate_derivative_of_lt n (n + 1) (by omega)⟩

open Classical in
/-- The integral index `a(n)` (OEIS A366189): the least `k ≥ 1` with `B_n^{(k)}(x) ∈ ℤ[x]`. -/
noncomputable def integralIndex (n : ℕ) : ℕ := Nat.find (exists_intCoeffs n)

theorem one_le_integralIndex (n : ℕ) : 1 ≤ integralIndex n := by
  classical
  exact (Nat.find_spec (exists_intCoeffs n)).1

/-- `a(n) ≤ k` iff `B_n^{(k)}(x) ∈ ℤ[x]`, for `k ≥ 1`. -/
theorem integralIndex_le_iff {n k : ℕ} (hk : 1 ≤ k) :
    integralIndex n ≤ k ↔ IntCoeffs (derivative^[k] (bernoulli n)) := by
  classical
  constructor
  · intro h
    exact intCoeffs_iterate_derivative_mono h (Nat.find_spec (exists_intCoeffs n)).2
  · intro h
    exact Nat.find_min' (exists_intCoeffs n) ⟨hk, h⟩

/-- Theorem 10, first part: if every prime larger than `k ≥ 1` is at least `p` (for instance, if `p` is
the least prime larger than `k`), then `B_n^{(k)}(x) ∈ ℤ[x]` for all `n ≤ (k+1)p - 2`. -/
theorem intCoeffs_of_le_gap {k p n : ℕ} (hk : 1 ≤ k)
    (hmin : ∀ q, q.Prime → k < q → p ≤ q) (hn : n + 2 ≤ (k + 1) * p) :
    IntCoeffs (derivative^[k] (bernoulli n)) := by
  rcases Nat.lt_or_ge n k with hnk | hnk
  · exact intCoeffs_iterate_derivative_of_lt n k hnk
  rw [intCoeffs_iff_no_witness hk hnk]
  intro q hq hw
  obtain ⟨hj, hr0⟩ := hw.le hq hk
  have hpq := hmin q hq (by omega)
  have hm : n - k + 1 < q * q := by
    have : (k + 1) * p ≤ q * q := Nat.mul_le_mul (by omega) hpq
    omega
  obtain ⟨c, h1, h2⟩ := (witness_large_iff hq hk hm).mp hw
  have hc : k + 1 ≤ c := by omega
  have e1 : c * (q - 1) + c = c * q := by
    rw [← Nat.mul_succ, show (q - 1).succ = q by have := hq.two_le; omega]
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hn
    · exact h
  have e2 : (k + 1) * (p - 1) + (k + 1) = (k + 1) * p := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
  have : (k + 1) * (p - 1) ≤ c * (q - 1) := Nat.mul_le_mul hc (by omega)
  omega

/-- Theorem 10, second part: `B_n^{(k)}(x) ∉ ℤ[x]` for `n = (k+1)p - 1`, for every prime `p > k ≥ 1`. -/
theorem not_intCoeffs_gap {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p) :
    ¬ IntCoeffs (derivative^[k] (bernoulli ((k + 1) * p - 1))) := by
  have hp2 := hp.two_le
  have h1 : (k + 1) * 2 ≤ (k + 1) * p := Nat.mul_le_mul_left _ hp2
  have h2 : (k + 1) * p ≤ p * p := Nat.mul_le_mul_right _ (by omega)
  rw [intCoeffs_iff_no_witness hk (by omega)]
  intro h
  apply h p hp
  rw [witness_large_iff hp hk (by omega)]
  exact ⟨k + 1, by omega, by omega⟩

/-- Theorem 10: if `p` is the least prime larger than `k ≥ 1`, the least `n` with `a(n) > k` is `(k+1)p - 1`. -/
theorem integralIndex_gap {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p)
    (hmin : ∀ q, q.Prime → k < q → p ≤ q) :
    (∀ n, n + 2 ≤ (k + 1) * p → integralIndex n ≤ k) ∧ k < integralIndex ((k + 1) * p - 1) := by
  refine ⟨fun n hn => (integralIndex_le_iff hk).mpr (intCoeffs_of_le_gap hk hmin hn), ?_⟩
  by_contra h
  exact not_intCoeffs_gap hk hp hkp ((integralIndex_le_iff hk).mp (by omega))

/-- Corollary 18: if `n + 1 = A B` with `A ≤ B` and `B` prime, then `a(n) ≥ A`. -/
theorem le_integralIndex_of_mul {A B : ℕ} (hB : B.Prime) (hAB : A ≤ B) : A ≤ integralIndex (A * B - 1) := by
  rcases Nat.lt_or_ge A 2 with hA | hA
  · have := one_le_integralIndex (A * B - 1)
    omega
  · by_contra h
    have := not_intCoeffs_gap (k := A - 1) (by omega) hB (by omega)
    rw [show A - 1 + 1 = A by omega] at this
    exact this ((integralIndex_le_iff (by omega)).mp (by omega))

/-- Corollary 11: `a(n) ≤ ⌈√(n+2)⌉ - 1`; note that `⌈√(n+2)⌉ - 1 = ⌊√(n+1)⌋`. -/
theorem integralIndex_le_sqrt (n : ℕ) : integralIndex n ≤ Nat.sqrt (n + 1) := by
  classical
  have hk : 1 ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.mpr (by omega)
  have hex : ∃ q, Nat.sqrt (n + 1) < q ∧ q.Prime := by
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (Nat.sqrt (n + 1) + 1)
    exact ⟨q, by omega, hq⟩
  have hspec := Nat.find_spec hex
  have hsq := Nat.lt_succ_sqrt (n + 1)
  rw [integralIndex_le_iff hk]
  apply intCoeffs_of_le_gap hk (fun q hq hkq => Nat.find_min' hex ⟨hkq, hq⟩)
  have : (Nat.sqrt (n + 1) + 1) * (Nat.sqrt (n + 1) + 1) ≤ (Nat.sqrt (n + 1) + 1) * Nat.find hex :=
    Nat.mul_le_mul_left _ hspec.1
  rw [Nat.succ_eq_add_one] at hsq
  omega

/-- Corollary 11, equality: `a(p² - 1) = p` for every prime `p`. -/
theorem integralIndex_sq_sub_one {p : ℕ} (hp : p.Prime) : integralIndex (p * p - 1) = p := by
  have hp2 := hp.two_le
  apply le_antisymm
  · have := integralIndex_le_sqrt (p * p - 1)
    rwa [show p * p - 1 + 1 = p * p by have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2; omega,
      Nat.sqrt_eq] at this
  · exact le_integralIndex_of_mul hp le_rfl

/-- The arithmetic core of Theorem 19: for `d ≥ 2` and `t ≥ 3d²`, the only `c` and `p ≥ t` with
`t² - d² ≤ c p ≤ t² - d² + c - t + 2d - 2` are `c = t - d`, `p = t + d`. -/
theorem family_core {c p t d : ℤ} (hd : 2 ≤ d) (ht : 3 * (d * d) ≤ t) (hpt : t ≤ p)
    (hA : t * t ≤ c * p + d * d) (hB : c * p + d * d + t + 2 ≤ t * t + c + 2 * d) : p = t + d := by
  have hc0 : 0 ≤ c := by nlinarith
  -- `c < t`
  have hct : c < t := by
    by_contra h
    have : t * (p - 1) ≤ c * (p - 1) := mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    nlinarith
  -- `c ≥ t - 2d + 2`
  have hck : t - 2 * d + 2 ≤ c := by nlinarith
  rcases lt_trichotomy c (t - d) with h | h | h
  · -- `y = t - c ∈ [d+1, 2d-2]`: then `p ≥ 2t - c + 1`, which is too large
    have hp : 2 * t - c + 1 ≤ p := by
      by_contra hp
      have : c * p ≤ c * (2 * t - c) := mul_le_mul_of_nonneg_left (by linarith) hc0
      nlinarith
    have : c * (2 * t - c + 1) ≤ c * p := mul_le_mul_of_nonneg_left hp hc0
    nlinarith
  · -- `c = t - d`: `t + d ≤ p ≤ t + d`
    subst h
    have h1 : t + d ≤ p := by
      by_contra hp
      have : (t - d) * p ≤ (t - d) * (t + d - 1) := mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      nlinarith
    have h2 : p ≤ t + d := by
      by_contra hp
      have : (t - d) * (t + d + 1) ≤ (t - d) * p := mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      nlinarith
    linarith
  · -- `y = t - c ∈ [1, d-1]`: then `p ≤ 2t - c - 1`, which is too small
    have hp : p ≤ 2 * t - c - 1 := by
      by_contra hp
      have : c * (2 * t - c) ≤ c * p := mul_le_mul_of_nonneg_left (by linarith) hc0
      nlinarith
    have : c * p ≤ c * (2 * t - c - 1) := mul_le_mul_of_nonneg_left hp hc0
    nlinarith

/-- Theorem 19, second part: if `d ≥ 2`, `t ≥ 3d²` and `t + d` is not a prime, then
`B_n^{(t-2d+1)}(x) ∈ ℤ[x]` for `n = t² - d² - 1`. -/
theorem intCoeffs_family {d t : ℕ} (hd : 2 ≤ d) (ht : 3 * (d * d) ≤ t) (hc : ¬ (t + d).Prime) :
    IntCoeffs (derivative^[t - 2 * d + 1] (bernoulli (t * t - d * d - 1))) := by
  have hdd : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have htt : 3 * (d * d) * t ≤ t * t := Nat.mul_le_mul_right t ht
  have h12 : 12 ≤ t := by omega
  have ht2 : 12 * t ≤ t * t := Nat.mul_le_mul_right t h12
  have hm : t * t - d * d - 1 - (t - 2 * d + 1) + 1 ≤ 2 * (t - 2 * d + 1) * (t - 2 * d + 1 + 1) := by
    -- in `ℤ`: `2k(k+1) - m = t(t - 8d + 7) + (9d - 5)(d - 1) > 0`, with `k = t - 2d + 1`
    have h8 : 8 * d ≤ t + 7 := by nlinarith
    have hdt : d * d + 1 ≤ t * t := by nlinarith
    zify [show 2 * d ≤ t by omega, show d * d ≤ t * t by omega, show 1 ≤ t * t - d * d by omega,
      show t - 2 * d + 1 ≤ t * t - d * d - 1 by omega]
    nlinarith [mul_le_mul_of_nonneg_left (show (8 * d : ℤ) ≤ t + 7 by exact_mod_cast h8)
      (show (0 : ℤ) ≤ t by positivity)]
  rw [intCoeffs_near_iff (by omega) (by omega) hm]
  rintro c p hp hpm ⟨h1, h2⟩
  have hA : t * t ≤ c * p + d * d := by omega
  have hB : c * p + d * d + t + 2 ≤ t * t + c + 2 * d := by omega
  have hC : t * t + 2 * d < p * p + d * d + t + 1 := by omega
  -- `p ≥ t`
  have hpt : t ≤ p := by
    by_contra h
    have : p * p ≤ (t - 1) * (t - 1) := Nat.mul_le_mul (by omega) (by omega)
    have e : (t - 1) * (t - 1) + 2 * t = t * t + 1 := by
      zify [show 1 ≤ t by omega]; ring
    omega
  have key := family_core (c := c) (p := p) (t := t) (d := d) (by exact_mod_cast hd)
    (by exact_mod_cast ht) (by exact_mod_cast hpt) (by exact_mod_cast hA) (by exact_mod_cast hB)
  have : p = t + d := by exact_mod_cast key
  exact hc (this ▸ hp)

/-- Theorem 19: for `d ≥ 2` and `t ≥ 3d²`, `a(t² - d² - 1) ≥ t - d` if `t + d` is prime, and
`a(t² - d² - 1) ≤ t - 2d + 1` otherwise. -/
theorem integralIndex_family {d t : ℕ} (hd : 2 ≤ d) (ht : 3 * (d * d) ≤ t) :
    ((t + d).Prime → t - d ≤ integralIndex (t * t - d * d - 1)) ∧
      (¬ (t + d).Prime → integralIndex (t * t - d * d - 1) ≤ t - 2 * d + 1) := by
  refine ⟨fun hp => ?_, fun hc => (integralIndex_le_iff (by omega)).mpr (intCoeffs_family hd ht hc)⟩
  have := le_integralIndex_of_mul hp (show t - d ≤ t + d by omega)
  rwa [show (t - d) * (t + d) = t * t - d * d by
    zify [show d ≤ t by nlinarith, show d * d ≤ t * t by nlinarith]; ring] at this

/-- Lemma 21: let `D + 3 ≤ t` and `k = t - 1 - D`, and suppose that `t² - k + 1 ≤ 2k(k+1)`. Then
`a(t²) ≤ t - 1 - D` iff there are no `y, e ≥ 1` with `y² < e(t - y) ≤ y² - y + D + 1` and `t + y + e` prime. -/
theorem intCoeffs_sq_iff {t D : ℕ} (hD : D + 3 ≤ t)
    (hm : t * t - (t - 1 - D) + 1 ≤ 2 * (t - 1 - D) * (t - 1 - D + 1)) :
    IntCoeffs (derivative^[t - 1 - D] (bernoulli (t * t))) ↔
      ∀ y e, 1 ≤ y → 1 ≤ e → y * y < e * (t - y) → e * (t - y) + y ≤ y * y + D + 1 →
        ¬ (t + y + e).Prime := by
  have ht2 : 3 * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
  rw [intCoeffs_near_iff (by omega) (by omega) hm]
  constructor
  · intro H y e hy he h1 h2 hp
    have hyt : y < t := by
      by_contra h
      rw [show t - y = 0 by omega, Nat.mul_zero] at h1
      omega
    apply H (t - y) (t + y + e) hp
    · have : t * t ≤ (t + y + e) * (t + y + e) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have key : (t - y) * (t + y + e) + y * y = t * t + e * (t - y) := by
        zify [hyt.le]; ring
      constructor
      · omega
      · omega
  · rintro H c p hp hpm ⟨h1, h2⟩
    have hp2 := hp.two_le
    clear hm
    obtain ⟨k, hk⟩ : ∃ k, k = t - 1 - D := ⟨_, rfl⟩
    rw [← hk] at h2 hpm
    have hkt : k + 1 + D = t := by omega
    have h2' : c * p + k ≤ t * t + c := by omega
    have hpm' : t * t + 1 < p * p + k := by omega
    clear h2 hpm
    -- `p ≥ t`
    have hpt : t ≤ p := by
      by_contra h
      have : p * p ≤ (t - 1) * (t - 1) := Nat.mul_le_mul (by omega) (by omega)
      have e : (t - 1) * (t - 1) + 2 * t = t * t + 1 := by
        zify [show 1 ≤ t by omega]; ring
      omega
    -- `c ≤ t - 1`
    have hct : c + 1 ≤ t := by
      by_contra h
      rcases Nat.lt_or_ge t c with h' | h'
      · have h3 : (t + 1) * (t - 1) ≤ c * (t - 1) := Nat.mul_le_mul_right _ (by omega)
        have h4 : c * t ≤ c * p := Nat.mul_le_mul_left c hpt
        have e1 : c * (t - 1) + c = c * t := by
          rw [← Nat.mul_succ, show (t - 1).succ = t by omega]
        have e2 : (t + 1) * (t - 1) + 1 = t * t := by
          zify [show 1 ≤ t by omega]; ring
        omega
      · have hc : c = t := by omega
        subst hc
        have : c * (c + 1) ≤ c * p := Nat.mul_le_mul_left c (by
          by_contra h3
          have : c * p ≤ c * c := Nat.mul_le_mul_left c (by omega)
          omega)
        have : c * (c + 1) = c * c + c := by ring
        omega
    -- `y = t - c`, `e = p - t - y`
    set y := t - c with hy
    have hcy : c = t - y := by omega
    have hyp : t + y < p := by
      by_contra h
      have : c * p ≤ c * (t + y) := Nat.mul_le_mul_left c (by omega)
      have : c * (t + y) + y * y = t * t := by
        rw [hcy]; zify [show y ≤ t by omega]; ring
      omega
    obtain ⟨e, he⟩ : ∃ e, p = t + y + e := ⟨p - (t + y), by omega⟩
    subst he
    have key : c * (t + y + e) + y * y = t * t + e * (t - y) := by
      rw [hcy]; zify [show y ≤ t by omega]; ring
    exact H y e (by omega) (by omega) (by omega) (by omega) hp

/-- Corollary 11: `S_k` contains `0, 1, …, k² + 2k - 1`. -/
theorem intCoeffs_of_le_sq_add {n k : ℕ} (hk : 1 ≤ k) (hn : n + 1 ≤ k * k + 2 * k) :
    IntCoeffs (derivative^[k] (bernoulli n)) :=
  intCoeffs_of_le_gap hk (p := k + 1) (fun _ _ hq => hq) (by nlinarith)

/-- Corollary 11: `k² + 2k ∈ S_k` iff `k + 1` is not a prime. -/
theorem intCoeffs_sq_add_iff {k : ℕ} (hk : 1 ≤ k) :
    IntCoeffs (derivative^[k] (bernoulli (k * k + 2 * k))) ↔ ¬ (k + 1).Prime := by
  constructor
  · intro h hp
    have h' := not_intCoeffs_gap hk hp (by omega)
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have e : (k + 1) * (k + 1) - 1 = k * k + 2 * k := by omega
    rw [e] at h'
    exact h' h
  · intro hp
    apply intCoeffs_of_le_gap hk (p := k + 2)
    · intro q hq hkq
      by_contra hlt
      have : q = k + 1 := by omega
      exact hp (this ▸ hq)
    · nlinarith

/-- Corollary 11: for `k ≥ 1` the least `n ≥ 1` with `a(n) = k` is `k q - 1`, where `q` is the least prime
`q ≥ k`; indeed `a(n) < k` for `1 ≤ n < k q - 1`. -/
theorem integralIndex_least {k q : ℕ} (hk : 1 ≤ k) (hq : q.Prime) (hkq : k ≤ q)
    (hmin : ∀ r, r.Prime → k ≤ r → q ≤ r) :
    integralIndex (k * q - 1) = k ∧ ∀ n, 1 ≤ n → n < k * q - 1 → integralIndex n < k := by
  have hq2 := hq.two_le
  have e : (k + 1) * q = k * q + q := by ring
  have hkq1 : 1 ≤ k * q := by nlinarith
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [integralIndex_le_iff hk]
    exact intCoeffs_of_le_gap hk (p := q) (fun r hr hkr => hmin r hr (by omega)) (by omega)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have := one_le_integralIndex (k * q - 1); omega
    by_contra hlt
    have hle : integralIndex (k * q - 1) ≤ k - 1 := by omega
    rw [integralIndex_le_iff (by omega)] at hle
    have h' := not_intCoeffs_gap (k := k - 1) (p := q) (by omega) hq (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h'
    exact h' hle
  · intro n hn1 hn
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      have := hmin 2 Nat.prime_two (by norm_num)
      omega
    have h := (integralIndex_le_iff (n := n) (k := k - 1) (by omega)).mpr
      (intCoeffs_of_le_gap (k := k - 1) (p := q) (by omega) (fun r hr hkr => hmin r hr (by omega))
        (by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; omega))
    omega

/-- For `c ≥ 1` and `q = ⌊n/c⌋ + 1 ≥ 2`: `q² + (n mod c) > n + 1` iff `c (c - 1) ≤ n`, as
`q² + (n mod c) - (n + 1) = (q - 1)(q + 1 - c)`. -/
theorem lt_sq_add_mod_iff {n c : ℕ} (hc : 1 ≤ c) (hq : 2 ≤ n / c + 1) :
    n + 1 < (n / c + 1) * (n / c + 1) + n % c ↔ c * (c - 1) ≤ n := by
  have hdiv := Nat.div_add_mod n c
  have hle : c - 1 ≤ n / c ↔ c * (c - 1) ≤ n := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
  rw [← hle]
  set q := n / c with hq'
  constructor
  · intro h
    by_contra hcon
    have : (q + 2) * q ≤ c * q := Nat.mul_le_mul_right q (by omega)
    nlinarith
  · intro h
    have : c * q ≤ (q + 1) * q := Nat.mul_le_mul_right q (by omega)
    nlinarith

/-- `M(n) = max {n mod c : c ≥ 2, c (c - 1) ≤ n, ⌊n/c⌋ + 1 prime}`, and `0` if there is no such `c`
(such `c` satisfy `c ≤ n`). -/
def maxRem (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun c => 2 ≤ c ∧ c * (c - 1) ≤ n ∧ (n / c + 1).Prime)).sup (fun c => n % c)

/-- Corollary 17, first part: `a(n) > M(n)` for all `n`. -/
theorem maxRem_lt_integralIndex (n : ℕ) : maxRem n < integralIndex n := by
  rcases Nat.eq_zero_or_pos (maxRem n) with h0 | h0
  · rw [h0]; exact one_le_integralIndex n
  have hne : ((Finset.range (n + 1)).filter
      (fun c => 2 ≤ c ∧ c * (c - 1) ≤ n ∧ (n / c + 1).Prime)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : maxRem n = 0 := by simp [maxRem, hne]
    omega
  obtain ⟨c, hc, hcM⟩ := Finset.exists_mem_eq_sup _ hne (fun c => n % c)
  have hcM' : maxRem n = n % c := hcM
  rw [Finset.mem_filter, Finset.mem_range] at hc
  obtain ⟨hcn, hc2, hcc, hp⟩ := hc
  have hq := (lt_sq_add_mod_iff (by omega) hp.two_le).mpr hcc
  have hmod := Nat.mod_lt n (show 0 < c by omega)
  have hdiv := Nat.div_add_mod n c
  have e : c * (n / c + 1) = c * (n / c) + c := by ring
  by_contra hlt
  have hle : integralIndex n ≤ maxRem n := by omega
  have hint := (integralIndex_le_iff (by omega)).mp hle
  rw [intCoeffs_iff_no_witness (by omega) (by omega)] at hint
  apply hint (n / c + 1) hp
  rw [witness_large_iff hp (by omega) (by omega)]
  exact ⟨c, by omega, by omega⟩

/-- Corollary 17: `a(n) = M(n) + 1` whenever `n - M(n) ≤ 2 (M(n) + 1)(M(n) + 2)`. -/
theorem integralIndex_eq_maxRem {n : ℕ} (h : n - maxRem n ≤ 2 * (maxRem n + 1) * (maxRem n + 2)) :
    integralIndex n = maxRem n + 1 := by
  refine le_antisymm ?_ (maxRem_lt_integralIndex n)
  set M := maxRem n with hM
  rw [integralIndex_le_iff (by omega)]
  rcases Nat.lt_or_ge n (M + 1) with hn | hn
  · exact intCoeffs_iterate_derivative_of_lt n (M + 1) hn
  have e : 2 * (M + 1) * (M + 1 + 1) = 2 * (M + 1) * (M + 2) := rfl
  rw [intCoeffs_near_iff (by omega) hn (by omega)]
  rintro c p hp hpm ⟨h1, h2⟩
  have hp2 := hp.two_le
  have hc : M + 2 ≤ c := by
    by_contra hc
    have : c * p ≤ n := by
      have : c * p ≤ n + c - (M + 1) := h2
      omega
    omega
  -- `p = ⌊n/c⌋ + 1` and `n mod c ≥ M + 1`
  have hdiv := Nat.div_add_mod n c
  have hmod := Nat.mod_lt n (show 0 < c by omega)
  have hq : p = n / c + 1 := by
    have e1 : c * (n / c) < c * p := by
      have : c * (n / c) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n c
      omega
    have e2 : c * p < c * (n / c + 2) := by
      rw [Nat.mul_add]; omega
    have := (Nat.mul_lt_mul_left (show 0 < c by omega)).mp e1
    have := (Nat.mul_lt_mul_left (show 0 < c by omega)).mp e2
    omega
  subst hq
  have hr : M + 1 ≤ n % c := by
    have : c * (n / c + 1) = c * (n / c) + c := by ring
    omega
  have hcn : c ≤ n := by
    by_contra hcn
    rw [Nat.div_eq_of_lt (by omega)] at hp
    exact Nat.not_prime_one hp
  have hmem : c ∈ (Finset.range (n + 1)).filter
      (fun c => 2 ≤ c ∧ c * (c - 1) ≤ n ∧ (n / c + 1).Prime) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, (lt_sq_add_mod_iff (by omega) hp2).mp (by omega), hp⟩
  have : n % c ≤ maxRem n := Finset.le_sup (f := fun c => n % c) hmem
  omega

end KellnerBernoulli
