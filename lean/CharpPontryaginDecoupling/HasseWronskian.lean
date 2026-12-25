module

public import CharpSumProduct.HasseSchmidtCocycle
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Hasse–Schmidt Wronskian, Frobenius-Power Annihilation, and Non-Additive Collapse Curves

This module formalizes the positive-characteristic Hasse–Schmidt calculus and Wronskian
obstructions for `CharpPontryaginDecoupling`:

1. **Frobenius-power annihilation (`coeff_pow_prime_pow`, `hasseDeriv_frobPow_eq_zero`)**:
   In characteristic `p`, `f ^ (p ^ k)` has coefficients supported exclusively on multiples of
   `p ^ k`, and every Hasse–Schmidt derivative `D^{(n)}` with `1 ≤ n < p` annihilates `f ^ (p ^ k)`
   for `k ≥ 1`.
2. **Hasse–Schmidt Wronskian & additive-perturbation invariance (`hasseWronskianMatrix`,
   `hasseWronskian`, `hasseWronskian_add_frobPerturb_eq`)**:
   For `d < p`, adding any finite Frobenius-power perturbation to a coordinate of `γ` leaves the
   entire `d × d` Hasse–Schmidt Wronskian matrix—and hence its determinant—unchanged.
3. **Exact kernel of `D^{(2)}` in odd prime characteristic (`hasseDeriv_two_eq_zero_iff_frobModule`)**:
   For `p > 2` over a field `F` of characteristic `p`, `D^{(2)} φ = 0` iff `coeff n φ = 0`
   whenever `n ≢ 0, 1 (mod p)`.
4. **The infinite non-additive collapse family `γ_{d,p}(s) = (s, s^2, …, s^{d-1}, s^{p+1})`**
   (`add_pow_prime_succ`, `hasseDeriv_X_pow_prime_succ_eq_zero`, `gammaDP`,
   `gammaDP_hasseWronskian_eq_zero`, `gammaDP_additive_poly_independent`):
   For `2 ≤ d < p`, `hasseWronskian d (gammaDP R d p) = 0`, while the coordinates of `gammaDP`
   satisfy no nontrivial `𝔽_p`-additive polynomial relation.
-/

@[expose] public section

namespace CharpPontryaginDecoupling

open scoped PowerSeries

/-! ## Section 1: Frobenius-Power Coefficients and Hasse–Schmidt Annihilation -/

section FrobeniusPowerAnnihilation

variable {R : Type*} [CommRing R]

private lemma coeff_pow_congr {n : ℕ} {f g : PowerSeries R}
    (h : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ r : ℕ, ∀ m ≤ n, PowerSeries.coeff m (f ^ r) = PowerSeries.coeff m (g ^ r) := by
  intro r
  induction r with
  | zero =>
    intro m _
    simp
  | succ r ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hsum : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
    rw [ih pq.1 (by omega), h pq.2 (by omega)]

private lemma coeff_C_mul_X_pow_pow_char {p : ℕ} [Fact p.Prime]
    (a : R) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.C a * PowerSeries.X ^ k) ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) (PowerSeries.C a * PowerSeries.X ^ k)) ^ p else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := hp_pos.ne'
  rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  by_cases hdiv : p ∣ n
  · rw [ite_eq_left hdiv]
    by_cases hkn : n = k * p
    · have hk_eq : n / p = k := by
        rw [hkn, Nat.mul_div_cancel _ hp_pos]
      rw [ite_eq_left hkn, ite_eq_left hk_eq]
    · have hk_ne : n / p ≠ k := by
        intro heq
        apply hkn
        rw [← heq, Nat.div_mul_cancel hdiv]
      rw [ite_eq_right hkn, ite_eq_right hk_ne, zero_pow hp_ne]
  · rw [ite_eq_right hdiv]
    have hkn : n ≠ k * p := by
      intro heq
      exact hdiv ⟨k, by linarith⟩
    rw [ite_eq_right hkn]

private lemma coe_polynomial_coeff_pow_char {p : ℕ} [CharP R p] [Fact p.Prime]
    (P : Polynomial R) (n : ℕ) :
    PowerSeries.coeff n ((P : PowerSeries R) ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) (P : PowerSeries R)) ^ p else 0 := by
  induction P using Polynomial.induction_on generalizing n with
  | C a =>
    simpa [Polynomial.coe_C] using coeff_C_mul_X_pow_pow_char (p := p) a 0 n
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, ← Polynomial.coe_add, ← Polynomial.coe_pow, add_pow_char,
      Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_pow, map_add, hP n, hQ n,
      Polynomial.coe_add, map_add]
    split_ifs with hdvd
    · rw [add_pow_char]
    · simp
  | monomial k a _ =>
    simpa [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X] using
      coeff_C_mul_X_pow_pow_char (p := p) a (k + 1) n

private lemma coeff_pow_char {p : ℕ} [CharP R p] [Fact p.Prime]
    (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (f ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  set P : Polynomial R := PowerSeries.trunc (n + 1) f
  have htrunc : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m (P : PowerSeries R) := by
    intro m hm
    exact (PowerSeries.coeff_coe_trunc_of_lt (by omega)).symm
  rw [coeff_pow_congr htrunc p n le_rfl, coe_polynomial_coeff_pow_char]
  split_ifs with hdiv
  · have hle : n / p ≤ n := Nat.div_le_self n p
    rw [← htrunc (n / p) hle]
  · rfl

/-- In characteristic `p`, the `n`-th coefficient of `f ^ (p ^ k)` vanishes unless `p ^ k ∣ n`,
in which case it equals `(coeff (n / p ^ k) f) ^ (p ^ k)`. -/
theorem coeff_pow_prime_pow {p : ℕ} [CharP R p] [Fact p.Prime]
    (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (f ^ (p ^ k)) =
      if p ^ k ∣ n then (PowerSeries.coeff (n / p ^ k) f) ^ (p ^ k) else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := hp_pos.ne'
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, pow_mul, coeff_pow_char]
    split_ifs with h1 h2 h2
    · rw [ih (n / p)]
      have hdiv_k : p ^ k ∣ n / p := by
        rcases h2 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, mul_assoc, mul_comm p q, ← mul_assoc, Nat.mul_div_cancel _ hp_pos]
      rw [ite_eq_left hdiv_k, ← pow_mul, Nat.div_div_eq_div_mul, mul_comm p (p ^ k)]
    · rw [ih (n / p)]
      have hndiv_k : ¬ (p ^ k ∣ n / p) := by
        intro hk
        apply h2
        rcases hk with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul := congrArg (· * p) hq
        rw [Nat.div_mul_cancel h1] at hmul
        linarith
      rw [ite_eq_right hndiv_k, zero_pow hp_ne]
    · exfalso
      apply h1
      exact dvd_trans (dvd_mul_left p (p ^ k)) h2
    · rfl

/-- In characteristic `p`, every Hasse–Schmidt higher derivative `D^{(n)}` with `1 ≤ n < p`
annihilates `f ^ (p ^ k)` for all `k ≥ 1`. -/
theorem hasseDeriv_frobPow_eq_zero {p : ℕ} [CharP R p] [Fact p.Prime]
    {n k : ℕ} (hn1 : 1 ≤ n) (hnp : n < p) (hk : 1 ≤ k) (f : PowerSeries R) :
    CharpSumProduct.hasseDeriv n (f ^ (p ^ k)) = 0 := by
  have hp : p.Prime := Fact.out
  ext m
  rw [CharpSumProduct.coeff_hasseDeriv, map_zero, coeff_pow_prime_pow]
  split_ifs with hdiv
  · have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hp_dvd_mn : p ∣ m + n := dvd_trans hp_dvd_pk hdiv
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hcomb : (m + n' + 1) * (m + n').choose n' = (m + n' + 1).choose (n' + 1) * (n' + 1) := by
      simpa [add_assoc] using Nat.add_one_mul_choose_eq (m + n') n'
    have hdvd_prod : p ∣ (m + (n' + 1)).choose (n' + 1) * (n' + 1) := by
      have hmn_eq : m + (n' + 1) = m + n' + 1 := by omega
      rw [hmn_eq, ← hcomb]
      exact dvd_mul_of_dvd_left (hmn_eq ▸ hp_dvd_mn) _
    have hndvd_n : ¬ (p ∣ n' + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n') hnp
    have hdvd_choose : p ∣ (m + (n' + 1)).choose (n' + 1) :=
      (hp.dvd_mul.mp hdvd_prod).resolve_right hndvd_n
    obtain ⟨c, hc⟩ := hdvd_choose
    rw [hc, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_mul]
  · rw [mul_zero]

end FrobeniusPowerAnnihilation

/-! ## Section 2: Hasse–Schmidt Wronskian & Additive-Perturbation Invariance -/

section HasseWronskian

variable {R : Type*} [CommRing R]

theorem hasseDeriv_C_mul (k : ℕ) (a : R) (f : PowerSeries R) :
    CharpSumProduct.hasseDeriv k (PowerSeries.C a * f) =
      PowerSeries.C a * CharpSumProduct.hasseDeriv k f := by
  ext n
  simp only [CharpSumProduct.coeff_hasseDeriv, PowerSeries.coeff_C_mul]
  ring

/-- The `d × d` Hasse–Schmidt Wronskian matrix of a formal curve `γ : Fin d → R⟦X⟧`,
with `(i, j)`-entry `D^{(j + 1)} (γ i)`. -/
noncomputable def hasseWronskianMatrix (d : ℕ) (γ : Fin d → PowerSeries R) :
    Matrix (Fin d) (Fin d) (PowerSeries R) :=
  Matrix.of fun i j => CharpSumProduct.hasseDeriv (j.1 + 1) (γ i)

/-- The Hasse–Schmidt Wronskian determinant `det (D^{(j + 1)} (γ i))_{0 ≤ i, j < d}`. -/
noncomputable def hasseWronskian (d : ℕ) (γ : Fin d → PowerSeries R) : PowerSeries R :=
  (hasseWronskianMatrix d γ).det

/-- For `d < p`, adding any finite `𝔽_p`-Frobenius-power perturbation to a coordinate of `γ`
leaves the entire `d × d` Hasse–Schmidt Wronskian matrix unchanged entry-by-entry. -/
theorem hasseWronskianMatrix_add_frobPerturb_eq {p : ℕ} [CharP R p] [Fact p.Prime] {d : ℕ}
    (hdp : d < p) (γ : Fin d → PowerSeries R) (i₀ j₀ : Fin d) (s : Finset ℕ) (c : ℕ → R) :
    hasseWronskianMatrix d
        (Function.update γ j₀ (γ j₀ + ∑ r ∈ s, PowerSeries.C (c r) * (γ i₀) ^ (p ^ (r + 1)))) =
      hasseWronskianMatrix d γ := by
  ext i j
  simp only [hasseWronskianMatrix, Matrix.of_apply, Function.update_apply]
  split_ifs with hij
  · subst hij
    rw [CharpSumProduct.hasseDeriv_add, CharpSumProduct.hasseDeriv_sum]
    have hzero :
        ∑ r ∈ s, CharpSumProduct.hasseDeriv (j.1 + 1)
            (PowerSeries.C (c r) * (γ i₀) ^ (p ^ (r + 1))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hasseDeriv_C_mul, hasseDeriv_frobPow_eq_zero (by omega) (by omega) (by omega), mul_zero]
    rw [hzero, add_zero]
  · rfl

/-- Theorem 1.3(c)(i): For `d < p`, the Hasse–Schmidt Wronskian `hasseWronskian d γ` is
invariant under adding any finite Frobenius-power perturbation to any coordinate of `γ`. -/
theorem hasseWronskian_add_frobPerturb_eq {p : ℕ} [CharP R p] [Fact p.Prime] {d : ℕ}
    (hdp : d < p) (γ : Fin d → PowerSeries R) (i₀ j₀ : Fin d) (s : Finset ℕ) (c : ℕ → R) :
    hasseWronskian d
        (Function.update γ j₀ (γ j₀ + ∑ r ∈ s, PowerSeries.C (c r) * (γ i₀) ^ (p ^ (r + 1)))) =
      hasseWronskian d γ := by
  unfold hasseWronskian
  rw [hasseWronskianMatrix_add_frobPerturb_eq hdp γ i₀ j₀ s c]

end HasseWronskian

/-! ## Section 3: Exact Kernel of `D^{(2)}` in Odd Prime Characteristic -/

section KernelHasseDerivTwo

/-- Theorem 1.3(c)(iii) (Kernel of `D^{(2)}`): Over a field `F` of odd prime characteristic `p > 2`,
`D^{(2)} φ = 0` if and only if `coeff n φ = 0` whenever `p ∤ n` and `p ∤ (n - 1)`. -/
theorem hasseDeriv_two_eq_zero_iff_frobModule {F : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] (hp2 : 2 < p) (φ : PowerSeries F) :
    CharpSumProduct.hasseDeriv 2 φ = 0 ↔
      ∀ n : ℕ, ¬(p ∣ n) → ¬(p ∣ (n - 1)) → PowerSeries.coeff n φ = 0 := by
  have hp : p.Prime := Fact.out
  have hndvd2 : ¬ (p ∣ 2) := Nat.not_dvd_of_pos_of_lt (by omega) hp2
  have hdvd_choose : ∀ m : ℕ, p ∣ (m + 2).choose 2 ↔ p ∣ (m + 2) ∨ p ∣ (m + 1) := by
    intro m
    have hcomb : (m + 2) * (m + 1) = (m + 2).choose 2 * 2 := by
      have h1 := Nat.add_one_mul_choose_eq (m + 1) 1
      rw [Nat.choose_one_right] at h1
      simpa [add_assoc] using h1
    constructor
    · intro h
      exact hp.dvd_mul.mp (hcomb ▸ dvd_mul_of_dvd_left h 2)
    · intro h
      have hmul : p ∣ (m + 2).choose 2 * 2 := by
        rw [← hcomb]
        rcases h with h | h
        · exact dvd_mul_of_dvd_left h _
        · exact dvd_mul_of_dvd_right h _
      exact (hp.dvd_mul.mp hmul).resolve_right hndvd2
  constructor
  · intro h0 n hn0 hn1
    have hn2 : 2 ≤ n := by
      by_contra hlt
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact hn0 (dvd_zero p)
      · exact hn1 (dvd_zero p)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hc := congrArg (PowerSeries.coeff m) h0
    rw [CharpSumProduct.coeff_hasseDeriv, map_zero] at hc
    rcases mul_eq_zero.mp hc with hch | hφ
    · exfalso
      have hdvd : p ∣ (m + 2).choose 2 := (CharP.cast_eq_zero_iff F p _).mp hch
      rcases (hdvd_choose m).mp hdvd with h | h
      · exact hn0 h
      · exact hn1 (by simpa using h)
    · exact hφ
  · intro hcoeff
    ext m
    rw [CharpSumProduct.coeff_hasseDeriv, map_zero]
    by_cases hd : p ∣ (m + 2) ∨ p ∣ (m + 1)
    · have hch : (((m + 2).choose 2 : ℕ) : F) = 0 :=
        (CharP.cast_eq_zero_iff F p _).mpr ((hdvd_choose m).mpr hd)
      rw [hch, zero_mul]
    · rcases not_or.mp hd with ⟨hd1, hd2⟩
      have hφ : PowerSeries.coeff (m + 2) φ = 0 :=
        hcoeff (m + 2) hd1 (by simpa using hd2)
      rw [hφ, mul_zero]

end KernelHasseDerivTwo

/-! ## Section 4: The Infinite Non-Additive Collapse Family `γ_{d,p}` -/

section NonAdditiveCollapseFamily

/-- Binomial expansion of `(s₀ + h) ^ (p + 1)` in characteristic `p`:
`(s₀ + h) ^ (p + 1) = s₀ ^ (p + 1) + s₀ ^ p * h + s₀ * h ^ p + h ^ (p + 1)`. -/
theorem add_pow_prime_succ {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime]
    (s₀ h : R) :
    (s₀ + h) ^ (p + 1) = s₀ ^ (p + 1) + s₀ ^ p * h + s₀ * h ^ p + h ^ (p + 1) := by
  rw [pow_succ, add_pow_char]
  ring

/-- In characteristic `p`, every Hasse–Schmidt derivative `D^{(k)}` with `2 ≤ k < p` annihilates
`X ^ (p + 1)`. -/
theorem hasseDeriv_X_pow_prime_succ_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] [Fact p.Prime] {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) :
    CharpSumProduct.hasseDeriv k ((PowerSeries.X : PowerSeries R) ^ (p + 1)) = 0 := by
  have hp : p.Prime := Fact.out
  rw [CharpSumProduct.hasseDeriv_X_pow]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hdvd1 : p ∣ p.choose k' := hp.dvd_choose_self (by omega) (by omega)
  have hdvd2 : p ∣ p.choose (k' + 1) := hp.dvd_choose_self (by omega) (by omega)
  have hdvd : p ∣ (p + 1).choose (k' + 1) := by
    rw [Nat.choose_succ_succ]
    exact dvd_add hdvd1 hdvd2
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, map_zero, zero_mul]

/-- The non-additive collapse curve `γ_{d,p}(s) = (s, s^2, …, s^{d-1}, s^{p+1})`. -/
noncomputable def gammaDP (R : Type*) [CommRing R] (d p : ℕ) : Fin d → PowerSeries R :=
  fun i => if i.1 + 1 < d then PowerSeries.X ^ (i.1 + 1) else PowerSeries.X ^ (p + 1)

/-- Theorem 1.3(c)(iii) (Wronskian collapse): For `2 ≤ d < p`, the `d`-th column of the
Hasse–Schmidt Wronskian matrix of `γ_{d,p}` vanishes identically, so
`hasseWronskian d (gammaDP R d p) = 0`. -/
theorem gammaDP_hasseWronskian_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] [Fact p.Prime] {d : ℕ} (hd2 : 2 ≤ d) (hdp : d < p) :
    hasseWronskian d (gammaDP R d p) = 0 := by
  unfold hasseWronskian
  let j₀ : Fin d := ⟨d - 1, by omega⟩
  refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  simp only [hasseWronskianMatrix, Matrix.of_apply, gammaDP]
  have hj₀ : j₀.1 + 1 = d := by dsimp [j₀]; omega
  rw [hj₀]
  split_ifs with hi
  · rw [CharpSumProduct.hasseDeriv_X_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero,
      map_zero, zero_mul]
  · exact hasseDeriv_X_pow_prime_succ_eq_zero hd2 hdp

private def expDP (d p : ℕ) (i : Fin d) : ℕ :=
  if i.1 + 1 < d then i.1 + 1 else p + 1

private lemma gammaDP_pow_eq (F : Type*) [CommRing F] (d p m : ℕ) (i : Fin d) :
    (gammaDP F d p i) ^ m = (PowerSeries.X : PowerSeries F) ^ (expDP d p i * m) := by
  unfold gammaDP expDP
  split_ifs <;> rw [← pow_mul]

private lemma expDP_pos (d p : ℕ) (i : Fin d) : 0 < expDP d p i := by
  unfold expDP
  split_ifs <;> omega

private lemma expDP_not_dvd {d p : ℕ} (hp : p.Prime) (hdp : d < p) (i : Fin d) :
    ¬ (p ∣ expDP d p i) := by
  unfold expDP
  split_ifs with hi
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.not_dvd_one h1

private lemma expDP_injective {d p : ℕ} (hdp : d < p) :
    Function.Injective (expDP d p) := by
  intro i j hij
  unfold expDP at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

private lemma expDP_mul_pow_eq_iff {d p : ℕ} (hp : p.Prime) (hdp : d < p)
    (i j : Fin d) (k l : ℕ) :
    expDP d p i * p ^ k = expDP d p j * p ^ l ↔ i = j ∧ k = l := by
  constructor
  · intro heq
    have hkl : k = l := by
      rcases lt_trichotomy k l with hlt | he | hgt
      · exfalso
        have hpow : p ^ l = p ^ k * p ^ (l - k) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hpow, ← mul_assoc, mul_comm (expDP d p j) (p ^ k), mul_assoc] at heq
        have hcancel : expDP d p i = p ^ (l - k) * expDP d p j := by
          have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k)
            (by rw [heq]; ring : expDP d p i * p ^ k = (p ^ (l - k) * expDP d p j) * p ^ k)
          exact this
        have hdvd : p ∣ expDP d p i := by
          rw [hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        exact expDP_not_dvd hp hdp i hdvd
      · exact he
      · exfalso
        have hpow : p ^ k = p ^ l * p ^ (k - l) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le]
        have hcancel : expDP d p j = p ^ (k - l) * expDP d p i := by
          have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos l)
            (by rw [← heq, hpow]; ring : expDP d p j * p ^ l = (p ^ (k - l) * expDP d p i) * p ^ l)
          exact this
        have hdvd : p ∣ expDP d p j := by
          rw [hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        exact expDP_not_dvd hp hdp j hdvd
    subst hkl
    have hij_exp : expDP d p i = expDP d p j :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) heq
    exact ⟨expDP_injective hdp hij_exp, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Theorem 1.3(c)(iii) (Additive-polynomial independence): For `2 ≤ d < p`, the coordinates of
`γ_{d,p}` satisfy no nontrivial `𝔽_p`-additive polynomial relation over any field `F` of
characteristic `p`. -/
theorem gammaDP_additive_poly_independent {F : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] {d K : ℕ} (hd2 : 2 ≤ d) (hdp : d < p)
    (c : Fin d → Fin K → F) (c₀ : F)
    (hsum : ∑ i : Fin d, ∑ k : Fin K,
        PowerSeries.C (c i k) * (gammaDP F d p i) ^ (p ^ k.1) = PowerSeries.C c₀) :
    ∀ i k, c i k = 0 := by
  have _ : 2 ≤ d := hd2
  have hp : p.Prime := Fact.out
  intro i₀ k₀
  have hne0 : expDP d p i₀ * p ^ k₀.1 ≠ 0 :=
    Nat.mul_ne_zero (expDP_pos d p i₀).ne' (pow_ne_zero _ hp.ne_zero)
  have hcoeff := congrArg (PowerSeries.coeff (expDP d p i₀ * p ^ k₀.1)) hsum
  rw [PowerSeries.coeff_C, ite_eq_right hne0, map_sum] at hcoeff
  simp_rw [map_sum, gammaDP_pow_eq, PowerSeries.coeff_C_mul_X_pow] at hcoeff
  have hlhs :
      ∑ i : Fin d, ∑ k : Fin K,
        (if expDP d p i₀ * p ^ k₀.1 = expDP d p i * p ^ k.1 then c i k else 0) =
        c i₀ k₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        refine ite_eq_right ?_
        intro heq
        exact hk (Fin.ext ((expDP_mul_pow_eq_iff hp hdp i₀ i₀ k₀.1 k.1).mp heq).2.symm)
      · intro hk₀
        exact absurd (Finset.mem_univ k₀) hk₀
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
      intro heq
      exact hi ((expDP_mul_pow_eq_iff hp hdp i₀ i k₀.1 k.1).mp heq).1.symm
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  rw [hlhs] at hcoeff
  exact hcoeff

end NonAdditiveCollapseFamily

end CharpPontryaginDecoupling
