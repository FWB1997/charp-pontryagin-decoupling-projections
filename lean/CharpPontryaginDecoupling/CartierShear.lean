module

public import CharpSumProduct.FiniteRingHarmonic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Trace

/-!
# Cartier Dual Frobenius Shear and Triangular Bijections on `TruncPoly F m`

This module formalizes the finite-field inverse Frobenius `frobInv`, exact Frobenius
power coefficients in `TruncPoly F m`, the Pontryagin--Cartier dual Frobenius shear
`dualCartierShear` (Theorem 1.1(i)-(ii)), and triangular shear / finite-quotient
nilpotent bijections (Theorem 1.1(iii)-(iv)).
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct CharpSumProduct.FiniteRingHarmonic

namespace CharpPontryaginDecoupling

section FiniteFieldFrobenius

/-- The `k`-th iterated Frobenius ring endomorphism `x ↦ x ^ (p ^ k)` on a field `F` of
prime characteristic `p`. -/
def frobPowHom (F : Type*) (p : ℕ) [Field F] [CharP F p] [Fact p.Prime] (k : ℕ) : F →+* F where
  toFun x := x ^ (p ^ k)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y (p ^ k)
  map_zero' := zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  map_add' x y := add_pow_char_pow x y p k

@[simp] lemma frobPowHom_apply (F : Type*) (p : ℕ) [Field F] [CharP F p] [Fact p.Prime]
    (k : ℕ) (x : F) :
    frobPowHom F p k x = x ^ (p ^ k) := rfl

lemma frobPowHom_bijective (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (k : ℕ) :
    Function.Bijective (frobPowHom F p k) :=
  (Fintype.bijective_iff_injective_and_card (frobPowHom F p k)).2
    ⟨(frobPowHom F p k).injective, rfl⟩

/-- The `k`-th inverse Frobenius ring automorphism `c ↦ c ^ (p ^ (-k))` on a finite field `F`
of prime characteristic `p`. -/
noncomputable def frobInv (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (k : ℕ) : F ≃+* F :=
  (RingEquiv.ofBijective (frobPowHom F p k) (frobPowHom_bijective F p k)).symm

@[simp] theorem frobInv_pow_eq (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p]
    [Fact p.Prime] (k : ℕ) (c : F) :
    (frobInv F p k c) ^ (p ^ k) = c := by
  change frobPowHom F p k (frobInv F p k c) = c
  exact (RingEquiv.ofBijective (frobPowHom F p k) (frobPowHom_bijective F p k)).apply_symm_apply c

@[simp] theorem pow_frobInv_eq (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p]
    [Fact p.Prime] (k : ℕ) (c : F) :
    frobInv F p k (c ^ (p ^ k)) = c := by
  change frobInv F p k (frobPowHom F p k c) = c
  exact (RingEquiv.ofBijective (frobPowHom F p k) (frobPowHom_bijective F p k)).symm_apply_apply c

private lemma zmod_pow_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ZMod p) :
    a ^ (p ^ k) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- The `k`-th iterated Frobenius as a `ZMod p`-algebra automorphism of a finite field `F`. -/
noncomputable def frobPowAlgEquiv (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p]
    [Fact p.Prime] [Algebra (ZMod p) F] (k : ℕ) : F ≃ₐ[ZMod p] F :=
  AlgEquiv.ofBijective
    { toRingHom := frobPowHom F p k
      commutes' := fun a => by
        change (algebraMap (ZMod p) F a) ^ (p ^ k) = algebraMap (ZMod p) F a
        rw [← map_pow, zmod_pow_prime_pow] }
    (frobPowHom_bijective F p k)

/-- Trace invariance under iterated Frobenius `x ↦ x ^ (p ^ k)` on a finite field `F` of
characteristic `p`. -/
theorem trace_pow_prime_pow (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p]
    [Fact p.Prime] [Algebra (ZMod p) F] (k : ℕ) (x : F) :
    Algebra.trace (ZMod p) F (x ^ (p ^ k)) = Algebra.trace (ZMod p) F x := by
  let σ : F ≃ₐ[ZMod p] F := frobPowAlgEquiv F p k
  change Algebra.trace (ZMod p) F (σ x) = Algebra.trace (ZMod p) F x
  rw [Algebra.trace_apply, Algebra.trace_apply]
  have hconj :
      Algebra.lmul (ZMod p) F (σ x) =
        σ.toLinearEquiv.conj (Algebra.lmul (ZMod p) F x) := by
    ext y
    simp [LinearEquiv.conj_apply]
  rw [hconj, LinearMap.trace_conj']

/-- Adjointness of `frobInv` and `s ↦ s ^ (p ^ k)` under the trace pairing on a finite field `F`. -/
theorem trace_frobInv_mul (F : Type*) (p : ℕ) [Field F] [Fintype F] [CharP F p]
    [Fact p.Prime] [Algebra (ZMod p) F] (k : ℕ) (c s : F) :
    Algebra.trace (ZMod p) F (frobInv F p k c * s) =
      Algebra.trace (ZMod p) F (c * s ^ (p ^ k)) := by
  calc
    Algebra.trace (ZMod p) F (frobInv F p k c * s)
        = Algebra.trace (ZMod p) F ((frobInv F p k c * s) ^ (p ^ k)) :=
          (trace_pow_prime_pow F p k (frobInv F p k c * s)).symm
    _ = Algebra.trace (ZMod p) F ((frobInv F p k c) ^ (p ^ k) * s ^ (p ^ k)) := by
          rw [mul_pow]
    _ = Algebra.trace (ZMod p) F (c * s ^ (p ^ k)) := by
          rw [frobInv_pow_eq]

end FiniteFieldFrobenius

section TruncPolyFrobeniusPowers

/-- Additive homomorphism extracting the `r`-th coefficient of a `TruncPoly F m`. -/
private def coeffAddHom {F : Type*} [CommRing F] {m : ℕ} (r : Fin m) : TruncPoly F m →+ F where
  toFun a := a.coeff r
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma truncPoly_sum_coeff {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → TruncPoly F m) (r : Fin m) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum (coeffAddHom r) f s

/-- Single-term truncated polynomial `c · t^i`. -/
private def truncMonomial {F : Type*} [Zero F] {m : ℕ} (i : Fin m) (c : F) : TruncPoly F m :=
  ⟨fun j => if j = i then c else 0⟩

private lemma truncPoly_eq_sum_monomial {F : Type*} [CommRing F] {m : ℕ} (s : TruncPoly F m) :
    s = ∑ i : Fin m, truncMonomial i (s.coeff i) := by
  ext j
  rw [truncPoly_sum_coeff]
  rw [Finset.sum_eq_single j]
  · simp [truncMonomial]
  · intro i _ hij
    simp [truncMonomial, hij.symm]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma truncMonomial_pow_coeff {F : Type*} [CommRing F] {m : ℕ}
    (i : Fin m) (c : F) (n : ℕ) (j : Fin m) :
    ((truncMonomial i c) ^ n).coeff j = if j.1 = n * i.1 then c ^ n else 0 := by
  induction n generalizing j with
  | zero =>
    simp [TruncPoly.one_coeff]
  | succ n ih =>
    rw [pow_succ, TruncPoly.mul_coeff]
    have hmul :
        (∑ u : Fin m, ∑ v : Fin m,
            if u.1 + v.1 = j.1 then ((truncMonomial i c) ^ n).coeff u * (truncMonomial i c).coeff v
            else 0) =
          ∑ u : Fin m,
            if u.1 + i.1 = j.1 then (if u.1 = n * i.1 then c ^ n else 0) * c else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [ih u]
        simp [truncMonomial]
      · intro v _ hvi
        split_ifs
        · simp [truncMonomial, hvi]
        · rfl
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [hmul]
    by_cases hji : j.1 = (n + 1) * i.1
    · have hu_lt : n * i.1 < m := by
        have hj : j.1 < m := j.2
        have : (n + 1) * i.1 = n * i.1 + i.1 := by ring
        omega
      let u₀ : Fin m := ⟨n * i.1, hu_lt⟩
      rw [Finset.sum_eq_single u₀]
      · have hsum : u₀.1 + i.1 = j.1 := by
          dsimp [u₀]
          have : (n + 1) * i.1 = n * i.1 + i.1 := by ring
          omega
        simp [u₀, hji, hsum, pow_succ]
      · intro u _ hu_ne
        have hu_val : u.1 ≠ n * i.1 := fun h => hu_ne (Fin.ext h)
        by_cases h1 : u.1 + i.1 = j.1
        · simp [h1, hu_val]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ u₀) h
    · simp only [hji, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with h1 h2
      · exfalso
        apply hji
        have : (n + 1) * i.1 = n * i.1 + i.1 := by ring
        omega
      · simp
      · rfl

/-- `TruncPoly F m` inherits characteristic `p` from `F` whenever `0 < m`. -/
lemma truncPoly_charP {F : Type*} {p m : ℕ} [CommRing F] [CharP F p] (hm : 0 < m) :
    CharP (TruncPoly F m) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have h0 : (n : TruncPoly F m).coeff ⟨0, hm⟩ = 0 := by rw [h]; rfl
      change (if (0 : ℕ) = 0 then (n : F) else 0) = 0 at h0
      simp only [↓reduceIte] at h0
      exact (CharP.cast_eq_zero_iff F p n).mp h0
    · intro h
      ext k
      change (if k.1 = 0 then (n : F) else 0) = 0
      split_ifs
      · exact (CharP.cast_eq_zero_iff F p n).mpr h
      · rfl

private lemma finset_sum_pow_char_pow {R ι : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] (k : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

/-- **Exact Frobenius Power Coefficients in `TruncPoly F m`**:
In characteristic `p`, raising `s : TruncPoly F m` to the `p^k`-th power dilates indices
by `p^k` and raises surviving coefficients to the `p^k`-th power. -/
theorem truncPoly_pow_prime_pow_coeff {F : Type*} {p k m : ℕ}
    [CommRing F] [CharP F p] [Fact p.Prime] (s : TruncPoly F m) (r : Fin m) :
    (s ^ (p ^ k)).coeff r =
      if p ^ k ∣ r.1 then
        (s.coeff ⟨r.1 / p ^ k, Nat.lt_of_le_of_lt (Nat.div_le_self r.1 (p ^ k)) r.2⟩) ^ (p ^ k)
      else 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt r.2
  have : CharP (TruncPoly F m) p := truncPoly_charP hm
  have hp_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  conv_lhs => rw [truncPoly_eq_sum_monomial s]
  rw [finset_sum_pow_char_pow k, truncPoly_sum_coeff]
  simp_rw [truncMonomial_pow_coeff]
  by_cases hdiv : p ^ k ∣ r.1
  · simp only [hdiv, ↓reduceIte]
    let i₀ : Fin m := ⟨r.1 / p ^ k, Nat.lt_of_le_of_lt (Nat.div_le_self r.1 (p ^ k)) r.2⟩
    rw [Finset.sum_eq_single i₀]
    · have hmul : r.1 = p ^ k * i₀.1 := (Nat.mul_div_cancel' hdiv).symm
      rw [ite_eq_left_iff]
      intro hne
      exact absurd hmul hne
    · intro i _ hi
      have hne : r.1 ≠ p ^ k * i.1 := by
        intro heq
        apply hi
        apply Fin.ext
        dsimp [i₀]
        rw [heq, Nat.mul_div_cancel_left _ hp_pos]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  · simp only [hdiv, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : r.1 ≠ p ^ k * i.1 := fun heq => hdiv ⟨i.1, heq⟩
    simp [hne]

end TruncPolyFrobeniusPowers

section DualCartierShear

/-- The Pontryagin--Cartier dual Frobenius shear `C_k : TruncPoly F m →+ TruncPoly F m`
adjoint to `s ↦ s ^ (p ^ k)` under the canonical residue character `truncPolyResidueChar`. -/
noncomputable def dualCartierShear (F : Type*) (p k m : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime] : TruncPoly F m →+ TruncPoly F m where
  toFun w :=
    ⟨fun j =>
      if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
      else 0⟩
  map_zero' := by
    ext j
    change (if h : p ^ k * (m - 1 - j.1) < m then
      frobInv F p k ((0 : TruncPoly F m).coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
      else 0) = 0
    split_ifs <;> simp
  map_add' w₁ w₂ := by
    ext j
    change (if h : p ^ k * (m - 1 - j.1) < m then
      frobInv F p k ((w₁ + w₂).coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
      else 0) =
      (if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w₁.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
        else 0) +
      (if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w₂.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
        else 0)
    split_ifs <;> simp [TruncPoly.add_coeff]

@[simp] lemma dualCartierShear_coeff (F : Type*) (p k m : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime] (w : TruncPoly F m) (j : Fin m) :
    (dualCartierShear F p k m w).coeff j =
      if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩)
      else 0 := rfl

/-- Helper: top coefficient `(a * b)_{m-1}` as a single sum over the right index. -/
private lemma topCoeff_mul_eq_sum {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a b : TruncPoly F m) :
    (a * b).coeff ⟨m - 1, by omega⟩ =
      ∑ t : Fin m, a.coeff ⟨m - 1 - t.1, by omega⟩ * b.coeff t := by
  rw [TruncPoly.mul_coeff, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  let i₀ : Fin m := ⟨m - 1 - t.1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · have hsum : i₀.1 + t.1 = m - 1 := by
      have ht := t.2
      dsimp [i₀]
      omega
    simp [i₀, hsum]
  · intro i _ hi
    have hne : i.1 + t.1 ≠ m - 1 := by
      intro hsum
      apply hi
      apply Fin.ext
      dsimp [i₀]
      have ht := t.2
      omega
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- **Theorem 1.1(i) (Pontryagin--Cartier Frobenius Adjointness)**:
Under the canonical residue character on `TruncPoly F m`, raising `s` to the `p^k`-th power
adjoints to applying `dualCartierShear` to the frequency `w`. -/
theorem truncPolyResidueChar_mul_pow_eq_cartierShear
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (k m : ℕ) (hm : 0 < m) (w s : TruncPoly F m) :
    truncPolyResidueChar F m hm (w * s ^ (p ^ k)) =
      truncPolyResidueChar F m hm (dualCartierShear F p k m w * s) := by
  simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1
  have hp_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  rw [topCoeff_mul_eq_sum hm w (s ^ (p ^ k)), topCoeff_mul_eq_sum hm (dualCartierShear F p k m w) s]
  rw [map_sum, map_sum]
  have hlhs :
      (∑ r : Fin m, Algebra.trace (ZMod p) F (w.coeff ⟨m - 1 - r.1, by omega⟩ * (s ^ (p ^ k)).coeff r)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => p ^ k ∣ r.1),
          Algebra.trace (ZMod p) F
            (w.coeff ⟨m - 1 - r.1, by omega⟩ *
              (s.coeff ⟨r.1 / p ^ k, Nat.lt_of_le_of_lt (Nat.div_le_self r.1 (p ^ k)) r.2⟩) ^ (p ^ k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [truncPoly_pow_prime_pow_coeff]
    split_ifs <;> simp
  have hrhs :
      (∑ t : Fin m, Algebra.trace (ZMod p) F
          ((dualCartierShear F p k m w).coeff ⟨m - 1 - t.1, by omega⟩ * s.coeff t)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin m => p ^ k * t.1 < m),
          Algebra.trace (ZMod p) F
            (w.coeff ⟨m - 1 - p ^ k * t.1, by omega⟩ * (s.coeff t) ^ (p ^ k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dualCartierShear_coeff]
    have ht_eq : m - 1 - (m - 1 - t.1) = t.1 := by
      have ht := t.2
      omega
    simp only [ht_eq]
    split_ifs with h
    · exact trace_frobInv_mul F p k (w.coeff ⟨m - 1 - p ^ k * t.1, by omega⟩) (s.coeff t)
    · simp
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_nbij
    (fun t : Fin m => if h : p ^ k * t.1 < m then ⟨p ^ k * t.1, h⟩ else t)
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    simp only [ht, ↓reduceDIte]
    exact dvd_mul_right (p ^ k) t.1
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    simp only [ht₁, ht₂, ↓reduceDIte] at heq
    have hval : p ^ k * t₁.1 = p ^ k * t₂.1 := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp_pos hval)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    let t₀ : Fin m := ⟨r.1 / p ^ k, Nat.lt_of_le_of_lt (Nat.div_le_self r.1 (p ^ k)) r.2⟩
    have ht₀ : p ^ k * t₀.1 < m := by
      dsimp [t₀]
      rw [Nat.mul_div_cancel' hr]
      exact r.2
    refine ⟨t₀, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht₀
    · simp only [ht₀, ↓reduceDIte]
      apply Fin.ext
      dsimp [t₀]
      exact Nat.mul_div_cancel' hr
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [ht, ↓reduceDIte]
    have hdiv : p ^ k * t.1 / p ^ k = t.1 := Nat.mul_div_cancel_left t.1 hp_pos
    congr 2
    congr 2
    exact Fin.ext hdiv.symm

/-- **Theorem 1.1(ii) (Exact Ideal Valuation Contraction)**:
`dualCartierShear` maps the `r`-th truncation ideal `t^r R_m` into
`t^{m - ⌈(m - r) / p^k⌉} R_m`. -/
theorem dualCartierShear_mem_truncPolyIdeal
    (F : Type*) (p k m r : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (hr : r ≤ m) {w : TruncPoly F m} (hw : w ∈ truncPolyIdeal F m r) :
    dualCartierShear F p k m w ∈ truncPolyIdeal F m (m - (m - r + p ^ k - 1) / p ^ k) := by
  intro j hj
  rw [dualCartierShear_coeff]
  split_ifs with h
  · have hp_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    have hmod : (m - r + p ^ k - 1) % p ^ k < p ^ k := Nat.mod_lt _ hp_pos
    have hdiv_add := Nat.div_add_mod (m - r + p ^ k - 1) (p ^ k)
    have hceil : m - r ≤ p ^ k * ((m - r + p ^ k - 1) / p ^ k) := by omega
    have hd_ge : (m - r + p ^ k - 1) / p ^ k ≤ m - 1 - j.1 := by
      have hj_lt := j.2
      omega
    have hprod_ge : m - r ≤ p ^ k * (m - 1 - j.1) :=
      le_trans hceil (Nat.mul_le_mul_left (p ^ k) hd_ge)
    have hidx_lt : m - 1 - p ^ k * (m - 1 - j.1) < r := by omega
    have hw0 : w.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩ = 0 :=
      hw ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩ hidx_lt
    rw [hw0, map_zero]
  · rfl

/-- **Exact Integer Floor Valuation Bound for `dualCartierShear`**:
For `r ≤ m` and `w ∈ truncPolyIdeal F m r`, every nonzero coordinate `j` of
`dualCartierShear F p k m w` satisfies `(j : ℤ) - m ≥ ((r : ℤ) - m) / (p ^ k : ℤ)`
(using Euclidean/floor division on `ℤ`). -/
theorem dualCartierShear_valuation_bound
    (F : Type*) (p k m r : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (hr : r ≤ m) {w : TruncPoly F m} (hw : w ∈ truncPolyIdeal F m r)
    (j : Fin m) (hj : (dualCartierShear F p k m w).coeff j ≠ 0) :
    ((r : ℤ) - (m : ℤ)) / ((p : ℤ) ^ k) ≤ (j.1 : ℤ) - (m : ℤ) := by
  rw [dualCartierShear_coeff] at hj
  by_cases h : p ^ k * (m - 1 - j.1) < m
  · simp only [h, ↓reduceDIte] at hj
    have hge : r ≤ m - 1 - p ^ k * (m - 1 - j.1) := by
      by_contra hlt
      push Not at hlt
      have hw0 := hw ⟨m - 1 - p ^ k * (m - 1 - j.1), by omega⟩ hlt
      exact hj (by rw [hw0, map_zero])
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ k := by
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
    have hnat : r + p ^ k * (m - 1 - j.1) ≤ m - 1 := by omega
    have hj_lt : j.1 < m := j.2
    have hsub_cast : ((m - 1 - j.1 : ℕ) : ℤ) = (m : ℤ) - 1 - (j.1 : ℤ) := by omega
    have hint : (r : ℤ) + (p : ℤ) ^ k * ((m : ℤ) - 1 - (j.1 : ℤ)) ≤ (m : ℤ) - 1 := by
      have hcast : ((r + p ^ k * (m - 1 - j.1) : ℕ) : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [hsub_cast] at hcast
      omega
    have hstrict :
        (r : ℤ) - (m : ℤ) < (p : ℤ) ^ k * (((j.1 : ℤ) - (m : ℤ)) + 1) := by
      nlinarith
    have hmod_nn : 0 ≤ ((r : ℤ) - (m : ℤ)) % ((p : ℤ) ^ k) :=
      Int.emod_nonneg _ hp_pos.ne'
    have hdiv_add :
        (p : ℤ) ^ k * (((r : ℤ) - (m : ℤ)) / ((p : ℤ) ^ k)) +
          ((r : ℤ) - (m : ℤ)) % ((p : ℤ) ^ k) = (r : ℤ) - (m : ℤ) :=
      Int.mul_ediv_add_emod _ _
    have hmul_lt :
        (p : ℤ) ^ k * (((r : ℤ) - (m : ℤ)) / ((p : ℤ) ^ k)) <
          (p : ℤ) ^ k * (((j.1 : ℤ) - (m : ℤ)) + 1) := by
      linarith
    have hdiv_lt :
        ((r : ℤ) - (m : ℤ)) / ((p : ℤ) ^ k) < ((j.1 : ℤ) - (m : ℤ)) + 1 :=
      lt_of_mul_lt_mul_left hmul_lt hp_pos.le
    omega
  · simp only [h, ↓reduceDIte] at hj
    exact absurd rfl hj

end DualCartierShear

section TriangularShearAndNilpotency

/-- Two-block triangular shear bijection `(a, b) ↦ (a + f b, b)` on any additive group `α`
and arbitrary base type `β`. -/
def blockShearEquiv {α β : Type*} [AddCommGroup α] (f : β → α) : (α × β) ≃ (α × β) where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp] lemma blockShearEquiv_apply {α β : Type*} [AddCommGroup α] (f : β → α) (p : α × β) :
    blockShearEquiv f p = (p.1 + f p.2, p.2) := rfl

@[simp] lemma blockShearEquiv_symm_apply {α β : Type*} [AddCommGroup α] (f : β → α) (p : α × β) :
    (blockShearEquiv f).symm p = (p.1 - f p.2, p.2) := rfl

/-- Backward recursive inverse builder for strictly upper-triangular coordinate shears. -/
def triangularShiftInvAux {d : ℕ} {α : Type*} [AddCommGroup α]
    (H : Fin d → (Fin d → α) → α) (y : Fin d → α) : ℕ → (Fin d → α)
  | 0 => fun _ => 0
  | k + 1 => fun i =>
      if d - 1 - i.1 ≤ k then
        y i - H i (triangularShiftInvAux H y k)
      else 0

private lemma triangularShiftInvAux_stable {d : ℕ} {α : Type*} [AddCommGroup α]
    (H : Fin d → (Fin d → α) → α)
    (h_strict : ∀ i x y, (∀ j : Fin d, i < j → x j = y j) → H i x = H i y)
    (y : Fin d → α) :
    ∀ k₁ k₂, k₁ ≤ k₂ → ∀ i : Fin d, d - 1 - i.1 < k₁ →
      triangularShiftInvAux H y k₁ i = triangularShiftInvAux H y k₂ i := by
  intro k₁
  induction k₁ with
  | zero =>
    intro _ _ _ hi
    omega
  | succ k₁ ih =>
    intro k₂ hk i hi
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      have hk' : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hk
      have hi1 : d - 1 - i.1 ≤ k₁ := Nat.lt_succ_iff.mp hi
      have hi2 : d - 1 - i.1 ≤ k₂ := le_trans hi1 hk'
      simp only [triangularShiftInvAux, hi1, hi2, ↓reduceIte]
      congr 1
      apply h_strict
      intro j hj
      have hj_lt : d - 1 - j.1 < k₁ := by
        have hij : i.1 < j.1 := hj
        have hj_bound : j.1 < d := j.2
        omega
      exact ih k₂ hk' j hj_lt

private lemma triangularShiftInvAux_left_inv {d : ℕ} {α : Type*} [AddCommGroup α]
    (H : Fin d → (Fin d → α) → α)
    (h_strict : ∀ i x y, (∀ j : Fin d, i < j → x j = y j) → H i x = H i y)
    (x : Fin d → α) :
    ∀ k, ∀ i : Fin d, d - 1 - i.1 < k →
      triangularShiftInvAux H (fun t => x t + H t x) k i = x i := by
  intro k
  induction k with
  | zero =>
    intro _ hi
    omega
  | succ k ih =>
    intro i hi
    have hi' : d - 1 - i.1 ≤ k := Nat.lt_succ_iff.mp hi
    simp only [triangularShiftInvAux, hi', ↓reduceIte]
    have hH : H i (triangularShiftInvAux H (fun t => x t + H t x) k) = H i x := by
      apply h_strict
      intro j hj
      have hj_lt : d - 1 - j.1 < k := by
        have hij : i.1 < j.1 := hj
        have hj_bound : j.1 < d := j.2
        omega
      exact ih j hj_lt
    rw [hH, add_sub_cancel_right]

/-- **Theorem 1.1(iii) (Triangular Shear Bijection)**:
Any strictly upper-triangular additive coordinate shift `x ↦ (i ↦ x i + H i x)` on
`Fin d → α` is an explicit bijection with computable backward-recursive inverse. -/
def triangularShiftEquiv {d : ℕ} {α : Type*} [AddCommGroup α]
    (H : Fin d → (Fin d → α) → α)
    (h_strict : ∀ i x y, (∀ j : Fin d, i < j → x j = y j) → H i x = H i y) :
    (Fin d → α) ≃ (Fin d → α) where
  toFun x i := x i + H i x
  invFun y := triangularShiftInvAux H y d
  left_inv x := by
    funext i
    have hi : d - 1 - i.1 < d := by
      have hi_lt : i.1 < d := i.2
      omega
    exact triangularShiftInvAux_left_inv H h_strict x d i hi
  right_inv y := by
    funext i
    set k : ℕ := d - 1 - i.1
    have hk_le : k + 1 ≤ d := by
      have hi_lt : i.1 < d := i.2
      omega
    have hval : triangularShiftInvAux H y d i =
        triangularShiftInvAux H y (k + 1) i :=
      (triangularShiftInvAux_stable H h_strict y (k + 1) d hk_le i (Nat.lt_succ_self k)).symm
    have hstep : triangularShiftInvAux H y (k + 1) i =
        y i - H i (triangularShiftInvAux H y k) := by
      simp only [triangularShiftInvAux, k, le_rfl, ↓reduceIte]
    have hH : H i (triangularShiftInvAux H y k) = H i (triangularShiftInvAux H y d) := by
      apply h_strict
      intro j hj
      have hj_lt : d - 1 - j.1 < k := by
        have hij : i.1 < j.1 := hj
        have hj_bound : j.1 < d := j.2
        omega
      exact triangularShiftInvAux_stable H h_strict y k d (Nat.le_of_succ_le hk_le) j hj_lt
    dsimp only
    rw [hval, hstep, hH, sub_add_cancel]

@[simp] lemma triangularShiftEquiv_apply {d : ℕ} {α : Type*} [AddCommGroup α]
    (H : Fin d → (Fin d → α) → α)
    (h_strict : ∀ i x y, (∀ j : Fin d, i < j → x j = y j) → H i x = H i y)
    (x : Fin d → α) (i : Fin d) :
    triangularShiftEquiv H h_strict x i = x i + H i x := rfl

/-- **Theorem 1.1(iv) (Abstract Finite-Quotient Nilpotent Perturbation Bijection)**:
If `T : V →+ V` strictly lowers a non-archimedean level function `lvl : V → ℕ` on all
nonzero elements of a finite additive group `V`, then `x ↦ x + T x` is bijective and
preserves `lvl` pointwise. -/
theorem finiteQuotient_nilpotent_add_bijective
    {V : Type*} [AddCommGroup V] [Fintype V]
    (lvl : V → ℕ)
    (hlvl_zero : lvl 0 = 0)
    (hlvl_add : ∀ x y : V, lvl (x + y) ≤ max (lvl x) (lvl y))
    (hlvl_neg : ∀ x : V, lvl (-x) = lvl x)
    (T : V →+ V)
    (hdrop : ∀ x : V, x ≠ 0 → lvl (T x) < lvl x) :
    Function.Bijective (fun x : V => x + T x) ∧ ∀ x : V, lvl (x + T x) = lvl x := by
  have hlvl_pres : ∀ x : V, lvl (x + T x) = lvl x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hlt : lvl (T x) < lvl x := hdrop x hx
      have hle : lvl (x + T x) ≤ lvl x :=
        (hlvl_add x (T x)).trans (max_le le_rfl hlt.le)
      have hge : lvl x ≤ lvl (x + T x) := by
        have hdecomp : x = (x + T x) + (-T x) := by abel
        have hbound : lvl x ≤ max (lvl (x + T x)) (lvl (T x)) := by
          conv_lhs => rw [hdecomp]
          simpa [hlvl_neg] using hlvl_add (x + T x) (-T x)
        omega
      exact le_antisymm hle hge
  refine ⟨?_, hlvl_pres⟩
  refine (Fintype.bijective_iff_injective_and_card (fun x : V => x + T x)).2 ⟨?_, rfl⟩
  intro x y hxy
  by_contra hne
  have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_zero : (x - y) + T (x - y) = 0 := by
    rw [map_sub]
    have h1 : x + T x - (y + T y) = 0 := sub_eq_zero.mpr hxy
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
  have h0 : lvl (x - y) = 0 := by
    rw [← hlvl_pres (x - y), hdiff_zero, hlvl_zero]
  have hlt := hdrop (x - y) hdiff_ne
  omega

/-- Non-archimedean frequency level on `TruncPoly F r`:
`truncPolyLevel w = max { r - i | w_i ≠ 0 }`, or `0` if `w = 0`. -/
def truncPolyLevel {F : Type*} [Zero F] [DecidableEq F] {r : ℕ} (w : TruncPoly F r) : ℕ :=
  Finset.univ.sup fun i : Fin r => if w.coeff i = 0 then 0 else r - i.1

lemma truncPolyLevel_zero {F : Type*} [Zero F] [DecidableEq F] {r : ℕ} :
    truncPolyLevel (0 : TruncPoly F r) = 0 := by
  simp [truncPolyLevel]

lemma truncPolyLevel_neg {F : Type*} [AddCommGroup F] [DecidableEq F] {r : ℕ}
    (w : TruncPoly F r) :
    truncPolyLevel (-w) = truncPolyLevel w := by
  simp [truncPolyLevel, TruncPoly.neg_coeff]

lemma truncPolyLevel_add_le {F : Type*} [AddCommGroup F] [DecidableEq F] {r : ℕ}
    (w₁ w₂ : TruncPoly F r) :
    truncPolyLevel (w₁ + w₂) ≤ max (truncPolyLevel w₁) (truncPolyLevel w₂) := by
  refine Finset.sup_le fun i _ => ?_
  by_cases h : (w₁ + w₂).coeff i = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have h12 : w₁.coeff i ≠ 0 ∨ w₂.coeff i ≠ 0 := by
      by_contra h0
      push Not at h0
      apply h
      simp [TruncPoly.add_coeff, h0.1, h0.2]
    rcases h12 with h1 | h2
    · have hle : (if w₁.coeff i = 0 then 0 else r - i.1) ≤ truncPolyLevel w₁ :=
        Finset.le_sup (f := fun t : Fin r => if w₁.coeff t = 0 then 0 else r - t.1)
          (Finset.mem_univ i)
      simp only [h1, ↓reduceIte] at hle
      exact le_trans hle (le_max_left _ _)
    · have hle : (if w₂.coeff i = 0 then 0 else r - i.1) ≤ truncPolyLevel w₂ :=
        Finset.le_sup (f := fun t : Fin r => if w₂.coeff t = 0 then 0 else r - t.1)
          (Finset.mem_univ i)
      simp only [h2, ↓reduceIte] at hle
      exact le_trans hle (le_max_right _ _)

lemma truncPolyLevel_pos_of_ne_zero {F : Type*} [Zero F] [DecidableEq F] {r : ℕ}
    {w : TruncPoly F r} (hw : w ≠ 0) :
    0 < truncPolyLevel w := by
  have hex : ∃ i : Fin r, w.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (TruncPoly.ext (funext h))
  rcases hex with ⟨i, hi⟩
  have hle : (if w.coeff i = 0 then 0 else r - i.1) ≤ truncPolyLevel w :=
    Finset.le_sup (f := fun t : Fin r => if w.coeff t = 0 then 0 else r - t.1)
      (Finset.mem_univ i)
  simp only [hi, ↓reduceIte] at hle
  have hi_lt : i.1 < r := i.2
  omega

lemma truncPolyLevel_mul_le {F : Type*} [CommRing F] [DecidableEq F] {r : ℕ}
    (a w : TruncPoly F r) :
    truncPolyLevel (a * w) ≤ truncPolyLevel w := by
  refine Finset.sup_le fun k _ => ?_
  by_cases hk : (a * w).coeff k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    rw [TruncPoly.mul_coeff] at hk
    have hex : ∃ i : Fin r, ∃ j : Fin r, i.1 + j.1 = k.1 ∧ w.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      apply hk
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rw [h i j hij, mul_zero]
      · rfl
    rcases hex with ⟨i, j, hij, hwj⟩
    have hle : r - k.1 ≤ r - j.1 := by omega
    have hsup : (if w.coeff j = 0 then 0 else r - j.1) ≤ truncPolyLevel w :=
      Finset.le_sup (f := fun t : Fin r => if w.coeff t = 0 then 0 else r - t.1)
        (Finset.mem_univ j)
    simp only [hwj, ↓reduceIte] at hsup
    exact hle.trans hsup

lemma cartier_quot_idx_lt {p k m e : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k)
    (j : Fin (m - e)) (h : p ^ k * (m - 1 - j.1) < m) :
    m - 1 - p ^ k * (m - 1 - j.1) < j.1 := by
  have hpk_ge_two : 2 ≤ p ^ k := by
    calc
      2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
  have h2 : 2 * (m - 1 - j.1) ≤ p ^ k * (m - 1 - j.1) :=
    Nat.mul_le_mul_right (m - 1 - j.1) hpk_ge_two
  have hj : j.1 < m - e := j.2
  omega

/-- Induced Cartier dual Frobenius shear on the finite quotient
`B_{q^m} / B_{q^e} ≅ TruncPoly F (m - e)` for `1 ≤ e ≤ m` and `k ≥ 1`. -/
noncomputable def dualCartierShearQuot (F : Type*) (p k m e : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k) :
    TruncPoly F (m - e) →+ TruncPoly F (m - e) where
  toFun w :=
    ⟨fun j =>
      if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k
          (w.coeff ⟨m - 1 - p ^ k * (m - 1 - j.1),
            lt_trans (cartier_quot_idx_lt he hem hk j h) j.2⟩)
      else 0⟩
  map_zero' := by
    ext j
    change (if h : p ^ k * (m - 1 - j.1) < m then
      frobInv F p k ((0 : TruncPoly F (m - e)).coeff _) else 0) = 0
    split_ifs <;> simp
  map_add' w₁ w₂ := by
    ext j
    change (if h : p ^ k * (m - 1 - j.1) < m then
      frobInv F p k ((w₁ + w₂).coeff _) else 0) =
      (if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w₁.coeff _) else 0) +
      (if h : p ^ k * (m - 1 - j.1) < m then
        frobInv F p k (w₂.coeff _) else 0)
    split_ifs <;> simp [TruncPoly.add_coeff]

lemma dualCartierShearQuot_truncMap (F : Type*) (p k m e : ℕ)
    [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k) (w : TruncPoly F m) :
    truncMap (Nat.sub_le m e) (dualCartierShear F p k m w) =
      dualCartierShearQuot F p k m e he hem hk (truncMap (Nat.sub_le m e) w) := by
  ext j
  change (dualCartierShear F p k m w).coeff ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le m e)⟩ = _
  rw [dualCartierShear_coeff]
  rfl

lemma dualCartierShearQuot_level_lt (F : Type*) (p k m e : ℕ)
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k)
    {w : TruncPoly F (m - e)} (hw : w ≠ 0) :
    truncPolyLevel (dualCartierShearQuot F p k m e he hem hk w) < truncPolyLevel w := by
  have hpos : 0 < truncPolyLevel w := truncPolyLevel_pos_of_ne_zero hw
  rw [truncPolyLevel, Finset.sup_lt_iff hpos]
  intro j _
  by_cases hj0 : (dualCartierShearQuot F p k m e he hem hk w).coeff j = 0
  · simp [hj0, hpos]
  · simp only [hj0, ↓reduceIte]
    change (if h : p ^ k * (m - 1 - j.1) < m then _ else 0) ≠ 0 at hj0
    by_cases h : p ^ k * (m - 1 - j.1) < m
    · simp only [h, ↓reduceDIte] at hj0
      let i : Fin (m - e) :=
        ⟨m - 1 - p ^ k * (m - 1 - j.1), lt_trans (cartier_quot_idx_lt he hem hk j h) j.2⟩
      have hwi : w.coeff i ≠ 0 := fun h0 => hj0 (by simp [i, h0])
      have hij : i.1 < j.1 := cartier_quot_idx_lt he hem hk j h
      have hlt : m - e - j.1 < m - e - i.1 := by
        have hj_lt : j.1 < m - e := j.2
        omega
      have hsup : (if w.coeff i = 0 then 0 else m - e - i.1) ≤ truncPolyLevel w :=
        Finset.le_sup (f := fun t : Fin (m - e) => if w.coeff t = 0 then 0 else m - e - t.1)
          (Finset.mem_univ i)
      simp only [hwi, ↓reduceIte] at hsup
      exact lt_of_lt_of_le hlt hsup
    · simp only [h, ↓reduceDIte] at hj0
      exact absurd rfl hj0

/-- **Concrete Cartier Nilpotent Quotient Bijection on `B_{q^m} / B_{q^e} ≅ TruncPoly F (m - e)`**:
For `1 ≤ e ≤ m` and `k ≥ 1`, `w ↦ w + dualCartierShearQuot F p k m e w` is a bijection on
`TruncPoly F (m - e)` that preserves the non-archimedean frequency level `truncPolyLevel`. -/
theorem truncPoly_cartier_nilpotent_quotient_bijective
    (F : Type*) (p k m e : ℕ)
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k) :
    Function.Bijective (fun w : TruncPoly F (m - e) =>
        w + dualCartierShearQuot F p k m e he hem hk w) ∧
      ∀ w : TruncPoly F (m - e),
        truncPolyLevel (w + dualCartierShearQuot F p k m e he hem hk w) = truncPolyLevel w := by
  exact finiteQuotient_nilpotent_add_bijective
    (V := TruncPoly F (m - e))
    truncPolyLevel
    truncPolyLevel_zero
    (fun x y => truncPolyLevel_add_le x y)
    (fun x => truncPolyLevel_neg x)
    (dualCartierShearQuot F p k m e he hem hk)
    (fun _ hw => dualCartierShearQuot_level_lt F p k m e he hem hk hw)

/-- **Weighted Cartier Nilpotent Quotient Bijection on `B_{q^m} / B_{q^e} ≅ TruncPoly F (m - e)`**:
For any coefficient polynomial `a : TruncPoly F (m - e)`, `1 ≤ e ≤ m`, and `k ≥ 1`,
the weighted Cartier perturbation `w ↦ w + dualCartierShearQuot F p k m e (a * w)` is a
level-preserving bijection on `TruncPoly F (m - e)`. -/
theorem truncPoly_cartier_weighted_quotient_bijective
    (F : Type*) (p k m e : ℕ)
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (he : 1 ≤ e) (hem : e ≤ m) (hk : 1 ≤ k) (a : TruncPoly F (m - e)) :
    Function.Bijective (fun w : TruncPoly F (m - e) =>
        w + dualCartierShearQuot F p k m e he hem hk (a * w)) ∧
      ∀ w : TruncPoly F (m - e),
        truncPolyLevel (w + dualCartierShearQuot F p k m e he hem hk (a * w)) =
          truncPolyLevel w := by
  let T : TruncPoly F (m - e) →+ TruncPoly F (m - e) :=
    (dualCartierShearQuot F p k m e he hem hk).comp (AddMonoidHom.mulLeft a)
  exact finiteQuotient_nilpotent_add_bijective
    (V := TruncPoly F (m - e))
    truncPolyLevel
    truncPolyLevel_zero
    (fun x y => truncPolyLevel_add_le x y)
    (fun x => truncPolyLevel_neg x)
    T
    (fun w hw => by
      dsimp [T]
      by_cases haw : a * w = 0
      · rw [haw, map_zero, truncPolyLevel_zero]
        exact truncPolyLevel_pos_of_ne_zero hw
      · exact lt_of_lt_of_le
          (dualCartierShearQuot_level_lt F p k m e he hem hk haw)
          (truncPolyLevel_mul_le a w))

end TriangularShearAndNilpotency

end CharpPontryaginDecoupling
