module

public import CharpPontryaginDecoupling.CartierShear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Characteristic-2 Quadratic Hypersurfaces, Artin--Schreier Paraboloids, and Exact `L^r` Isometry

This module formalizes Theorem 1.2 of `CharpPontryaginDecoupling`:

1. **Strict Anisotropy & Geometric Ellipticity of the Artin--Schreier Paraboloid in Char 2**
   (`artinSchreierQuad`, `artinSchreierQuad_eq_zero_at_mod_t`,
   `artinSchreierQuad_strict_anisotropy`, `artinSchreierQuad_no_affine_line`,
   `artinSchreierQuad_hessian_det_eq_one`, `artinSchreierQuad_not_additive`).
2. **General `n`-Variable Characteristic-2 Quadratic Hypersurface Exact `L^r` Isometry**
   via the Pontryagin--Cartier dual Frobenius shear (`quadExtOp`, `cartierQuadShearEquiv`,
   `char2_quadExtOp_eq_comp_cartierShear`, `char2_quadric_Lr_isometry`,
   `char2_artinSchreier_paraboloid_Lr_isometry_saddle`).
3. **Exact Constant-1 `ℓ² L^r` Breakdown for General `(n, k)` Split Saddles & Char-2 Quadrics**
   (`splitSaddle`, `char2_quadric_l2Lr_exact_blowup`, and exact specializations
   `char2_artinSchreier_paraboloid_R_one_eighth`,
   `char2_artinSchreier_paraboloid_smallcap_R_one_fourth`,
   `char2_additive_paraboloid_R_one_fourth`).
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct CharpSumProduct.FiniteRingHarmonic

namespace CharpPontryaginDecoupling

section ArtinSchreierParaboloid

/-- The Artin--Schreier quadratic form `Q(x, y) = x^2 + x * y + α * y^2` over `TruncPoly F m`. -/
def artinSchreierQuad {F : Type*} [CommRing F] {m : ℕ}
    (α x y : TruncPoly F m) : TruncPoly F m :=
  x ^ 2 + x * y + α * y ^ 2

/-- In characteristic 2, if `Tr_{F / 𝔽_2}(α₀) = 1`, then the binary quadratic form
`a^2 + a * b + α₀ * b^2` over `F` is strictly anisotropic. -/
theorem artinSchreierQuad_eq_zero_at_mod_t
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {α₀ : F} (hTr : Algebra.trace (ZMod 2) F α₀ = 1)
    {a b : F} (h : a ^ 2 + a * b + α₀ * b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h
    exact ⟨sq_eq_zero_iff.mp h, rfl⟩
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let u : F := a * b⁻¹
    have hu : u ^ 2 + u + α₀ = 0 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have hmul : (u ^ 2 + u + α₀) * b ^ 2 = 0 := by
        dsimp [u]
        have h1 : (a * b⁻¹) ^ 2 * b ^ 2 = a ^ 2 := by
          rw [mul_pow, mul_assoc, inv_pow, inv_mul_cancel₀ hb2, mul_one]
        have h2 : (a * b⁻¹) * b ^ 2 = a * b := by
          rw [sq, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel₀ hb, mul_one]
        calc
          ((a * b⁻¹) ^ 2 + a * b⁻¹ + α₀) * b ^ 2
              = (a * b⁻¹) ^ 2 * b ^ 2 + (a * b⁻¹) * b ^ 2 + α₀ * b ^ 2 := by ring
          _ = a ^ 2 + a * b + α₀ * b ^ 2 := by rw [h1, h2]
          _ = 0 := h
      exact (mul_eq_zero.mp hmul).resolve_right hb2
    have htr0 : Algebra.trace (ZMod 2) F (u ^ 2 + u + α₀) = 0 := by
      rw [hu, map_zero]
    have htr_sq : Algebra.trace (ZMod 2) F (u ^ 2) = Algebra.trace (ZMod 2) F u := by
      simpa using trace_pow_prime_pow F 2 1 u
    have hadd :
        Algebra.trace (ZMod 2) F (u ^ 2 + u + α₀) =
          (Algebra.trace (ZMod 2) F u + Algebra.trace (ZMod 2) F u) + 1 := by
      rw [map_add, map_add, htr_sq, hTr]
    have htwo : Algebra.trace (ZMod 2) F u + Algebra.trace (ZMod 2) F u = 0 := by
      have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      rw [← two_mul, h2, zero_mul]
    rw [hadd, htwo, zero_add] at htr0
    exact one_ne_zero htr0

/-- Helper: leading degree `2 * r` coefficient of `artinSchreierQuad α x y` when
`x, y ∈ truncPolyIdeal F m r`. -/
private lemma artinSchreierQuad_coeff_two_mul
    {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (α x y : TruncPoly F m) {r : ℕ} (hr : 2 * r < m)
    (hx : x ∈ truncPolyIdeal F m r) (hy : y ∈ truncPolyIdeal F m r) :
    (artinSchreierQuad α x y).coeff ⟨2 * r, hr⟩ =
      (x.coeff ⟨r, by omega⟩) ^ 2 +
        x.coeff ⟨r, by omega⟩ * y.coeff ⟨r, by omega⟩ +
        α.coeff ⟨0, hm⟩ * (y.coeff ⟨r, by omega⟩) ^ 2 := by
  have hrr : r + r = 2 * r := by omega
  have hr_lt : r < m := by omega
  have hx2 : (x ^ 2).coeff ⟨2 * r, hr⟩ = (x.coeff ⟨r, hr_lt⟩) ^ 2 := by
    rw [sq, sq]
    have h := coeff_mul_lead_of_lower_zero (s := ⟨r, hr_lt⟩) (k := ⟨r, hr_lt⟩)
      (fun j hj => hx j hj) (fun j hj => hx j hj) (by omega : r + r < m)
    simpa [hrr] using h
  have hxy : (x * y).coeff ⟨2 * r, hr⟩ = x.coeff ⟨r, hr_lt⟩ * y.coeff ⟨r, hr_lt⟩ := by
    have h := coeff_mul_lead_of_lower_zero (s := ⟨r, hr_lt⟩) (k := ⟨r, hr_lt⟩)
      (fun j hj => hx j hj) (fun j hj => hy j hj) (by omega : r + r < m)
    simpa [hrr] using h
  have hy2_low : ∀ j : Fin m, j.1 < 2 * r → (y ^ 2).coeff j = 0 := by
    intro j hj
    rw [sq]
    exact coeff_mul_eq_zero_of_lower_zero (fun i hi => hy i hi) (fun i hi => hy i hi) j (by omega)
  have hy2 : (y ^ 2).coeff ⟨2 * r, hr⟩ = (y.coeff ⟨r, hr_lt⟩) ^ 2 := by
    rw [sq, sq]
    have h := coeff_mul_lead_of_lower_zero (s := ⟨r, hr_lt⟩) (k := ⟨r, hr_lt⟩)
      (fun j hj => hy j hj) (fun j hj => hy j hj) (by omega : r + r < m)
    simpa [hrr] using h
  have hay2 : (α * y ^ 2).coeff ⟨2 * r, hr⟩ = α.coeff ⟨0, hm⟩ * (y.coeff ⟨r, hr_lt⟩) ^ 2 := by
    have h := coeff_mul_lead_of_lower_zero (b := α) (x := y ^ 2)
      (s := ⟨0, hm⟩) (k := ⟨2 * r, hr⟩)
      (fun j hj => by exact absurd hj (Nat.not_lt_zero j.1)) hy2_low (by omega : 0 + 2 * r < m)
    simpa [hy2] using h
  simp only [artinSchreierQuad, TruncPoly.add_coeff, hx2, hxy, hay2]

/-- **Theorem 1.2(c) / Proposition 3.1 (Strict Anisotropy of Artin--Schreier Paraboloid)**:
In characteristic 2, if `Tr_{F / 𝔽_2}(α₀) = 1`, then for every `r` with `2 * r < m`,
`artinSchreierQuad α x y ∈ t^{2r+1} R_m` forces `x, y ∈ t^{r+1} R_m`. -/
theorem artinSchreierQuad_strict_anisotropy
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (hm : 0 < m) {α : TruncPoly F m}
    (hTr : Algebra.trace (ZMod 2) F (α.coeff ⟨0, hm⟩) = 1)
    (x y : TruncPoly F m) (r : ℕ) (hr : 2 * r < m)
    (hQ : artinSchreierQuad α x y ∈ truncPolyIdeal F m (2 * r + 1)) :
    x ∈ truncPolyIdeal F m (r + 1) ∧ y ∈ truncPolyIdeal F m (r + 1) := by
  induction r with
  | zero =>
    have hx0 : x ∈ truncPolyIdeal F m 0 := fun j h => absurd h (Nat.not_lt_zero j.1)
    have hy0 : y ∈ truncPolyIdeal F m 0 := fun j h => absurd h (Nat.not_lt_zero j.1)
    have hcoef : (artinSchreierQuad α x y).coeff ⟨0, hm⟩ = 0 := hQ ⟨0, hm⟩ (by simp)
    rw [artinSchreierQuad_coeff_two_mul hm α x y hr hx0 hy0] at hcoef
    rcases artinSchreierQuad_eq_zero_at_mod_t hTr hcoef with ⟨hx_zero, hy_zero⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rw [hj0]; exact hx_zero
    · have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rw [hj0]; exact hy_zero
  | succ r ih =>
    have hprev : x ∈ truncPolyIdeal F m (r + 1) ∧ y ∈ truncPolyIdeal F m (r + 1) :=
      ih (by omega) (fun j hj => hQ j (by omega))
    have hcoef : (artinSchreierQuad α x y).coeff ⟨2 * (r + 1), hr⟩ = 0 :=
      hQ ⟨2 * (r + 1), hr⟩ (Nat.lt_succ_self _)
    rw [artinSchreierQuad_coeff_two_mul hm α x y hr hprev.1 hprev.2] at hcoef
    rcases artinSchreierQuad_eq_zero_at_mod_t hTr hcoef with ⟨hx_r, hy_r⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev.1 j hlt
      · have hjr : j = ⟨r + 1, by omega⟩ := Fin.ext heq
        rw [hjr]; exact hx_r
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev.2 j hlt
      · have hjr : j = ⟨r + 1, by omega⟩ := Fin.ext heq
        rw [hjr]; exact hy_r

/-- **No Affine Lines on the Artin--Schreier Paraboloid over `F` (`|F| > 2`)**:
If `Tr_{F / 𝔽_2}(α₀) = 1` and `2 < |F|`, no nontrivial affine line
`(x₀ + s * a, y₀ + s * b, z₀ + s * c)` lies on `z = x^2 + x * y + α₀ * y^2` for all `s : F`. -/
theorem artinSchreierQuad_no_affine_line
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {α₀ : F} (hTr : Algebra.trace (ZMod 2) F α₀ = 1)
    (hcard : 2 < Fintype.card F)
    (x₀ y₀ z₀ a b c : F)
    (hline : ∀ s : F,
      z₀ + s * c = (x₀ + s * a) ^ 2 + (x₀ + s * a) * (y₀ + s * b) + α₀ * (y₀ + s * b) ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  have hex : ∃ s : F, s ≠ 0 ∧ s ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset F) ⊆ ({0, 1} : Finset F) := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (hall x hx0)
    have hle : Fintype.card F ≤ ({0, 1} : Finset F).card := by
      simpa using Finset.card_le_card hsub
    have hpair : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    omega
  rcases hex with ⟨s, hs0, hs1⟩
  have h2F : (2 : F) = 0 := by
    have h : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
    simpa [Nat.cast_ofNat] using h
  have hchar2 : ∀ u : F, u + u = 0 := fun u => by
    rw [← two_mul, h2F, zero_mul]
  have hsq_add : ∀ u v : F, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    have h : (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
    rw [h, hchar2 (u * v), add_zero]
  have hexpand : ∀ t : F,
      z₀ + t * c =
        (x₀ ^ 2 + x₀ * y₀ + α₀ * y₀ ^ 2) +
          t * (x₀ * b + a * y₀) +
          t ^ 2 * (a ^ 2 + a * b + α₀ * b ^ 2) := by
    intro t
    have ht := hline t
    rw [hsq_add, hsq_add] at ht
    calc
      z₀ + t * c = x₀ ^ 2 + (t * a) ^ 2 + (x₀ + t * a) * (y₀ + t * b) +
          α₀ * (y₀ ^ 2 + (t * b) ^ 2) := ht
      _ = (x₀ ^ 2 + x₀ * y₀ + α₀ * y₀ ^ 2) +
            t * (x₀ * b + a * y₀) +
            t ^ 2 * (a ^ 2 + a * b + α₀ * b ^ 2) := by ring
  have h0 := hexpand 0
  simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  have h1 := hexpand 1
  simp only [one_mul, one_pow] at h1
  have hc : c = (x₀ * b + a * y₀) + (a ^ 2 + a * b + α₀ * b ^ 2) := by
    have hsub := congrArg (fun u => u - z₀) h1
    rw [← h0] at hsub
    have hlhs : z₀ + c - z₀ = c := by ring
    have hrhs : z₀ + (x₀ * b + a * y₀) + (a ^ 2 + a * b + α₀ * b ^ 2) - z₀ =
        (x₀ * b + a * y₀) + (a ^ 2 + a * b + α₀ * b ^ 2) := by ring
    rw [hlhs, hrhs] at hsub
    exact hsub
  have hs := hexpand s
  rw [← h0, hc] at hs
  have hq_mul : (s ^ 2 - s) * (a ^ 2 + a * b + α₀ * b ^ 2) = 0 := by
    have hdiff := congrArg (fun u => u - (z₀ + s * (x₀ * b + a * y₀) +
      s * (a ^ 2 + a * b + α₀ * b ^ 2))) hs
    have hlhs : z₀ + s * (x₀ * b + a * y₀ + (a ^ 2 + a * b + α₀ * b ^ 2)) -
        (z₀ + s * (x₀ * b + a * y₀) + s * (a ^ 2 + a * b + α₀ * b ^ 2)) = 0 := by ring
    have hrhs : z₀ + s * (x₀ * b + a * y₀) + s ^ 2 * (a ^ 2 + a * b + α₀ * b ^ 2) -
        (z₀ + s * (x₀ * b + a * y₀) + s * (a ^ 2 + a * b + α₀ * b ^ 2)) =
        (s ^ 2 - s) * (a ^ 2 + a * b + α₀ * b ^ 2) := by ring
    rw [hlhs, hrhs] at hdiff
    exact hdiff.symm
  have hs_ne : s ^ 2 - s ≠ 0 := by
    have hfac : s ^ 2 - s = s * (s - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have hQ0 : a ^ 2 + a * b + α₀ * b ^ 2 = 0 := (mul_eq_zero.mp hq_mul).resolve_left hs_ne
  rcases artinSchreierQuad_eq_zero_at_mod_t hTr hQ0 with ⟨ha, hb⟩
  refine ⟨ha, hb, ?_⟩
  rw [hc, ha, hb]
  ring

/-- The bivariate Artin--Schreier quadratic polynomial `X₀² + X₀ X₁ + α₀ X₁²`
in `MvPolynomial (Fin 2) F`. -/
noncomputable def artinSchreierQuadPoly {F : Type*} [CommRing F] (α₀ : F) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C α₀ * MvPolynomial.X 1 ^ 2

/-- The `2 × 2` formal Hessian matrix `(∂²P / ∂Xᵢ ∂Xⱼ)_{i,j ∈ Fin 2}` of a bivariate polynomial
`P : MvPolynomial (Fin 2) F`. -/
noncomputable def polyHessian {F : Type*} [CommRing F] (P : MvPolynomial (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j P)

/-- The formal Hessian determinant of the Artin--Schreier quadratic polynomial
`X₀² + X₀ X₁ + α₀ X₁²` in characteristic `2` equals `1`. -/
theorem artinSchreierQuad_hessian_det_eq_one
    (F : Type*) [Field F] [CharP F 2] (α₀ : F) :
    Matrix.det (polyHessian (artinSchreierQuadPoly α₀)) = (1 : MvPolynomial (Fin 2) F) := by
  have h2F : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have h2P : (2 : MvPolynomial (Fin 2) F) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, h2F, map_zero]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) (artinSchreierQuadPoly α₀) = MvPolynomial.X 1 := by
    simp [artinSchreierQuadPoly, MvPolynomial.pderiv_X, h10, h2P]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) (artinSchreierQuadPoly α₀) = MvPolynomial.X 0 := by
    simp [artinSchreierQuadPoly, MvPolynomial.pderiv_X, h01, h2P]
  have h00 : polyHessian (artinSchreierQuadPoly α₀) 0 0 = 0 := by
    simp [polyHessian, hp0, MvPolynomial.pderiv_X, h10]
  have h01' : polyHessian (artinSchreierQuadPoly α₀) 0 1 = 1 := by
    simp [polyHessian, hp1, MvPolynomial.pderiv_X]
  have h10' : polyHessian (artinSchreierQuadPoly α₀) 1 0 = 1 := by
    simp [polyHessian, hp0, MvPolynomial.pderiv_X]
  rw [Matrix.det_fin_two, h00, h01', h10', zero_mul, mul_one, zero_sub]
  have h11 : (1 : MvPolynomial (Fin 2) F) + 1 = 0 := by
    rwa [one_add_one_eq_two]
  exact neg_eq_iff_add_eq_zero.mpr h11

/-- The Artin--Schreier quadratic form `x^2 + x * y + α * y^2` is strictly non-additive
whenever `0 < m` and `F` is nontrivial. -/
theorem artinSchreierQuad_not_additive
    {F : Type*} [CommRing F] [Nontrivial F] {m : ℕ} (hm : 0 < m) (α : TruncPoly F m) :
    ∃ x₁ y₁ x₂ y₂ : TruncPoly F m,
      artinSchreierQuad α (x₁ + x₂) (y₁ + y₂) ≠
        artinSchreierQuad α x₁ y₁ + artinSchreierQuad α x₂ y₂ := by
  refine ⟨1, 0, 0, 1, ?_⟩
  intro h
  simp only [artinSchreierQuad, add_zero, zero_add, one_pow, mul_one, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0)] at h
  have h10 : (1 : TruncPoly F m) = 0 := by
    have h' := congrArg (fun z => z - (1 + α)) h
    have hlhs : (1 + 1 + α) - (1 + α) = (1 : TruncPoly F m) := by ring
    have hrhs : (1 + α) - (1 + α) = (0 : TruncPoly F m) := sub_self _
    rw [hlhs, hrhs] at h'
    exact h'
  have hcoeff := congrArg (fun z : TruncPoly F m => z.coeff ⟨0, hm⟩) h10
  simp only [TruncPoly.one_coeff, TruncPoly.zero_coeff, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

end ArtinSchreierParaboloid

section Char2QuadricIsometry

/-- Finite-ring Fourier extension operator attached to a hypersurface `Q : R_m^n → R_m`
with respect to an additive character `ψ : AddChar (TruncPoly F m) ℂ`. -/
def quadExtOp {F : Type*} [CommRing F] [Fintype F] {n m : ℕ}
    (ψ : AddChar (TruncPoly F m) ℂ)
    (Q : (Fin n → TruncPoly F m) → TruncPoly F m)
    (g : (Fin n → TruncPoly F m) → ℂ)
    (p : (Fin n → TruncPoly F m) × TruncPoly F m) : ℂ :=
  ∑ x : Fin n → TruncPoly F m, g x * ψ ((∑ i : Fin n, p.1 i * x i) + p.2 * Q x)

/-- Explicit Pontryagin--Cartier shear bijection on `(TruncPoly F m)^n × TruncPoly F m`
sending `(u, w) ↦ (fun i => u i + dualCartierShear F 2 1 m (w * c i), w)`. -/
noncomputable def cartierQuadShearEquiv
    (F : Type*) [Field F] [Fintype F] [CharP F 2] {n : ℕ} (m : ℕ)
    (c : Fin n → TruncPoly F m) :
    ((Fin n → TruncPoly F m) × TruncPoly F m) ≃ ((Fin n → TruncPoly F m) × TruncPoly F m) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  blockShearEquiv (fun w : TruncPoly F m => fun i : Fin n => dualCartierShear F 2 1 m (w * c i))

@[simp] lemma cartierQuadShearEquiv_apply
    (F : Type*) [Field F] [Fintype F] [CharP F 2] {n : ℕ} (m : ℕ)
    (c : Fin n → TruncPoly F m) (u : Fin n → TruncPoly F m) (w : TruncPoly F m) :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    cartierQuadShearEquiv F m c (u, w) =
      (fun i : Fin n => u i + dualCartierShear F 2 1 m (w * c i), w) := rfl

/-- Helper: an additive character maps finite sums to finite products. -/
private lemma addChar_map_sum_eq_prod {A ι : Type*} [AddCommMonoid A]
    (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **Pointwise Cartier Shear Conjugacy for General Characteristic-2 Quadrics**:
Absorbing all diagonal squares `∑ c_i x_i^2` into the linear frequency `u` via
`cartierQuadShearEquiv` identifies the extension operator of `Q(x) = ∑ c_i x_i^2 + B(x)`
with that of `B(x)`. -/
theorem char2_quadExtOp_eq_comp_cartierShear
    (F : Type*) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {n m : ℕ} (hm : 0 < m)
    (c : Fin n → TruncPoly F m)
    (B : (Fin n → TruncPoly F m) → TruncPoly F m)
    (g : (Fin n → TruncPoly F m) → ℂ)
    (u : Fin n → TruncPoly F m) (w : TruncPoly F m) :
    quadExtOp (truncPolyResidueChar F m hm)
      (fun x => (∑ i : Fin n, c i * (x i) ^ 2) + B x) g (u, w) =
    quadExtOp (truncPolyResidueChar F m hm) B g (cartierQuadShearEquiv F m c (u, w)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [quadExtOp, cartierQuadShearEquiv_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  set ψ := truncPolyResidueChar F m hm
  have hdiag :
      ψ (w * ∑ i : Fin n, c i * (x i) ^ 2) =
        ψ (∑ i : Fin n, dualCartierShear F 2 1 m (w * c i) * x i) := by
    rw [Finset.mul_sum, addChar_map_sum_eq_prod, addChar_map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    simpa [pow_one] using
      truncPolyResidueChar_mul_pow_eq_cartierShear F 1 m hm (w * c i) (x i)
  calc
    ψ ((∑ i : Fin n, u i * x i) + w * ((∑ i : Fin n, c i * (x i) ^ 2) + B x))
        = ψ ((∑ i : Fin n, u i * x i) + w * (∑ i : Fin n, c i * (x i) ^ 2) + w * B x) := by
            congr 1; ring
    _ = ψ (∑ i : Fin n, u i * x i) * ψ (w * ∑ i : Fin n, c i * (x i) ^ 2) * ψ (w * B x) := by
            rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    _ = ψ (∑ i : Fin n, u i * x i) *
          ψ (∑ i : Fin n, dualCartierShear F 2 1 m (w * c i) * x i) * ψ (w * B x) := by
            rw [hdiag]
    _ = ψ (((∑ i : Fin n, u i * x i) +
            ∑ i : Fin n, dualCartierShear F 2 1 m (w * c i) * x i) + w * B x) := by
            rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    _ = ψ ((∑ i : Fin n, (u i + dualCartierShear F 2 1 m (w * c i)) * x i) + w * B x) := by
            congr 2
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 1.2(a) (Exact `L^r` Isometry for General `n`-Variable Characteristic-2 Quadrics)**:
For every `r : ℝ` and every amplitude `g` (in particular, any cap restriction `g · 1_θ`),
dropping all diagonal square terms `∑ c_i x_i^2` preserves the exact `L^r` norm of the
extension operator on `(TruncPoly F m)^n × TruncPoly F m`. -/
theorem char2_quadric_Lr_isometry
    (F : Type*) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {n m : ℕ} (hm : 0 < m)
    (c : Fin n → TruncPoly F m)
    (B : (Fin n → TruncPoly F m) → TruncPoly F m)
    (g : (Fin n → TruncPoly F m) → ℂ) (r : ℝ) :
    ∑ p : (Fin n → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm)
        (fun x => (∑ i : Fin n, c i * (x i) ^ 2) + B x) g p‖ ^ r =
    ∑ p : (Fin n → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm) B g p‖ ^ r := by
  refine Fintype.sum_equiv (cartierQuadShearEquiv F m c) _ _ fun p => ?_
  rcases p with ⟨u, w⟩
  rw [char2_quadExtOp_eq_comp_cartierShear]

/-- Specialization of `char2_quadric_Lr_isometry` to any subset restriction `θ` of the domain. -/
theorem char2_quadric_Lr_isometry_restrict
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {n m : ℕ} (hm : 0 < m)
    (c : Fin n → TruncPoly F m)
    (B : (Fin n → TruncPoly F m) → TruncPoly F m)
    (g : (Fin n → TruncPoly F m) → ℂ)
    (θ : Finset (Fin n → TruncPoly F m)) (r : ℝ) :
    ∑ p : (Fin n → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm)
        (fun x => (∑ i : Fin n, c i * (x i) ^ 2) + B x)
        (fun x => if x ∈ θ then g x else 0) p‖ ^ r =
    ∑ p : (Fin n → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm) B
        (fun x => if x ∈ θ then g x else 0) p‖ ^ r :=
  char2_quadric_Lr_isometry F hm c B (fun x => if x ∈ θ then g x else 0) r

/-- **Exact `L^r` Isometry Between the Artin--Schreier Paraboloid and the Hyperbolic Saddle**:
In characteristic 2, the strictly anisotropic paraboloid `Q(x, y) = x^2 + x * y + α * y^2`
has the exact same extension-operator `L^r` norms as the hyperbolic saddle `B(x, y) = x * y`. -/
theorem char2_artinSchreier_paraboloid_Lr_isometry_saddle
    (F : Type*) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (hm : 0 < m) (α : TruncPoly F m)
    (g : (Fin 2 → TruncPoly F m) → ℂ) (r : ℝ) :
    ∑ p : (Fin 2 → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm)
        (fun x => artinSchreierQuad α (x 0) (x 1)) g p‖ ^ r =
    ∑ p : (Fin 2 → TruncPoly F m) × TruncPoly F m,
      ‖quadExtOp (truncPolyResidueChar F m hm) (fun x => x 0 * x 1) g p‖ ^ r := by
  let c : Fin 2 → TruncPoly F m := ![1, α]
  have hQ : (fun x : Fin 2 → TruncPoly F m =>
      (∑ i : Fin 2, c i * (x i) ^ 2) + x 0 * x 1) =
      (fun x : Fin 2 → TruncPoly F m => artinSchreierQuad α (x 0) (x 1)) := by
    funext x
    simp only [artinSchreierQuad, Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
    ring
  rw [← hQ]
  exact char2_quadric_Lr_isometry F hm c (fun x => x 0 * x 1) g r

end Char2QuadricIsometry

section SplitSaddleBlowup

/-- Split hyperbolic saddle quadratic form of rank `2k` on `(TruncPoly F m)^n`:
`splitSaddle n k h2k x = ∑_{i=0}^{k-1} x_{2i} * x_{2i+1}`. -/
def splitSaddle {F : Type*} [CommRing F] {m : ℕ} (n k : ℕ) (h2k : 2 * k ≤ n)
    (x : Fin n → TruncPoly F m) : TruncPoly F m :=
  ∑ i : Fin k, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩

/-- Predicate selecting the `n - k` flat coordinates (all indices outside `{1, 3, ..., 2k - 1}`). -/
def isFlatCoord (k : ℕ) {n : ℕ} (j : Fin n) : Prop :=
  ¬ (j.1 < 2 * k ∧ j.1 % 2 = 1)

instance instDecidableIsFlatCoord (k : ℕ) {n : ℕ} (j : Fin n) :
    Decidable (isFlatCoord k j) := by
  unfold isFlatCoord
  infer_instance

instance instDecidableMemTruncPolyIdeal {F : Type*} [CommRing F] [DecidableEq F]
    {m b : ℕ} (a : TruncPoly F m) : Decidable (a ∈ truncPolyIdeal F m b) :=
  inferInstanceAs (Decidable (∀ i : Fin m, i.1 < b → a.coeff i = 0))

/-- Exact count of zeroed odd saddle coordinates `{1, 3, ..., 2k - 1}`. -/
private lemma card_not_isFlatCoord (n k : ℕ) (h2k : 2 * k ≤ n) :
    Fintype.card {j : Fin n // ¬ isFlatCoord k j} = k := by
  let e : Fin k ≃ {j : Fin n // ¬ isFlatCoord k j} :=
    { toFun := fun i => ⟨⟨2 * i.1 + 1, by omega⟩, by
        unfold isFlatCoord
        push Not
        exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
      invFun := fun j => ⟨j.1.1 / 2, by
        have hj := j.2
        unfold isFlatCoord at hj
        push Not at hj
        omega⟩
      left_inv := fun i => by
        ext
        dsimp only
        omega
      right_inv := fun j => by
        ext
        have hj := j.2
        unfold isFlatCoord at hj
        push Not at hj
        dsimp only
        omega }
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- Exact count of flat coordinates: `n - k`. -/
lemma card_isFlatCoord (n k : ℕ) (h2k : 2 * k ≤ n) :
    Fintype.card {j : Fin n // isFlatCoord k j} = n - k := by
  have hsum :
      Fintype.card {j : Fin n // isFlatCoord k j} +
        Fintype.card {j : Fin n // ¬ isFlatCoord k j} = Fintype.card (Fin n) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (isFlatCoord k))
  rw [card_not_isFlatCoord n k h2k, Fintype.card_fin] at hsum
  omega

/-- Flat-subspace test function `gFlat` equal to `1` iff all `k` odd saddle coordinates vanish. -/
def gFlat {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ} (n k : ℕ) (h2k : 2 * k ≤ n)
    (x : Fin n → TruncPoly F m) : ℂ :=
  if ∀ i : Fin k, x ⟨2 * i.1 + 1, by omega⟩ = 0 then 1 else 0

/-- Active cap restriction `gFlatCap` of `gFlat` to the precision-`b` cap indexed by
`τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b`. -/
def gFlatCap {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ} (n k : ℕ) (h2k : 2 * k ≤ n)
    {b : ℕ} (hb : b ≤ m) (τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b)
    (x : Fin n → TruncPoly F m) : ℂ :=
  if (∀ i : Fin k, x ⟨2 * i.1 + 1, by omega⟩ = 0) ∧
      (∀ j : {j : Fin n // isFlatCoord k j}, truncMap hb (x j.1) = τ j) then 1 else 0

/-- The active caps `gFlatCap ... τ` form an exact partition of `gFlat`. -/
lemma sum_gFlatCap_eq_gFlat {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (n k : ℕ) (h2k : 2 * k ≤ n) {b : ℕ} (hb : b ≤ m)
    (x : Fin n → TruncPoly F m) :
    (∑ τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b, gFlatCap n k h2k hb τ x) =
      gFlat n k h2k x := by
  unfold gFlatCap gFlat
  by_cases hx : ∀ i : Fin k, x ⟨2 * i.1 + 1, by omega⟩ = 0
  · have hrew : ∀ τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b,
        (if (∀ i : Fin k, x ⟨2 * i.1 + 1, by omega⟩ = 0) ∧
            (∀ j : {j : Fin n // isFlatCoord k j}, truncMap hb (x j.1) = τ j) then (1 : ℂ) else 0) =
          if ∀ j : {j : Fin n // isFlatCoord k j}, truncMap hb (x j.1) = τ j then 1 else 0 := by
      intro τ
      split_ifs <;> tauto
    simp_rw [hrew]
    have hrhs : (if ∀ i : Fin k, x ⟨2 * i.1 + 1, by omega⟩ = 0 then (1 : ℂ) else 0) = 1 := by
      split_ifs
      rfl
    rw [hrhs]
    let τ₀ : {j : Fin n // isFlatCoord k j} → TruncPoly F b := fun j => truncMap hb (x j.1)
    rw [Finset.sum_eq_single τ₀]
    · simp [τ₀]
    · intro τ _ hne
      have hnot : ¬ ∀ j : {j : Fin n // isFlatCoord k j}, truncMap hb (x j.1) = τ j := by
        intro h
        apply hne
        funext j
        exact (h j).symm
      split_ifs
      rfl
    · intro h
      exact absurd (Finset.mem_univ τ₀) h
  · simp [hx]

/-- Exact cardinality of the truncation ideal `truncPolyIdeal F m b` for `b ≤ m`. -/
lemma card_truncPolyIdeal (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {m b : ℕ} (hb : b ≤ m) :
    Fintype.card {y : TruncPoly F m // y ∈ truncPolyIdeal F m b} = Fintype.card F ^ (m - b) := by
  let e : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b} ≃ (Fin (m - b) → F) :=
    { toFun := fun y j => y.1.coeff ⟨b + j.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun i => if h : b ≤ i.1 then f ⟨i.1 - b, by omega⟩ else 0⟩,
          fun i hi => by
            have hnot : ¬ b ≤ i.1 := Nat.not_le.mpr hi
            simp [hnot]⟩
      left_inv := fun y => by
        ext i
        dsimp only
        split_ifs with h
        · congr 1
          ext
          dsimp only
          omega
        · exact (y.2 i (Nat.lt_of_not_ge h)).symm
      right_inv := fun f => by
        funext j
        have hle : b ≤ b + j.1 := Nat.le_add_right b j.1
        dsimp only
        simp only [hle, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- Helper: multiplying `a ∈ truncPolyIdeal F m (m - b)` by `y ∈ truncPolyIdeal F m b`
annihilates the top coefficient `m - 1`. -/
private lemma topCoeff_mul_eq_zero_of_ideal {F : Type*} [CommRing F] {m b : ℕ}
    (hm : 0 < m) (hb : b ≤ m) {a y : TruncPoly F m}
    (ha : a ∈ truncPolyIdeal F m (m - b)) (hy : y ∈ truncPolyIdeal F m b) :
    (a * y).coeff ⟨m - 1, by omega⟩ = 0 := by
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · by_cases hi : i.1 < m - b
    · rw [ha i hi, zero_mul]
    · have hj : j.1 < b := by omega
      rw [hy j hj, mul_zero]
  · rfl

/-- Helper: exact evaluation of the residue character sum over `truncPolyIdeal F m b`. -/
private lemma sum_truncPolyResidueChar_ideal
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m b : ℕ} (hm : 0 < m) (hb : b ≤ m) (a : TruncPoly F m) :
    (∑ y : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b},
        truncPolyResidueChar F m hm (a * y.1)) =
      if a ∈ truncPolyIdeal F m (m - b) then (Fintype.card F ^ (m - b) : ℂ) else 0 := by
  set I : AddSubgroup (TruncPoly F m) := (truncPolyIdeal F m b).toAddSubgroup
  by_cases ha : a ∈ truncPolyIdeal F m (m - b)
  · simp only [ha, ↓reduceIte]
    have h1 : ∀ y : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b},
        truncPolyResidueChar F m hm (a * y.1) = 1 := by
      intro y
      simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [topCoeff_mul_eq_zero_of_ideal hm hb ha y.2, map_zero, AddChar.map_zero_eq_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_truncPolyIdeal F hb]
    norm_cast
  · simp only [ha, ↓reduceIte]
    let _ : DecidablePred (· ∈ I) := fun y => instDecidableMemTruncPolyIdeal y
    let χ : AddChar I ℂ :=
      ((truncPolyResidueChar F m hm).mulShift a).compAddMonoidHom I.subtype
    let eI : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b} ≃ I := Equiv.refl _
    have hsum :
        (∑ y : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b},
            truncPolyResidueChar F m hm (a * y.1)) = ∑ y : I, χ y := by
      refine Fintype.sum_equiv eI _ _ fun y => ?_
      simp [eI, χ, AddChar.mulShift_apply]
    rw [hsum]
    apply AddChar.sum_eq_zero_of_ne_one
    intro hχ1
    apply ha
    intro i hi
    by_contra hai
    have htr := (traceForm_nondegenerate (ZMod p) F).1 (a.coeff i)
    simp_rw [Algebra.traceForm_apply] at htr
    have hex_c : ∃ c : F, Algebra.trace (ZMod p) F (a.coeff i * c) ≠ 0 := by
      by_contra! hf
      exact hai (htr hf)
    rcases hex_c with ⟨c, hc⟩
    let y₀ : TruncPoly F m := ⟨fun j : Fin m => if j.1 = m - 1 - i.1 then c else 0⟩
    have hy₀ : y₀ ∈ truncPolyIdeal F m b := by
      intro j hj
      have hne : j.1 ≠ m - 1 - i.1 := by omega
      simp [y₀, hne]
    have hval := DFunLike.congr_fun hχ1 ⟨y₀, hy₀⟩
    have htop : (a * y₀).coeff ⟨m - 1, by omega⟩ = a.coeff i * c := by
      rw [TruncPoly.mul_coeff]
      let j₀ : Fin m := ⟨m - 1 - i.1, by omega⟩
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j₀]
        · have hij : i.1 + j₀.1 = m - 1 := by
            have := i.2
            dsimp [j₀]
            omega
          simp [j₀, y₀, hij]
        · intro j _ hjne
          have hjv : j.1 ≠ m - 1 - i.1 := fun h => hjne (Fin.ext h)
          simp [y₀, hjv]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro u _ hune
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with huj
        · dsimp only at huj
          have hjv : j.1 ≠ m - 1 - i.1 := by
            intro h
            have := i.2
            exact hune (Fin.ext (by omega))
          simp [y₀, hjv]
        · rfl
      · intro h; exact absurd (Finset.mem_univ i) h
    have hchar1 : truncPolyResidueChar F m hm (a * y₀) = 1 := by
      simpa [χ, AddChar.mulShift_apply, mul_comm] using hval
    simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      htop] at hchar1
    have hzero : Algebra.trace (ZMod p) F (a.coeff i * c) = 0 := by
      apply ZMod.injective_stdAddChar (N := p)
      simpa using hchar1
    exact hc hzero

/-- Exact norm of the residue character sum over any single precision-`b` fiber
`{z : TruncPoly F m | truncMap hb z = t}`. -/
lemma norm_sum_truncPolyResidueChar_fiber
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m b : ℕ} (hm : 0 < m) (hb : b ≤ m)
    (t : TruncPoly F b) (a : TruncPoly F m) :
    ‖∑ z ∈ Finset.univ.filter (fun z : TruncPoly F m => truncMap hb z = t),
        truncPolyResidueChar F m hm (a * z)‖ =
      if a ∈ truncPolyIdeal F m (m - b) then (Fintype.card F ^ (m - b) : ℝ) else 0 := by
  let z₀ : TruncPoly F m := ⟨fun j => if h : j.1 < b then t.coeff ⟨j.1, h⟩ else 0⟩
  have hz₀ : truncMap hb z₀ = t := by
    ext j
    simp [z₀, truncMap_coeff, j.2]
  have hrew :
      (∑ z ∈ Finset.univ.filter (fun z : TruncPoly F m => truncMap hb z = t),
          truncPolyResidueChar F m hm (a * z)) =
        truncPolyResidueChar F m hm (a * z₀) *
          ∑ y : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b},
            truncPolyResidueChar F m hm (a * y.1) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun y : {y : TruncPoly F m // y ∈ truncPolyIdeal F m b} => z₀ + y.1)
      ?_ ?_ ?_ ?_
    · intro y _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext j
      rw [truncMap_coeff, TruncPoly.add_coeff, y.2 ⟨j.1, lt_of_lt_of_le j.2 hb⟩ j.2, add_zero]
      exact congrArg (fun p : TruncPoly F b => p.coeff j) hz₀
    · intro y₁ _ y₂ _ h
      exact Subtype.ext (add_left_cancel h)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hmem : z - z₀ ∈ truncPolyIdeal F m b := by
        intro j hj
        rw [TruncPoly.sub_coeff]
        have h1 : z.coeff j = t.coeff ⟨j.1, hj⟩ := by
          have := congrArg (fun p : TruncPoly F b => p.coeff ⟨j.1, hj⟩) hz
          simpa [truncMap_coeff] using this
        have h2 : z₀.coeff j = t.coeff ⟨j.1, hj⟩ := by
          simp [z₀, hj]
        rw [h1, h2, sub_self]
      refine ⟨⟨z - z₀, hmem⟩, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel z₀ z⟩
    · intro y _
      rw [mul_add, AddChar.map_add_eq_mul]
  rw [hrew, norm_mul, (truncPoly_residueChar_nondegenerate F m hm).1 (a * z₀), one_mul,
    sum_truncPolyResidueChar_ideal F hm hb a]
  split_ifs
  · rw [norm_pow, Complex.norm_natCast]
  · simp

/-- Exact evaluation of `‖quadExtOp ψ (splitSaddle n k h2k) gFlat (u, w)‖`. -/
theorem quadExtOp_splitSaddle_gFlat_eval
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (n k : ℕ) (h2k : 2 * k ≤ n)
    (u : Fin n → TruncPoly F m) (w : TruncPoly F m) :
    ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k) (gFlat n k h2k) (u, w)‖ =
      if ∀ j : Fin n, isFlatCoord k j → u j = 0 then
        ((Fintype.card F ^ m : ℝ) ^ (n - k))
      else 0 := by
  set ψ := truncPolyResidueChar F m hm
  set allFiber : {j : Fin n // isFlatCoord k j} → Finset (TruncPoly F m) := fun _ => Finset.univ
  have hsum_flat :
      quadExtOp ψ (splitSaddle n k h2k) (gFlat n k h2k) (u, w) =
        ∑ y ∈ Fintype.piFinset allFiber,
          ∏ j : {j : Fin n // isFlatCoord k j}, ψ (u j.1 * y j) := by
    unfold quadExtOp gFlat
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij
      (fun (y : {j : Fin n // isFlatCoord k j} → TruncPoly F m) (j : Fin n) =>
        if h : isFlatCoord k j then y ⟨j, h⟩ else 0)
      ?_ ?_ ?_ ?_
    · intro y _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hnot : ¬ isFlatCoord k (⟨2 * i.1 + 1, by omega⟩ : Fin n) := by
        unfold isFlatCoord
        push Not
        exact ⟨by dsimp; omega, by dsimp; omega⟩
      simp only [hnot, ↓reduceDIte]
    · intro y₁ _ y₂ _ heq
      funext ⟨j, hj⟩
      have h := congrFun heq j
      simpa [hj] using h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨fun j => x j.1, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        exact Finset.mem_univ _
      · funext j
        dsimp only
        split_ifs with hj
        · rfl
        · unfold isFlatCoord at hj
          push Not at hj
          have hlt : j.1 / 2 < k := by omega
          have hj_eq : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]
          exact (hx ⟨j.1 / 2, hlt⟩).symm
    · intro y _
      have hsaddle :
          splitSaddle n k h2k
            (fun j : Fin n => if h : isFlatCoord k j then y ⟨j, h⟩ else 0) = 0 := by
        unfold splitSaddle
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ isFlatCoord k (⟨2 * i.1 + 1, by omega⟩ : Fin n) := by
          unfold isFlatCoord
          push Not
          exact ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [hnot, ↓reduceDIte, mul_zero]
      rw [hsaddle, mul_zero, add_zero, ← addChar_map_sum_eq_prod]
      congr 1
      have hsplit :
          (∑ j : Fin n, u j * (if h : isFlatCoord k j then y ⟨j, h⟩ else 0)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => isFlatCoord k j),
              u j * (if h : isFlatCoord k j then y ⟨j, h⟩ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_nbij (fun j : {j : Fin n // isFlatCoord k j} => j.1)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact ⟨⟨j, hj.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro j _; simp [j.2]
  have hprod_sum :
      (∑ y ∈ Fintype.piFinset allFiber,
          ∏ j : {j : Fin n // isFlatCoord k j}, ψ (u j.1 * y j)) =
        ∏ j : {j : Fin n // isFlatCoord k j}, ∑ z : TruncPoly F m, ψ (u j.1 * z) :=
    (Finset.prod_univ_sum (t := allFiber) (f := fun j z => ψ (u j.1 * z))).symm
  rw [hsum_flat, hprod_sum]
  have hfactor : ∀ j : {j : Fin n // isFlatCoord k j},
      (∑ z : TruncPoly F m, ψ (u j.1 * z)) =
        if u j.1 = 0 then (Fintype.card F ^ m : ℂ) else 0 := by
    intro j
    rw [(truncPoly_residueChar_nondegenerate F m hm).2 (u j.1), TruncPoly.card_truncPoly]
    norm_cast
  simp_rw [hfactor]
  split_ifs with hu
  · have hprod :
        (∏ j : {j : Fin n // isFlatCoord k j},
            if u j.1 = 0 then (Fintype.card F ^ m : ℂ) else 0) =
          (Fintype.card F ^ m : ℂ) ^ (n - k) := by
      have h1 : ∀ j : {j : Fin n // isFlatCoord k j},
          (if u j.1 = 0 then (Fintype.card F ^ m : ℂ) else 0) = (Fintype.card F ^ m : ℂ) :=
        fun j => by simp [hu j.1 j.2]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, card_isFlatCoord n k h2k]
    rw [hprod, norm_pow, Complex.norm_pow, Complex.norm_natCast]
  · push Not at hu
    rcases hu with ⟨j₀, hj₀_flat, hj₀_ne⟩
    have hzero :
        (∏ j : {j : Fin n // isFlatCoord k j},
            if u j.1 = 0 then (Fintype.card F ^ m : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀_flat⟩) (by simp [hj₀_ne])
    rw [hzero, norm_zero]

/-- Exact evaluation of `‖quadExtOp ψ (splitSaddle n k h2k) (gFlatCap ... τ) (u, w)‖`. -/
theorem quadExtOp_splitSaddle_gFlat_cap_eval
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (n k : ℕ) (h2k : 2 * k ≤ n) {b : ℕ} (hb : b ≤ m)
    (τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b)
    (u : Fin n → TruncPoly F m) (w : TruncPoly F m) :
    ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
        (gFlatCap n k h2k hb τ) (u, w)‖ =
      if ∀ j : Fin n, isFlatCoord k j → u j ∈ truncPolyIdeal F m (m - b) then
        ((Fintype.card F ^ (m - b) : ℝ) ^ (n - k))
      else 0 := by
  set ψ := truncPolyResidueChar F m hm
  set fiber : {j : Fin n // isFlatCoord k j} → Finset (TruncPoly F m) :=
    fun j => Finset.univ.filter (fun z : TruncPoly F m => truncMap hb z = τ j)
  have hsum_flat :
      quadExtOp ψ (splitSaddle n k h2k) (gFlatCap n k h2k hb τ) (u, w) =
        ∑ y ∈ Fintype.piFinset fiber,
          ∏ j : {j : Fin n // isFlatCoord k j}, ψ (u j.1 * y j) := by
    unfold quadExtOp gFlatCap
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij
      (fun (y : {j : Fin n // isFlatCoord k j} → TruncPoly F m) (j : Fin n) =>
        if h : isFlatCoord k j then y ⟨j, h⟩ else 0)
      ?_ ?_ ?_ ?_
    · intro y hy
      rw [Fintype.mem_piFinset] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hnot : ¬ isFlatCoord k (⟨2 * i.1 + 1, by omega⟩ : Fin n) := by
          unfold isFlatCoord
          push Not
          exact ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [hnot, ↓reduceDIte]
      · simp only [j.2, ↓reduceDIte]
        have hj := hy j
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
    · intro y₁ _ y₂ _ heq
      funext ⟨j, hj⟩
      have h := congrFun heq j
      simpa [hj] using h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨fun j => x j.1, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.2 j
      · funext j
        dsimp only
        split_ifs with hj
        · rfl
        · unfold isFlatCoord at hj
          push Not at hj
          have hlt : j.1 / 2 < k := by omega
          have hj_eq : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]
          exact (hx.1 ⟨j.1 / 2, hlt⟩).symm
    · intro y _
      have hsaddle :
          splitSaddle n k h2k
            (fun j : Fin n => if h : isFlatCoord k j then y ⟨j, h⟩ else 0) = 0 := by
        unfold splitSaddle
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ isFlatCoord k (⟨2 * i.1 + 1, by omega⟩ : Fin n) := by
          unfold isFlatCoord
          push Not
          exact ⟨by dsimp; omega, by dsimp; omega⟩
        simp only [hnot, ↓reduceDIte, mul_zero]
      rw [hsaddle, mul_zero, add_zero, ← addChar_map_sum_eq_prod]
      congr 1
      have hsplit :
          (∑ j : Fin n, u j * (if h : isFlatCoord k j then y ⟨j, h⟩ else 0)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => isFlatCoord k j),
              u j * (if h : isFlatCoord k j then y ⟨j, h⟩ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_nbij (fun j : {j : Fin n // isFlatCoord k j} => j.1)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact ⟨⟨j, hj.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro j _; simp [j.2]
  have hprod_sum :
      (∑ y ∈ Fintype.piFinset fiber,
          ∏ j : {j : Fin n // isFlatCoord k j}, ψ (u j.1 * y j)) =
        ∏ j : {j : Fin n // isFlatCoord k j}, ∑ z ∈ fiber j, ψ (u j.1 * z) :=
    (Finset.prod_univ_sum (t := fiber) (f := fun j z => ψ (u j.1 * z))).symm
  rw [hsum_flat, hprod_sum, norm_prod]
  have hfactor : ∀ j : {j : Fin n // isFlatCoord k j},
      ‖∑ z ∈ fiber j, ψ (u j.1 * z)‖ =
        if u j.1 ∈ truncPolyIdeal F m (m - b) then (Fintype.card F ^ (m - b) : ℝ) else 0 :=
    fun j => norm_sum_truncPolyResidueChar_fiber F hm hb (τ j) (u j.1)
  simp_rw [hfactor]
  split_ifs with hu
  · have h1 : ∀ j : {j : Fin n // isFlatCoord k j},
        (if u j.1 ∈ truncPolyIdeal F m (m - b) then (Fintype.card F ^ (m - b) : ℝ) else 0) =
          (Fintype.card F ^ (m - b) : ℝ) := fun j => by
      split_ifs with h
      · rfl
      · exact absurd (hu j.1 j.2) h
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const, Finset.card_univ,
      card_isFlatCoord n k h2k]
  · push Not at hu
    rcases hu with ⟨j₀, hj₀_flat, hj₀_not⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀_flat⟩) ?_
    split_ifs with h
    · exact absurd h hj₀_not
    · rfl

/-- Discrete `L^r` norm of an extension operator on `(TruncPoly F m)^n × TruncPoly F m`. -/
noncomputable def extLrNorm {F : Type*} [CommRing F] [Fintype F] {n m : ℕ}
    (E : ((Fin n → TruncPoly F m) × TruncPoly F m) → ℂ) (r : ℝ) : ℝ :=
  (∑ p : (Fin n → TruncPoly F m) × TruncPoly F m, ‖E p‖ ^ r) ^ (1 / r : ℝ)

/-- Exact support cardinality for `quadExtOp ψ (splitSaddle n k h2k) gFlat`. -/
private lemma card_support_gFlat (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (n k : ℕ) (h2k : 2 * k ≤ n) :
    (Finset.univ.filter fun p : (Fin n → TruncPoly F m) × TruncPoly F m =>
        ∀ j : Fin n, isFlatCoord k j → p.1 j = 0).card =
      (Fintype.card F ^ m) ^ (k + 1) := by
  let e : {p : (Fin n → TruncPoly F m) × TruncPoly F m //
      ∀ j : Fin n, isFlatCoord k j → p.1 j = 0} ≃
      ({j : Fin n // ¬ isFlatCoord k j} → TruncPoly F m) × TruncPoly F m :=
    { toFun := fun p => (fun j => p.1.1 j.1, p.1.2)
      invFun := fun q =>
        ⟨(fun j => if h : isFlatCoord k j then 0 else q.1 ⟨j, h⟩, q.2),
          fun j hj => by simp [hj]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · funext j
          dsimp only
          split_ifs with h
          · exact (p.2 j h).symm
          · rfl
        · rfl
      right_inv := fun q => by
        ext j
        · dsimp only
          simp [j.2]
        · rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    card_not_isFlatCoord n k h2k, TruncPoly.card_truncPoly, pow_succ]

/-- Exact support cardinality for `quadExtOp ψ (splitSaddle n k h2k) (gFlatCap ... τ)`. -/
private lemma card_support_gFlatCap (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {m b : ℕ} (hb : b ≤ m) (n k : ℕ) (h2k : 2 * k ≤ n) :
    (Finset.univ.filter fun p : (Fin n → TruncPoly F m) × TruncPoly F m =>
        ∀ j : Fin n, isFlatCoord k j → p.1 j ∈ truncPolyIdeal F m (m - b)).card =
      (Fintype.card F ^ b) ^ (n - k) * (Fintype.card F ^ m) ^ (k + 1) := by
  let e : {p : (Fin n → TruncPoly F m) × TruncPoly F m //
      ∀ j : Fin n, isFlatCoord k j → p.1 j ∈ truncPolyIdeal F m (m - b)} ≃
      ({j : Fin n // isFlatCoord k j} →
          {a : TruncPoly F m // a ∈ truncPolyIdeal F m (m - b)}) ×
        (({j : Fin n // ¬ isFlatCoord k j} → TruncPoly F m) × TruncPoly F m) :=
    { toFun := fun p => (fun j => ⟨p.1.1 j.1, p.2 j.1 j.2⟩, (fun j => p.1.1 j.1, p.1.2))
      invFun := fun q =>
        ⟨(fun j => if h : isFlatCoord k j then (q.1 ⟨j, h⟩).1 else q.2.1 ⟨j, h⟩, q.2.2),
          fun j hj => by simp only [hj, ↓reduceDIte]; exact (q.1 ⟨j, hj⟩).2⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext j
        · dsimp only
          split_ifs with h <;> rfl
        · rfl
      right_inv := fun q => by
        rcases q with ⟨q1, q2, w⟩
        ext j
        · dsimp only
          simp [j.2]
        · dsimp only
          simp [j.2]
        · rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, card_isFlatCoord n k h2k, card_not_isFlatCoord n k h2k,
    card_truncPolyIdeal F (Nat.sub_le m b), TruncPoly.card_truncPoly, Nat.sub_sub_self hb,
    pow_succ]

/-- Exact `L^r` norm of `quadExtOp ψ (splitSaddle n k h2k) gFlat` for any `r > 0`. -/
lemma extLrNorm_splitSaddle_gFlat
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (n k : ℕ) (h2k : 2 * k ≤ n) {r : ℝ} (hr : 0 < r) :
    extLrNorm (quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k) (gFlat n k h2k)) r =
      (((Fintype.card F : ℝ) ^ m) ^ (k + 1)) ^ (1 / r : ℝ) *
        ((Fintype.card F : ℝ) ^ m) ^ (n - k) := by
  unfold extLrNorm
  have hsum :
      (∑ x : (Fin n → TruncPoly F m) × TruncPoly F m,
          ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k) (gFlat n k h2k) x‖ ^ r) =
        (((Fintype.card F : ℝ) ^ m) ^ (k + 1)) * (((Fintype.card F : ℝ) ^ m) ^ (n - k)) ^ r := by
    have hpt : ∀ x : (Fin n → TruncPoly F m) × TruncPoly F m,
        ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k) (gFlat n k h2k) x‖ ^ r =
          if ∀ j : Fin n, isFlatCoord k j → x.1 j = 0 then
            (((Fintype.card F : ℝ) ^ m) ^ (n - k)) ^ r
          else 0 := by
      intro x
      rw [quadExtOp_splitSaddle_gFlat_eval F hm n k h2k x.1 x.2]
      split_ifs
      · rfl
      · exact Real.zero_rpow hr.ne'
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_support_gFlat F n k h2k]
    push_cast
    rfl
  rw [hsum]
  have hA : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ m) ^ (k + 1) := by positivity
  have hB : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ m) ^ (n - k) := by positivity
  rw [Real.mul_rpow hA (Real.rpow_nonneg hB r), ← Real.rpow_mul hB,
    mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Exact `L^r` norm of `quadExtOp ψ (splitSaddle n k h2k) (gFlatCap ... τ)` for any `r > 0`. -/
lemma extLrNorm_splitSaddle_gFlatCap
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m b : ℕ} (hm : 0 < m) (hb : b ≤ m)
    (n k : ℕ) (h2k : 2 * k ≤ n)
    (τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b)
    {r : ℝ} (hr : 0 < r) :
    extLrNorm (quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
        (gFlatCap n k h2k hb τ)) r =
      (((Fintype.card F : ℝ) ^ b) ^ (n - k)) ^ (1 / r : ℝ) *
        (((Fintype.card F : ℝ) ^ m) ^ (k + 1)) ^ (1 / r : ℝ) *
        ((Fintype.card F : ℝ) ^ (m - b)) ^ (n - k) := by
  unfold extLrNorm
  have hsum :
      (∑ x : (Fin n → TruncPoly F m) × TruncPoly F m,
          ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
              (gFlatCap n k h2k hb τ) x‖ ^ r) =
        (((Fintype.card F : ℝ) ^ b) ^ (n - k) * ((Fintype.card F : ℝ) ^ m) ^ (k + 1)) *
          (((Fintype.card F : ℝ) ^ (m - b)) ^ (n - k)) ^ r := by
    have hpt : ∀ x : (Fin n → TruncPoly F m) × TruncPoly F m,
        ‖quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
            (gFlatCap n k h2k hb τ) x‖ ^ r =
          if ∀ j : Fin n, isFlatCoord k j → x.1 j ∈ truncPolyIdeal F m (m - b) then
            (((Fintype.card F : ℝ) ^ (m - b)) ^ (n - k)) ^ r
          else 0 := by
      intro x
      rw [quadExtOp_splitSaddle_gFlat_cap_eval F hm n k h2k hb τ x.1 x.2]
      split_ifs
      · rfl
      · exact Real.zero_rpow hr.ne'
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_support_gFlatCap F hb n k h2k]
    push_cast
    rfl
  rw [hsum]
  have hA1 : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ b) ^ (n - k) := by positivity
  have hA2 : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ m) ^ (k + 1) := by positivity
  have hB : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ (m - b)) ^ (n - k) := by positivity
  rw [Real.mul_rpow (mul_nonneg hA1 hA2) (Real.rpow_nonneg hB r),
    Real.mul_rpow hA1 hA2, ← Real.rpow_mul hB, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- **Theorem 1.2(b) (Exact Constant-1 `ℓ² L^r` Breakdown for General `(n, k)` Char-2 Quadrics)**:
For ANY `Q(x) = ∑ c_i x_i^2 + splitSaddle n k h2k x` in characteristic 2, any precision `m > 0`,
any cap precision `b ≤ m`, and any `r > 0`, the global `L^r` norm of `gFlat` exceeds the `ℓ² L^r`
cap norm over the `(q^b)^(n-k)` active precision-`b` caps by the exact factor
`(q^b)^((n - k) * (1 / 2 - 1 / r))` with constant `1`. -/
theorem char2_quadric_l2Lr_exact_blowup
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {n k m b : ℕ} (hm : 0 < m) (h2k : 2 * k ≤ n) (hb : b ≤ m)
    (c : Fin n → TruncPoly F m) {r : ℝ} (hr : 0 < r) :
    let Q : (Fin n → TruncPoly F m) → TruncPoly F m :=
      fun x => (∑ i : Fin n, c i * (x i) ^ 2) + splitSaddle n k h2k x
    extLrNorm (quadExtOp (truncPolyResidueChar F m hm) Q (gFlat n k h2k)) r =
      ((Fintype.card F : ℝ) ^ b) ^ (((n - k : ℕ) : ℝ) * (1 / 2 - 1 / r)) *
        (∑ τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b,
          (extLrNorm (quadExtOp (truncPolyResidueChar F m hm) Q
              (gFlatCap n k h2k hb τ)) r) ^ 2) ^ (1 / 2 : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Q
  have hlhs :
      extLrNorm (quadExtOp (truncPolyResidueChar F m hm) Q (gFlat n k h2k)) r =
        extLrNorm (quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
          (gFlat n k h2k)) r := by
    unfold extLrNorm
    rw [char2_quadric_Lr_isometry F hm c (splitSaddle n k h2k) (gFlat n k h2k) r]
  have hrhs_cap : ∀ τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b,
      extLrNorm (quadExtOp (truncPolyResidueChar F m hm) Q (gFlatCap n k h2k hb τ)) r =
        extLrNorm (quadExtOp (truncPolyResidueChar F m hm) (splitSaddle n k h2k)
          (gFlatCap n k h2k hb τ)) r := by
    intro τ
    unfold extLrNorm
    rw [char2_quadric_Lr_isometry F hm c (splitSaddle n k h2k) (gFlatCap n k h2k hb τ) r]
  rw [hlhs]
  simp_rw [hrhs_cap, extLrNorm_splitSaddle_gFlatCap F hm hb n k h2k _ hr]
  rw [extLrNorm_splitSaddle_gFlat F hm n k h2k hr]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqb_pos : 0 < q ^ b := pow_pos hq_pos b
  set C : ℝ := ((q ^ b) ^ (n - k)) ^ (1 / r : ℝ) *
    ((q ^ m) ^ (k + 1)) ^ (1 / r : ℝ) * (q ^ (m - b)) ^ (n - k)
  have hC_nn : 0 ≤ C := by positivity
  have hcard_τ :
      (Fintype.card ({j : Fin n // isFlatCoord k j} → TruncPoly F b) : ℝ) =
        (q ^ b) ^ (n - k) := by
    rw [Fintype.card_fun, card_isFlatCoord n k h2k, TruncPoly.card_truncPoly]
    push_cast
    rfl
  have hsum_τ :
      (∑ _τ : {j : Fin n // isFlatCoord k j} → TruncPoly F b, C ^ 2) ^ (1 / 2 : ℝ) =
        ((q ^ b) ^ (n - k)) ^ (1 / 2 : ℝ) * C := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_τ,
      Real.mul_rpow (pow_nonneg hqb_pos.le _) (sq_nonneg C),
      ← Real.rpow_natCast C 2, ← Real.rpow_mul hC_nn]
    norm_num
  rw [hsum_τ]
  have hpow_combine :
      (q ^ b) ^ (((n - k : ℕ) : ℝ) * (1 / 2 - 1 / r)) *
          ((q ^ b) ^ (n - k)) ^ (1 / 2 : ℝ) *
          ((q ^ b) ^ (n - k)) ^ (1 / r : ℝ) =
        (q ^ b) ^ (n - k) := by
    rw [← Real.rpow_natCast (q ^ b) (n - k),
      ← Real.rpow_mul hqb_pos.le, ← Real.rpow_mul hqb_pos.le,
      ← Real.rpow_add hqb_pos, ← Real.rpow_add hqb_pos]
    congr 1
    ring
  have hqm : (q ^ b) ^ (n - k) * (q ^ (m - b)) ^ (n - k) = (q ^ m) ^ (n - k) := by
    rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hb]
  calc
    ((q ^ m) ^ (k + 1)) ^ (1 / r : ℝ) * (q ^ m) ^ (n - k)
        = ((q ^ m) ^ (k + 1)) ^ (1 / r : ℝ) * ((q ^ b) ^ (n - k) * (q ^ (m - b)) ^ (n - k)) := by
            rw [hqm]
    _ = ((q ^ b) ^ (n - k)) * ((q ^ m) ^ (k + 1)) ^ (1 / r : ℝ) * (q ^ (m - b)) ^ (n - k) := by
            ring
    _ = ((q ^ b) ^ (((n - k : ℕ) : ℝ) * (1 / 2 - 1 / r)) *
          ((q ^ b) ^ (n - k)) ^ (1 / 2 : ℝ) *
          ((q ^ b) ^ (n - k)) ^ (1 / r : ℝ)) *
          ((q ^ m) ^ (k + 1)) ^ (1 / r : ℝ) * (q ^ (m - b)) ^ (n - k) := by
            rw [hpow_combine]
    _ = (q ^ b) ^ (((n - k : ℕ) : ℝ) * (1 / 2 - 1 / r)) *
          (((q ^ b) ^ (n - k)) ^ (1 / 2 : ℝ) * C) := by
            dsimp [C]; ring

/-- Helper: `artinSchreierQuad α (x 0) (x 1)` equals the diagonal-square plus rank-2 split
saddle form `∑ i, ![1, α] i * (x i)^2 + splitSaddle 2 1 _ x`. -/
private lemma artinSchreierQuad_eq_diag_add_splitSaddle
    {F : Type*} [CommRing F] {m : ℕ} (α : TruncPoly F m) :
    (fun x : Fin 2 → TruncPoly F m => artinSchreierQuad α (x 0) (x 1)) =
      (fun x : Fin 2 → TruncPoly F m =>
        (∑ i : Fin 2, (![1, α] : Fin 2 → TruncPoly F m) i * (x i) ^ 2) +
          splitSaddle 2 1 (by omega) x) := by
  funext x
  simp only [artinSchreierQuad, splitSaddle, Fin.sum_univ_two, Fin.sum_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.val_zero, mul_zero, zero_add]
  change x 0 ^ 2 + x 0 * x 1 + α * x 1 ^ 2 = x 0 ^ 2 + α * x 1 ^ 2 + x 0 * x 1
  ring

/-- **Theorem 1.2(c) (`R^{1/8}` Canonical-Cap Breakdown for the Artin--Schreier Paraboloid)**:
At `n = 2, k = 1, m = 2 * N, b = N, r = 4` (scale `R = q^{2N}`, canonical caps of side
`R^{-1/2} = q^{-N}`), the strictly anisotropic Artin--Schreier paraboloid
`Q(x, y) = x^2 + x * y + α * y^2` exhibits exact constant-1 `ℓ² L^4` blowup `R^{1/8}`. -/
theorem char2_artinSchreier_paraboloid_R_one_eighth
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {N : ℕ} (hN : 0 < N) (α : TruncPoly F (2 * N)) :
    let Q : (Fin 2 → TruncPoly F (2 * N)) → TruncPoly F (2 * N) :=
      fun x => artinSchreierQuad α (x 0) (x 1)
    extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
        (gFlat 2 1 (by omega))) 4 =
      ((Fintype.card F : ℝ) ^ (2 * N)) ^ (1 / 8 : ℝ) *
        (∑ τ : {j : Fin 2 // isFlatCoord 1 j} → TruncPoly F N,
          (extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
              (gFlatCap 2 1 (by omega) (by omega : N ≤ 2 * N) τ)) 4) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmain := char2_quadric_l2Lr_exact_blowup F (n := 2) (k := 1) (m := 2 * N) (b := N)
    (by omega) (by omega) (by omega) (![1, α] : Fin 2 → TruncPoly F (2 * N)) (r := 4)
    (by norm_num)
  rw [← artinSchreierQuad_eq_diag_add_splitSaddle α] at hmain
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  have hfac :
      ((Fintype.card F : ℝ) ^ N) ^ (((2 - 1 : ℕ) : ℝ) * (1 / 2 - 1 / 4)) =
        ((Fintype.card F : ℝ) ^ (2 * N)) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) N,
      ← Real.rpow_natCast (Fintype.card F : ℝ) (2 * N),
      ← Real.rpow_mul hq_nn, ← Real.rpow_mul hq_nn]
    congr 1
    push_cast
    ring
  simpa only [hfac] using hmain

/-- **Theorem 1.2(c) (`R^{1/4}` Small-Cap Breakdown for the Artin--Schreier Paraboloid)**:
At `n = 2, k = 1, m = 2 * N, b = 2 * N, r = 4` (scale `R = q^{2N}`, point-scale caps of side
`R^{-1} = q^{-2N}`), the Artin--Schreier paraboloid exhibits exact constant-1 `ℓ² L^4` blowup
`R^{1/4}`. -/
theorem char2_artinSchreier_paraboloid_smallcap_R_one_fourth
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {N : ℕ} (hN : 0 < N) (α : TruncPoly F (2 * N)) :
    let Q : (Fin 2 → TruncPoly F (2 * N)) → TruncPoly F (2 * N) :=
      fun x => artinSchreierQuad α (x 0) (x 1)
    extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
        (gFlat 2 1 (by omega))) 4 =
      ((Fintype.card F : ℝ) ^ (2 * N)) ^ (1 / 4 : ℝ) *
        (∑ τ : {j : Fin 2 // isFlatCoord 1 j} → TruncPoly F (2 * N),
          (extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
              (gFlatCap 2 1 (by omega) le_rfl τ)) 4) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmain := char2_quadric_l2Lr_exact_blowup F (n := 2) (k := 1) (m := 2 * N) (b := 2 * N)
    (by omega) (by omega) le_rfl (![1, α] : Fin 2 → TruncPoly F (2 * N)) (r := 4)
    (by norm_num)
  rw [← artinSchreierQuad_eq_diag_add_splitSaddle α] at hmain
  have hexp : (((2 - 1 : ℕ) : ℝ) * (1 / 2 - 1 / 4 : ℝ)) = (1 / 4 : ℝ) := by norm_num
  simpa only [hexp] using hmain

/-- **Theorem 1.2(b) (`R^{1/4}` Canonical-Cap Breakdown for the Additive Paraboloid)**:
At `n = 2, k = 0, m = 2 * N, b = N, r = 4`, the purely diagonal additive paraboloid
`Q(x, y) = x^2 + y^2` in characteristic 2 exhibits exact constant-1 `ℓ² L^4` blowup `R^{1/4}`. -/
theorem char2_additive_paraboloid_R_one_fourth
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {N : ℕ} (hN : 0 < N) :
    let Q : (Fin 2 → TruncPoly F (2 * N)) → TruncPoly F (2 * N) :=
      fun x => (x 0) ^ 2 + (x 1) ^ 2
    extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
        (gFlat 2 0 (by omega))) 4 =
      ((Fintype.card F : ℝ) ^ (2 * N)) ^ (1 / 4 : ℝ) *
        (∑ τ : {j : Fin 2 // isFlatCoord 0 j} → TruncPoly F N,
          (extLrNorm (quadExtOp (truncPolyResidueChar F (2 * N) (by omega)) Q
              (gFlatCap 2 0 (by omega) (by omega : N ≤ 2 * N) τ)) 4) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmain := char2_quadric_l2Lr_exact_blowup F (n := 2) (k := 0) (m := 2 * N) (b := N)
    (by omega) (by omega) (by omega) (![1, 1] : Fin 2 → TruncPoly F (2 * N)) (r := 4)
    (by norm_num)
  have hQ :
      (fun x : Fin 2 → TruncPoly F (2 * N) =>
        (∑ i : Fin 2, (![1, 1] : Fin 2 → TruncPoly F (2 * N)) i * (x i) ^ 2) +
          splitSaddle 2 0 (by omega) x) =
      (fun x : Fin 2 → TruncPoly F (2 * N) => (x 0) ^ 2 + (x 1) ^ 2) := by
    funext x
    simp [splitSaddle, Fin.sum_univ_two]
  rw [hQ] at hmain
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  have hfac :
      ((Fintype.card F : ℝ) ^ N) ^ (((2 - 0 : ℕ) : ℝ) * (1 / 2 - 1 / 4)) =
        ((Fintype.card F : ℝ) ^ (2 * N)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) N,
      ← Real.rpow_natCast (Fintype.card F : ℝ) (2 * N),
      ← Real.rpow_mul hq_nn, ← Real.rpow_mul hq_nn]
    congr 1
    push_cast
    ring
  simpa only [hfac] using hmain

end SplitSaddleBlowup

end CharpPontryaginDecoupling
