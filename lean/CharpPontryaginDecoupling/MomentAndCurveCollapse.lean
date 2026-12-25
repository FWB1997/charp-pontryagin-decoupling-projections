module

public import CharpPontryaginDecoupling.CartierShear
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Moment Curve & Plane Curve Constant-1 Decoupling Collapse in Characteristic `p`

This module formalizes Theorem 1.3(a), (b)(i), and (c)(iii) of the characteristic-`p`
Pontryagin decoupling theory over `TruncPoly F M ≅ 𝔽_q[t] / (t^M)`:

1. **Finite-Ring Moment Curve Extension Operator & All-`p ≤ d` Collapse (Theorem 1.3(a))**:
   - `momentExtOp`, `jRed`, `jKill`, `dRed`, `sKill`, `redMomentExtOp`.
   - `dRed_add_sKill_eq`, `p_le_sKill`.
   - `momentCurve_global_cartier_reduction` (global Cartier reduction killing all `p ∣ j`).
   - `momentCurve_all_p_le_d_l2Lr_collapse` and `momentCurve_critical_collapse_p_le_d`.
2. **Universal `p = 2, d = 2` Plane-Curve Collapse (Theorem 1.3(b)(i))**:
   - `char2_plane_curve_reg_l2Lr_collapse` (every regular analytic curve at `L = 2 M0, N = 3 M0, M = 6 M0`).
   - `char2_frob_curve_s2_s4_l2L6_collapse` (`D^{(1)} γ = 0` prototype `γ(s) = (s^2, s^4)`).
3. **Non-Additive Family `γ_{2,p}(s) = (s, s^{p+1})` & Char-3 `(s, s^4)` Collapse (Theorem 1.3(c)(iii))**:
   - `gamma2p_all_basepoints_l2Lr_collapse` (all primes `p ≥ 3`, all basepoints `s₀`).
   - `char3_s_s4_all_basepoints_l2L6_collapse` (specialization to `p = 3, r = 6`).
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct CharpSumProduct.FiniteRingHarmonic

namespace CharpPontryaginDecoupling

section TruncPolyShiftAndBalls

/-- The monomial `t^k` in `TruncPoly F M` (which is `0` when `k ≥ M`). -/
def tPow (F : Type*) [Zero F] [One F] (M k : ℕ) : TruncPoly F M :=
  ⟨fun j => if j.1 = k then 1 else 0⟩

@[simp] lemma tPow_coeff (F : Type*) [Zero F] [One F] (M k : ℕ) (j : Fin M) :
    (tPow F M k).coeff j = if j.1 = k then 1 else 0 := rfl

lemma tPow_zero (F : Type*) [Zero F] [One F] (M : ℕ) :
    tPow F M 0 = 1 := rfl

lemma tPow_eq_zero_of_ge (F : Type*) [Zero F] [One F] {M k : ℕ} (hk : M ≤ k) :
    tPow F M k = 0 := by
  ext j
  have hne : j.1 ≠ k := Nat.ne_of_lt (lt_of_lt_of_le j.2 hk)
  simp [tPow_coeff, hne]

lemma tPow_mul_coeff {F : Type*} [CommRing F] {M : ℕ} (k : ℕ) (a : TruncPoly F M) (j : Fin M) :
    (tPow F M k * a).coeff j =
      if h : k ≤ j.1 then a.coeff ⟨j.1 - k, by omega⟩ else 0 := by
  rw [TruncPoly.mul_coeff]
  by_cases hkj : k ≤ j.1
  · simp only [hkj, ↓reduceDIte]
    have hk_lt : k < M := lt_of_le_of_lt hkj j.2
    let u₀ : Fin M := ⟨k, hk_lt⟩
    let v₀ : Fin M := ⟨j.1 - k, by omega⟩
    rw [Finset.sum_eq_single u₀]
    · rw [Finset.sum_eq_single v₀]
      · have hsum : u₀.1 + v₀.1 = j.1 := by dsimp [u₀, v₀]; omega
        simp [u₀, v₀, hsum]
      · intro v _ hv
        have hne : u₀.1 + v.1 ≠ j.1 := by
          intro hsum
          apply hv
          apply Fin.ext
          dsimp [u₀, v₀] at hsum ⊢
          omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hu_ne : u.1 ≠ k := fun h => hu (Fin.ext h)
      simp [tPow_coeff, hu_ne]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  · simp only [hkj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hsum
    · have hu_ne : u.1 ≠ k := by omega
      simp [tPow_coeff, hu_ne]
    · rfl

lemma tPow_add {F : Type*} [CommRing F] {M : ℕ} (a b : ℕ) :
    tPow F M (a + b) = tPow F M a * tPow F M b := by
  ext j
  rw [tPow_coeff, tPow_mul_coeff]
  by_cases ha : a ≤ j.1
  · simp only [ha, ↓reduceDIte, tPow_coeff]
    have hiff : j.1 = a + b ↔ j.1 - a = b := by omega
    simp [hiff]
  · simp only [ha, ↓reduceDIte]
    have hne : j.1 ≠ a + b := by omega
    simp [hne]

lemma tPow_pow {F : Type*} [CommRing F] {M : ℕ} (a n : ℕ) :
    (tPow F M a) ^ n = tPow F M (n * a) := by
  induction n with
  | zero => simp [tPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← tPow_add, Nat.succ_mul]

lemma tPow_mul_mem_ideal {F : Type*} [CommRing F] {M : ℕ} (k : ℕ) (a : TruncPoly F M) :
    tPow F M k * a ∈ truncPolyIdeal F M k := by
  intro j hj
  rw [tPow_mul_coeff]
  have hnot : ¬ k ≤ j.1 := not_le.mpr hj
  simp [hnot]

/-- Shift-down division by `t^r` on `TruncPoly F M`: right inverse to `tPow F M r * ·` on
`truncPolyIdeal F M r`. -/
def divTPow (F : Type*) [Zero F] (M r : ℕ) (z : TruncPoly F M) : TruncPoly F M :=
  ⟨fun j => if h : j.1 + r < M then z.coeff ⟨j.1 + r, h⟩ else 0⟩

lemma tPow_mul_divTPow {F : Type*} [CommRing F] {M r : ℕ} {z : TruncPoly F M}
    (hz : z ∈ truncPolyIdeal F M r) :
    tPow F M r * divTPow F M r z = z := by
  ext j
  rw [tPow_mul_coeff]
  by_cases h : r ≤ j.1
  · simp only [h, ↓reduceDIte, divTPow]
    have hlt : j.1 - r + r < M := by have := j.2; omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp
    omega
  · simp only [h, ↓reduceDIte]
    exact (hz j (not_le.mp h)).symm

lemma mul_tPow_eq_zero_iff_mem_ideal {F : Type*} [CommRing F] {M k : ℕ} (hk : k ≤ M)
    (a : TruncPoly F M) :
    a * tPow F M k = 0 ↔ a ∈ truncPolyIdeal F M (M - k) := by
  rw [mul_comm]
  constructor
  · intro h j hj
    have hjk : j.1 + k < M := by omega
    have hcoeff : (tPow F M k * a).coeff ⟨j.1 + k, hjk⟩ = 0 := by rw [h]; rfl
    rw [tPow_mul_coeff] at hcoeff
    have hle : k ≤ j.1 + k := Nat.le_add_left k j.1
    simp only [hle, ↓reduceDIte] at hcoeff
    have hidx : (⟨j.1 + k - k, by omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
    rwa [hidx] at hcoeff
  · intro ha
    ext j
    rw [tPow_mul_coeff, TruncPoly.zero_coeff]
    split_ifs with h
    · exact ha ⟨j.1 - k, by omega⟩ (by dsimp; have := j.2; omega)
    · rfl

/-- Zero-padded embedding `TruncPoly F N → TruncPoly F M`. -/
def liftTrunc {F : Type*} [Zero F] (N M : ℕ) (a : TruncPoly F N) :
    TruncPoly F M :=
  ⟨fun j => if h : j.1 < N then a.coeff ⟨j.1, h⟩ else 0⟩

@[simp] lemma liftTrunc_coeff {F : Type*} [Zero F] {N M : ℕ}
    (a : TruncPoly F N) (j : Fin M) :
    (liftTrunc N M a).coeff j = if h : j.1 < N then a.coeff ⟨j.1, h⟩ else 0 := rfl

lemma truncMap_liftTrunc {F : Type*} [Zero F] {N M : ℕ} (hNM : N ≤ M) (a : TruncPoly F N) :
    truncMap hNM (liftTrunc N M a) = a := by
  ext j
  simp [truncMap_coeff, liftTrunc_coeff, j.2]

/-- Split `TruncPoly F M` into low coefficients (`< M - k`) and high coefficients (`≥ M - k`). -/
def truncPolySplitEquiv (F : Type*) {M k : ℕ} (hk : k ≤ M) :
    TruncPoly F M ≃ TruncPoly F (M - k) × TruncPoly F k where
  toFun u :=
    (⟨fun j => u.coeff ⟨j.1, by omega⟩⟩,
     ⟨fun j => u.coeff ⟨M - k + j.1, by omega⟩⟩)
  invFun p :=
    ⟨fun j =>
      if h : j.1 < M - k then p.1.coeff ⟨j.1, h⟩
      else p.2.coeff ⟨j.1 - (M - k), by have := j.2; omega⟩⟩
  left_inv u := by
    ext j
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    ext j
    · dsimp only
      have hj : j.1 < M - k := j.2
      simp [hj]
    · dsimp only
      have hnot : ¬ M - k + j.1 < M - k := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Equivalence between `TruncPoly F (M - k)` and the ideal `{z : TruncPoly F M // z ∈ t^k R_M}`. -/
def truncPolyIdealEquiv (F : Type*) [CommRing F] {M k : ℕ} (hk : k ≤ M) :
    TruncPoly F (M - k) ≃ {z : TruncPoly F M // z ∈ truncPolyIdeal F M k} where
  toFun u := ⟨tPow F M k * liftTrunc (M - k) M u, tPow_mul_mem_ideal k _⟩
  invFun z := ⟨fun j => z.1.coeff ⟨k + j.1, by have := j.2; omega⟩⟩
  left_inv u := by
    ext j
    dsimp only
    rw [tPow_mul_coeff]
    have hle : k ≤ k + j.1 := Nat.le_add_right k j.1
    simp only [hle, ↓reduceDIte, liftTrunc_coeff]
    have hlt : k + j.1 - k < M - k := by have := j.2; omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp
    omega
  right_inv z := by
    apply Subtype.ext
    ext j
    dsimp only
    rw [tPow_mul_coeff]
    by_cases h : k ≤ j.1
    · simp only [h, ↓reduceDIte, liftTrunc_coeff]
      have hlt : j.1 - k < M - k := by have := j.2; omega
      simp only [hlt, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · simp only [h, ↓reduceDIte]
      exact (z.2 j (not_le.mp h)).symm

/-- `TruncPoly F M` decomposed into the image of `u ↦ t^k * u` and the `k`-dimensional fiber. -/
def truncPolyMulTPowEquiv (F : Type*) [CommRing F] {M k : ℕ} (hk : k ≤ M) :
    TruncPoly F M ≃ {z : TruncPoly F M // z ∈ truncPolyIdeal F M k} × TruncPoly F k :=
  (truncPolySplitEquiv F hk).trans
    (Equiv.prodCongr (truncPolyIdealEquiv F hk) (Equiv.refl _))

lemma tPow_mul_eq_fst_equiv {F : Type*} [CommRing F] {M k : ℕ} (hk : k ≤ M)
    (u : TruncPoly F M) :
    tPow F M k * u = (truncPolyMulTPowEquiv F hk u).1.1 := by
  ext j
  change (tPow F M k * u).coeff j =
    (tPow F M k * liftTrunc (M - k) M (truncPolySplitEquiv F hk u).1).coeff j
  rw [tPow_mul_coeff, tPow_mul_coeff]
  split_ifs with h
  · rw [liftTrunc_coeff]
    have hlt : j.1 - k < M - k := by have := j.2; omega
    simp [hlt, truncPolySplitEquiv]
  · rfl

/-- The ideal `truncPolyIdeal F M k` as a `Finset`. -/
def truncPolyIdealFinset (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (M k : ℕ) :
    Finset (TruncPoly F M) :=
  Finset.univ.filter (fun z : TruncPoly F M => ∀ j : Fin M, j.1 < k → z.coeff j = 0)

@[simp] lemma mem_truncPolyIdealFinset {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M k : ℕ} {z : TruncPoly F M} :
    z ∈ truncPolyIdealFinset F M k ↔ z ∈ truncPolyIdeal F M k := by
  simp [truncPolyIdealFinset, truncPolyIdeal]

lemma card_truncPolyIdealFinset (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {M k : ℕ} (hk : k ≤ M) :
    (truncPolyIdealFinset F M k).card = Fintype.card F ^ (M - k) := by
  classical
  have h1 : (truncPolyIdealFinset F M k).card =
      Fintype.card {z : TruncPoly F M // z ∈ truncPolyIdeal F M k} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => mem_truncPolyIdealFinset)
  rw [h1, ← Fintype.card_congr (truncPolyIdealEquiv F hk), TruncPoly.card_truncPoly]

lemma sum_tPow_mul_nsmul {F α : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [AddCommMonoid α] {M k : ℕ} (hk : k ≤ M) (f : TruncPoly F M → α) :
    ∑ u : TruncPoly F M, f (tPow F M k * u) =
      (Fintype.card F ^ k) • ∑ z ∈ truncPolyIdealFinset F M k, f z := by
  classical
  have h1 :
      (∑ u : TruncPoly F M, f (tPow F M k * u)) =
        ∑ p : {z : TruncPoly F M // z ∈ truncPolyIdeal F M k} × TruncPoly F k, f p.1.1 := by
    refine Fintype.sum_equiv (truncPolyMulTPowEquiv F hk) _ _ fun u => ?_
    rw [tPow_mul_eq_fst_equiv hk u]
  rw [h1, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly]
  congr 1
  rw [← Finset.sum_coe_sort (truncPolyIdealFinset F M k)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => mem_truncPolyIdealFinset.symm)
    _ _ (fun _ => rfl)

lemma sum_tPow_mul_complex {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M k : ℕ} (hk : k ≤ M) (f : TruncPoly F M → ℂ) :
    ∑ u : TruncPoly F M, f (tPow F M k * u) =
      (Fintype.card F ^ k : ℂ) * ∑ z ∈ truncPolyIdealFinset F M k, f z := by
  rw [sum_tPow_mul_nsmul hk f, nsmul_eq_mul]
  push_cast
  rfl

lemma sum_tPow_mul_real {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M k : ℕ} (hk : k ≤ M) (f : TruncPoly F M → ℝ) :
    ∑ u : TruncPoly F M, f (tPow F M k * u) =
      (Fintype.card F ^ k : ℝ) * ∑ z ∈ truncPolyIdealFinset F M k, f z := by
  rw [sum_tPow_mul_nsmul hk f, nsmul_eq_mul]
  push_cast
  rfl

/-- Ultrametric ball `s₀ + t^L R_M` in `TruncPoly F M`. -/
def truncPolyBall (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (M L : ℕ)
    (s₀ : TruncPoly F M) : Finset (TruncPoly F M) :=
  Finset.univ.filter (fun s => ∀ j : Fin M, j.1 < L → (s - s₀).coeff j = 0)

@[simp] lemma mem_truncPolyBall {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M L : ℕ} {s₀ s : TruncPoly F M} :
    s ∈ truncPolyBall F M L s₀ ↔ s - s₀ ∈ truncPolyIdeal F M L := by
  simp [truncPolyBall, truncPolyIdeal]

/-- Cap `θ(s₀) = {s : TruncPoly F M | truncMap hNM s = s₀}` indexed by `s₀ : TruncPoly F N`. -/
def truncPolyCap (F : Type*) [Fintype F] [DecidableEq F] (M N : ℕ) (hNM : N ≤ M)
    (s₀ : TruncPoly F N) : Finset (TruncPoly F M) :=
  Finset.univ.filter (fun s => truncMap hNM s = s₀)

lemma truncPolyCap_eq_ball (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {M N : ℕ} (hNM : N ≤ M) (s₀ : TruncPoly F N) :
    truncPolyCap F M N hNM s₀ = truncPolyBall F M N (liftTrunc N M s₀) := by
  ext s
  simp only [truncPolyCap, Finset.mem_filter, Finset.mem_univ, true_and, mem_truncPolyBall]
  constructor
  · intro h j hj
    have hcoeff : (truncMap hNM s).coeff ⟨j.1, hj⟩ = s₀.coeff ⟨j.1, hj⟩ := by rw [h]
    simp only [TruncPoly.sub_coeff, liftTrunc_coeff, hj, ↓reduceDIte]
    rw [sub_eq_zero]
    simpa [truncMap_coeff] using hcoeff
  · intro h
    ext j
    have hj : j.1 < N := j.2
    have h0 := h ⟨j.1, lt_of_lt_of_le hj hNM⟩ hj
    simp only [TruncPoly.sub_coeff, liftTrunc_coeff, hj, ↓reduceDIte, sub_eq_zero] at h0
    simpa [truncMap_coeff] using h0

lemma sum_ball_eq_tPow_sum {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M L : ℕ} (hLM : L ≤ M) (s₀ : TruncPoly F M) (g : TruncPoly F M → ℂ) :
    ∑ u : TruncPoly F M, g (s₀ + tPow F M L * u) =
      (Fintype.card F ^ L : ℂ) * ∑ s ∈ truncPolyBall F M L s₀, g s := by
  rw [sum_tPow_mul_complex hLM (fun z => g (s₀ + z))]
  congr 1
  refine Finset.sum_nbij (fun z => s₀ + z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_truncPolyBall, add_sub_cancel_left]
    exact mem_truncPolyIdealFinset.mp hz
  · intro z₁ _ z₂ _ h
    exact add_left_cancel h
  · intro s hs
    refine ⟨s - s₀, ?_, add_sub_cancel s₀ s⟩
    exact mem_truncPolyIdealFinset.mpr (mem_truncPolyBall.mp hs)
  · intro z _
    rfl

lemma sum_residueChar_mul_tPow
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {M L : ℕ} (hm : 0 < M) (hLM : L ≤ M) (a : TruncPoly F M) :
    ∑ u : TruncPoly F M, truncPolyResidueChar F M hm (a * (tPow F M L * u)) =
      if a ∈ truncPolyIdealFinset F M (M - L) then (Fintype.card F ^ M : ℂ) else 0 := by
  have hnondeg := truncPoly_residueChar_nondegenerate F M hm
  have hsum :
      (∑ u : TruncPoly F M, truncPolyResidueChar F M hm (a * (tPow F M L * u))) =
        ∑ u : TruncPoly F M, truncPolyResidueChar F M hm ((a * tPow F M L) * u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc]
  rw [hsum, hnondeg.2 (a * tPow F M L), TruncPoly.card_truncPoly]
  have hiff : a * tPow F M L = 0 ↔ a ∈ truncPolyIdealFinset F M (M - L) := by
    rw [mul_tPow_eq_zero_iff_mem_ideal hLM a, ← mem_truncPolyIdealFinset]
  simp only [hiff]
  push_cast
  rfl

/-- Additive characters map finite sums to finite products. -/
private lemma addChar_map_sum {R ι : Type*} [AddCommMonoid R] (ψ : AddChar R ℂ)
    (s : Finset ι) (f : ι → R) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

end TruncPolyShiftAndBalls

section MomentCurveCollapse

/-- Finite-ring moment-curve extension operator on `TruncPoly F M`:
`E_S 1 (x) = ∑_{s ∈ S} ψ (∑_{j=1}^d x_j s^j)`. -/
def momentExtOp {F : Type*} [CommRing F] (d M : ℕ) (ψ : AddChar (TruncPoly F M) ℂ)
    (S : Finset (TruncPoly F M)) (x : Fin d → TruncPoly F M) : ℂ :=
  ∑ s ∈ S, ψ (∑ j : Fin d, x j * s ^ (j.1 + 1))

/-- `L^r` norm of the finite-ring moment-curve extension operator on `(TruncPoly F M)^d`. -/
noncomputable def momentLrNorm {F : Type*} [CommRing F] [Fintype F] (d M : ℕ)
    (ψ : AddChar (TruncPoly F M) ℂ) (S : Finset (TruncPoly F M)) (r : ℝ) : ℝ :=
  (∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ S x‖ ^ r) ^ (1 / r)

/-- Reduced moment-curve coordinates `j ∈ {1, ..., d}` with `p ∤ j`. -/
def jRed (d p : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun j => ¬(p ∣ (j.1 + 1)))

/-- Killed moment-curve coordinates `j ∈ {1, ..., d}` with `p ∣ j`. -/
def jKill (d p : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun j => p ∣ (j.1 + 1))

/-- Sum of reduced degrees `∑_{j ∈ jRed} j`. -/
def dRed (d p : ℕ) : ℕ :=
  ∑ j ∈ jRed d p, (j.1 + 1)

/-- Sum of killed degrees `∑_{j ∈ jKill} j`. -/
def sKill (d p : ℕ) : ℕ :=
  ∑ j ∈ jKill d p, (j.1 + 1)

private lemma two_mul_sum_fin_succ (d : ℕ) :
    2 * ∑ j : Fin d, (j.1 + 1) = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring_nf at ih ⊢
    omega

theorem two_mul_dRed_add_sKill_eq (d p : ℕ) :
    2 * (dRed d p + sKill d p) = d * (d + 1) := by
  have hpart : dRed d p + sKill d p = ∑ j : Fin d, (j.1 + 1) := by
    rw [dRed, sKill, jRed, jKill, add_comm]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => p ∣ (j.1 + 1))
      (fun j : Fin d => j.1 + 1)
  rw [hpart, two_mul_sum_fin_succ]

theorem dRed_add_sKill_eq (d p : ℕ) :
    dRed d p + sKill d p = d * (d + 1) / 2 := by
  have h := two_mul_dRed_add_sKill_eq d p
  omega

theorem p_le_sKill {d p : ℕ} (hp : p ≤ d) (hp0 : 0 < p) :
    p ≤ sKill d p := by
  let j₀ : Fin d := ⟨p - 1, by omega⟩
  have hj₀_val : j₀.1 + 1 = p := by dsimp [j₀]; omega
  have hj₀_mem : j₀ ∈ jKill d p := by
    simp [jKill, hj₀_val]
  calc
    p = j₀.1 + 1 := hj₀_val.symm
    _ ≤ ∑ j ∈ jKill d p, (j.1 + 1) :=
      Finset.single_le_sum (f := fun j : Fin d => j.1 + 1) (fun _ _ => Nat.zero_le _) hj₀_mem

/-- Reduced moment-curve extension operator retaining only coordinates `p ∤ (j + 1)`. -/
def redMomentExtOp {F : Type*} [CommRing F] (d p M : ℕ) (ψ : AddChar (TruncPoly F M) ℂ)
    (S : Finset (TruncPoly F M))
    (y : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M) : ℂ :=
  ∑ s ∈ S, ψ (∑ j : {j : Fin d // ¬(p ∣ j.1 + 1)}, y j * s ^ (j.1.1 + 1))

/-- Exponent of `p` dividing `n`. -/
private def pExp (p n : ℕ) : ℕ :=
  n.factorization p

/-- `p`-free part of `n`: `n / p ^ (pExp p n)`. -/
private def pRed (p n : ℕ) : ℕ :=
  n / p ^ (pExp p n)

private lemma pRed_mul_pow_pExp (p n : ℕ) :
    pRed p n * p ^ (pExp p n) = n :=
  Nat.div_mul_cancel (Nat.ordProj_dvd n p)

private lemma pRed_not_dvd {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ¬ (p ∣ pRed p n) :=
  Nat.not_dvd_ordCompl (Fact.out : p.Prime) hn.ne'

private lemma pRed_pos {p n : ℕ} (hn : 0 < n) :
    0 < pRed p n := by
  by_contra h0
  have heq : pRed p n = 0 := by omega
  have hmul := pRed_mul_pow_pExp p n
  rw [heq, zero_mul] at hmul
  omega

private lemma pRed_le (p n : ℕ) : pRed p n ≤ n :=
  Nat.div_le_self n _

/-- Equivalence splitting `Fin d → α` into `p ∤ (j + 1)` and `p ∣ (j + 1)` blocks. -/
private def splitRedKillEquiv (d p : ℕ) (α : Type*) :
    (Fin d → α) ≃
      (({j : Fin d // ¬(p ∣ j.1 + 1)} → α) × ({j : Fin d // p ∣ j.1 + 1} → α)) where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun pq j := if h : p ∣ j.1 + 1 then pq.2 ⟨j, h⟩ else pq.1 ⟨j, h⟩
  left_inv x := by
    funext j
    dsimp only
    split_ifs <;> rfl
  right_inv pq := by
    ext j
    · dsimp only
      simp [j.2]
    · dsimp only
      simp [j.2]

/-- Target reduced coordinate `m = pRed p (j + 1)` for any `j : Fin d`. -/
private def redTarget (d p : ℕ) [Fact p.Prime] (j : Fin d) :
    {i : Fin d // ¬(p ∣ i.1 + 1)} :=
  let m := pRed p (j.1 + 1)
  have hm_pos : 0 < m := pRed_pos (Nat.succ_pos j.1)
  have hm_le : m ≤ j.1 + 1 := pRed_le p (j.1 + 1)
  have hm_lt : m - 1 < d := by have := j.2; omega
  ⟨⟨m - 1, hm_lt⟩, by
    have hnd : ¬(p ∣ m) := pRed_not_dvd (Nat.succ_pos j.1)
    have hsucc : m - 1 + 1 = m := by omega
    simpa [hsucc] using hnd⟩

private lemma redTarget_val_succ (d p : ℕ) [Fact p.Prime] (j : Fin d) :
    (redTarget d p j).1.1 + 1 = pRed p (j.1 + 1) := by
  dsimp [redTarget]
  have hm_pos : 0 < pRed p (j.1 + 1) := pRed_pos (Nat.succ_pos j.1)
  omega

/-- **Step 1 (Global Triangular Cartier Shear Reduction)**:
Applying `dualCartierShear` to every killed coordinate `p ∣ (j + 1)` reduces `momentExtOp`
to `redMomentExtOp` up to the exact fiber volume `(q ^ M) ^ |jKill d p|`. -/
theorem momentCurve_global_cartier_reduction
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (d M : ℕ) (hm : 0 < M)
    (S : Finset (TruncPoly F M)) (r : ℝ) :
    ∑ x : Fin d → TruncPoly F M,
        ‖momentExtOp d M (truncPolyResidueChar F M hm) S x‖ ^ r =
      ((Fintype.card F ^ M : ℝ) ^ (jKill d p).card) *
        ∑ y : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M,
          ‖redMomentExtOp d p M (truncPolyResidueChar F M hm) S y‖ ^ r := by
  let ψ := truncPolyResidueChar F M hm
  let shift : ({j : Fin d // p ∣ j.1 + 1} → TruncPoly F M) →
      ({j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M) := fun z i =>
    ∑ j ∈ Finset.univ.filter (fun j : {j : Fin d // p ∣ j.1 + 1} => redTarget d p j.1 = i),
      dualCartierShear F p (pExp p (j.1.1 + 1)) M (z j)
  have hphase :
      ∀ (y : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M)
        (z : {j : Fin d // p ∣ j.1 + 1} → TruncPoly F M) (s : TruncPoly F M),
        ψ (∑ j : Fin d, (splitRedKillEquiv d p (TruncPoly F M)).symm (y, z) j * s ^ (j.1 + 1)) =
          ψ (∑ i : {j : Fin d // ¬(p ∣ j.1 + 1)}, (y i + shift z i) * s ^ (i.1.1 + 1)) := by
    intro y z s
    have hsplit :
        (∑ j : Fin d, (splitRedKillEquiv d p (TruncPoly F M)).symm (y, z) j * s ^ (j.1 + 1)) =
          (∑ i : {j : Fin d // ¬(p ∣ j.1 + 1)}, y i * s ^ (i.1.1 + 1)) +
          (∑ j : {j : Fin d // p ∣ j.1 + 1}, z j * s ^ (j.1.1 + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => ¬(p ∣ j.1 + 1))]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j : {j : Fin d // ¬(p ∣ j.1 + 1)} => j.1) ?_ ?_ ?_ ?_
        · intro j _; simp [j.2]
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro j _
          simp [splitRedKillEquiv, j.2]
      · symm
        refine Finset.sum_nbij (fun j : {j : Fin d // p ∣ j.1 + 1} => j.1) ?_ ?_ ?_ ?_
        · intro j _; simp [j.2]
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact ⟨⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro j _
          simp [splitRedKillEquiv, j.2]
    rw [hsplit, AddChar.map_add_eq_mul]
    have hkill :
        ψ (∑ j : {j : Fin d // p ∣ j.1 + 1}, z j * s ^ (j.1.1 + 1)) =
          ψ (∑ i : {j : Fin d // ¬(p ∣ j.1 + 1)}, shift z i * s ^ (i.1.1 + 1)) := by
      rw [addChar_map_sum]
      have hterm :
          ∀ j : {j : Fin d // p ∣ j.1 + 1},
            ψ (z j * s ^ (j.1.1 + 1)) =
              ψ (dualCartierShear F p (pExp p (j.1.1 + 1)) M (z j) *
                s ^ ((redTarget d p j.1).1.1 + 1)) := by
        intro j
        have hpow : s ^ (j.1.1 + 1) =
            (s ^ ((redTarget d p j.1).1.1 + 1)) ^ (p ^ (pExp p (j.1.1 + 1))) := by
          rw [← pow_mul, redTarget_val_succ, pRed_mul_pow_pExp]
        rw [hpow]
        exact truncPolyResidueChar_mul_pow_eq_cartierShear F (pExp p (j.1.1 + 1)) M hm _ _
      simp_rw [hterm]
      rw [← addChar_map_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun j : {j : Fin d // p ∣ j.1 + 1} => redTarget d p j.1)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [shift]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj]
    rw [hkill, ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  let e := (splitRedKillEquiv d p (TruncPoly F M)).trans (blockShearEquiv shift)
  have hsum :
      (∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ S x‖ ^ r) =
        ∑ pq : ({j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M) ×
            ({j : Fin d // p ∣ j.1 + 1} → TruncPoly F M),
          ‖redMomentExtOp d p M ψ S pq.1‖ ^ r := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hx : x = (splitRedKillEquiv d p (TruncPoly F M)).symm
        (splitRedKillEquiv d p (TruncPoly F M) x) :=
      ((splitRedKillEquiv d p (TruncPoly F M)).symm_apply_apply x).symm
    have hval : momentExtOp d M ψ S x = redMomentExtOp d p M ψ S (e x).1 := by
      conv_lhs => rw [hx]
      simp only [momentExtOp, redMomentExtOp, e, Equiv.trans_apply, blockShearEquiv_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact hphase _ _ s
    rw [hval]
  rw [hsum, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      Fintype.card ({j : Fin d // p ∣ j.1 + 1} → TruncPoly F M) =
        (Fintype.card F ^ M) ^ (jKill d p).card := by
    rw [Fintype.card_fun, TruncPoly.card_truncPoly]
    congr 1
    rw [jKill, Fintype.card_subtype]
  rw [hcard]
  push_cast
  rfl

/-- Ideal valuation preservation under `dualCartierShear` for `l = l' * p^k`:
if `w ∈ t^(l * N) R_M` with `l * N ≤ M`, then `dualCartierShear F p k M w ∈ t^(l' * N) R_M`. -/
private lemma dualCartierShear_tPow_valuation_le
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    {k M N l l' : ℕ} (hl : l' * p ^ k = l) (hlM : l * N ≤ M)
    {w : TruncPoly F M} (hw : w ∈ truncPolyIdeal F M (l * N)) :
    dualCartierShear F p k M w ∈ truncPolyIdeal F M (l' * N) := by
  have hmem := dualCartierShear_mem_truncPolyIdeal F p k M (l * N) hlM hw
  intro j hj
  apply hmem j
  have hpk_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hpk_ge : 1 ≤ p ^ k := hpk_pos
  have hmul_le : M ≤ p ^ k * M := Nat.le_mul_of_pos_left M hpk_pos
  have hceil_le : (M - l * N + p ^ k - 1) / p ^ k ≤ M - l' * N := by
    rw [Nat.div_le_iff_le_mul_add_pred hpk_pos]
    have hprod : p ^ k * (l' * N) = l * N := by
      calc
        p ^ k * (l' * N) = (l' * p ^ k) * N := by ring
        _ = l * N := by rw [hl]
    have hl'N_le : l' * N ≤ M := by
      have : l' ≤ l := by
        calc
          l' = l' * 1 := (mul_one l').symm
          _ ≤ l' * p ^ k := Nat.mul_le_mul_left l' hpk_ge
          _ = l := hl
      exact le_trans (Nat.mul_le_mul_right N this) hlM
    have hdist : p ^ k * (M - l' * N) = p ^ k * M - p ^ k * (l' * N) :=
      Nat.mul_sub_left_distrib (p ^ k) M (l' * N)
    rw [hdist, hprod]
    omega
  omega

/-- Strictly upper-triangular bijection on `RedIdx d p → TruncPoly F M` built via
`triangularShiftEquiv` and `Finset.orderIsoOfFin`. -/
private def redTriangularShiftEquiv (d p : ℕ) {α : Type*} [AddCommGroup α]
    (H : {j : Fin d // ¬(p ∣ j.1 + 1)} → ({j : Fin d // ¬(p ∣ j.1 + 1)} → α) → α)
    (h_strict : ∀ i x y, (∀ j : {j : Fin d // ¬(p ∣ j.1 + 1)}, i.1 < j.1 → x j = y j) →
      H i x = H i y) :
    ({j : Fin d // ¬(p ∣ j.1 + 1)} → α) ≃ ({j : Fin d // ¬(p ∣ j.1 + 1)} → α) := by
  let e1 : Fin (jRed d p).card ≃o {j : Fin d // j ∈ jRed d p} :=
    Finset.orderIsoOfFin (jRed d p) rfl
  let e2 : {j : Fin d // j ∈ jRed d p} ≃o {j : Fin d // ¬(p ∣ j.1 + 1)} :=
    { toFun := fun j => ⟨j.1, by simpa [jRed] using j.2⟩
      invFun := fun j => ⟨j.1, by simp [jRed, j.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let e : Fin (jRed d p).card ≃o {j : Fin d // ¬(p ∣ j.1 + 1)} := e1.trans e2
  let piE : ({j : Fin d // ¬(p ∣ j.1 + 1)} → α) ≃ (Fin (jRed d p).card → α) :=
    { toFun := fun f i => f (e i)
      invFun := fun g j => g (e.symm j)
      left_inv := fun f => by funext j; simp
      right_inv := fun g => by funext i; simp }
  let H' : Fin (jRed d p).card → (Fin (jRed d p).card → α) → α :=
    fun i x => H (e i) (piE.symm x)
  have h_strict' : ∀ i x y, (∀ j : Fin (jRed d p).card, i < j → x j = y j) →
      H' i x = H' i y := by
    intro i x y hxy
    apply h_strict (e i) (piE.symm x) (piE.symm y)
    intro j hj
    have hlt : i < e.symm j := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact hj
    exact hxy (e.symm j) hlt
  exact piE.trans ((triangularShiftEquiv H' h_strict').trans piE.symm)

private lemma redTriangularShiftEquiv_apply (d p : ℕ) {α : Type*} [AddCommGroup α]
    (H : {j : Fin d // ¬(p ∣ j.1 + 1)} → ({j : Fin d // ¬(p ∣ j.1 + 1)} → α) → α)
    (h_strict : ∀ i x y, (∀ j : {j : Fin d // ¬(p ∣ j.1 + 1)}, i.1 < j.1 → x j = y j) →
      H i x = H i y)
    (y : {j : Fin d // ¬(p ∣ j.1 + 1)} → α) (i : {j : Fin d // ¬(p ∣ j.1 + 1)}) :
    redTriangularShiftEquiv d p H h_strict y i = y i + H i y := by
  dsimp only [redTriangularShiftEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk, triangularShiftEquiv_apply]
  simp only [OrderIso.apply_symm_apply]

/-- Coordinatewise `t^(k i)` scaling fiber-sum identity on a finite product of `TruncPoly F M`. -/
private lemma sum_pi_tPow_mul_real {F ι : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {M : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ M)
    (f : (ι → TruncPoly F M) → ℝ) :
    ∑ y : ι → TruncPoly F M, f (fun i => tPow F M (k i) * y i) =
      (Fintype.card F ^ (∑ i : ι, k i) : ℝ) *
        ∑ z ∈ Fintype.piFinset (fun i => truncPolyIdealFinset F M (k i)), f z := by
  classical
  let e1 : (ι → TruncPoly F M) ≃
      ((i : ι) → {z : TruncPoly F M // z ∈ truncPolyIdeal F M (k i)} × TruncPoly F (k i)) :=
    Equiv.piCongrRight (fun i => truncPolyMulTPowEquiv F (hk i))
  let e2 : ((i : ι) → {z : TruncPoly F M // z ∈ truncPolyIdeal F M (k i)} × TruncPoly F (k i)) ≃
      (((i : ι) → {z : TruncPoly F M // z ∈ truncPolyIdeal F M (k i)}) ×
        ((i : ι) → TruncPoly F (k i))) :=
    { toFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      invFun := fun pq i => (pq.1 i, pq.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := e1.trans e2
  have h1 :
      (∑ y : ι → TruncPoly F M, f (fun i => tPow F M (k i) * y i)) =
        ∑ pq : (((i : ι) → {z : TruncPoly F M // z ∈ truncPolyIdeal F M (k i)}) ×
            ((i : ι) → TruncPoly F (k i))),
          f (fun i => (pq.1 i).1) := by
    refine Fintype.sum_equiv e _ _ fun y => ?_
    congr 1
    funext i
    exact tPow_mul_eq_fst_equiv (hk i) (y i)
  rw [h1, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      Fintype.card ((i : ι) → TruncPoly F (k i)) = Fintype.card F ^ (∑ i : ι, k i) := by
    rw [Fintype.card_pi]
    simp_rw [TruncPoly.card_truncPoly]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hcard]
  push_cast
  congr 1
  refine Finset.sum_nbij (fun z i => (z i).1) ?_ ?_ ?_ ?_
  · intro z _
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_truncPolyIdealFinset.mpr (z i).2
  · intro z₁ _ z₂ _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hz
    exact ⟨fun i => ⟨z i, mem_truncPolyIdealFinset.mp (hz i)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _
    rfl

/-- Cap-level phase identity for `redMomentExtOp`: expanding `(s₀ + t^N u)^m`, applying
`dualCartierShear` to every `p`-divisible power of `u`, and factoring `t^(m' * N)`. -/
private lemma redMomentExtOp_cap_norm_eq
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (s₀ : TruncPoly F N) (y : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F (d * N)) :
    let M := d * N
    let hm : 0 < M := Nat.mul_pos (by omega) hN
    let hNM : N ≤ M := Nat.le_mul_of_pos_left N (by omega)
    let ψ := truncPolyResidueChar F M hm
    let s₀M := liftTrunc N M s₀
    let H : {j : Fin d // ¬(p ∣ j.1 + 1)} →
        ({j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F M) → TruncPoly F M := fun i' y =>
      ∑ i ∈ Finset.univ.filter (fun i : {j : Fin d // ¬(p ∣ j.1 + 1)} => i'.1 < i.1),
        ∑ l ∈ (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1),
          divTPow F M ((i'.1.1 + 1) * N)
            (dualCartierShear F p (pExp p l) M
              (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)))
    ‖(Fintype.card F ^ N : ℂ) * redMomentExtOp d p M ψ (truncPolyCap F M N hNM s₀) y‖ =
      ‖redMomentExtOp d p M ψ Finset.univ
        (fun i' => tPow F M ((i'.1.1 + 1) * N) * (y i' + H i' y))‖ := by
  intro M hm hNM ψ s₀M H
  let RedIdx := {j : Fin d // ¬(p ∣ j.1 + 1)}
  rw [truncPolyCap_eq_ball F hNM s₀, redMomentExtOp]
  rw [← sum_ball_eq_tPow_sum hNM s₀M]
  have hfactor :
      (∑ u : TruncPoly F M,
          ψ (∑ i : RedIdx, y i * (s₀M + tPow F M N * u) ^ (i.1.1 + 1))) =
        ψ (∑ i : RedIdx, y i * s₀M ^ (i.1.1 + 1)) *
          redMomentExtOp d p M ψ Finset.univ
            (fun i' => tPow F M ((i'.1.1 + 1) * N) * (y i' + H i' y)) := by
    rw [redMomentExtOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← AddChar.map_add_eq_mul]
    have hterm_inner :
        ∀ i : RedIdx,
          ψ (y i * (s₀M + tPow F M N * u) ^ (i.1.1 + 1)) =
            ψ (y i * s₀M ^ (i.1.1 + 1)) *
              ψ (tPow F M ((i.1.1 + 1) * N) * y i * u ^ (i.1.1 + 1)) *
              ψ (∑ l ∈ Finset.Ico 1 (i.1.1 + 1),
                  dualCartierShear F p (pExp p l) M
                    (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                      s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
                    u ^ (pRed p l)) := by
      intro i
      set m : ℕ := i.1.1 + 1
      have hbinom :
          (s₀M + tPow F M N * u) ^ m =
            s₀M ^ m + (tPow F M N * u) ^ m +
              ∑ l ∈ Finset.Ico 1 m,
                ((m.choose l : TruncPoly F M) * s₀M ^ (m - l) * (tPow F M N * u) ^ l) := by
        rw [add_pow]
        have hrange : Finset.range (m + 1) =
            insert 0 (insert m (Finset.Ico 1 m)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero,
          Nat.choose_self, Nat.sub_self, one_mul]
        have hrev :
            (∑ l ∈ Finset.Ico 1 m,
                s₀M ^ l * (tPow F M N * u) ^ (m - l) * (m.choose l : TruncPoly F M)) =
              ∑ l ∈ Finset.Ico 1 m,
                (m.choose l : TruncPoly F M) * s₀M ^ (m - l) * (tPow F M N * u) ^ l := by
          refine Finset.sum_nbij (fun l => m - l) ?_ ?_ ?_ ?_
          · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
          · intro l₁ hl₁ l₂ hl₂ heq
            simp only [Finset.mem_coe, Finset.mem_Ico] at hl₁ hl₂
            dsimp only at heq
            omega
          · intro l hl
            simp only [Finset.mem_coe, Finset.mem_Ico] at hl
            exact ⟨m - l, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
          · intro l hl
            simp only [Finset.mem_Ico] at hl
            have hsub : m - (m - l) = l := by omega
            rw [hsub, Nat.choose_symm (le_of_lt hl.2)]
            ring
        rw [hrev]
        ring
      rw [hbinom, mul_add, mul_add, Finset.mul_sum,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      congr 1
      · congr 1
        rw [mul_pow, tPow_pow]
        congr 1
        ring
      · rw [addChar_map_sum, addChar_map_sum]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [mul_pow, tPow_pow]
        have hpow_u : u ^ l = (u ^ (pRed p l)) ^ (p ^ (pExp p l)) := by
          rw [← pow_mul, pRed_mul_pow_pExp]
        have hmul_rew :
            y i * ((m.choose l : TruncPoly F M) * s₀M ^ (m - l) *
                (tPow F M (l * N) * u ^ l)) =
              (y i * (m.choose l : TruncPoly F M) * s₀M ^ (m - l) * tPow F M (l * N)) *
                (u ^ (pRed p l)) ^ (p ^ (pExp p l)) := by
          rw [← hpow_u]
          ring
        rw [hmul_rew]
        exact truncPolyResidueChar_mul_pow_eq_cartierShear F (pExp p l) M hm _ _
    rw [addChar_map_sum]
    simp_rw [hterm_inner]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← addChar_map_sum, ← addChar_map_sum, ← addChar_map_sum,
      mul_assoc, ← AddChar.map_add_eq_mul]
    have hgroup :
        (∑ i : RedIdx, ∑ l ∈ Finset.Ico 1 (i.1.1 + 1),
            dualCartierShear F p (pExp p l) M
              (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
              u ^ (pRed p l)) =
          ∑ i' : RedIdx, (tPow F M ((i'.1.1 + 1) * N) * H i' y) * u ^ (i'.1.1 + 1) := by
      have hstep1 :
          ∀ i : RedIdx,
            (∑ l ∈ Finset.Ico 1 (i.1.1 + 1),
                dualCartierShear F p (pExp p l) M
                  (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                    s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
                  u ^ (pRed p l)) =
              ∑ i' ∈ Finset.univ.filter (fun i' : RedIdx => i'.1 < i.1),
                ∑ l ∈ (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1),
                  dualCartierShear F p (pExp p l) M
                    (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                      s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
                    u ^ (i'.1.1 + 1) := by
        intro i
        let g : ℕ → RedIdx := fun l =>
          if h : 1 ≤ l ∧ l < i.1.1 + 1 then
            ⟨⟨pRed p l - 1, by
              have hle := pRed_le p l
              have hpos := pRed_pos (p := p) (show 0 < l by omega)
              have hi := i.1.2
              omega⟩, by
              have hnd := pRed_not_dvd (p := p) (show 0 < l by omega)
              have hpos := pRed_pos (p := p) (show 0 < l by omega)
              have hsucc : pRed p l - 1 + 1 = pRed p l := by omega
              simpa [hsucc] using hnd⟩
          else i
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ico 1 (i.1.1 + 1))
          (t := Finset.univ.filter (fun i' : RedIdx => i'.1 < i.1)) (g := g)]
        · refine Finset.sum_congr rfl fun i' _ => ?_
          have hfilt :
              (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => g l = i') =
                (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨hl, hgl⟩
              refine ⟨hl, ?_⟩
              simp only [g, hl, and_self, ↓reduceDIte] at hgl
              have hval : pRed p l - 1 = i'.1.1 := congrArg (fun a : RedIdx => a.1.1) hgl
              have hpos := pRed_pos (p := p) (show 0 < l by omega)
              omega
            · rintro ⟨hl, hpl⟩
              refine ⟨hl, ?_⟩
              simp only [g, hl, and_self, ↓reduceDIte]
              apply Subtype.ext; apply Fin.ext; dsimp; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun l hl => ?_
          simp only [Finset.mem_filter] at hl
          rw [hl.2]
        · intro l hl
          simp only [Finset.mem_Ico] at hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hl, and_self, ↓reduceDIte]
          have hle := pRed_le p l
          have hpos := pRed_pos (p := p) (show 0 < l by omega)
          change pRed p l - 1 < i.1.1
          omega
      simp_rw [hstep1]
      have hswap :
          (∑ i : RedIdx, ∑ i' ∈ Finset.univ.filter (fun i' : RedIdx => i'.1 < i.1),
              ∑ l ∈ (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1),
                dualCartierShear F p (pExp p l) M
                  (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                    s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
                  u ^ (i'.1.1 + 1)) =
            ∑ i' : RedIdx, ∑ i ∈ Finset.univ.filter (fun i : RedIdx => i'.1 < i.1),
              ∑ l ∈ (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1),
                dualCartierShear F p (pExp p l) M
                  (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
                    s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) *
                  u ^ (i'.1.1 + 1) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i' _ => ?_
      dsimp only [H]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hl
      congr 1
      have hw_mem :
          y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
              s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N) ∈
            truncPolyIdeal F M (l * N) := by
        rw [mul_comm _ (tPow F M (l * N))]
        exact tPow_mul_mem_ideal (l * N) _
      have hlM : l * N ≤ M := by
        have hi : i.1.1 + 1 ≤ d := i.1.2
        exact Nat.mul_le_mul_right N (le_trans (le_of_lt hl.1.2) hi)
      have hshear_mem :
          dualCartierShear F p (pExp p l) M
            (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
              s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)) ∈
            truncPolyIdeal F M ((i'.1.1 + 1) * N) := by
        rw [← hl.2]
        exact dualCartierShear_tPow_valuation_le F (pRed_mul_pow_pExp p l) hlM hw_mem
      exact (tPow_mul_divTPow hshear_mem).symm
    rw [hgroup, ← Finset.sum_add_distrib, ← AddChar.map_add_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hfactor, norm_mul, (truncPoly_residueChar_nondegenerate F M hm).1, one_mul]

/-- **Step 2 (Cap-Independent Upper-Triangular Rescaling for `redMomentExtOp`)**:
On every cap `θ(s₀)`, expanding `(s₀ + t^N u)^m`, applying `dualCartierShear` to every
`p`-divisible power of `u`, and factoring `t^(m' * N)` gives an exact upper-triangular
rescaling bound with constant 1. -/
theorem redMomentExtOp_cap_l_r_le
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (s₀ : TruncPoly F N) (r : ℝ) :
    ((Fintype.card F ^ N : ℝ) ^ r) *
        ∑ y : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F (d * N),
          ‖redMomentExtOp d p (d * N)
            (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
            (truncPolyCap F (d * N) N (Nat.le_mul_of_pos_left N (by omega)) s₀) y‖ ^ r ≤
      (Fintype.card F ^ (dRed d p * N) : ℝ) *
        ∑ z : {j : Fin d // ¬(p ∣ j.1 + 1)} → TruncPoly F (d * N),
          ‖redMomentExtOp d p (d * N)
            (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
            Finset.univ z‖ ^ r := by
  let M : ℕ := d * N
  have hm : 0 < M := Nat.mul_pos (by omega) hN
  have hNM : N ≤ M := Nat.le_mul_of_pos_left N (by omega)
  let ψ := truncPolyResidueChar F M hm
  let s₀M : TruncPoly F M := liftTrunc N M s₀
  let RedIdx := {j : Fin d // ¬(p ∣ j.1 + 1)}
  let H : RedIdx → (RedIdx → TruncPoly F M) → TruncPoly F M := fun i' y =>
    ∑ i ∈ Finset.univ.filter (fun i : RedIdx => i'.1 < i.1),
      ∑ l ∈ (Finset.Ico 1 (i.1.1 + 1)).filter (fun l => pRed p l = i'.1.1 + 1),
        divTPow F M ((i'.1.1 + 1) * N)
          (dualCartierShear F p (pExp p l) M
            (y i * ((i.1.1 + 1).choose l : TruncPoly F M) *
              s₀M ^ ((i.1.1 + 1) - l) * tPow F M (l * N)))
  have hH_strict : ∀ i' y₁ y₂, (∀ i : RedIdx, i'.1 < i.1 → y₁ i = y₂ i) →
      H i' y₁ = H i' y₂ := by
    intro i' y₁ y₂ hy
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hy i hi]
  have hrew :
      ((Fintype.card F ^ N : ℝ) ^ r) *
          ∑ y : RedIdx → TruncPoly F M,
            ‖redMomentExtOp d p M ψ (truncPolyCap F M N hNM s₀) y‖ ^ r =
        ∑ y : RedIdx → TruncPoly F M,
          ‖redMomentExtOp d p M ψ Finset.univ
            (fun i' => tPow F M ((i'.1.1 + 1) * N) * (y i' + H i' y))‖ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← redMomentExtOp_cap_norm_eq F hd hN s₀ y, norm_mul, norm_pow, Complex.norm_natCast,
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [hrew]
  let eShift := redTriangularShiftEquiv d p H hH_strict
  have hshift_sum :
      (∑ y : RedIdx → TruncPoly F M,
          ‖redMomentExtOp d p M ψ Finset.univ
            (fun i' => tPow F M ((i'.1.1 + 1) * N) * (y i' + H i' y))‖ ^ r) =
        ∑ y' : RedIdx → TruncPoly F M,
          ‖redMomentExtOp d p M ψ Finset.univ
            (fun i' => tPow F M ((i'.1.1 + 1) * N) * y' i')‖ ^ r := by
    refine Fintype.sum_equiv eShift _ _ fun y => ?_
    have hfun : (fun i' : RedIdx => tPow F M ((i'.1.1 + 1) * N) * (y i' + H i' y)) =
        (fun i' : RedIdx => tPow F M ((i'.1.1 + 1) * N) * eShift y i') := by
      funext i'
      rw [redTriangularShiftEquiv_apply]
    rw [hfun]
  rw [hshift_sum]
  have hk_le : ∀ i' : RedIdx, (i'.1.1 + 1) * N ≤ M := fun i' =>
    Nat.mul_le_mul_right N i'.1.2
  rw [sum_pi_tPow_mul_real (f := fun z => ‖redMomentExtOp d p M ψ Finset.univ z‖ ^ r)
    (fun i' : RedIdx => (i'.1.1 + 1) * N) hk_le]
  have hsum_k : ∑ i' : RedIdx, (i'.1.1 + 1) * N = dRed d p * N := by
    rw [← Finset.sum_mul]
    congr 1
    rw [dRed, jRed]
    refine Finset.sum_nbij (fun i' => i'.1) ?_ ?_ ?_ ?_
    · intro i' _; simp [i'.2]
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hsum_k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro z _ _
  exact Real.rpow_nonneg (norm_nonneg _) r

/-- **Theorem 1.3(a) (All-`p ≤ d` Moment-Curve Exact Constant-1 `ℓ² Lʳ` Decoupling Collapse)**:
For every prime `p`, degree `d ≥ 2`, scale `N > 0` (`M = d * N`), and every `r > 0`,
the `ℓ² Lʳ` decoupling ratio on the finite-ring moment curve blows up by at least
`(q ^ N) ^ (1 / 2 - dRed d p / r)` with exact constant `1`. -/
theorem momentCurve_all_p_le_d_l2Lr_collapse
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    {r : ℝ} (hr : 0 < r) :
    ((Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2 - (dRed d p : ℝ) / r)) *
        Real.sqrt (∑ s₀ : TruncPoly F N,
          (momentLrNorm d (d * N)
            (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
            (truncPolyCap F (d * N) N (Nat.le_mul_of_pos_left N (by omega)) s₀) r) ^ 2) ≤
      momentLrNorm d (d * N)
        (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
        Finset.univ r := by
  let M : ℕ := d * N
  have hm : 0 < M := Nat.mul_pos (by omega) hN
  have hNM : N ≤ M := Nat.le_mul_of_pos_left N (by omega)
  let ψ := truncPolyResidueChar F M hm
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqN_pos : (0 : ℝ) < (Fintype.card F ^ N : ℝ) := pow_pos hq_pos N
  have hcap_bound :
      ∀ s₀ : TruncPoly F N,
        momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r ≤
          ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
            momentLrNorm d M ψ Finset.univ r := by
    intro s₀
    have hred := redMomentExtOp_cap_l_r_le F hd hN s₀ r
    have hkill_nn : (0 : ℝ) ≤ ((Fintype.card F ^ M : ℝ) ^ (jKill d p).card) := by positivity
    have hmul_kill := mul_le_mul_of_nonneg_left hred hkill_nn
    have hfull :
        ((Fintype.card F ^ N : ℝ) ^ r) *
            ∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ (truncPolyCap F M N hNM s₀) x‖ ^ r ≤
          (Fintype.card F ^ (dRed d p * N) : ℝ) *
            ∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ Finset.univ x‖ ^ r := by
      rw [momentCurve_global_cartier_reduction F d M hm (truncPolyCap F M N hNM s₀) r,
        momentCurve_global_cartier_reduction F d M hm Finset.univ r]
      linarith
    have hdiv :
        ∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ (truncPolyCap F M N hNM s₀) x‖ ^ r ≤
          ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) - r)) *
            ∑ x : Fin d → TruncPoly F M, ‖momentExtOp d M ψ Finset.univ x‖ ^ r := by
      have hfactor :
          (Fintype.card F ^ (dRed d p * N) : ℝ) =
            ((Fintype.card F ^ N : ℝ) ^ r) *
              ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) - r)) := by
        rw [← Real.rpow_add hqN_pos, add_sub_cancel, Real.rpow_natCast, ← pow_mul, mul_comm N]
      rw [hfactor, mul_assoc] at hfull
      exact le_of_mul_le_mul_left hfull (Real.rpow_pos_of_pos hqN_pos r)
    have hsum_nn : 0 ≤ ∑ x : Fin d → TruncPoly F M,
        ‖momentExtOp d M ψ (truncPolyCap F M N hNM s₀) x‖ ^ r :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) r
    have huniv_nn : 0 ≤ ∑ x : Fin d → TruncPoly F M,
        ‖momentExtOp d M ψ Finset.univ x‖ ^ r :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) r
    have hrpow := Real.rpow_le_rpow hsum_nn hdiv (by positivity : (0 : ℝ) ≤ 1 / r)
    rw [Real.mul_rpow (Real.rpow_nonneg hqN_pos.le _) huniv_nn,
      ← Real.rpow_mul hqN_pos.le] at hrpow
    have hexp : ((dRed d p : ℝ) - r) * (1 / r) = (dRed d p : ℝ) / r - 1 := by
      field_simp [hr.ne']
    rw [hexp] at hrpow
    exact hrpow
  have hnorm_nn : 0 ≤ momentLrNorm d M ψ Finset.univ r :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) r) _
  have hsum_sq :
      ∑ s₀ : TruncPoly F N, (momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r) ^ 2 ≤
        (Fintype.card F ^ N : ℝ) *
          (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
            momentLrNorm d M ψ Finset.univ r) ^ 2 := by
    calc
      ∑ s₀ : TruncPoly F N, (momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r) ^ 2
          ≤ ∑ _s₀ : TruncPoly F N,
              (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
                momentLrNorm d M ψ Finset.univ r) ^ 2 := by
        refine Finset.sum_le_sum fun s₀ _ => ?_
        have hcap_nn : 0 ≤ momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r :=
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) r) _
        exact pow_le_pow_left₀ hcap_nn (hcap_bound s₀) 2
      _ = (Fintype.card F ^ N : ℝ) *
            (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
              momentLrNorm d M ψ Finset.univ r) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
        push_cast
        rfl
  have hsqrt :
      Real.sqrt (∑ s₀ : TruncPoly F N, (momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r) ^ 2) ≤
        ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - (1 : ℝ) / 2)) *
          momentLrNorm d M ψ Finset.univ r := by
    have hrhs_nn : 0 ≤ ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
        momentLrNorm d M ψ Finset.univ r :=
      mul_nonneg (Real.rpow_nonneg hqN_pos.le _) hnorm_nn
    calc
      Real.sqrt (∑ s₀ : TruncPoly F N, (momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r) ^ 2)
          ≤ Real.sqrt ((Fintype.card F ^ N : ℝ) *
              (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
                momentLrNorm d M ψ Finset.univ r) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (Fintype.card F ^ N : ℝ) *
            (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
              momentLrNorm d M ψ Finset.univ r) := by
        rw [Real.sqrt_mul hqN_pos.le, Real.sqrt_sq hrhs_nn]
      _ = ((Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2) *
            (Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - 1)) *
            momentLrNorm d M ψ Finset.univ r := by
        rw [Real.sqrt_eq_rpow, mul_assoc]
      _ = ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - (1 : ℝ) / 2)) *
            momentLrNorm d M ψ Finset.univ r := by
        rw [← Real.rpow_add hqN_pos]
        congr 2
        ring
  calc
    ((Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2 - (dRed d p : ℝ) / r)) *
        Real.sqrt (∑ s₀ : TruncPoly F N, (momentLrNorm d M ψ (truncPolyCap F M N hNM s₀) r) ^ 2)
        ≤ ((Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2 - (dRed d p : ℝ) / r)) *
            (((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - (1 : ℝ) / 2)) *
              momentLrNorm d M ψ Finset.univ r) :=
      mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hqN_pos.le _)
    _ = (((Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2 - (dRed d p : ℝ) / r)) *
          ((Fintype.card F ^ N : ℝ) ^ ((dRed d p : ℝ) / r - (1 : ℝ) / 2))) *
          momentLrNorm d M ψ Finset.univ r := by ring
    _ = momentLrNorm d M ψ Finset.univ r := by
      rw [← Real.rpow_add hqN_pos]
      have h0 : ((1 : ℝ) / 2 - (dRed d p : ℝ) / r) + ((dRed d p : ℝ) / r - (1 : ℝ) / 2) = 0 := by
        ring
      rw [h0, Real.rpow_zero, one_mul]

/-- **Theorem 1.3(a) Critical-Exponent Specialization (`r = d(d + 1)`, `p ≤ d`)**:
At the Bourgain--Demeter--Guth critical exponent `r = d(d + 1)`, the blow-up exponent
simplifies to `sKill d p / (d(d + 1)) ≥ p / (d(d + 1)) > 0`. -/
theorem momentCurve_critical_collapse_p_le_d
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) (hp : p ≤ d) :
    ((Fintype.card F ^ N : ℝ) ^ ((p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)))) *
        Real.sqrt (∑ s₀ : TruncPoly F N,
          (momentLrNorm d (d * N)
            (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
            (truncPolyCap F (d * N) N (Nat.le_mul_of_pos_left N (by omega)) s₀)
            ((d : ℝ) * ((d : ℝ) + 1))) ^ 2) ≤
      momentLrNorm d (d * N)
        (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
        Finset.univ ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  have hmain := momentCurve_all_p_le_d_l2Lr_collapse F hd hN hr
  have htwo : (2 : ℝ) * ((dRed d p : ℝ) + (sKill d p : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast two_mul_dRed_add_sKill_eq d p
  have hexp_eq :
      (1 : ℝ) / 2 - (dRed d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) =
        (sKill d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    field_simp [hr.ne']
    linarith
  have hp_le : (p : ℝ) ≤ (sKill d p : ℝ) := by
    exact_mod_cast p_le_sKill hp (Fact.out : p.Prime).pos
  have hexp_le :
      (p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) ≤
        (1 : ℝ) / 2 - (dRed d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [hexp_eq]
    exact div_le_div_of_nonneg_right hp_le hr.le
  have hqN_ge_one : (1 : ℝ) ≤ (Fintype.card F ^ N : ℝ) := by
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
    exact_mod_cast Nat.one_le_pow N (Fintype.card F) hq
  have hpow_le :
      (Fintype.card F ^ N : ℝ) ^ ((p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1))) ≤
        (Fintype.card F ^ N : ℝ) ^ ((1 : ℝ) / 2 - (dRed d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le hqN_ge_one hexp_le
  exact (mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans hmain

/-- **Theorem 1.3(a) Sharper Critical-Exponent `S_kill(d, p)` Collapse**:
At the Bourgain--Demeter--Guth critical exponent `r = d(d + 1)`, the exact collapse
blow-up exponent is `sKill d p / (d(d + 1))` (strictly sharpening `p / (d(d + 1))`
whenever `2p ≤ d`). -/
theorem momentCurve_critical_sKill_collapse_p_le_d
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) :
    ((Fintype.card F ^ N : ℝ) ^ ((sKill d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)))) *
        Real.sqrt (∑ s₀ : TruncPoly F N,
          (momentLrNorm d (d * N)
            (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
            (truncPolyCap F (d * N) N (Nat.le_mul_of_pos_left N (by omega)) s₀)
            ((d : ℝ) * ((d : ℝ) + 1))) ^ 2) ≤
      momentLrNorm d (d * N)
        (truncPolyResidueChar F (d * N) (Nat.mul_pos (by omega) hN))
        Finset.univ ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  have hmain := momentCurve_all_p_le_d_l2Lr_collapse F hd hN hr
  have htwo : (2 : ℝ) * ((dRed d p : ℝ) + (sKill d p : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast two_mul_dRed_add_sKill_eq d p
  have hexp_eq :
      (1 : ℝ) / 2 - (dRed d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) =
        (sKill d p : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    field_simp [hr.ne']
    linarith
  rwa [hexp_eq] at hmain

end MomentCurveCollapse

section PlaneCurveCollapse

/-- Finite-ring plane-curve extension operator on `TruncPoly F M`:
`E_S 1 (x₁, x₂) = ∑_{s ∈ S} ψ (x₁ · (γ s).1 + x₂ · (γ s).2)`. -/
def curveExtOp {F : Type*} [CommRing F] {M : ℕ} (ψ : AddChar (TruncPoly F M) ℂ)
    (γ : TruncPoly F M → TruncPoly F M × TruncPoly F M)
    (S : Finset (TruncPoly F M)) (x : TruncPoly F M × TruncPoly F M) : ℂ :=
  ∑ s ∈ S, ψ (x.1 * (γ s).1 + x.2 * (γ s).2)

/-- `L^r` norm of the plane-curve extension operator on `(TruncPoly F M)^2`. -/
noncomputable def curveLrNorm {F : Type*} [CommRing F] [Fintype F] {M : ℕ}
    (ψ : AddChar (TruncPoly F M) ℂ)
    (γ : TruncPoly F M → TruncPoly F M × TruncPoly F M)
    (S : Finset (TruncPoly F M)) (r : ℝ) : ℝ :=
  (∑ x : TruncPoly F M × TruncPoly F M, ‖curveExtOp ψ γ S x‖ ^ r) ^ (1 / r)

/-- Center of the `a`-th sub-cap of radius `N` inside the ball `s₀ + t^L R_M`. -/
def subCapCenter {F : Type*} [CommRing F] (M L K : ℕ) (s₀ : TruncPoly F M)
    (a : TruncPoly F K) : TruncPoly F M :=
  s₀ + tPow F M L * liftTrunc K M a

/-- The `a`-th sub-cap `truncPolyBall F M N (subCapCenter M L K s₀ a)` inside `s₀ + t^L R_M`. -/
def subCapBall (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (M L N K : ℕ)
    (s₀ : TruncPoly F M) (a : TruncPoly F K) : Finset (TruncPoly F M) :=
  truncPolyBall F M N (subCapCenter M L K s₀ a)

/-- When `L + K = N ≤ M`, the sub-caps `subCapBall F M L N K s₀ a` (`a : TruncPoly F K`)
form a pairwise disjoint partition of `truncPolyBall F M L s₀`. -/
lemma subCapBall_disjoint (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {M L N K : ℕ} (hLKN : L + K = N) (hNM : N ≤ M) (s₀ : TruncPoly F M) :
    Pairwise (fun a b : TruncPoly F K =>
      Disjoint (subCapBall F M L N K s₀ a) (subCapBall F M L N K s₀ b)) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro s hsa hsb
  apply hab
  rw [subCapBall, mem_truncPolyBall] at hsa hsb
  have hdiff : subCapCenter M L K s₀ b - subCapCenter M L K s₀ a ∈ truncPolyIdeal F M N := by
    have hrew : subCapCenter M L K s₀ b - subCapCenter M L K s₀ a =
        (s - subCapCenter M L K s₀ a) - (s - subCapCenter M L K s₀ b) := by ring
    rw [hrew]
    exact (truncPolyIdeal F M N).sub_mem hsa hsb
  ext j
  have hj_lt : L + j.1 < N := by have := j.2; omega
  have hjM : L + j.1 < M := lt_of_lt_of_le hj_lt hNM
  have h0 := hdiff ⟨L + j.1, hjM⟩ hj_lt
  have hrew2 : subCapCenter M L K s₀ b - subCapCenter M L K s₀ a =
      tPow F M L * (liftTrunc K M b - liftTrunc K M a) := by
    simp only [subCapCenter]
    ring
  rw [hrew2, tPow_mul_coeff] at h0
  have hle : L ≤ L + j.1 := Nat.le_add_right L j.1
  simp only [hle, ↓reduceDIte, TruncPoly.sub_coeff, liftTrunc_coeff] at h0
  have hsub : L + j.1 - L < K := by have := j.2; omega
  simp only [hsub, ↓reduceDIte] at h0
  have hidx : (⟨L + j.1 - L, hsub⟩ : Fin K) = j := Fin.ext (by dsimp; omega)
  rw [hidx, sub_eq_zero] at h0
  exact h0.symm

lemma subCapBall_biUnion (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {M L N K : ℕ} (hLKN : L + K = N) (hNM : N ≤ M) (s₀ : TruncPoly F M) :
    Finset.biUnion Finset.univ (subCapBall F M L N K s₀) = truncPolyBall F M L s₀ := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, subCapBall, mem_truncPolyBall]
  constructor
  · rintro ⟨a, ha⟩ j hj
    have hN : j.1 < N := by omega
    have h1 := ha j hN
    have h2 : (tPow F M L * liftTrunc K M a).coeff j = 0 := tPow_mul_mem_ideal L _ j hj
    have hrew : s - s₀ = (s - subCapCenter M L K s₀ a) + tPow F M L * liftTrunc K M a := by
      simp only [subCapCenter]
      ring
    rw [hrew, TruncPoly.add_coeff, h1, h2, add_zero]
  · intro hs
    let a : TruncPoly F K := ⟨fun j => (s - s₀).coeff ⟨L + j.1, by have := j.2; omega⟩⟩
    refine ⟨a, fun j hj => ?_⟩
    have hrew : s - subCapCenter M L K s₀ a = (s - s₀) - tPow F M L * liftTrunc K M a := by
      simp only [subCapCenter]
      ring
    rw [hrew, TruncPoly.sub_coeff, tPow_mul_coeff]
    by_cases hL : L ≤ j.1
    · simp only [hL, ↓reduceDIte, liftTrunc_coeff]
      have hlt : j.1 - L < K := by omega
      simp only [hlt, ↓reduceDIte, a]
      have hidx : (⟨L + (j.1 - L), by omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
      rw [hidx, sub_self]
    · simp only [hL, ↓reduceDIte, sub_zero]
      exact hs j (not_le.mp hL)

/-- Exact `L^r` norm of any plane-curve extension operator whose modulus is a sheared
indicator of `truncPolyIdealFinset F M (M - L)` with amplitude `q ^ (M - L)`. -/
private lemma curveLrNorm_of_sheared_ideal_indicator
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M L : ℕ} (hLM : L ≤ M) (ψ : AddChar (TruncPoly F M) ℂ)
    (γ : TruncPoly F M → TruncPoly F M × TruncPoly F M)
    (S : Finset (TruncPoly F M)) {r : ℝ} (hr : 0 < r)
    (f : TruncPoly F M → TruncPoly F M)
    (hnorm : ∀ x : TruncPoly F M × TruncPoly F M,
      ‖curveExtOp ψ γ S x‖ =
        if x.1 + f x.2 ∈ truncPolyIdealFinset F M (M - L) then
          (Fintype.card F ^ (M - L) : ℝ)
        else 0) :
    curveLrNorm ψ γ S r =
      ((Fintype.card F ^ (L + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - L) : ℝ) := by
  have hsum :
      (∑ x : TruncPoly F M × TruncPoly F M, ‖curveExtOp ψ γ S x‖ ^ r) =
        (Fintype.card F ^ (L + M) : ℝ) * ((Fintype.card F ^ (M - L) : ℝ) ^ r) := by
    have heq :
        (∑ x : TruncPoly F M × TruncPoly F M, ‖curveExtOp ψ γ S x‖ ^ r) =
          ∑ p : TruncPoly F M × TruncPoly F M,
            if p.1 ∈ truncPolyIdealFinset F M (M - L) then
              (Fintype.card F ^ (M - L) : ℝ) ^ r
            else 0 := by
      refine Fintype.sum_equiv (blockShearEquiv f) _ _ fun x => ?_
      rw [hnorm x, blockShearEquiv_apply]
      split_ifs
      · rfl
      · exact Real.zero_rpow hr.ne'
    rw [heq, Fintype.sum_prod_type]
    have hinner :
        ∀ x : TruncPoly F M,
          (∑ _y : TruncPoly F M,
              if x ∈ truncPolyIdealFinset F M (M - L) then
                (Fintype.card F ^ (M - L) : ℝ) ^ r
              else 0) =
            (Fintype.card F ^ M : ℝ) *
              (if x ∈ truncPolyIdealFinset F M (M - L) then
                (Fintype.card F ^ (M - L) : ℝ) ^ r
              else 0) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
      push_cast
      rfl
    have hsum1 :
        (∑ x : TruncPoly F M, ∑ y : TruncPoly F M,
            if (x, y).1 ∈ truncPolyIdealFinset F M (M - L) then
              (Fintype.card F ^ (M - L) : ℝ) ^ r
            else 0) =
          ∑ x : TruncPoly F M, (Fintype.card F ^ M : ℝ) *
            (if x ∈ truncPolyIdealFinset F M (M - L) then
              (Fintype.card F ^ (M - L) : ℝ) ^ r
            else 0) :=
      Finset.sum_congr rfl fun x _ => hinner x
    rw [hsum1, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      card_truncPolyIdealFinset F (Nat.sub_le M L), nsmul_eq_mul]
    have hsub : M - (M - L) = L := Nat.sub_sub_self hLM
    rw [hsub]
    push_cast
    rw [← mul_assoc, pow_add, mul_comm ((Fintype.card F : ℝ) ^ M)]
  rw [curveLrNorm, hsum]
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F ^ (M - L) : ℝ) := by positivity
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_nn r),
    ← Real.rpow_mul hq_nn, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Cartier-shear reduction of a plane curve `(s, φ(s))` on a ball `s₀ + t^L R_M` when
`φ(s₀ + t^L u) - φ(s₀) = c₁ (t^L u) + c₂ (t^L u)^(p^k)` with `p^k * L ≤ M`. -/
private lemma curveExtOp_ball_norm_of_cartier_linear
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {M L k : ℕ} (hm : 0 < M) (hLM : L ≤ M) (hpkL : p ^ k * L ≤ M)
    (s₀ : TruncPoly F M) (φ : TruncPoly F M → TruncPoly F M) (c₁ c₂ : TruncPoly F M)
    (hφ : ∀ u : TruncPoly F M,
      φ (s₀ + tPow F M L * u) - φ s₀ =
        c₁ * (tPow F M L * u) + c₂ * (tPow F M L * u) ^ (p ^ k)) :
    ∃ f : TruncPoly F M → TruncPoly F M,
      ∀ x : TruncPoly F M × TruncPoly F M,
        ‖curveExtOp (truncPolyResidueChar F M hm) (fun s => (s, φ s))
            (truncPolyBall F M L s₀) x‖ =
          if x.1 + f x.2 ∈ truncPolyIdealFinset F M (M - L) then
            (Fintype.card F ^ (M - L) : ℝ)
          else 0 := by
  let ψ := truncPolyResidueChar F M hm
  let f : TruncPoly F M → TruncPoly F M := fun x₂ =>
    x₂ * c₁ + divTPow F M L (dualCartierShear F p k M (x₂ * c₂ * tPow F M (p ^ k * L)))
  refine ⟨f, fun x => ?_⟩
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqL_pos : (0 : ℝ) < (Fintype.card F ^ L : ℝ) := pow_pos hq_pos L
  have hw_mem :
      dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L)) ∈ truncPolyIdeal F M L := by
    have hmul_mem : x.2 * c₂ * tPow F M (p ^ k * L) ∈ truncPolyIdeal F M (p ^ k * L) := by
      rw [mul_comm _ (tPow F M (p ^ k * L))]
      exact tPow_mul_mem_ideal (p ^ k * L) _
    have h := dualCartierShear_tPow_valuation_le F (l' := 1) (l := p ^ k) (N := L)
      (one_mul (p ^ k)) hpkL hmul_mem
    simpa [one_mul] using h
  have hdiv :
      tPow F M L * divTPow F M L (dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L))) =
        dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L)) :=
    tPow_mul_divTPow hw_mem
  have hscaled :
      (Fintype.card F ^ L : ℂ) * curveExtOp ψ (fun s => (s, φ s)) (truncPolyBall F M L s₀) x =
        ψ (x.1 * s₀ + x.2 * φ s₀) *
          ∑ u : TruncPoly F M, ψ ((x.1 + f x.2) * (tPow F M L * u)) := by
    rw [curveExtOp, ← sum_ball_eq_tPow_sum hLM s₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hφu : φ (s₀ + tPow F M L * u) =
        φ s₀ + c₁ * (tPow F M L * u) + c₂ * (tPow F M L * u) ^ (p ^ k) := by
      have h := hφ u
      calc
        φ (s₀ + tPow F M L * u) = φ s₀ + (φ (s₀ + tPow F M L * u) - φ s₀) := by ring
        _ = φ s₀ + (c₁ * (tPow F M L * u) + c₂ * (tPow F M L * u) ^ (p ^ k)) := by rw [h]
        _ = φ s₀ + c₁ * (tPow F M L * u) + c₂ * (tPow F M L * u) ^ (p ^ k) := by ring
    rw [hφu]
    have hsplit :
        x.1 * (s₀ + tPow F M L * u) +
            x.2 * (φ s₀ + c₁ * (tPow F M L * u) + c₂ * (tPow F M L * u) ^ (p ^ k)) =
          (x.1 * s₀ + x.2 * φ s₀) +
            ((x.1 + x.2 * c₁) * (tPow F M L * u) +
              (x.2 * c₂ * tPow F M (p ^ k * L)) * u ^ (p ^ k)) := by
      rw [mul_pow, tPow_pow]
      ring
    rw [hsplit, AddChar.map_add_eq_mul]
    congr 1
    rw [AddChar.map_add_eq_mul, truncPolyResidueChar_mul_pow_eq_cartierShear F k M hm,
      ← AddChar.map_add_eq_mul]
    congr 1
    dsimp only [f]
    calc
      (x.1 + x.2 * c₁) * (tPow F M L * u) +
          dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L)) * u
          = (x.1 + x.2 * c₁) * (tPow F M L * u) +
              (tPow F M L * divTPow F M L
                (dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L)))) * u := by
        rw [hdiv]
      _ = (x.1 + (x.2 * c₁ + divTPow F M L
            (dualCartierShear F p k M (x.2 * c₂ * tPow F M (p ^ k * L))))) *
            (tPow F M L * u) := by ring
  have hnorm_scaled :
      (Fintype.card F ^ L : ℝ) *
          ‖curveExtOp ψ (fun s => (s, φ s)) (truncPolyBall F M L s₀) x‖ =
        if x.1 + f x.2 ∈ truncPolyIdealFinset F M (M - L) then
          (Fintype.card F ^ M : ℝ)
        else 0 := by
    have h := congrArg norm hscaled
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul,
      (truncPoly_residueChar_nondegenerate F M hm).1, one_mul,
      sum_residueChar_mul_tPow F hm hLM (x.1 + f x.2)] at h
    rw [h]
    split_ifs
    · rw [norm_pow, Complex.norm_natCast]
    · simp
  apply mul_left_cancel₀ hqL_pos.ne'
  rw [hnorm_scaled]
  split_ifs
  · rw [← pow_add, Nat.add_sub_of_le hLM]
  · simp

/-- Exact constant-1 `ℓ² Lʳ` collapse ratio from sheared-ideal indicator norms on `I` and
all `q ^ K` sub-caps `subCapBall F M L N K s₀ a` (`L + K = N ≤ M`). -/
private lemma plane_curve_sheared_ball_collapse_eq
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M L N K : ℕ} (hLKN : L + K = N) (hNM : N ≤ M)
    (ψ : AddChar (TruncPoly F M) ℂ)
    (γ : TruncPoly F M → TruncPoly F M × TruncPoly F M)
    (s₀ : TruncPoly F M) (r : ℝ)
    (hI : curveLrNorm ψ γ (truncPolyBall F M L s₀) r =
      ((Fintype.card F ^ (L + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - L) : ℝ))
    (hcap : ∀ a : TruncPoly F K,
      curveLrNorm ψ γ (subCapBall F M L N K s₀ a) r =
        ((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ)) :
    ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        Real.sqrt (∑ a : TruncPoly F K,
          (curveLrNorm ψ γ (subCapBall F M L N K s₀ a) r) ^ 2) =
      curveLrNorm ψ γ (truncPolyBall F M L s₀) r := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqK_pos : (0 : ℝ) < (Fintype.card F ^ K : ℝ) := pow_pos hq_pos K
  have hcap_nn : (0 : ℝ) ≤
      ((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ) := by
    positivity
  have hsum :
      (∑ a : TruncPoly F K, (curveLrNorm ψ γ (subCapBall F M L N K s₀ a) r) ^ 2) =
        (Fintype.card F ^ K : ℝ) *
          (((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ)) ^ 2 := by
    simp_rw [hcap]
    rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum, hI, Real.sqrt_mul hqK_pos.le, Real.sqrt_sq hcap_nn, Real.sqrt_eq_rpow]
  have hcombine1 :
      ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
          ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2)) =
        (Fintype.card F ^ K : ℝ) * ((Fintype.card F ^ K : ℝ) ^ (-(1 / r))) := by
    rw [← Real.rpow_add hqK_pos]
    have h1 : (1 : ℝ) / 2 - 1 / r + 1 / 2 = 1 + -(1 / r) := by ring
    rw [h1, Real.rpow_add hqK_pos, Real.rpow_one]
  have hcombine2 :
      (Fintype.card F ^ K : ℝ) * (Fintype.card F ^ (M - N) : ℝ) =
        (Fintype.card F ^ (M - L) : ℝ) := by
    rw [← pow_add]
    congr 1
    omega
  have hcombine3 :
      ((Fintype.card F ^ K : ℝ) ^ (-(1 / r))) *
          ((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) =
        ((Fintype.card F ^ (L + M) : ℝ) ^ (1 / r)) := by
    have hNM_eq : (Fintype.card F ^ (N + M) : ℝ) =
        (Fintype.card F ^ K : ℝ) * (Fintype.card F ^ (L + M) : ℝ) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hNM_eq, Real.mul_rpow hqK_pos.le (by positivity), ← mul_assoc,
      ← Real.rpow_add hqK_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc
    ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        (((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2)) *
          (((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ)))
        = (((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
            ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2))) *
            (((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ)) := by
      ring
    _ = ((Fintype.card F ^ K : ℝ) * ((Fintype.card F ^ K : ℝ) ^ (-(1 / r)))) *
          (((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ)) := by
      rw [hcombine1]
    _ = (((Fintype.card F ^ K : ℝ) ^ (-(1 / r))) *
          ((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r))) *
          ((Fintype.card F ^ K : ℝ) * (Fintype.card F ^ (M - N) : ℝ)) := by ring
    _ = ((Fintype.card F ^ (L + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - L) : ℝ) := by
      rw [hcombine3, hcombine2]

/-- **Theorem 1.3(b)(i) — Regular Plane Curves in Characteristic 2**:
Over any finite field `F` of characteristic `2`, for any `M0 ≥ 1`, `L = 2 * M0`, `N = 3 * M0`,
`M = 6 * M0`, and ANY plane curve `(s, φ(s))` whose mod-`t^M` expansion on `I = s₀ + t^L R_M`
is `φ(s₀ + t^L u) - φ(s₀) = c₁ (t^L u) + c₂ (t^L u)^2` (automatic for every analytic curve
since `3L = M`), the `ℓ² Lʳ` decoupling ratio equals `(q ^ M0) ^ (1 / 2 - 1 / r)` with exact
constant `1` (at `r = 6`: `q ^ (M0 / 3) = δ ^ (-1/9)`). -/
theorem char2_plane_curve_reg_l2Lr_collapse
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0)
    (s₀ : TruncPoly F (6 * M0)) (φ : TruncPoly F (6 * M0) → TruncPoly F (6 * M0))
    (c₁ c₂ : TruncPoly F (6 * M0))
    (hφ : ∀ u : TruncPoly F (6 * M0),
      φ (s₀ + tPow F (6 * M0) (2 * M0) * u) - φ s₀ =
        c₁ * (tPow F (6 * M0) (2 * M0) * u) + c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2)
    {r : ℝ} (hr : 0 < r) :
    let hm : 0 < 6 * M0 := by omega
    let ψ := truncPolyResidueChar F (6 * M0) hm
    ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        Real.sqrt (∑ a : TruncPoly F M0,
          (curveLrNorm ψ (fun s => (s, φ s))
            (subCapBall F (6 * M0) (2 * M0) (3 * M0) M0 s₀ a) r) ^ 2) =
      curveLrNorm ψ (fun s => (s, φ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hm ψ
  have : CharP (TruncPoly F (6 * M0)) 2 := truncPoly_charP hm
  have hI_ind := curveExtOp_ball_norm_of_cartier_linear F (p := 2) (k := 1) hm
    (by omega : 2 * M0 ≤ 6 * M0) (by omega : 2 ^ 1 * (2 * M0) ≤ 6 * M0) s₀ φ c₁ c₂
    (by simpa [pow_one] using hφ)
  rcases hI_ind with ⟨fI, hfI⟩
  have hI := curveLrNorm_of_sheared_ideal_indicator (by omega : 2 * M0 ≤ 6 * M0) ψ
    (fun s => (s, φ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) hr fI hfI
  have hcap :
      ∀ a : TruncPoly F M0,
        curveLrNorm ψ (fun s => (s, φ s))
            (subCapBall F (6 * M0) (2 * M0) (3 * M0) M0 s₀ a) r =
          ((Fintype.card F ^ (3 * M0 + 6 * M0) : ℝ) ^ (1 / r)) *
            (Fintype.card F ^ (6 * M0 - 3 * M0) : ℝ) := by
    intro a
    set s₁ := subCapCenter (6 * M0) (2 * M0) M0 s₀ a
    have hφ_sub :
        ∀ v : TruncPoly F (6 * M0),
          φ (s₁ + tPow F (6 * M0) (3 * M0) * v) - φ s₁ =
            c₁ * (tPow F (6 * M0) (3 * M0) * v) +
              (0 : TruncPoly F (6 * M0)) * (tPow F (6 * M0) (3 * M0) * v) ^ (2 ^ 0) := by
      intro v
      set u₁ : TruncPoly F (6 * M0) := liftTrunc M0 (6 * M0) a
      set u₂ : TruncPoly F (6 * M0) := u₁ + tPow F (6 * M0) M0 * v
      have hs₁ : s₁ = s₀ + tPow F (6 * M0) (2 * M0) * u₁ := rfl
      have hs₂ : s₁ + tPow F (6 * M0) (3 * M0) * v = s₀ + tPow F (6 * M0) (2 * M0) * u₂ := by
        have ht : tPow F (6 * M0) (2 * M0) * tPow F (6 * M0) M0 = tPow F (6 * M0) (3 * M0) := by
          rw [← tPow_add]
          congr 1
          omega
        simp only [hs₁, u₂, mul_add, ← mul_assoc, ht]
        ring
      have h1 := hφ u₁
      have h2 := hφ u₂
      have hsq_zero : (tPow F (6 * M0) (3 * M0) * v) ^ 2 = 0 := by
        rw [mul_pow, tPow_pow, tPow_eq_zero_of_ge F (by omega : 6 * M0 ≤ 2 * (3 * M0)), zero_mul]
      have hsq_eq : (tPow F (6 * M0) (2 * M0) * u₂) ^ 2 = (tPow F (6 * M0) (2 * M0) * u₁) ^ 2 := by
        have hdecomp : tPow F (6 * M0) (2 * M0) * u₂ =
            tPow F (6 * M0) (2 * M0) * u₁ + tPow F (6 * M0) (3 * M0) * v := by
          have ht : tPow F (6 * M0) (2 * M0) * tPow F (6 * M0) M0 = tPow F (6 * M0) (3 * M0) := by
            rw [← tPow_add]
            congr 1
            omega
          simp only [u₂, mul_add, ← mul_assoc, ht]
        rw [hdecomp, add_pow_char, hsq_zero, add_zero]
      have hlin : tPow F (6 * M0) (2 * M0) * u₂ - tPow F (6 * M0) (2 * M0) * u₁ =
          tPow F (6 * M0) (3 * M0) * v := by
        have ht : tPow F (6 * M0) (2 * M0) * tPow F (6 * M0) M0 = tPow F (6 * M0) (3 * M0) := by
          rw [← tPow_add]
          congr 1
          omega
        simp only [u₂, mul_add, ← mul_assoc, ht]
        ring
      calc
        φ (s₁ + tPow F (6 * M0) (3 * M0) * v) - φ s₁
            = (φ (s₀ + tPow F (6 * M0) (2 * M0) * u₂) - φ s₀) -
                (φ (s₀ + tPow F (6 * M0) (2 * M0) * u₁) - φ s₀) := by rw [hs₂, hs₁]; ring
        _ = (c₁ * (tPow F (6 * M0) (2 * M0) * u₂) + c₂ * (tPow F (6 * M0) (2 * M0) * u₂) ^ 2) -
              (c₁ * (tPow F (6 * M0) (2 * M0) * u₁) + c₂ * (tPow F (6 * M0) (2 * M0) * u₁) ^ 2) := by
          rw [h2, h1]
        _ = c₁ * (tPow F (6 * M0) (2 * M0) * u₂ - tPow F (6 * M0) (2 * M0) * u₁) := by
          rw [hsq_eq]; ring
        _ = c₁ * (tPow F (6 * M0) (3 * M0) * v) +
              (0 : TruncPoly F (6 * M0)) * (tPow F (6 * M0) (3 * M0) * v) ^ (2 ^ 0) := by
          rw [hlin, zero_mul, add_zero]
    rcases curveExtOp_ball_norm_of_cartier_linear F (p := 2) (k := 0) hm
      (by omega : 3 * M0 ≤ 6 * M0) (by simp; omega) s₁ φ c₁ 0 hφ_sub with ⟨fa, hfa⟩
    exact curveLrNorm_of_sheared_ideal_indicator (by omega : 3 * M0 ≤ 6 * M0) ψ
      (fun s => (s, φ s)) (truncPolyBall F (6 * M0) (3 * M0) s₁) hr fa hfa
  exact plane_curve_sheared_ball_collapse_eq (by omega : 2 * M0 + M0 = 3 * M0)
    (by omega : 3 * M0 ≤ 6 * M0) ψ (fun s => (s, φ s)) s₀ r hI hcap

private lemma truncMap_add_eq {F : Type*} [CommRing F] {N M : ℕ} (hNM : N ≤ M)
    (a b : TruncPoly F M) :
    truncMap hNM (a + b) = truncMap hNM a + truncMap hNM b := by
  ext j
  simp [truncMap_coeff, TruncPoly.add_coeff]

private lemma truncMap_neg_eq {F : Type*} [CommRing F] {N M : ℕ} (hNM : N ≤ M)
    (a : TruncPoly F M) :
    truncMap hNM (-a) = -truncMap hNM a := by
  ext j
  simp [truncMap_coeff, TruncPoly.neg_coeff]

private lemma truncMap_mul_eq {F : Type*} [CommRing F] {N M : ℕ} (hNM : N ≤ M)
    (a b : TruncPoly F M) :
    truncMap hNM (a * b) = truncMap hNM a * truncMap hNM b := by
  have hsum_cast : ∀ (g : Fin M → F), (∀ x : Fin M, N ≤ x.1 → g x = 0) →
      ∑ x : Fin M, g x = ∑ x : Fin N, g (Fin.castLE hNM x) := by
    intro g hg
    have hmap : ∑ x : Fin N, g (Fin.castLE hNM x) =
        ∑ x ∈ Finset.univ.map (Fin.castLEEmb hNM), g x := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    apply hg x
    by_contra hlt
    apply hx
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨⟨x.1, not_le.mp hlt⟩, rfl⟩
  ext j
  rw [truncMap_coeff, TruncPoly.mul_coeff, TruncPoly.mul_coeff]
  rw [hsum_cast (fun u => ∑ v : Fin M, if u.1 + v.1 = j.1 then a.coeff u * b.coeff v else 0)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsum_cast (fun v => if (Fin.castLE hNM u).1 + v.1 = j.1 then
        a.coeff (Fin.castLE hNM u) * b.coeff v else 0)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [Fin.castLE, truncMap_coeff]
    · intro v hv
      have hne : u.1 + v.1 ≠ j.1 := by have := j.2; omega
      simp [Fin.castLE, hne]
  · intro u hu
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : u.1 + v.1 ≠ j.1 := by have := j.2; omega
    simp [hne]

private lemma mem_truncPolyIdealFinset_iff_truncMap_eq_zero
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {M k : ℕ} (hk : k ≤ M) (z : TruncPoly F M) :
    z ∈ truncPolyIdealFinset F M k ↔ truncMap hk z = 0 := by
  rw [mem_truncPolyIdealFinset]
  constructor
  · intro hz
    ext j
    rw [truncMap_coeff, TruncPoly.zero_coeff]
    exact hz ⟨j.1, lt_of_lt_of_le j.2 hk⟩ j.2
  · intro hz j hj
    have h := congrArg (fun p : TruncPoly F k => p.coeff ⟨j.1, hj⟩) hz
    simpa [truncMap_coeff] using h

/-- Exact quotient projection identity connecting the shifted Cartier shear on `TruncPoly F (6 * M0)`
with `dualCartierShearQuot F 2 1 (6 * M0) (2 * M0)` on `TruncPoly F (6 * M0 - 2 * M0)`. -/
private lemma truncMap_divTPow_dualCartierShear_char2
    (F : Type*) [Field F] [Fintype F] [CharP F 2]
    {M0 : ℕ} (hM0 : 1 ≤ M0) (z : TruncPoly F (6 * M0)) :
    truncMap (Nat.sub_le (6 * M0) (2 * M0))
        (divTPow F (6 * M0) (2 * M0)
          (dualCartierShear F 2 1 (6 * M0) (z * tPow F (6 * M0) (4 * M0)))) =
      dualCartierShearQuot F 2 1 (6 * M0) (2 * M0) (by omega) (by omega) (by omega)
        (truncMap (Nat.sub_le (6 * M0) (2 * M0)) z) := by
  ext j
  rw [truncMap_coeff]
  dsimp only [divTPow]
  have hj_add : j.1 + 2 * M0 < 6 * M0 := by have := j.2; omega
  simp only [hj_add, ↓reduceDIte, dualCartierShear_coeff]
  change (if h1 : 2 ^ 1 * (6 * M0 - 1 - (j.1 + 2 * M0)) < 6 * M0 then
      frobInv F 2 1 ((z * tPow F (6 * M0) (4 * M0)).coeff
        ⟨6 * M0 - 1 - 2 ^ 1 * (6 * M0 - 1 - (j.1 + 2 * M0)), by omega⟩) else 0) =
    if h3 : 2 ^ 1 * (6 * M0 - 1 - j.1) < 6 * M0 then
      frobInv F 2 1 ((truncMap (Nat.sub_le (6 * M0) (2 * M0)) z).coeff
        ⟨6 * M0 - 1 - 2 ^ 1 * (6 * M0 - 1 - j.1), _⟩) else 0
  by_cases h3 : 2 ^ 1 * (6 * M0 - 1 - j.1) < 6 * M0
  · have h1 : 2 ^ 1 * (6 * M0 - 1 - (j.1 + 2 * M0)) < 6 * M0 := by have := j.2; omega
    simp only [h3, h1, ↓reduceDIte]
    rw [mul_comm z (tPow F (6 * M0) (4 * M0)), tPow_mul_coeff]
    have h2 : 4 * M0 ≤ 6 * M0 - 1 - 2 ^ 1 * (6 * M0 - 1 - (j.1 + 2 * M0)) := by
      have := j.2; omega
    simp only [h2, ↓reduceDIte, truncMap_coeff]
    congr 2
    apply Fin.ext
    dsimp
    have := j.2
    omega
  · simp only [h3, ↓reduceDIte]
    split_ifs with h1
    · rw [mul_comm z (tPow F (6 * M0) (4 * M0)), tPow_mul_coeff]
      have h2 : ¬ 4 * M0 ≤ 6 * M0 - 1 - 2 ^ 1 * (6 * M0 - 1 - (j.1 + 2 * M0)) := by
        have := j.2; omega
      simp only [h2, ↓reduceDIte, map_zero]
    · rfl

/-- Linear plane-curve ball norm when `γ₁(s₁ + t^L v) - γ₁(s₁) = t^L v` and
`γ₂(s₁ + t^L v) - γ₂(s₁) = c₁ (t^L v)`. -/
private lemma curveExtOp_ball_norm_of_linear_pair
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {M L : ℕ} (hm : 0 < M) (hLM : L ≤ M)
    (s₁ : TruncPoly F M) (γ₁ γ₂ : TruncPoly F M → TruncPoly F M) (c₁ : TruncPoly F M)
    (hγ₁ : ∀ v : TruncPoly F M, γ₁ (s₁ + tPow F M L * v) - γ₁ s₁ = tPow F M L * v)
    (hγ₂ : ∀ v : TruncPoly F M, γ₂ (s₁ + tPow F M L * v) - γ₂ s₁ = c₁ * (tPow F M L * v)) :
    ∀ x : TruncPoly F M × TruncPoly F M,
      ‖curveExtOp (truncPolyResidueChar F M hm) (fun s => (γ₁ s, γ₂ s))
          (truncPolyBall F M L s₁) x‖ =
        if x.1 + x.2 * c₁ ∈ truncPolyIdealFinset F M (M - L) then
          (Fintype.card F ^ (M - L) : ℝ)
        else 0 := by
  let ψ := truncPolyResidueChar F M hm
  intro x
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqL_pos : (0 : ℝ) < (Fintype.card F ^ L : ℝ) := pow_pos hq_pos L
  have hscaled :
      (Fintype.card F ^ L : ℂ) *
          curveExtOp ψ (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F M L s₁) x =
        ψ (x.1 * γ₁ s₁ + x.2 * γ₂ s₁) *
          ∑ v : TruncPoly F M, ψ ((x.1 + x.2 * c₁) * (tPow F M L * v)) := by
    rw [curveExtOp, ← sum_ball_eq_tPow_sum hLM s₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : γ₁ (s₁ + tPow F M L * v) = γ₁ s₁ + tPow F M L * v := by
      have := hγ₁ v; calc
        γ₁ (s₁ + tPow F M L * v) = γ₁ s₁ + (γ₁ (s₁ + tPow F M L * v) - γ₁ s₁) := by ring
        _ = γ₁ s₁ + tPow F M L * v := by rw [this]
    have h2 : γ₂ (s₁ + tPow F M L * v) = γ₂ s₁ + c₁ * (tPow F M L * v) := by
      have := hγ₂ v; calc
        γ₂ (s₁ + tPow F M L * v) = γ₂ s₁ + (γ₂ (s₁ + tPow F M L * v) - γ₂ s₁) := by ring
        _ = γ₂ s₁ + c₁ * (tPow F M L * v) := by rw [this]
    rw [h1, h2]
    have hsplit :
        x.1 * (γ₁ s₁ + tPow F M L * v) + x.2 * (γ₂ s₁ + c₁ * (tPow F M L * v)) =
          (x.1 * γ₁ s₁ + x.2 * γ₂ s₁) + (x.1 + x.2 * c₁) * (tPow F M L * v) := by ring
    rw [hsplit, AddChar.map_add_eq_mul]
  have hnorm_scaled :
      (Fintype.card F ^ L : ℝ) *
          ‖curveExtOp ψ (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F M L s₁) x‖ =
        if x.1 + x.2 * c₁ ∈ truncPolyIdealFinset F M (M - L) then
          (Fintype.card F ^ M : ℝ)
        else 0 := by
    have h := congrArg norm hscaled
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul,
      (truncPoly_residueChar_nondegenerate F M hm).1, one_mul,
      sum_residueChar_mul_tPow F hm hLM (x.1 + x.2 * c₁)] at h
    rw [h]
    split_ifs
    · rw [norm_pow, Complex.norm_natCast]
    · simp
  apply mul_left_cancel₀ hqL_pos.ne'
  rw [hnorm_scaled]
  split_ifs
  · rw [← pow_add, Nat.add_sub_of_le hLM]
  · simp

/-- Non-graph characteristic-2 Cartier-shear reduction using
`truncPoly_cartier_weighted_quotient_bijective` to invert the quadratic self-coupling
`a₂` in the first coordinate `γ₁` on the quotient `TruncPoly F (6 * M0 - 2 * M0)`. -/
private lemma curveExtOp_ball_norm_of_char2_nongraph_quad
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0)
    (s₀ : TruncPoly F (6 * M0))
    (γ₁ γ₂ : TruncPoly F (6 * M0) → TruncPoly F (6 * M0))
    (a₂ c₁ c₂ : TruncPoly F (6 * M0))
    (hγ₁ : ∀ u : TruncPoly F (6 * M0),
      γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₁ s₀ =
        (tPow F (6 * M0) (2 * M0) * u) + a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2)
    (hγ₂ : ∀ u : TruncPoly F (6 * M0),
      γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₂ s₀ =
        c₁ * (tPow F (6 * M0) (2 * M0) * u) + c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2) :
    let hm : 0 < 6 * M0 := by omega
    ∃ fI : TruncPoly F (6 * M0) → TruncPoly F (6 * M0),
      ∀ x : TruncPoly F (6 * M0) × TruncPoly F (6 * M0),
        ‖curveExtOp (truncPolyResidueChar F (6 * M0) hm) (fun s => (γ₁ s, γ₂ s))
            (truncPolyBall F (6 * M0) (2 * M0) s₀) x‖ =
          if x.1 + fI x.2 ∈ truncPolyIdealFinset F (6 * M0) (6 * M0 - 2 * M0) then
            (Fintype.card F ^ (6 * M0 - 2 * M0) : ℝ)
          else 0 := by
  intro hm
  let ψ := truncPolyResidueChar F (6 * M0) hm
  have hsub : 6 * M0 - 2 * M0 ≤ 6 * M0 := Nat.sub_le (6 * M0) (2 * M0)
  let Q := dualCartierShearQuot F 2 1 (6 * M0) (2 * M0) (by omega) (by omega) (by omega)
  let Φ : TruncPoly F (6 * M0 - 2 * M0) → TruncPoly F (6 * M0 - 2 * M0) :=
    fun w => w + Q (truncMap hsub a₂ * w)
  have hΦ_bij : Function.Bijective Φ :=
    (truncPoly_cartier_weighted_quotient_bijective F 2 1 (6 * M0) (2 * M0)
      (by omega) (by omega) (by omega) (truncMap hsub a₂)).1
  let Φ_equiv := Equiv.ofBijective Φ hΦ_bij
  let b : TruncPoly F (6 * M0) → TruncPoly F (6 * M0 - 2 * M0) := fun x₂ =>
    truncMap hsub (x₂ * c₁) + Q (truncMap hsub (x₂ * c₂))
  let fI : TruncPoly F (6 * M0) → TruncPoly F (6 * M0) := fun x₂ =>
    -liftTrunc (6 * M0 - 2 * M0) (6 * M0) (Φ_equiv.symm (-b x₂))
  refine ⟨fI, fun x => ?_⟩
  let g : TruncPoly F (6 * M0) :=
    (x.1 + x.2 * c₁) + divTPow F (6 * M0) (2 * M0)
      (dualCartierShear F 2 1 (6 * M0) ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)))
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hqL_pos : (0 : ℝ) < (Fintype.card F ^ (2 * M0) : ℝ) := pow_pos hq_pos (2 * M0)
  have hw_mem :
      dualCartierShear F 2 1 (6 * M0) ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)) ∈
        truncPolyIdeal F (6 * M0) (2 * M0) := by
    have h4 : 2 * (2 * M0) = 4 * M0 := by omega
    have hmul_mem :
        (x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (2 ^ 1 * (2 * M0)) ∈
          truncPolyIdeal F (6 * M0) (2 ^ 1 * (2 * M0)) := by
      rw [mul_comm _ (tPow F (6 * M0) (2 ^ 1 * (2 * M0)))]
      exact tPow_mul_mem_ideal (2 ^ 1 * (2 * M0)) _
    have h := dualCartierShear_tPow_valuation_le F (p := 2) (k := 1) (M := 6 * M0)
      (l' := 1) (l := 2 ^ 1) (N := 2 * M0) (one_mul (2 ^ 1)) (by omega) hmul_mem
    simpa [one_mul, pow_one, h4] using h
  have hdiv :
      tPow F (6 * M0) (2 * M0) *
          divTPow F (6 * M0) (2 * M0)
            (dualCartierShear F 2 1 (6 * M0)
              ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0))) =
        dualCartierShear F 2 1 (6 * M0)
          ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)) :=
    tPow_mul_divTPow hw_mem
  have hscaled :
      (Fintype.card F ^ (2 * M0) : ℂ) *
          curveExtOp ψ (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) x =
        ψ (x.1 * γ₁ s₀ + x.2 * γ₂ s₀) *
          ∑ u : TruncPoly F (6 * M0), ψ (g * (tPow F (6 * M0) (2 * M0) * u)) := by
    rw [curveExtOp, ← sum_ball_eq_tPow_sum (by omega : 2 * M0 ≤ 6 * M0) s₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * u) =
        γ₁ s₀ + (tPow F (6 * M0) (2 * M0) * u) + a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2 := by
      have := hγ₁ u; calc
        γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * u)
            = γ₁ s₀ + (γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₁ s₀) := by ring
        _ = γ₁ s₀ + ((tPow F (6 * M0) (2 * M0) * u) +
              a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2) := by rw [this]
        _ = γ₁ s₀ + (tPow F (6 * M0) (2 * M0) * u) +
              a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2 := by ring
    have h2 : γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * u) =
        γ₂ s₀ + c₁ * (tPow F (6 * M0) (2 * M0) * u) + c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2 := by
      have := hγ₂ u; calc
        γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * u)
            = γ₂ s₀ + (γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₂ s₀) := by ring
        _ = γ₂ s₀ + (c₁ * (tPow F (6 * M0) (2 * M0) * u) +
              c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2) := by rw [this]
        _ = γ₂ s₀ + c₁ * (tPow F (6 * M0) (2 * M0) * u) +
              c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2 := by ring
    rw [h1, h2]
    have hsplit :
        x.1 * (γ₁ s₀ + (tPow F (6 * M0) (2 * M0) * u) + a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2) +
            x.2 * (γ₂ s₀ + c₁ * (tPow F (6 * M0) (2 * M0) * u) +
              c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2) =
          (x.1 * γ₁ s₀ + x.2 * γ₂ s₀) +
            ((x.1 + x.2 * c₁) * (tPow F (6 * M0) (2 * M0) * u) +
              ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)) * u ^ (2 ^ 1)) := by
      rw [mul_pow, tPow_pow, pow_one]
      have h4 : 2 * (2 * M0) = 4 * M0 := by omega
      rw [h4]
      ring
    rw [hsplit, AddChar.map_add_eq_mul]
    congr 1
    rw [AddChar.map_add_eq_mul, truncPolyResidueChar_mul_pow_eq_cartierShear F 1 (6 * M0) hm,
      ← AddChar.map_add_eq_mul]
    congr 1
    dsimp only [g]
    calc
      (x.1 + x.2 * c₁) * (tPow F (6 * M0) (2 * M0) * u) +
          dualCartierShear F 2 1 (6 * M0)
            ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)) * u
          = (x.1 + x.2 * c₁) * (tPow F (6 * M0) (2 * M0) * u) +
              (tPow F (6 * M0) (2 * M0) * divTPow F (6 * M0) (2 * M0)
                (dualCartierShear F 2 1 (6 * M0)
                  ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)))) * u := by
        rw [hdiv]
      _ = ((x.1 + x.2 * c₁) + divTPow F (6 * M0) (2 * M0)
            (dualCartierShear F 2 1 (6 * M0)
              ((x.1 * a₂ + x.2 * c₂) * tPow F (6 * M0) (4 * M0)))) *
            (tPow F (6 * M0) (2 * M0) * u) := by ring
  have hmem_iff :
      g ∈ truncPolyIdealFinset F (6 * M0) (6 * M0 - 2 * M0) ↔
        x.1 + fI x.2 ∈ truncPolyIdealFinset F (6 * M0) (6 * M0 - 2 * M0) := by
    rw [mem_truncPolyIdealFinset_iff_truncMap_eq_zero hsub,
      mem_truncPolyIdealFinset_iff_truncMap_eq_zero hsub]
    have hg_proj : truncMap hsub g = Φ (truncMap hsub x.1) + b x.2 := by
      dsimp only [g, Φ, b, Q]
      rw [truncMap_add_eq, truncMap_add_eq, truncMap_divTPow_dualCartierShear_char2 F hM0,
        truncMap_add_eq, map_add, truncMap_mul_eq hsub x.1 a₂,
        mul_comm (truncMap hsub x.1) (truncMap hsub a₂)]
      abel
    have hfI_proj : truncMap hsub (x.1 + fI x.2) = truncMap hsub x.1 - Φ_equiv.symm (-b x.2) := by
      dsimp only [fI]
      rw [truncMap_add_eq, truncMap_neg_eq, truncMap_liftTrunc, sub_eq_add_neg]
    rw [hg_proj, hfI_proj, sub_eq_zero, add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      have h' : Φ_equiv (truncMap hsub x.1) = -b x.2 := h
      exact (Φ_equiv.eq_symm_apply).mpr h'
    · intro h
      exact (Φ_equiv.eq_symm_apply).mp h
  have hnorm_scaled :
      (Fintype.card F ^ (2 * M0) : ℝ) *
          ‖curveExtOp ψ (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) x‖ =
        if x.1 + fI x.2 ∈ truncPolyIdealFinset F (6 * M0) (6 * M0 - 2 * M0) then
          (Fintype.card F ^ (6 * M0) : ℝ)
        else 0 := by
    have h := congrArg norm hscaled
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul,
      (truncPoly_residueChar_nondegenerate F (6 * M0) hm).1, one_mul,
      sum_residueChar_mul_tPow F hm (by omega : 2 * M0 ≤ 6 * M0) g] at h
    rw [h]
    simp only [hmem_iff]
    split_ifs
    · rw [norm_pow, Complex.norm_natCast]
    · simp
  apply mul_left_cancel₀ hqL_pos.ne'
  rw [hnorm_scaled]
  split_ifs
  · rw [← pow_add, Nat.add_sub_of_le (by omega : 2 * M0 ≤ 6 * M0)]
  · simp

/-- **Theorem 1.3(b)(i) — Genuine Non-Graph Regular Plane Curves in Characteristic 2**:
For ANY regular non-graph plane curve `γ = (γ₁, γ₂)` in characteristic `2` whose mod-`t^(6 M0)`
local expansion on `I = s₀ + t^(2 M0) R_{6 M0}` includes an arbitrary quadratic self-coupling
term `a₂ (t^(2 M0) u)^2` in the first coordinate `γ₁`, the nilpotent quotient bijection
`truncPoly_cartier_weighted_quotient_bijective` inverts `w ↦ w + Q(a₂ * w)` on
`TruncPoly F (6 * M0 - 2 * M0)` and yields exact constant-1 `ℓ² Lʳ` collapse
`(q ^ M0) ^ (1 / 2 - 1 / r)`. -/
theorem char2_plane_curve_nongraph_nilpotent_l2Lr_collapse
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0)
    (s₀ : TruncPoly F (6 * M0))
    (γ₁ γ₂ : TruncPoly F (6 * M0) → TruncPoly F (6 * M0))
    (a₂ c₁ c₂ : TruncPoly F (6 * M0))
    (hγ₁ : ∀ u : TruncPoly F (6 * M0),
      γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₁ s₀ =
        (tPow F (6 * M0) (2 * M0) * u) + a₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2)
    (hγ₂ : ∀ u : TruncPoly F (6 * M0),
      γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * u) - γ₂ s₀ =
        c₁ * (tPow F (6 * M0) (2 * M0) * u) + c₂ * (tPow F (6 * M0) (2 * M0) * u) ^ 2)
    {r : ℝ} (hr : 0 < r) :
    let hm : 0 < 6 * M0 := by omega
    let ψ := truncPolyResidueChar F (6 * M0) hm
    ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        Real.sqrt (∑ a : TruncPoly F M0,
          (curveLrNorm ψ (fun s => (γ₁ s, γ₂ s))
            (subCapBall F (6 * M0) (2 * M0) (3 * M0) M0 s₀ a) r) ^ 2) =
      curveLrNorm ψ (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hm ψ
  have : CharP (TruncPoly F (6 * M0)) 2 := truncPoly_charP hm
  rcases curveExtOp_ball_norm_of_char2_nongraph_quad F hM0 s₀ γ₁ γ₂ a₂ c₁ c₂ hγ₁ hγ₂ with ⟨fI, hfI⟩
  have hI := curveLrNorm_of_sheared_ideal_indicator (by omega : 2 * M0 ≤ 6 * M0) ψ
    (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F (6 * M0) (2 * M0) s₀) hr fI hfI
  have hcap :
      ∀ a : TruncPoly F M0,
        curveLrNorm ψ (fun s => (γ₁ s, γ₂ s))
            (subCapBall F (6 * M0) (2 * M0) (3 * M0) M0 s₀ a) r =
          ((Fintype.card F ^ (3 * M0 + 6 * M0) : ℝ) ^ (1 / r)) *
            (Fintype.card F ^ (6 * M0 - 3 * M0) : ℝ) := by
    intro a
    set s₁ := subCapCenter (6 * M0) (2 * M0) M0 s₀ a
    have hsub_pair :
        (∀ v : TruncPoly F (6 * M0),
          γ₁ (s₁ + tPow F (6 * M0) (3 * M0) * v) - γ₁ s₁ = tPow F (6 * M0) (3 * M0) * v) ∧
        (∀ v : TruncPoly F (6 * M0),
          γ₂ (s₁ + tPow F (6 * M0) (3 * M0) * v) - γ₂ s₁ =
            c₁ * (tPow F (6 * M0) (3 * M0) * v)) := by
      have hdecomp_all : ∀ v : TruncPoly F (6 * M0),
          let u₁ : TruncPoly F (6 * M0) := liftTrunc M0 (6 * M0) a
          let u₂ : TruncPoly F (6 * M0) := u₁ + tPow F (6 * M0) M0 * v
          s₁ = s₀ + tPow F (6 * M0) (2 * M0) * u₁ ∧
          s₁ + tPow F (6 * M0) (3 * M0) * v = s₀ + tPow F (6 * M0) (2 * M0) * u₂ ∧
          (tPow F (6 * M0) (2 * M0) * u₂) ^ 2 = (tPow F (6 * M0) (2 * M0) * u₁) ^ 2 ∧
          tPow F (6 * M0) (2 * M0) * u₂ - tPow F (6 * M0) (2 * M0) * u₁ =
            tPow F (6 * M0) (3 * M0) * v := by
        intro v
        dsimp only
        have ht : tPow F (6 * M0) (2 * M0) * tPow F (6 * M0) M0 = tPow F (6 * M0) (3 * M0) := by
          rw [← tPow_add]; congr 1; omega
        have hdecomp : tPow F (6 * M0) (2 * M0) * (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v) =
            tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a + tPow F (6 * M0) (3 * M0) * v := by
          simp only [mul_add, ← mul_assoc, ht]
        have hsq_zero : (tPow F (6 * M0) (3 * M0) * v) ^ 2 = 0 := by
          rw [mul_pow, tPow_pow, tPow_eq_zero_of_ge F (by omega : 6 * M0 ≤ 2 * (3 * M0)), zero_mul]
        refine ⟨rfl, ?_, ?_, ?_⟩
        · change s₀ + tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a +
              tPow F (6 * M0) (3 * M0) * v = _
          rw [hdecomp]; ring
        · rw [hdecomp, add_pow_char, hsq_zero, add_zero]
        · rw [hdecomp]; ring
      refine ⟨fun v => ?_, fun v => ?_⟩
      · rcases hdecomp_all v with ⟨hs₁, hs₂, hsq, hlin⟩
        have h1 := hγ₁ (liftTrunc M0 (6 * M0) a)
        have h2 := hγ₁ (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)
        calc
          γ₁ (s₁ + tPow F (6 * M0) (3 * M0) * v) - γ₁ s₁
              = (γ₁ (s₀ + tPow F (6 * M0) (2 * M0) *
                    (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) - γ₁ s₀) -
                  (γ₁ (s₀ + tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) - γ₁ s₀) := by
            rw [hs₂, hs₁]; ring
          _ = ((tPow F (6 * M0) (2 * M0) * (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) +
                a₂ * (tPow F (6 * M0) (2 * M0) *
                  (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) ^ 2) -
                ((tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) +
                  a₂ * (tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) ^ 2) := by
            rw [h2, h1]
          _ = tPow F (6 * M0) (2 * M0) * (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v) -
                tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a := by rw [hsq]; ring
          _ = tPow F (6 * M0) (3 * M0) * v := hlin
      · rcases hdecomp_all v with ⟨hs₁, hs₂, hsq, hlin⟩
        have h1 := hγ₂ (liftTrunc M0 (6 * M0) a)
        have h2 := hγ₂ (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)
        calc
          γ₂ (s₁ + tPow F (6 * M0) (3 * M0) * v) - γ₂ s₁
              = (γ₂ (s₀ + tPow F (6 * M0) (2 * M0) *
                    (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) - γ₂ s₀) -
                  (γ₂ (s₀ + tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) - γ₂ s₀) := by
            rw [hs₂, hs₁]; ring
          _ = (c₁ * (tPow F (6 * M0) (2 * M0) * (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) +
                c₂ * (tPow F (6 * M0) (2 * M0) *
                  (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v)) ^ 2) -
                (c₁ * (tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) +
                  c₂ * (tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) ^ 2) := by
            rw [h2, h1]
          _ = c₁ * (tPow F (6 * M0) (2 * M0) * (liftTrunc M0 (6 * M0) a + tPow F (6 * M0) M0 * v) -
                tPow F (6 * M0) (2 * M0) * liftTrunc M0 (6 * M0) a) := by rw [hsq]; ring
          _ = c₁ * (tPow F (6 * M0) (3 * M0) * v) := by rw [hlin]
    have hfa := curveExtOp_ball_norm_of_linear_pair F (p := 2) hm
      (by omega : 3 * M0 ≤ 6 * M0) s₁ γ₁ γ₂ c₁ hsub_pair.1 hsub_pair.2
    exact curveLrNorm_of_sheared_ideal_indicator (by omega : 3 * M0 ≤ 6 * M0) ψ
      (fun s => (γ₁ s, γ₂ s)) (truncPolyBall F (6 * M0) (3 * M0) s₁) hr (fun x₂ => x₂ * c₁) hfa
  exact plane_curve_sheared_ball_collapse_eq (by omega : 2 * M0 + M0 = 3 * M0)
    (by omega : 3 * M0 ≤ 6 * M0) ψ (fun s => (γ₁ s, γ₂ s)) s₀ r hI hcap

/-- Kernel cardinality of `x₁ ↦ dualCartierShear F 2 1 (4 * M0) (x₁ * t^(2 * M0))`:
exactly `M0` odd coordinates below `2 * M0` vanish, giving `q ^ (3 * M0)` solutions. -/
private lemma card_ker_char2_frob_shear
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {M0 : ℕ} (hM0 : 1 ≤ M0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (Finset.univ.filter (fun x₁ : TruncPoly F (4 * M0) =>
        dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0)).card =
      Fintype.card F ^ (3 * M0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Fin (4 * M0) → Prop := fun i => i.1 < 2 * M0 ∧ i.1 % 2 = 1
  have hker_iff :
      ∀ x₁ : TruncPoly F (4 * M0),
        dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 ↔
          ∀ i : Fin (4 * M0), P i → x₁.coeff i = 0 := by
    intro x₁
    constructor
    · intro h i hi
      let j : Fin (4 * M0) := ⟨3 * M0 + i.1 / 2, by omega⟩
      have h0 : (dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0))).coeff j = 0 := by
        rw [h]; rfl
      rw [dualCartierShear_coeff] at h0
      have hcond : 2 ^ 1 * (4 * M0 - 1 - j.1) < 4 * M0 := by dsimp [j]; omega
      simp only [hcond, ↓reduceDIte] at h0
      have hcoeff0 :
          (x₁ * tPow F (4 * M0) (2 * M0)).coeff ⟨4 * M0 - 1 - 2 ^ 1 * (4 * M0 - 1 - j.1), by omega⟩ = 0 :=
        (frobInv F 2 1).map_eq_zero_iff.mp h0
      rw [mul_comm x₁ (tPow F (4 * M0) (2 * M0)), tPow_mul_coeff] at hcoeff0
      have hge : 2 * M0 ≤ (⟨4 * M0 - 1 - 2 ^ 1 * (4 * M0 - 1 - j.1), by omega⟩ : Fin (4 * M0)).1 := by
        dsimp [j]; omega
      simp only [hge, ↓reduceDIte] at hcoeff0
      have hidx : (⟨4 * M0 - 1 - 2 ^ 1 * (4 * M0 - 1 - j.1) - 2 * M0, by omega⟩ : Fin (4 * M0)) = i := by
        apply Fin.ext
        dsimp [j]
        have hmod := hi.2
        have hlt := hi.1
        omega
      rwa [hidx] at hcoeff0
    · intro hx
      ext j
      rw [dualCartierShear_coeff, TruncPoly.zero_coeff]
      split_ifs with hcond
      · rw [mul_comm x₁ (tPow F (4 * M0) (2 * M0)), tPow_mul_coeff]
        split_ifs with hge
        · have hPi : P ⟨4 * M0 - 1 - 2 ^ 1 * (4 * M0 - 1 - j.1) - 2 * M0, by omega⟩ := by
            dsimp only [P] at hge ⊢
            omega
          rw [hx _ hPi, map_zero]
        · exact map_zero _
      · rfl
  have hfilt_eq :
      Finset.univ.filter (fun x₁ : TruncPoly F (4 * M0) =>
          dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0) =
        Finset.univ.filter (fun x₁ : TruncPoly F (4 * M0) => ∀ i : Fin (4 * M0), P i → x₁.coeff i = 0) := by
    ext x₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hker_iff x₁
  rw [hfilt_eq]
  let S : Finset (Fin (4 * M0)) := Finset.univ.filter (fun i : Fin (4 * M0) => ¬ P i)
  have hS_card : S.card = 3 * M0 := by
    have hP_card : (Finset.univ.filter (fun i : Fin (4 * M0) => P i)).card = M0 := by
      have hbij : (Finset.univ.filter (fun i : Fin (4 * M0) => P i)).card = (Finset.univ : Finset (Fin M0)).card := by
        symm
        refine Finset.card_bij (fun t _ => (⟨2 * t.1 + 1, by have := t.2; omega⟩ : Fin (4 * M0)))
          ?_ ?_ ?_
        · intro t _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          have := t.2
          omega
        · intro t₁ _ t₂ _ heq
          have hval : 2 * t₁.1 + 1 = 2 * t₂.1 + 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
          refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp
          omega
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsum : (Finset.univ.filter (fun i : Fin (4 * M0) => P i)).card + S.card =
        (Finset.univ : Finset (Fin (4 * M0))).card := by
      simpa only [Finset.card_eq_sum_ones, S] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * M0))) P (fun _ => 1)
    rw [Finset.card_univ, Fintype.card_fin, hP_card] at hsum
    omega
  let e : {x₁ : TruncPoly F (4 * M0) // ∀ i : Fin (4 * M0), P i → x₁.coeff i = 0} ≃
      ({i : Fin (4 * M0) // i ∈ S} → F) :=
    { toFun := fun x i => x.1.coeff i.1
      invFun := fun g =>
        ⟨⟨fun i => if h : i ∈ S then g ⟨i, h⟩ else 0⟩, by
          intro i hi
          have hnot : i ∉ S := by simp [S, hi]
          simp [hnot]⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext i
        dsimp only
        by_cases h : i ∈ S
        · simp [h]
        · have hPi : P i := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
            exact h
          simp [h, x.2 i hPi]
      right_inv := fun g => by
        funext i
        simp [i.2] }
  have hcard :
      (Finset.univ.filter (fun x₁ : TruncPoly F (4 * M0) => ∀ i : Fin (4 * M0), P i → x₁.coeff i = 0)).card =
        Fintype.card {x₁ : TruncPoly F (4 * M0) // ∀ i : Fin (4 * M0), P i → x₁.coeff i = 0} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hS_card]

/-- **Theorem 1.3(b)(i) — `D^{(1)} γ = 0` Prototype `γ(s) = (s^2, s^4)` in Characteristic 2 (`r > 0`)**:
For any `M0 ≥ 1`, `L = M0`, `N = 2 * M0`, `M = 4 * M0`, any basepoint `s₀ : TruncPoly F (4 * M0)`,
and any `r > 0`, the `ℓ² Lʳ` decoupling ratio for `γ(s) = (s^2, s^4)` equals
`(q ^ M0) ^ (1 / 2 - 1 / r)` with exact constant `1`. -/
theorem char2_frob_curve_s2_s4_l2Lr_collapse
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0) (s₀ : TruncPoly F (4 * M0)) {r : ℝ} (hr : 0 < r) :
    let hm : 0 < 4 * M0 := by omega
    let ψ := truncPolyResidueChar F (4 * M0) hm
    let γ : TruncPoly F (4 * M0) → TruncPoly F (4 * M0) × TruncPoly F (4 * M0) :=
      fun s => (s ^ 2, s ^ 4)
    ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        Real.sqrt (∑ a : TruncPoly F M0,
          (curveLrNorm ψ γ (subCapBall F (4 * M0) M0 (2 * M0) M0 s₀ a) r) ^ 2) =
      curveLrNorm ψ γ (truncPolyBall F (4 * M0) M0 s₀) r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hm ψ γ
  have : CharP (TruncPoly F (4 * M0)) 2 := truncPoly_charP hm
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hI_pt :
      ∀ x : TruncPoly F (4 * M0) × TruncPoly F (4 * M0),
        ‖curveExtOp ψ γ (truncPolyBall F (4 * M0) M0 s₀) x‖ =
          if dualCartierShear F 2 1 (4 * M0) (x.1 * tPow F (4 * M0) (2 * M0)) = 0 then
            (Fintype.card F ^ (3 * M0) : ℝ)
          else 0 := by
    intro x
    have hscaled :
        (Fintype.card F ^ M0 : ℂ) * curveExtOp ψ γ (truncPolyBall F (4 * M0) M0 s₀) x =
          ψ (x.1 * s₀ ^ 2 + x.2 * s₀ ^ 4) *
            ∑ u : TruncPoly F (4 * M0),
              ψ (dualCartierShear F 2 1 (4 * M0) (x.1 * tPow F (4 * M0) (2 * M0)) * u) := by
      rw [curveExtOp, ← sum_ball_eq_tPow_sum (by omega : M0 ≤ 4 * M0) s₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsq : (s₀ + tPow F (4 * M0) M0 * u) ^ 2 =
          s₀ ^ 2 + tPow F (4 * M0) (2 * M0) * u ^ 2 := by
        rw [add_pow_char, mul_pow, tPow_pow]
      have hfour : (s₀ + tPow F (4 * M0) M0 * u) ^ 4 = s₀ ^ 4 := by
        calc
          (s₀ + tPow F (4 * M0) M0 * u) ^ 4 = ((s₀ + tPow F (4 * M0) M0 * u) ^ 2) ^ 2 := by ring
          _ = (s₀ ^ 2 + tPow F (4 * M0) (2 * M0) * u ^ 2) ^ 2 := by rw [hsq]
          _ = (s₀ ^ 2) ^ 2 + (tPow F (4 * M0) (2 * M0) * u ^ 2) ^ 2 := add_pow_char _ _ 2
          _ = s₀ ^ 4 + tPow F (4 * M0) (2 * (2 * M0)) * (u ^ 2) ^ 2 := by
            rw [mul_pow, tPow_pow]; ring_nf
          _ = s₀ ^ 4 := by
            rw [tPow_eq_zero_of_ge F (by omega : 4 * M0 ≤ 2 * (2 * M0)), zero_mul, add_zero]
      dsimp only [γ]
      rw [hsq, hfour]
      have hadd :
          x.1 * (s₀ ^ 2 + tPow F (4 * M0) (2 * M0) * u ^ 2) + x.2 * s₀ ^ 4 =
            (x.1 * s₀ ^ 2 + x.2 * s₀ ^ 4) + (x.1 * tPow F (4 * M0) (2 * M0)) * u ^ (2 ^ 1) := by
        ring
      rw [hadd, AddChar.map_add_eq_mul]
      congr 1
      exact truncPolyResidueChar_mul_pow_eq_cartierShear F 1 (4 * M0) hm _ _
    have hnorm_scaled :
        (Fintype.card F ^ M0 : ℝ) * ‖curveExtOp ψ γ (truncPolyBall F (4 * M0) M0 s₀) x‖ =
          if dualCartierShear F 2 1 (4 * M0) (x.1 * tPow F (4 * M0) (2 * M0)) = 0 then
            (Fintype.card F ^ (4 * M0) : ℝ)
          else 0 := by
      have h := congrArg norm hscaled
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul,
        (truncPoly_residueChar_nondegenerate F (4 * M0) hm).1, one_mul,
        (truncPoly_residueChar_nondegenerate F (4 * M0) hm).2,
        TruncPoly.card_truncPoly] at h
      rw [h]
      split_ifs
      · rw [Complex.norm_natCast]
        push_cast
        rfl
      · simp
    apply mul_left_cancel₀ (pow_pos hq_pos M0).ne'
    rw [hnorm_scaled]
    split_ifs
    · rw [← pow_add]
      congr 1
      omega
    · simp
  have hI :
      curveLrNorm ψ γ (truncPolyBall F (4 * M0) M0 s₀) r =
        ((Fintype.card F ^ (7 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (3 * M0) : ℝ) := by
    have hsum :
        (∑ x : TruncPoly F (4 * M0) × TruncPoly F (4 * M0),
            ‖curveExtOp ψ γ (truncPolyBall F (4 * M0) M0 s₀) x‖ ^ r) =
          (Fintype.card F ^ (7 * M0) : ℝ) * ((Fintype.card F ^ (3 * M0) : ℝ) ^ r) := by
      simp_rw [hI_pt]
      rw [Fintype.sum_prod_type]
      have hconst_y :
          (∑ x₁ : TruncPoly F (4 * M0), ∑ x₂ : TruncPoly F (4 * M0),
              (if dualCartierShear F 2 1 (4 * M0) ((x₁, x₂).1 * tPow F (4 * M0) (2 * M0)) = 0 then
                (Fintype.card F ^ (3 * M0) : ℝ)
              else 0) ^ r) =
            ∑ x₁ : TruncPoly F (4 * M0), (Fintype.card F ^ (4 * M0) : ℝ) *
              (if dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 then
                (Fintype.card F ^ (3 * M0) : ℝ)
              else 0) ^ r := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        change (∑ _x₂ : TruncPoly F (4 * M0),
            (if dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 then
              (Fintype.card F ^ (3 * M0) : ℝ)
            else 0) ^ r) = _
        rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
        push_cast
        rfl
      rw [hconst_y, ← Finset.mul_sum]
      have hinner :
          (∑ x₁ : TruncPoly F (4 * M0),
              (if dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 then
                (Fintype.card F ^ (3 * M0) : ℝ)
              else 0) ^ r) =
            (Fintype.card F ^ (3 * M0) : ℝ) * ((Fintype.card F ^ (3 * M0) : ℝ) ^ r) := by
        have hsplit :
            ∀ x₁ : TruncPoly F (4 * M0),
              (if dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 then
                (Fintype.card F ^ (3 * M0) : ℝ)
              else 0) ^ r =
                if dualCartierShear F 2 1 (4 * M0) (x₁ * tPow F (4 * M0) (2 * M0)) = 0 then
                  (Fintype.card F ^ (3 * M0) : ℝ) ^ r
                else 0 := by
          intro x₁
          split_ifs
          · rfl
          · exact Real.zero_rpow hr.ne'
        simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [card_ker_char2_frob_shear F hM0]
        push_cast
        rfl
      rw [hinner, ← mul_assoc, ← pow_add]
      congr 2
      omega
    rw [curveLrNorm, hsum]
    have hq_nn : (0 : ℝ) ≤ (Fintype.card F ^ (3 * M0) : ℝ) := by positivity
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_nn r),
      ← Real.rpow_mul hq_nn, mul_one_div_cancel hr.ne', Real.rpow_one]
  have hcap :
      ∀ a : TruncPoly F M0,
        curveLrNorm ψ γ (subCapBall F (4 * M0) M0 (2 * M0) M0 s₀ a) r =
          ((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ) := by
    intro a
    set s₁ := subCapCenter (4 * M0) M0 M0 s₀ a
    have hpt :
        ∀ x : TruncPoly F (4 * M0) × TruncPoly F (4 * M0),
          ‖curveExtOp ψ γ (truncPolyBall F (4 * M0) (2 * M0) s₁) x‖ =
            (Fintype.card F ^ (2 * M0) : ℝ) := by
      intro x
      have hscaled :
          (Fintype.card F ^ (2 * M0) : ℂ) *
              curveExtOp ψ γ (truncPolyBall F (4 * M0) (2 * M0) s₁) x =
            (Fintype.card F ^ (4 * M0) : ℂ) * ψ (x.1 * s₁ ^ 2 + x.2 * s₁ ^ 4) := by
        rw [curveExtOp, ← sum_ball_eq_tPow_sum (by omega : 2 * M0 ≤ 4 * M0) s₁]
        have hconst :
            ∀ u : TruncPoly F (4 * M0),
              ψ (x.1 * (γ (s₁ + tPow F (4 * M0) (2 * M0) * u)).1 +
                  x.2 * (γ (s₁ + tPow F (4 * M0) (2 * M0) * u)).2) =
                ψ (x.1 * s₁ ^ 2 + x.2 * s₁ ^ 4) := by
          intro u
          have hsq : (s₁ + tPow F (4 * M0) (2 * M0) * u) ^ 2 = s₁ ^ 2 := by
            rw [add_pow_char, mul_pow, tPow_pow,
              tPow_eq_zero_of_ge F (by omega : 4 * M0 ≤ 2 * (2 * M0)), zero_mul, add_zero]
          have hfour : (s₁ + tPow F (4 * M0) (2 * M0) * u) ^ 4 = s₁ ^ 4 := by
            calc
              (s₁ + tPow F (4 * M0) (2 * M0) * u) ^ 4 =
                  ((s₁ + tPow F (4 * M0) (2 * M0) * u) ^ 2) ^ 2 := by ring
              _ = (s₁ ^ 2) ^ 2 := by rw [hsq]
              _ = s₁ ^ 4 := by ring
          dsimp only [γ]
          rw [hsq, hfour]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
        push_cast
        rfl
      have hnorm := congrArg norm hscaled
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast,
        (truncPoly_residueChar_nondegenerate F (4 * M0) hm).1, mul_one] at hnorm
      apply mul_left_cancel₀ (pow_pos hq_pos (2 * M0)).ne'
      rw [hnorm, ← pow_add]
      congr 1
      omega
    change (∑ x : TruncPoly F (4 * M0) × TruncPoly F (4 * M0),
        ‖curveExtOp ψ γ (truncPolyBall F (4 * M0) (2 * M0) s₁) x‖ ^ r) ^ (1 / r) = _
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, TruncPoly.card_truncPoly,
      nsmul_eq_mul]
    push_cast
    rw [← pow_add]
    have h8 : 4 * M0 + 4 * M0 = 8 * M0 := by omega
    rw [h8]
    have hq_nn : (0 : ℝ) ≤ (Fintype.card F ^ (2 * M0) : ℝ) := by positivity
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_nn r),
      ← Real.rpow_mul hq_nn, mul_one_div_cancel hr.ne', Real.rpow_one]
  have hqM0_pos : (0 : ℝ) < (Fintype.card F ^ M0 : ℝ) := pow_pos hq_pos M0
  have hcap_nn : (0 : ℝ) ≤
      ((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ) := by
    positivity
  have hsum :
      (∑ a : TruncPoly F M0,
          (curveLrNorm ψ γ (subCapBall F (4 * M0) M0 (2 * M0) M0 s₀ a) r) ^ 2) =
        (Fintype.card F ^ M0 : ℝ) *
          (((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ)) ^ 2 := by
    simp_rw [hcap]
    rw [Finset.sum_const, Finset.card_univ, TruncPoly.card_truncPoly, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum, hI, Real.sqrt_mul hqM0_pos.le, Real.sqrt_sq hcap_nn, Real.sqrt_eq_rpow]
  have hc1 :
      ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
          ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2)) =
        (Fintype.card F ^ M0 : ℝ) * ((Fintype.card F ^ M0 : ℝ) ^ (-(1 / r))) := by
    rw [← Real.rpow_add hqM0_pos]
    have h1 : (1 : ℝ) / 2 - 1 / r + 1 / 2 = 1 + -(1 / r) := by ring
    rw [h1, Real.rpow_add hqM0_pos, Real.rpow_one]
  have hc2 :
      (Fintype.card F ^ M0 : ℝ) * (Fintype.card F ^ (2 * M0) : ℝ) =
        (Fintype.card F ^ (3 * M0) : ℝ) := by
    rw [← pow_add]; congr 1; omega
  have hc3 :
      ((Fintype.card F ^ M0 : ℝ) ^ (-(1 / r))) * ((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) =
        ((Fintype.card F ^ (7 * M0) : ℝ) ^ (1 / r)) := by
    have h87 : (Fintype.card F ^ (8 * M0) : ℝ) =
        (Fintype.card F ^ M0 : ℝ) * (Fintype.card F ^ (7 * M0) : ℝ) := by
      rw [← pow_add]; congr 1; omega
    rw [h87, Real.mul_rpow hqM0_pos.le (by positivity), ← mul_assoc,
      ← Real.rpow_add hqM0_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc
    ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        (((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2)) *
          (((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ)))
        = (((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
            ((Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2))) *
            (((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ)) := by
      ring
    _ = ((Fintype.card F ^ M0 : ℝ) * ((Fintype.card F ^ M0 : ℝ) ^ (-(1 / r)))) *
          (((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (2 * M0) : ℝ)) := by
      rw [hc1]
    _ = (((Fintype.card F ^ M0 : ℝ) ^ (-(1 / r))) *
          ((Fintype.card F ^ (8 * M0) : ℝ) ^ (1 / r))) *
          ((Fintype.card F ^ M0 : ℝ) * (Fintype.card F ^ (2 * M0) : ℝ)) := by ring
    _ = ((Fintype.card F ^ (7 * M0) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (3 * M0) : ℝ) := by
      rw [hc3, hc2]

/-- **Theorem 1.3(b)(i) — Critical `ℓ² L⁶` Specialization for `γ(s) = (s^2, s^4)` in Char 2**:
At `r = 6`, the exact constant-1 blow-up factor is `q ^ (M0 / 3) = (q ^ (2 * M0)) ^ (1 / 6) = δ ^ (-1/6)`. -/
theorem char2_frob_curve_s2_s4_l2L6_collapse
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0) (s₀ : TruncPoly F (4 * M0)) :
    let hm : 0 < 4 * M0 := by omega
    let ψ := truncPolyResidueChar F (4 * M0) hm
    let γ : TruncPoly F (4 * M0) → TruncPoly F (4 * M0) × TruncPoly F (4 * M0) :=
      fun s => (s ^ 2, s ^ 4)
    ((Fintype.card F ^ (2 * M0) : ℝ) ^ ((1 : ℝ) / 6)) *
        Real.sqrt (∑ a : TruncPoly F M0,
          (curveLrNorm ψ γ (subCapBall F (4 * M0) M0 (2 * M0) M0 s₀ a) 6) ^ 2) =
      curveLrNorm ψ γ (truncPolyBall F (4 * M0) M0 s₀) 6 := by
  have h := char2_frob_curve_s2_s4_l2Lr_collapse F hM0 s₀ (r := 6) (by norm_num)
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F ^ M0 : ℝ) := by positivity
  have hpow :
      (Fintype.card F ^ (2 * M0) : ℝ) ^ ((1 : ℝ) / 6) =
        (Fintype.card F ^ M0 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 6) := by
    have h2 : (Fintype.card F ^ (2 * M0) : ℝ) = ((Fintype.card F ^ M0 : ℝ) ^ (2 : ℕ)) := by
      rw [← pow_mul, mul_comm M0 2]
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    congr 1
    norm_num
  simpa only [hpow] using h

end PlaneCurveCollapse

section NonAdditiveGamma2pCollapse

/-- **Theorem 1.3(c)(iii) — Characteristic-`p` Non-Additive Family `γ_{2,p}(s) = (s, s^{p+1})`**:
For EVERY prime `p ≥ 3`, ANY `M0 ≥ 1`, `L = 2 * M0`, `N = (p + 1) * M0`, `M = 2 * N`,
EVERY basepoint `s₀ : TruncPoly F M`, and EVERY `r > 0`, the `ℓ² Lʳ` decoupling ratio on
`I = s₀ + t^L R_M` against its `q ^ ((p - 1) * M0)` sub-caps of radius `N` equals
`(q ^ ((p - 1) * M0)) ^ (1 / 2 - 1 / r)` with exact constant `1`. -/
theorem gamma2p_all_basepoints_l2Lr_collapse
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (hp3 : 3 ≤ p) {M0 : ℕ} (hM0 : 1 ≤ M0)
    (s₀ : TruncPoly F (2 * ((p + 1) * M0))) {r : ℝ} (hr : 0 < r) :
    let L := 2 * M0
    let N := (p + 1) * M0
    let M := 2 * N
    let hm : 0 < M := by positivity
    let ψ := truncPolyResidueChar F M hm
    let γ : TruncPoly F M → TruncPoly F M × TruncPoly F M := fun s => (s, s ^ (p + 1))
    ((Fintype.card F ^ ((p - 1) * M0) : ℝ) ^ ((1 : ℝ) / 2 - 1 / r)) *
        Real.sqrt (∑ a : TruncPoly F ((p - 1) * M0),
          (curveLrNorm ψ γ (subCapBall F M L N ((p - 1) * M0) s₀ a) r) ^ 2) =
      curveLrNorm ψ γ (truncPolyBall F M L s₀) r := by
  intro L N M hm ψ γ
  have : CharP (TruncPoly F M) p := truncPoly_charP hm
  have hLKN : L + (p - 1) * M0 = N := by
    dsimp only [L, N]
    have h1 : 2 + (p - 1) = p + 1 := by omega
    calc
      2 * M0 + (p - 1) * M0 = (2 + (p - 1)) * M0 := by ring
      _ = (p + 1) * M0 := by rw [h1]
  have hNM : N ≤ M := by dsimp only [M]; omega
  have hLM : L ≤ M := by omega
  have hpL_le : p ^ 1 * L ≤ M := by
    dsimp only [M, N, L]
    rw [pow_one]
    have : p * (2 * M0) ≤ 2 * ((p + 1) * M0) := by
      calc
        p * (2 * M0) = 2 * (p * M0) := by ring
        _ ≤ 2 * ((p + 1) * M0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M0 (by omega))
    exact this
  have hφ_I :
      ∀ u : TruncPoly F M,
        (s₀ + tPow F M L * u) ^ (p + 1) - s₀ ^ (p + 1) =
          s₀ ^ p * (tPow F M L * u) + s₀ * (tPow F M L * u) ^ (p ^ 1) := by
    intro u
    have hpow : (s₀ + tPow F M L * u) ^ (p + 1) =
        (s₀ ^ p + (tPow F M L * u) ^ p) * (s₀ + tPow F M L * u) := by
      rw [pow_succ, add_pow_char]
    have hvan : (tPow F M L * u) ^ p * (tPow F M L * u) = 0 := by
      rw [← pow_succ, mul_pow, tPow_pow]
      have hge : M ≤ (p + 1) * L := by
        dsimp only [M, N, L]
        have : 2 * ((p + 1) * M0) = (p + 1) * (2 * M0) := by ring
        omega
      rw [tPow_eq_zero_of_ge F hge, zero_mul]
    rw [hpow, pow_one]
    calc
      (s₀ ^ p + (tPow F M L * u) ^ p) * (s₀ + tPow F M L * u) - s₀ ^ (p + 1)
          = s₀ ^ p * s₀ + s₀ ^ p * (tPow F M L * u) + s₀ * (tPow F M L * u) ^ p +
              (tPow F M L * u) ^ p * (tPow F M L * u) - s₀ ^ (p + 1) := by ring
      _ = s₀ ^ (p + 1) + s₀ ^ p * (tPow F M L * u) + s₀ * (tPow F M L * u) ^ p + 0 -
            s₀ ^ (p + 1) := by rw [← pow_succ, hvan]
      _ = s₀ ^ p * (tPow F M L * u) + s₀ * (tPow F M L * u) ^ p := by ring
  rcases curveExtOp_ball_norm_of_cartier_linear F (p := p) (k := 1) hm hLM hpL_le
    s₀ (fun s => s ^ (p + 1)) (s₀ ^ p) s₀ hφ_I with ⟨fI, hfI⟩
  have hI := curveLrNorm_of_sheared_ideal_indicator hLM ψ γ (truncPolyBall F M L s₀) hr fI hfI
  have hcap :
      ∀ a : TruncPoly F ((p - 1) * M0),
        curveLrNorm ψ γ (subCapBall F M L N ((p - 1) * M0) s₀ a) r =
          ((Fintype.card F ^ (N + M) : ℝ) ^ (1 / r)) * (Fintype.card F ^ (M - N) : ℝ) := by
    intro a
    set s₁ := subCapCenter M L ((p - 1) * M0) s₀ a
    have hφ_sub :
        ∀ v : TruncPoly F M,
          (s₁ + tPow F M N * v) ^ (p + 1) - s₁ ^ (p + 1) =
            s₁ ^ p * (tPow F M N * v) + (0 : TruncPoly F M) * (tPow F M N * v) ^ (p ^ 0) := by
      intro v
      have hpow : (s₁ + tPow F M N * v) ^ (p + 1) =
          (s₁ ^ p + (tPow F M N * v) ^ p) * (s₁ + tPow F M N * v) := by
        rw [pow_succ, add_pow_char]
      have hvan : (tPow F M N * v) ^ p = 0 := by
        rw [mul_pow, tPow_pow]
        have hge : M ≤ p * N := by
          dsimp only [M]
          exact Nat.mul_le_mul_right N (by omega)
        rw [tPow_eq_zero_of_ge F hge, zero_mul]
      rw [hpow, hvan, add_zero, zero_mul, add_zero, pow_succ]
      ring
    rcases curveExtOp_ball_norm_of_cartier_linear F (p := p) (k := 0) hm hNM (by simp; omega)
      s₁ (fun s => s ^ (p + 1)) (s₁ ^ p) 0 hφ_sub with ⟨fa, hfa⟩
    exact curveLrNorm_of_sheared_ideal_indicator hNM ψ γ (truncPolyBall F M N s₁) hr fa hfa
  exact plane_curve_sheared_ball_collapse_eq hLKN hNM ψ γ s₀ r hI hcap

/-- **Theorem 1.3(c)(iii) — Characteristic-3 Specialization `γ_{2,3}(s) = (s, s^4)` at `r = 6`**:
For EVERY `M0 ≥ 1` and EVERY basepoint `s₀ : TruncPoly F (8 * M0)`, the `ℓ² L⁶` decoupling
ratio on `I = s₀ + t^(2 M0) R_{8 M0}` against its `q ^ (2 M0)` sub-caps of radius `4 * M0`
equals `(q ^ (4 * M0)) ^ (1 / 6) = δ ^ (-1/6) = R ^ (1/12)` with exact constant `1`. -/
theorem char3_s_s4_all_basepoints_l2L6_collapse
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 3] [Algebra (ZMod 3) F]
    {M0 : ℕ} (hM0 : 1 ≤ M0) (s₀ : TruncPoly F (8 * M0)) :
    let hm : 0 < 8 * M0 := by omega
    let ψ := truncPolyResidueChar F (8 * M0) hm
    let γ : TruncPoly F (8 * M0) → TruncPoly F (8 * M0) × TruncPoly F (8 * M0) :=
      fun s => (s, s ^ 4)
    ((Fintype.card F ^ (4 * M0) : ℝ) ^ ((1 : ℝ) / 6)) *
        Real.sqrt (∑ a : TruncPoly F (2 * M0),
          (curveLrNorm ψ γ (subCapBall F (8 * M0) (2 * M0) (4 * M0) (2 * M0) s₀ a) 6) ^ 2) =
      curveLrNorm ψ γ (truncPolyBall F (8 * M0) (2 * M0) s₀) 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h8 : 2 * ((3 + 1) * M0) = 8 * M0 := by ring
  have h4 : (3 + 1) * M0 = 4 * M0 := by ring
  have h2 : (3 - 1) * M0 = 2 * M0 := by ring
  have hmain := gamma2p_all_basepoints_l2Lr_collapse F (p := 3) (by decide : 3 ≤ 3) hM0
    (h8.symm ▸ s₀) (r := 6) (by norm_num)
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F ^ (2 * M0) : ℝ) := by positivity
  have hpow :
      (Fintype.card F ^ (4 * M0) : ℝ) ^ ((1 : ℝ) / 6) =
        (Fintype.card F ^ (2 * M0) : ℝ) ^ ((1 : ℝ) / 2 - 1 / 6) := by
    have h42 : (Fintype.card F ^ (4 * M0) : ℝ) = ((Fintype.card F ^ (2 * M0) : ℝ) ^ (2 : ℕ)) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [h42, ← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    congr 1
    norm_num
  have hgen :
      ∀ (M N K : ℕ) (hM : M = 8 * M0) (hN : N = 4 * M0) (hK : K = 2 * M0)
        (t₀ : TruncPoly F M) (hm : 0 < M),
        ((Fintype.card F ^ K : ℝ) ^ ((1 : ℝ) / 2 - 1 / 6)) *
            Real.sqrt (∑ a : TruncPoly F K,
              (curveLrNorm (truncPolyResidueChar F M hm) (fun s => (s, s ^ 4))
                (subCapBall F M (2 * M0) N K t₀ a) 6) ^ 2) =
          curveLrNorm (truncPolyResidueChar F M hm) (fun s => (s, s ^ 4))
            (truncPolyBall F M (2 * M0) t₀) 6 →
        ((Fintype.card F ^ (4 * M0) : ℝ) ^ ((1 : ℝ) / 6)) *
            Real.sqrt (∑ a : TruncPoly F (2 * M0),
              (curveLrNorm (truncPolyResidueChar F (8 * M0) (by omega)) (fun s => (s, s ^ 4))
                (subCapBall F (8 * M0) (2 * M0) (4 * M0) (2 * M0) (hM ▸ t₀) a) 6) ^ 2) =
          curveLrNorm (truncPolyResidueChar F (8 * M0) (by omega)) (fun s => (s, s ^ 4))
            (truncPolyBall F (8 * M0) (2 * M0) (hM ▸ t₀)) 6 := by
    rintro _ _ _ rfl rfl rfl t₀ _ h
    simpa only [hpow] using h
  have hcast_eq : ∀ {a b : ℕ} (h : a = b) (x : TruncPoly F b), h ▸ (h.symm ▸ x) = x := by
    rintro a _ rfl x
    rfl
  simpa only [hcast_eq h8 s₀] using hgen (2 * ((3 + 1) * M0)) ((3 + 1) * M0) ((3 - 1) * M0)
    h8 h4 h2 (h8.symm ▸ s₀) (by positivity) hmain

end NonAdditiveGamma2pCollapse

end CharpPontryaginDecoupling
