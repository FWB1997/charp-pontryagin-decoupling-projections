module

public import CharpSumProduct.TruncPolyRing
public import CharpSumProduct.FiniteRingHarmonic
public import Mathlib.Algebra.CharP.Frobenius

/-!
# Projection Obstructions, Subfield Sharpness, 3D Ultrametric DFT, and Elementary-Baseline Gaps

This module formalizes:
1. The Frobenius-power / subfield subring `frobSubringFinset` in `TruncPoly F (d * m)` and its
   exact cardinality, subring closure, and `p`-th power stability.
2. 100%-direction restricted projection collapse in `R_M^3` for lines and planes in characteristic
   `2`, non-additive `θ^(p+1)` projections in characteristic `p`, and general Frobenius-module
   curves `φ = F + θ G`.
3. Subfield cube `O_F^3` sharpness for line and plane projections.
4. 3D ultrametric DFT `ringDFT3`, Plancherel / Parseval identities, and constant-1 indicator
   high-low orthogonality.
5. Elementary-baseline strict-beat algebraic inequalities for planes and lines.
-/

@[expose] public section

open scoped BigOperators
open Finset
open CharpSumProduct
open CharpSumProduct.FiniteRingHarmonic

namespace CharpPontryaginDecoupling

/-! ## Section 1: Frobenius-Power / Subfield Subring `frobSubringFinset` -/

section FrobSubring

/-- The subring `O_{F,d,m} ⊆ TruncPoly F (d * m)` of truncated polynomials supported only on
degrees divisible by `d`, realized as a `Finset`. -/
def frobSubringFinset (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d m : ℕ) :
    Finset (TruncPoly F (d * m)) :=
  Finset.univ.filter (fun x : TruncPoly F (d * m) =>
    ∀ i : Fin (d * m), ¬(d ∣ i.1) → x.coeff i = 0)

lemma mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d m : ℕ} {x : TruncPoly F (d * m)} :
    x ∈ frobSubringFinset F d m ↔ ∀ i : Fin (d * m), ¬(d ∣ i.1) → x.coeff i = 0 := by
  simp [frobSubringFinset]

/-- Explicit equivalence between `Fin m → F` and the subtype of `frobSubringFinset F d m`
for `0 < d`. -/
def frobSubringEquiv (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    {d m : ℕ} (hd : 0 < d) :
    (Fin m → F) ≃ { x : TruncPoly F (d * m) // x ∈ frobSubringFinset F d m } where
  toFun c :=
    ⟨⟨fun k =>
        if d ∣ k.1 then c ⟨k.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (lt_of_lt_of_eq k.2 (mul_comm d m))⟩
        else 0⟩,
      by
        rw [mem_frobSubringFinset]
        intro i hi
        simp [hi]⟩
  invFun x j := x.1.coeff ⟨d * j.1, Nat.mul_lt_mul_of_pos_left j.2 hd⟩
  left_inv c := by
    funext j
    have hdvd : d ∣ d * j.1 := dvd_mul_right d j.1
    have hdiv : d * j.1 / d = j.1 := Nat.mul_div_cancel_left j.1 hd
    simp only [hdvd, ↓reduceIte]
    congr 1
    exact Fin.ext hdiv
  right_inv x := by
    apply Subtype.ext
    ext k
    by_cases hk : d ∣ k.1
    · simp only [hk, ↓reduceIte]
      congr 1
      exact Fin.ext (Nat.mul_div_cancel' hk)
    · simp only [hk, ↓reduceIte]
      exact (mem_frobSubringFinset.mp x.2 k hk).symm

/-- Exact cardinality of `frobSubringFinset F d m`: `|O_{F,d,m}| = |F|^m` for `0 < d`. -/
theorem card_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d m : ℕ} (hd : 0 < d) :
    (frobSubringFinset F d m).card = Fintype.card F ^ m := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (frobSubringEquiv F hd),
    Fintype.card_fun, Fintype.card_fin]

lemma zero_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [Zero F] (d m : ℕ) :
    (0 : TruncPoly F (d * m)) ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset]
  intro _ _
  rfl

lemma one_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [Zero F] [One F]
    (d m : ℕ) :
    (1 : TruncPoly F (d * m)) ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset]
  intro i hi
  have hi0 : i.1 ≠ 0 := by
    intro h0
    exact hi (h0 ▸ dvd_zero d)
  simp [hi0]

lemma add_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [AddZeroClass F]
    {d m : ℕ} {x y : TruncPoly F (d * m)}
    (hx : x ∈ frobSubringFinset F d m) (hy : y ∈ frobSubringFinset F d m) :
    x + y ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset] at hx hy ⊢
  intro i hi
  simp [hx i hi, hy i hi]

lemma neg_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F]
    {d m : ℕ} {x : TruncPoly F (d * m)}
    (hx : x ∈ frobSubringFinset F d m) :
    -x ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset] at hx ⊢
  intro i hi
  simp [hx i hi]

lemma sub_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F]
    {d m : ℕ} {x y : TruncPoly F (d * m)}
    (hx : x ∈ frobSubringFinset F d m) (hy : y ∈ frobSubringFinset F d m) :
    x - y ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset] at hx hy ⊢
  intro i hi
  simp [hx i hi, hy i hi]

lemma mul_mem_frobSubringFinset {F : Type*} [Fintype F] [DecidableEq F] [Semiring F]
    {d m : ℕ} {x y : TruncPoly F (d * m)}
    (hx : x ∈ frobSubringFinset F d m) (hy : y ∈ frobSubringFinset F d m) :
    x * y ∈ frobSubringFinset F d m := by
  rw [mem_frobSubringFinset] at hx hy ⊢
  intro i hi
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · by_cases hu : d ∣ u.1
    · have hv : ¬(d ∣ v.1) := fun hvd => hi (huv ▸ dvd_add hu hvd)
      rw [hy v hv, mul_zero]
    · rw [hx u hu, zero_mul]
  · rfl

/-- Single-degree monomial `c · t^r` in `TruncPoly F n`. -/
private def truncMonomial {F : Type*} [Zero F] {n : ℕ} (r : Fin n) (c : F) : TruncPoly F n :=
  ⟨fun k => if k = r then c else 0⟩

private lemma truncPoly_eq_sum_monomial {F : Type*} [CommRing F] {n : ℕ} (x : TruncPoly F n) :
    x = ∑ r : Fin n, truncMonomial r (x.coeff r) := by
  ext k
  have hsum : ∀ s : Finset (Fin n),
      (∑ r ∈ s, truncMonomial r (x.coeff r)).coeff k =
        ∑ r ∈ s, (truncMonomial r (x.coeff r)).coeff k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TruncPoly.add_coeff, ih]
  rw [hsum]
  rw [Finset.sum_eq_single k]
  · simp [truncMonomial]
  · intro r _ hrk
    simp [truncMonomial, Ne.symm hrk]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

private lemma truncMonomial_pow_coeff {F : Type*} [CommRing F] {n : ℕ}
    (r : Fin n) (c : F) :
    ∀ (e : ℕ) (k : Fin n),
      ((truncMonomial r c) ^ e).coeff k = if k.1 = e * r.1 then c ^ e else 0
  | 0, k => by
    simp [pow_zero]
  | e + 1, k => by
    rw [pow_succ, TruncPoly.mul_coeff]
    have hrew :
        (∑ u : Fin n, ∑ v : Fin n,
          if u.1 + v.1 = k.1 then ((truncMonomial r c) ^ e).coeff u * (truncMonomial r c).coeff v
          else 0) =
        ∑ u : Fin n,
          if u.1 + r.1 = k.1 then
            (if u.1 = e * r.1 then c ^ e else 0) * c
          else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [truncMonomial_pow_coeff r c e u]
        simp [truncMonomial]
      · intro v _ hvr
        split_ifs <;> simp [truncMonomial, hvr]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    rw [hrew]
    by_cases hk : k.1 = (e + 1) * r.1
    · have hu_lt : e * r.1 < n := by
        have hklt := k.2
        have hle : e * r.1 ≤ (e + 1) * r.1 := Nat.mul_le_mul_right r.1 (Nat.le_succ e)
        omega
      let u₀ : Fin n := ⟨e * r.1, hu_lt⟩
      simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single u₀]
      · have hsum : u₀.1 + r.1 = k.1 := by
          dsimp [u₀]
          rw [hk, add_mul, one_mul]
        simp only [hsum, hk, ↓reduceIte, u₀, pow_succ]
      · intro u _ hu0
        have hne : u.1 ≠ e * r.1 := fun h => hu0 (Fin.ext h)
        simp only [hne, ↓reduceIte, zero_mul, ite_self]
      · intro hmem
        exact absurd (Finset.mem_univ u₀) hmem
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with h1 h2
      · exfalso
        apply hk
        rw [← h1, h2, add_mul, one_mul]
      · simp
      · rfl

private lemma charP_truncPoly {F : Type*} [CommRing F] {p n : ℕ} (hn : 0 < n) [CharP F p] :
    CharP (TruncPoly F n) p := by
  constructor
  intro k
  constructor
  · intro hk
    have h0 := congrArg (fun x : TruncPoly F n => x.coeff ⟨0, hn⟩) hk
    change (if (0 : ℕ) = 0 then (k : F) else 0) = 0 at h0
    simp only [↓reduceIte] at h0
    exact (CharP.cast_eq_zero_iff F p k).mp h0
  · intro hdvd
    ext i
    change (if i.1 = 0 then (k : F) else 0) = 0
    have hkf : (k : F) = 0 := (CharP.cast_eq_zero_iff F p k).mpr hdvd
    simp [hkf]

private lemma sum_pow_char_finset {R : Type*} {ι : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- In characteristic `p` (`p` prime), the `p`-th power of every element of `TruncPoly F (p * m)`
lies in `frobSubringFinset F p m`. -/
theorem pow_char_mem_frobSubringFinset {F : Type*} {p m : ℕ}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (x : TruncPoly F (p * m)) :
    x ^ p ∈ frobSubringFinset F p m := by
  rw [mem_frobSubringFinset]
  intro i hi
  have hm : 0 < p * m := Nat.zero_lt_of_lt i.2
  have : CharP (TruncPoly F (p * m)) p := charP_truncPoly hm
  have hxpow : x ^ p = ∑ r : Fin (p * m), (truncMonomial r (x.coeff r)) ^ p := by
    conv_lhs => rw [truncPoly_eq_sum_monomial x]
    exact sum_pow_char_finset Finset.univ (fun r => truncMonomial r (x.coeff r))
  rw [hxpow]
  have hsum : ∀ s : Finset (Fin (p * m)),
      (∑ r ∈ s, (truncMonomial r (x.coeff r)) ^ p).coeff i =
        ∑ r ∈ s, ((truncMonomial r (x.coeff r)) ^ p).coeff i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TruncPoly.add_coeff, ih]
  rw [hsum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [truncMonomial_pow_coeff]
  have hne : i.1 ≠ p * r.1 := fun h => hi ⟨r.1, h⟩
  simp [hne]

/-- For `x, y ∈ frobSubringFinset F p m` and any `θ : TruncPoly F (p * m)`,
`x + θ ^ p * y ∈ frobSubringFinset F p m`. -/
theorem add_pow_char_mul_mem_frobSubringFinset {F : Type*} {p m : ℕ}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    {x y : TruncPoly F (p * m)}
    (hx : x ∈ frobSubringFinset F p m) (hy : y ∈ frobSubringFinset F p m)
    (θ : TruncPoly F (p * m)) :
    x + θ ^ p * y ∈ frobSubringFinset F p m :=
  add_mem_frobSubringFinset hx (mul_mem_frobSubringFinset (pow_char_mem_frobSubringFinset θ) hy)

end FrobSubring

/-! ## Section 2: 100%-Direction Restricted Projection Collapse in `R_M^3` -/

section ProjectionCollapse

/-- Standard moment-curve line projection `π_θ(x₁, x₂, x₃) = x₁ + θ x₂ + θ² x₃`. -/
def lineProj {R : Type*} [Semiring R] (θ : R) (x : R × R × R) : R :=
  x.1 + θ * x.2.1 + θ ^ 2 * x.2.2

/-- Standard quotient plane projection `P_θ(x₁, x₂, x₃) = (x₂ - θ x₁, x₃ - θ² x₁)`. -/
def quotPlaneProj {R : Type*} [Ring R] (θ : R) (x : R × R × R) : R × R :=
  (x.2.1 - θ * x.1, x.2.2 - θ ^ 2 * x.1)

/-- Non-additive characteristic-`p` line projection `x₁ + θ x₂ + θ^(p+1) x₃`. -/
def nonAddLineProj {R : Type*} [Semiring R] (p : ℕ) (θ : R) (x : R × R × R) : R :=
  x.1 + θ * x.2.1 + θ ^ (p + 1) * x.2.2

/-- Non-additive characteristic-`p` plane projection `(x₂ - θ x₁, x₃ - θ^(p+1) x₁)`. -/
def nonAddPlaneProj {R : Type*} [Ring R] (p : ℕ) (θ : R) (x : R × R × R) : R × R :=
  (x.2.1 - θ * x.1, x.2.2 - θ ^ (p + 1) * x.1)

/-- **Characteristic-2 100%-Direction Line Projection Collapse** (Theorem 1.4(c)(i)):
The set `A₁ = O_F × {0} × O_F ⊆ R_{2m}³` has size `|F|^{2m}` yet collapses to at most `|F|^m`
points under `lineProj θ` for EVERY direction `θ ∈ R_{2m}`. -/
theorem char2_line_proj_100pct_collapse
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (m : ℕ) :
    let A₁ : Finset (TruncPoly F (2 * m) × TruncPoly F (2 * m) × TruncPoly F (2 * m)) :=
      frobSubringFinset F 2 m ×ˢ ({(0 : TruncPoly F (2 * m))} ×ˢ frobSubringFinset F 2 m)
    A₁.card = Fintype.card F ^ (2 * m) ∧
      ∀ θ : TruncPoly F (2 * m), (A₁.image (lineProj θ)).card ≤ Fintype.card F ^ m := by
  intro A₁
  have h2 : 0 < 2 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardO : (frobSubringFinset F 2 m).card = Fintype.card F ^ m :=
    card_frobSubringFinset h2
  refine ⟨?_, fun θ => ?_⟩
  · simp only [A₁, Finset.card_product, Finset.card_singleton, one_mul, hcardO, ← pow_add,
      two_mul]
  · have hsub : A₁.image (lineProj θ) ⊆ frobSubringFinset F 2 m := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [A₁, Finset.mem_product, Finset.mem_singleton] at hx
      rcases hx with ⟨hx1, hx2, hx3⟩
      have heq : lineProj θ x = x.1 + θ ^ 2 * x.2.2 := by
        simp [lineProj, hx2]
      rw [heq]
      exact add_pow_char_mul_mem_frobSubringFinset hx1 hx3 θ
    calc
      (A₁.image (lineProj θ)).card ≤ (frobSubringFinset F 2 m).card := Finset.card_le_card hsub
      _ = Fintype.card F ^ m := hcardO

/-- **Characteristic-2 100%-Direction Plane Projection Collapse** (Theorem 1.4(c)(i)):
The set `A₂ = O_F × R_{2m} × O_F ⊆ R_{2m}³` has size `|F|^{4m}` yet collapses to at most
`|F|^{3m}` points under `quotPlaneProj θ` for EVERY direction `θ ∈ R_{2m}`. -/
theorem char2_plane_proj_100pct_collapse
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (m : ℕ) :
    let A₂ : Finset (TruncPoly F (2 * m) × TruncPoly F (2 * m) × TruncPoly F (2 * m)) :=
      frobSubringFinset F 2 m ×ˢ
        ((Finset.univ : Finset (TruncPoly F (2 * m))) ×ˢ frobSubringFinset F 2 m)
    A₂.card = Fintype.card F ^ (4 * m) ∧
      ∀ θ : TruncPoly F (2 * m), (A₂.image (quotPlaneProj θ)).card ≤ Fintype.card F ^ (3 * m) := by
  intro A₂
  have h2 : 0 < 2 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardO : (frobSubringFinset F 2 m).card = Fintype.card F ^ m :=
    card_frobSubringFinset h2
  have hcardU : (Finset.univ : Finset (TruncPoly F (2 * m))).card = Fintype.card F ^ (2 * m) := by
    rw [Finset.card_univ, TruncPoly.card_truncPoly]
  refine ⟨?_, fun θ => ?_⟩
  · simp only [A₂, Finset.card_product, hcardO, hcardU, ← pow_add]
    congr 1
    ring
  · have hsub : A₂.image (quotPlaneProj θ) ⊆
        (Finset.univ : Finset (TruncPoly F (2 * m))) ×ˢ frobSubringFinset F 2 m := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [A₂, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
      exact sub_mem_frobSubringFinset hx.2
        (mul_mem_frobSubringFinset (pow_char_mem_frobSubringFinset θ) hx.1)
    calc
      (A₂.image (quotPlaneProj θ)).card
          ≤ ((Finset.univ : Finset (TruncPoly F (2 * m))) ×ˢ frobSubringFinset F 2 m).card :=
        Finset.card_le_card hsub
      _ = Fintype.card F ^ (3 * m) := by
        rw [Finset.card_product, hcardU, hcardO, ← pow_add]
        congr 1
        ring

/-- **Characteristic-`p` Non-Additive `θ^(p+1)` 100%-Direction Line Projection Collapse**
(Theorem 1.4(c)(ii)):
`A = {0} × O_F × O_F ⊆ R_{pm}³` has size `|F|^{2m}` yet collapses to at most `|F|^m` points under
`nonAddLineProj p θ` for EVERY `θ ∈ R_{pm}`. -/
theorem charp_nonadditive_line_proj_100pct_collapse
    {F : Type*} {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (m : ℕ) :
    let A : Finset (TruncPoly F (p * m) × TruncPoly F (p * m) × TruncPoly F (p * m)) :=
      {(0 : TruncPoly F (p * m))} ×ˢ (frobSubringFinset F p m ×ˢ frobSubringFinset F p m)
    A.card = Fintype.card F ^ (2 * m) ∧
      ∀ θ : TruncPoly F (p * m), (A.image (nonAddLineProj p θ)).card ≤ Fintype.card F ^ m := by
  intro A
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcardO : (frobSubringFinset F p m).card = Fintype.card F ^ m :=
    card_frobSubringFinset hp
  refine ⟨?_, fun θ => ?_⟩
  · simp only [A, Finset.card_product, Finset.card_singleton, one_mul, hcardO, ← pow_add, two_mul]
  · have hsub : A.image (nonAddLineProj p θ) ⊆ (frobSubringFinset F p m).image (fun z => θ * z) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [A, Finset.mem_product, Finset.mem_singleton] at hx
      rcases hx with ⟨hx1, hx2, hx3⟩
      refine Finset.mem_image.mpr ⟨x.2.1 + θ ^ p * x.2.2,
        add_pow_char_mul_mem_frobSubringFinset hx2 hx3 θ, ?_⟩
      simp only [nonAddLineProj, hx1, zero_add, pow_succ]
      ring
    calc
      (A.image (nonAddLineProj p θ)).card
          ≤ ((frobSubringFinset F p m).image (fun z => θ * z)).card := Finset.card_le_card hsub
      _ ≤ (frobSubringFinset F p m).card := Finset.card_image_le
      _ = Fintype.card F ^ m := hcardO

/-- **Characteristic-`p` Non-Additive `θ^(p+1)` 100%-Direction Plane Projection Collapse**
(Theorem 1.4(c)(ii)):
`A = R_{pm} × O_F × O_F ⊆ R_{pm}³` has size `|F|^{(p+2)m}` yet collapses to at most
`|F|^{(p+1)m}` points under `nonAddPlaneProj p θ` for EVERY `θ ∈ R_{pm}`. -/
theorem charp_nonadditive_plane_proj_100pct_collapse
    {F : Type*} {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (m : ℕ) :
    let A : Finset (TruncPoly F (p * m) × TruncPoly F (p * m) × TruncPoly F (p * m)) :=
      (Finset.univ : Finset (TruncPoly F (p * m))) ×ˢ
        (frobSubringFinset F p m ×ˢ frobSubringFinset F p m)
    A.card = Fintype.card F ^ ((p + 2) * m) ∧
      ∀ θ : TruncPoly F (p * m),
        (A.image (nonAddPlaneProj p θ)).card ≤ Fintype.card F ^ ((p + 1) * m) := by
  intro A
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcardO : (frobSubringFinset F p m).card = Fintype.card F ^ m :=
    card_frobSubringFinset hp
  have hcardU : (Finset.univ : Finset (TruncPoly F (p * m))).card = Fintype.card F ^ (p * m) := by
    rw [Finset.card_univ, TruncPoly.card_truncPoly]
  refine ⟨?_, fun θ => ?_⟩
  · simp only [A, Finset.card_product, hcardU, hcardO, ← pow_add]
    congr 1
    ring
  · let shear : TruncPoly F (p * m) × TruncPoly F (p * m) →
        TruncPoly F (p * m) × TruncPoly F (p * m) :=
      fun y => (y.1, y.2 - θ ^ p * y.1)
    have hshear_inj : Function.Injective shear := by
      intro y₁ y₂ h
      have h1 : y₁.1 = y₂.1 := by simpa [shear] using congrArg Prod.fst h
      have h2 : y₁.2 - θ ^ p * y₁.1 = y₂.2 - θ ^ p * y₂.1 := by
        simpa [shear] using congrArg Prod.snd h
      rw [h1] at h2
      exact Prod.ext h1 (sub_left_inj.mp h2)
    have hsub : (A.image (nonAddPlaneProj p θ)).image shear ⊆
        (Finset.univ : Finset (TruncPoly F (p * m))) ×ˢ frobSubringFinset F p m := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [A, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
      have hsnd : (shear (nonAddPlaneProj p θ x)).2 = x.2.2 - θ ^ p * x.2.1 := by
        simp only [shear, nonAddPlaneProj, pow_succ]
        ring
      rw [hsnd]
      exact sub_mem_frobSubringFinset hx.2
        (mul_mem_frobSubringFinset (pow_char_mem_frobSubringFinset θ) hx.1)
    calc
      (A.image (nonAddPlaneProj p θ)).card
          = ((A.image (nonAddPlaneProj p θ)).image shear).card :=
        (Finset.card_image_of_injective _ hshear_inj).symm
      _ ≤ ((Finset.univ : Finset (TruncPoly F (p * m))) ×ˢ frobSubringFinset F p m).card :=
        Finset.card_le_card hsub
      _ = Fintype.card F ^ ((p + 1) * m) := by
        rw [Finset.card_product, hcardU, hcardO, ← pow_add]
        congr 1
        ring

/-- **General Frobenius-Module Curve Line Projection Collapse**:
Whenever `φ_val = F_val + θ * G_val` with `F_val, G_val ∈ O_F`, the cube `A = O_F³`
(`card = |F|^{3m}`) collapses to at most `|F|^{2m}` points under `(x₁, x₂, x₃) ↦ x₁ + θ x₂ + φ x₃`. -/
theorem charp_frobModule_general_line_collapse
    {F : Type*} {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (m : ℕ) (θ F_val G_val : TruncPoly F (p * m))
    (hF : F_val ∈ frobSubringFinset F p m) (hG : G_val ∈ frobSubringFinset F p m) :
    let φ_val : TruncPoly F (p * m) := F_val + θ * G_val
    let A : Finset (TruncPoly F (p * m) × TruncPoly F (p * m) × TruncPoly F (p * m)) :=
      frobSubringFinset F p m ×ˢ (frobSubringFinset F p m ×ˢ frobSubringFinset F p m)
    A.card = Fintype.card F ^ (3 * m) ∧
      (A.image (fun x => x.1 + θ * x.2.1 + φ_val * x.2.2)).card ≤ Fintype.card F ^ (2 * m) := by
  intro φ_val A
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcardO : (frobSubringFinset F p m).card = Fintype.card F ^ m :=
    card_frobSubringFinset hp
  refine ⟨?_, ?_⟩
  · simp only [A, Finset.card_product, hcardO, ← pow_add]
    congr 1
    ring
  · have hsub :
        A.image (fun x => x.1 + θ * x.2.1 + φ_val * x.2.2) ⊆
          (frobSubringFinset F p m ×ˢ frobSubringFinset F p m).image (fun ab => ab.1 + θ * ab.2) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [A, Finset.mem_product] at hx
      rcases hx with ⟨hx1, hx2, hx3⟩
      refine Finset.mem_image.mpr ⟨(x.1 + F_val * x.2.2, x.2.1 + G_val * x.2.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨add_mem_frobSubringFinset hx1 (mul_mem_frobSubringFinset hF hx3),
           add_mem_frobSubringFinset hx2 (mul_mem_frobSubringFinset hG hx3)⟩
      · simp only [φ_val]
        ring
    calc
      (A.image (fun x => x.1 + θ * x.2.1 + φ_val * x.2.2)).card
          ≤ ((frobSubringFinset F p m ×ˢ frobSubringFinset F p m).image
              (fun ab => ab.1 + θ * ab.2)).card := Finset.card_le_card hsub
      _ ≤ (frobSubringFinset F p m ×ˢ frobSubringFinset F p m).card := Finset.card_image_le
      _ = Fintype.card F ^ (2 * m) := by
        rw [Finset.card_product, hcardO, ← pow_add, two_mul]

end ProjectionCollapse

/-! ## Section 3: Subfield Cube `O_F^3` Sharpness -/

section SubfieldCubeSharpness

/-- **Subfield Cube `O_F^3` Sharpness for Lines and Planes** (Theorem 1.4(c)(iii)):
For any finite field `F`, `d ≥ 2`, `m : ℕ`, let `OF = frobSubringFinset F d m` (`|OF| = |F|^m`)
and `A = OF³` (`|A| = |F|^{3m}`). For every direction `θ ∈ OF`, `lineProj θ` maps `A` onto `OF`
(exact size `|F|^m`) and `quotPlaneProj θ` maps `A` onto `OF²` (exact size `|F|^{2m}`). -/
theorem subfield_cube_sharpness_lines_and_planes
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d m : ℕ} (hd : 2 ≤ d) :
    let OF : Finset (TruncPoly F (d * m)) := frobSubringFinset F d m
    let A : Finset (TruncPoly F (d * m) × TruncPoly F (d * m) × TruncPoly F (d * m)) :=
      OF ×ˢ (OF ×ˢ OF)
    OF.card = Fintype.card F ^ m ∧
      A.card = Fintype.card F ^ (3 * m) ∧
      ∀ θ ∈ OF,
        (A.image (lineProj θ)).card = Fintype.card F ^ m ∧
        (A.image (quotPlaneProj θ)).card = Fintype.card F ^ (2 * m) := by
  intro OF A
  have hd_pos : 0 < d := by omega
  have hcardO : OF.card = Fintype.card F ^ m := card_frobSubringFinset hd_pos
  have h0O : (0 : TruncPoly F (d * m)) ∈ OF := zero_mem_frobSubringFinset d m
  refine ⟨hcardO, ?_, fun θ hθ => ?_⟩
  · simp only [A, Finset.card_product, hcardO, ← pow_add]
    congr 1
    ring
  · have hθ2 : θ ^ 2 ∈ OF := by
      rw [sq]
      exact mul_mem_frobSubringFinset hθ hθ
    constructor
    · have heq : A.image (lineProj θ) = OF := by
        apply Finset.Subset.antisymm
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [A, Finset.mem_product] at hx
          rcases hx with ⟨hx1, hx2, hx3⟩
          exact add_mem_frobSubringFinset
            (add_mem_frobSubringFinset hx1 (mul_mem_frobSubringFinset hθ hx2))
            (mul_mem_frobSubringFinset hθ2 hx3)
        · intro u hu
          refine Finset.mem_image.mpr ⟨(u, 0, 0), ?_, ?_⟩
          · simp only [A, Finset.mem_product]
            exact ⟨hu, h0O, h0O⟩
          · simp [lineProj]
      rw [heq, hcardO]
    · have heq : A.image (quotPlaneProj θ) = OF ×ˢ OF := by
        apply Finset.Subset.antisymm
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [A, Finset.mem_product] at hx ⊢
          rcases hx with ⟨hx1, hx2, hx3⟩
          exact ⟨sub_mem_frobSubringFinset hx2 (mul_mem_frobSubringFinset hθ hx1),
            sub_mem_frobSubringFinset hx3 (mul_mem_frobSubringFinset hθ2 hx1)⟩
        · intro y hy
          rcases y with ⟨u, v⟩
          simp only [Finset.mem_product] at hy
          refine Finset.mem_image.mpr ⟨(0, u, v), ?_, ?_⟩
          · simp only [A, Finset.mem_product]
            exact ⟨h0O, hy.1, hy.2⟩
          · simp [quotPlaneProj]
      rw [heq, Finset.card_product, hcardO, ← pow_add, two_mul]

end SubfieldCubeSharpness

/-! ## Section 4: 3D Ultrametric DFT Parseval & Constant-1 Indicator High-Low Orthogonality -/

section UltrametricDFT3D

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- 3D discrete Fourier transform on `R³ = Fin 3 → R` with respect to an additive character `ψ`. -/
def ringDFT3 (ψ : AddChar R ℂ) (f : (Fin 3 → R) → ℂ) (ξ : Fin 3 → R) : ℂ :=
  ∑ x : Fin 3 → R, f x * ψ (∑ i : Fin 3, ξ i * x i)

/-- **3D Plancherel Identity** for `ringDFT3` with any nondegenerate additive character `ψ`. -/
theorem plancherel_3D {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f g : (Fin 3 → R) → ℂ) :
    ∑ ξ : Fin 3 → R, ringDFT3 ψ f ξ * starRingEnd ℂ (ringDFT3 ψ g ξ) =
      (Fintype.card R : ℂ) ^ 3 * ∑ x : Fin 3 → R, f x * starRingEnd ℂ (g x) := by
  have h1 :
      (∑ ξ : Fin 3 → R, ringDFT3 ψ f ξ * starRingEnd ℂ (ringDFT3 ψ g ξ)) =
        ∑ ξ : Fin 3 → R, ∑ x : Fin 3 → R, ∑ y : Fin 3 → R,
          (f x * starRingEnd ℂ (g y)) * ψ (∑ i : Fin 3, (x i - y i) * ξ i) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [ringDFT3, map_sum, map_mul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_addChar_eq_neg hψ.1]
    have hchar :
        ψ (∑ i : Fin 3, ξ i * x i) * ψ (-(∑ i : Fin 3, ξ i * y i)) =
          ψ (∑ i : Fin 3, (x i - y i) * ξ i) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc
      f x * ψ (∑ i : Fin 3, ξ i * x i) *
          (starRingEnd ℂ (g y) * ψ (-(∑ i : Fin 3, ξ i * y i)))
          = (f x * starRingEnd ℂ (g y)) *
              (ψ (∑ i : Fin 3, ξ i * x i) * ψ (-(∑ i : Fin 3, ξ i * y i))) := by ring
      _ = (f x * starRingEnd ℂ (g y)) * ψ (∑ i : Fin 3, (x i - y i) * ξ i) := by rw [hchar]
  have hexpand :
      (∑ ξ : Fin 3 → R, ringDFT3 ψ f ξ * starRingEnd ℂ (ringDFT3 ψ g ξ)) =
        ∑ x : Fin 3 → R, ∑ y : Fin 3 → R,
          (f x * starRingEnd ℂ (g y)) * ∑ ξ : Fin 3 → R, ψ (∑ i : Fin 3, (x i - y i) * ξ i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have horth_sum (x y : Fin 3 → R) :
      (∑ ξ : Fin 3 → R, ψ (∑ i : Fin 3, (x i - y i) * ξ i)) =
        if x = y then (Fintype.card R : ℂ) ^ 3 else 0 := by
    have hmap_sum : ∀ (s : Finset (Fin 3)) (a : Fin 3 → R),
        ψ (∑ i ∈ s, a i) = ∏ i ∈ s, ψ (a i) := by
      intro s a
      induction s using Finset.cons_induction with
      | empty => simp [AddChar.map_zero_eq_one]
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]
    have hprod :
        (∑ ξ : Fin 3 → R, ψ (∑ i : Fin 3, (x i - y i) * ξ i)) =
          ∏ i : Fin 3, ∑ r : R, ψ ((x i - y i) * r) := by
      calc
        (∑ ξ : Fin 3 → R, ψ (∑ i : Fin 3, (x i - y i) * ξ i))
            = ∑ ξ : Fin 3 → R, ∏ i : Fin 3, ψ ((x i - y i) * ξ i) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              exact hmap_sum Finset.univ (fun i => (x i - y i) * ξ i)
        _ = ∏ i : Fin 3, ∑ r : R, ψ ((x i - y i) * r) :=
              (Fintype.prod_sum (fun i r => ψ ((x i - y i) * r))).symm
    rw [hprod]
    simp_rw [hψ.2, sub_eq_zero]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      have hne : ∃ i : Fin 3, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      rcases hne with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have horth (x : Fin 3 → R) :
      (∑ y : Fin 3 → R, (f x * starRingEnd ℂ (g y)) *
          ∑ ξ : Fin 3 → R, ψ (∑ i : Fin 3, (x i - y i) * ξ i)) =
        (Fintype.card R : ℂ) ^ 3 * (f x * starRingEnd ℂ (g x)) := by
    simp only [horth_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp_rw [horth, ← Finset.mul_sum]

/-- **3D Parseval Identity** for `ringDFT3`. -/
theorem parseval_3D {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f : (Fin 3 → R) → ℂ) :
    ∑ ξ : Fin 3 → R, ‖ringDFT3 ψ f ξ‖ ^ 2 =
      (Fintype.card R : ℝ) ^ 3 * ∑ x : Fin 3 → R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  exact plancherel_3D hψ f f

/-- **3D Constant-1 Indicator High-Low Orthogonality**:
For any decidable low-frequency predicate `P : (Fin 3 → R) → Prop`, splitting `f̂ = f̂_low + f̂_high`
preserves exact `L²` Parseval energy with zero cross-term loss. -/
theorem high_low_3D_orthogonality {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (f : (Fin 3 → R) → ℂ) (P : (Fin 3 → R) → Prop) [DecidablePred P] :
    ∑ ξ : Fin 3 → R, ‖if P ξ then ringDFT3 ψ f ξ else 0‖ ^ 2 +
      ∑ ξ : Fin 3 → R, ‖if ¬P ξ then ringDFT3 ψ f ξ else 0‖ ^ 2 =
      (Fintype.card R : ℝ) ^ 3 * ∑ x : Fin 3 → R, ‖f x‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  have hsplit :
      (∑ ξ : Fin 3 → R,
          (‖if P ξ then ringDFT3 ψ f ξ else 0‖ ^ 2 +
            ‖if ¬P ξ then ringDFT3 ψ f ξ else 0‖ ^ 2)) =
        ∑ ξ : Fin 3 → R, ‖ringDFT3 ψ f ξ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hP : P ξ <;> simp [hP]
  rw [hsplit]
  exact parseval_3D hψ f

end UltrametricDFT3D

/-! ## Section 5: Elementary-Baseline Strict-Beat Algebraic Lemmas -/

section ElementaryBaselineStrictBeat

/-- **Elementary-Baseline Strict-Beat Inequality for Planes** (Theorem 1.4(b)):
In the nontrivial plane regime `1 < s`, `s - 1 < u < min s 2`, the restricted-projection
exponent `max 0 (1 + u - s)` is strictly smaller than the elementary baseline
`min (min u 1) (min 1 (max 0 (2 * (1 + u - s))))`. -/
theorem elementary_baseline_strict_beat_planes {s u : ℝ}
    (hs1 : 1 < s) (hu_lo : s - 1 < u) (hu_hi : u < min s 2) :
    max 0 (1 + u - s) < min (min u 1) (min 1 (max 0 (2 * (1 + u - s)))) := by
  have hus : u < s := (lt_min_iff.mp hu_hi).1
  refine max_lt ?_ ?_
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))

/-- **Elementary-Baseline Strict-Beat Inequality for Lines** (Theorem 1.4(b)):
In the nontrivial line regime `max 0 (max ((2 - s) / 3) (s - 2)) < u < min s 1`,
the conditional `(WE)` restricted-projection exponent `max 0 (1 + (u - s) / 2)` is
strictly smaller than the elementary baseline
`min (min 1 (2 * u)) (min 1 (max 0 (2 + u - s)))`. -/
theorem elementary_baseline_strict_beat_lines {s u : ℝ}
    (hu_lo : max 0 (max ((2 - s) / 3) (s - 2)) < u) (hu_hi : u < min s 1) :
    max 0 (1 + (u - s) / 2) < min (min 1 (2 * u)) (min 1 (max 0 (2 + u - s))) := by
  have hu0 : 0 < u := (max_lt_iff.mp hu_lo).1
  have hu_rest : max ((2 - s) / 3) (s - 2) < u := (max_lt_iff.mp hu_lo).2
  have hu_3 : (2 - s) / 3 < u := (max_lt_iff.mp hu_rest).1
  have hu_2 : s - 2 < u := (max_lt_iff.mp hu_rest).2
  have hus : u < s := (lt_min_iff.mp hu_hi).1
  refine max_lt ?_ ?_
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))

/-- **Unconditional `ℓ² L⁶` Curved-Cone Line Strict-Beat Inequality** (Theorem 1.4(b)):
In the regime `max 0 (max (1 - s / 2) (s - 2)) < u < min (s - 1 / 2) 1`, the unconditional
`ℓ² L⁶` curved-cone line bound `max 0 (2 / 3 * (2 + u - s))` strictly beats both Kaufman
and Falconer--Mattila. -/
theorem elementary_baseline_strict_beat_lines_unconditional {s u : ℝ}
    (hu_lo : max 0 (max (1 - s / 2) (s - 2)) < u) (hu_hi : u < min (s - 1 / 2) 1) :
    max 0 ((2 : ℝ) / 3 * (2 + u - s)) < min (min 1 (2 * u)) (min 1 (max 0 (2 + u - s))) := by
  have hu0 : 0 < u := (max_lt_iff.mp hu_lo).1
  have hu_rest : max (1 - s / 2) (s - 2) < u := (max_lt_iff.mp hu_lo).2
  have hu_kauf : 1 - s / 2 < u := (max_lt_iff.mp hu_rest).1
  have hu_fm : s - 2 < u := (max_lt_iff.mp hu_rest).2
  have hu_s : u < s - 1 / 2 := (lt_min_iff.mp hu_hi).1
  refine max_lt ?_ ?_
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))
  · refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (lt_max_of_lt_right (by linarith)))

end ElementaryBaselineStrictBeat

end CharpPontryaginDecoupling
