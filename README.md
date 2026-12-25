# Pontryagin--Cartier Frobenius Shears, $`\ell^2`$ Decoupling Collapse, Characteristic-2 Quadratic Hypersurface Isometries, and Restricted Projections over $`\mathbb{F}_q((t))^d`$

This repository contains the manuscript, Lean 4.36.0 formalization, deterministic finite-ring dual-litmus verification suite, and automated audit pipeline for our study of Pontryagin--Cartier dual Frobenius shears, $`\ell^2`$ decoupling collapse, characteristic-2 quadratic hypersurface isometries, and restricted projections in positive-characteristic local fields $`K = \mathbb{F}_q((t))`$ ($`q = p^f`$).

> **AI Authorship and Verification Disclosure:** The mathematical proofs, Lean 4.36.0 formalization, deterministic finite-ring numerical controls, and manuscript drafting were developed predominantly by Gemini 4 Neon under the problem formulation, methodological direction, and adversarial review protocol of FWB1997. See the Honest Verification Boundary table below for the exact sub-item split between Tier 1 (machine-verified in Lean 4.36.0) and Tier 2 (continuous analytic proofs in the manuscript).

---

## Core Results

1. **Theorem 1.1 (Pontryagin--Cartier Dual Frobenius Shear & Finite-Quotient Nilpotency):** Under the canonical residue--trace additive character $`\psi(x) = \exp(2\pi i \mathrm{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\mathrm{Res}(x\,dt))/p)`$, the $`k`$-th iterate of the classical Cartier operator $`\mathcal{C}^k(w) = \sum_{m \in \mathbb{Z}} w_{-1 - p^k m}^{p^{-k}} t^{-1-m}`$ satisfies $`\psi(w s^{p^k}) = \psi(\mathcal{C}^k(w) s)`$ and the sharp valuation bound $`v_t(\mathcal{C}^k(w)) \ge \lfloor v_t(w)/p^k \rfloor`$. Consequently $`\mathcal{C}^k(B_R) \subseteq B_R`$ for all $`R = q^M \ge 1`$, generating Haar-measure-preserving triangular shears on $`B_R^d`$ and strictly nilpotent endomorphisms $`\overline{T}`$ on finite quotients $`V = (B_R / B_{q^e})^r`$ ($`e = 2c_0 + 2`$) whose perturbations $`\mathrm{Id}_V + \overline{T}`$ are exact bijections.
2. **Theorem 1.2 (Arf-Independent Classification of All Characteristic-2 Quadratic Hypersurfaces):** Over $`K = \mathbb{F}_{2^f}((t))`$, for every $`n`$-variable quadratic polynomial $`Q \in \mathcal{O}_K[x_1,\dots,x_n]`$ of alternating rank $`2k`$ with PID symplectic Smith Normal Form invariant-factor valuations $`0 \le a_1 \le \dots \le a_k`$, the extension operator $`E_Q`$ is $`L^r(B_R^{n+1})`$ isometric to the weighted split hyperbolic saddle $`H_{k,\mathbf{a}}(y) = \sum_{j=1}^k t^{a_j} y_{2j-1} y_{2j}`$ for all $`r \in (0,\infty]`$, annihilating all diagonal squares and the Arf invariant, and violates $`\ell^2 L^r`$ decoupling by the exact constant-1 factor $`A(N,\beta,\mathbf{a})^{1/2 - 1/r} \ge R^{\beta(n-k)(1/2 - 1/r)}`$ ($`r \ge 2`$). In particular, the strictly anisotropic Artin--Schreier elliptic paraboloid $`Q(x,y) = x^2 + xy + \alpha y^2`$ ($`\mathrm{Tr}(\alpha_0) = 1`$, zero affine lines, $`\lvert Q(x,y)\rvert = \max(\lvert x\rvert,\lvert y\rvert)^2`$, $`\det \mathrm{Hess}(Q) = 1`$, non-additive) is $`L^r(B_R^3)`$ isometric to $`z = xy`$, giving exact $`\ell^2 L^4`$ blow-up $`R^{1/8}`$ on canonical $`R^{-1/2}`$ caps and $`R^{1/4}`$ on $`R^{-1}`$ small caps while preserving $`\ell^4 L^4`$ scaling $`R^{1/4}`$.
3. **Theorem 1.3 (All $`p \le d`$ Curve Collapse & $`p > d`$ Hasse--Schmidt Wronskian Dichotomy):**
   - For all $`p \le d`$, all $`R = q^M \ge \delta^{-d}`$, and all real $`r \in [1,\infty)`$, the standard moment curve $`(s,\dots,s^d)`$ violates $`\ell^2 L^r`$ decoupling with exact constant 1 by $`\delta^{-(1/2 - D_{\mathrm{red}}/r)}`$, giving $`\delta^{-S_{\mathrm{kill}}(d,p)/(d(d+1))} \ge \delta^{-p/(d(d+1))}`$ at $`r = d(d+1)`$.
   - When $`p = 2, d = 2`$, no non-constant convergent analytic curve satisfies canonical $`\ell^2 L^6`$ decoupling (covering both $`D^{(1)}\gamma \not\equiv 0`$ via finite-quotient nilpotency with exact constant-1 blow-up $`\delta^{-1/9}`$ for $`M \ge c_0 + 1`$, and $`D^{(1)}\gamma \equiv 0`$ via maximal $`s^{2^k}`$ extraction); general $`p \le d`$ full-rank non-Frobenius jets likewise collapse with exact constant 1.
   - For $`p > d`$, the Hasse--Schmidt Wronskian $`W_{\mathrm{HS}}(\gamma)`$ is invariant under $`\mathbb{F}_p`$-additive perturbations ($`j \neq i`$) and yields an exact decoupling iff criterion for curves of osculating rank $`d - 1`$. Naive $`\mathbb{F}_p`$-additive independence is refuted by the infinite family $`\gamma_{d,p}(s) = (s,\dots,s^{d-1}, s^{p+1})`$ (starting with $`(s, s^4)`$ in characteristic 3, exact blow-up $`\delta^{-1/6} = R^{1/12}`$ at every basepoint).
4. **Theorem 1.4 ($`p > d`$ Decoupling, $`p \ge 3`$ Curved-Cone $`\ell^2 L^6`$ Decoupling, & $`\mathbb{F}_q((t))^3`$ Restricted Projections):**
   - Gives a self-contained positive-characteristic proof of tame $`p > d`$ moment-curve decoupling (ultrametric Guo--Li--Yung--Zorin-Kranich induction) and proves unconditional $`p \ge 3`$ curved-cone $`\ell^2 L^6`$ decoupling over $`\mathbb{F}_q((t))^3`$ without $`\mathrm{SO}(3)`$ symmetry (plus an explicit conditional bridge from the 3D non-Archimedean curved-cone wave-envelope hypothesis `(WE)` to fractal small-cap $`L^4`$ bounds).
   - Proves sharp unconditional exceptional-set bounds for quotient plane projections $`\pi_\theta : K^3 \to K^3/K\Gamma(\theta)`$ ($`\dim_{\mathrm{H}}(E_u^{\mathrm{plane}}(A)) \le \max(0, 1 + u - \alpha)`$) and unconditional $`\ell^2 L^6`$ bounds for line projections $`\rho_\theta(x) = x \cdot \Gamma(\theta)`$ ($`\dim_{\mathrm{H}}(E_u^{\mathrm{line}}(A)) \le \max(0, \frac{2}{3}(2 + u - \alpha))`$, upgraded to sharp $`\max(0, 1 + (u-\alpha)/2)`$ conditionally on `(WE)`), strictly beating ultrametric Kaufman and Falconer--Mattila baselines on the exact stated regions while honestly marking the sub-half boundary $`\alpha \in (0, 1/2]`$.
   - Completes the dichotomy with 100%-direction projection collapses for $`p = 2`$, $`(1,\theta,\theta^{p+1})`$, and $`F(\theta^p) + \theta G(\theta^p)`$, plus limiting pointwise sharpness on subfield cubes $`\mathcal{O}_F^3`$.

---

## Honest Verification Boundary (Tier 1 vs. Tier 2)

All 6 Lean 4.36.0 files (**6,057 lines**, **64 `#print axioms`-audited theorems**) compile with `autoImplicit = false`, `relaxedAutoImplicit = false`, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and depend exclusively on `{propext, Classical.choice, Quot.sound}`.

| Result | Tier 1: Machine-Verified in Lean 4.36.0 | Tier 2: Continuous Analytic Proof |
| :--- | :--- | :--- |
| **Thm. 1.1(i)-(iii)** | `CartierShear.lean` (850 lines): `frobPowHom_bijective`, `trace_pow_prime_pow`, `trace_frobInv_mul`, `truncPolyResidueChar_mul_pow_eq_cartierShear`, `dualCartierShear_mem_truncPolyIdeal`, `dualCartierShear_valuation_bound` on $`R_m = \mathbb{F}_q[t]/(t^m)`$ | Sec. 2: $`K = \mathbb{F}_q((t))`$ Laurent uniqueness, exact equality at $`v_t(w) \equiv -1 \pmod{p^k}`$, Haar-measure Fubini bijection on $`B_R^d`$ |
| **Thm. 1.1(iv)** | `CartierShear.lean`: abstract level-dropping bijection `finiteQuotient_nilpotent_add_bijective` on any finite group $`V`$; 1-variable weighted Cartier quotient bijections on $`R_{m-e}`$ (instantiated on non-graph curves in `MomentAndCurveCollapse.lean`) | Sec. 2: $`r`$-dimensional outer-weighted perturbation ($`\lvert b_{m,\ell}\rvert \le q^{c_0}`$, floor $`e = 2c_0 + 2`$) and $`B_{q^e}^r`$-locally constant Haar integral invariance |
| **Thm. 1.2(a)-(c)** | `Char2Quadrics.lean` (1,286 lines): diagonal-square Cartier-shear $`L^r`$ isometry for arbitrary $`B(x)`$ and all $`r \in \mathbb{R}`$; exact $`(n,k)`$ blow-up for unimodular $`\sum c_i x_i^2 + H_k(x)`$ ($`r > 0`$); Artin--Schreier strict anisotropy on $`R_m`$, zero affine lines ($`a = b = c = 0`$) over finite $`F`$ with $`\lvert F\rvert > 2`$, symbolic `MvPolynomial.pderiv` Hessian $`\det H_Q = 1`$, non-additivity, exact $`z = xy`$ isometry, and exact $`R^{1/8}`$ / $`R^{1/4}`$ ratios | Sec. 3: PID symplectic Smith Normal Form $`T \in \mathrm{GL}_n(\mathcal{O}_K)`$ for arbitrary (including non-unimodular) $`B_Q`$, weighted saddle $`H_{k,\mathbf{a}}`$, general $`A(N,\beta,\mathbf{a})^{1/2-1/r}`$ blow-up, zero affine lines over infinite $`K`$ including $`q = 2`$, and continuous $`L^r(B_R^{n+1})`$ isometry for $`g \in L^1(\mathcal{O}_K^n)`$, $`r \in (0,\infty]`$ |
| **Thm. 1.3(a)** | `MomentAndCurveCollapse.lean` (2,634 lines): `two_mul_dRed_add_sKill_eq`, `p_le_sKill`, global Cartier reduction, cap inequality, exact constant-1 $`\ell^2 L^r`$ collapse for all $`p \le d`$, $`r > 0`$, and both critical $`S_{\mathrm{kill}}(d,p)`$ and $`p`$ bounds at $`r = d(d+1)`$ | Sec. 4: continuous $`L^r(B_R^d)`$ Haar formulation for all $`R = q^M \ge \delta^{-d}`$ and all real $`r \in [1,\infty)`$ |
| **Thm. 1.3(b)** | `MomentAndCurveCollapse.lean`: exact constant-1 $`p = 2, d = 2`$ regular-point collapse for both graphs $`(s,\phi(s))`$ and non-graph self-coupled curves $`(\gamma_1,\gamma_2)`$ via `truncPoly_cartier_weighted_quotient_bijective` ($`\delta^{-1/9}`$ at $`r = 6`$), plus $`D^{(1)}\gamma \equiv 0`$ model curve $`(s^2, s^4)`$ ($`\delta^{-1/6}`$ at $`r = 6`$) | Sec. 4: arbitrary regular defect $`c_0 > 0`$, general $`D^{(1)}\gamma \equiv 0`$ maximal $`s^{2^k}`$ extraction ($`k \ge 1`$), and general $`p \le d`$ ($`d \ge 3`$) full-rank jet collapse with SNF defect $`c_0`$ |
| **Thm. 1.3(c)** | `HasseWronskian.lean` (452 lines) + `MomentAndCurveCollapse.lean`: $`D^{(n)}(f^{p^k}) = 0`$ ($`n < p`$), finite-sum additive invariance of $`W_{\mathrm{HS}}`$, $`d = 2`$ ($`p > 2`$) $`D^{(2)}\phi = 0`$ Frobenius-module iff, $`W_{\mathrm{HS}}(\gamma_{d,p}) = 0`$ and $`\mathbb{F}_p`$-additive independence for all $`2 \le d < p`$, and exact all-basepoint collapse for $`\gamma_{2,p}`$ ($`p \ge 3`$) and characteristic-3 $`(s, s^4)`$ ($`\delta^{-1/6}`$) | Sec. 4-5: convergent infinite additive sums, general $`d \ge 3`$ Bostan--Dumas $`K((s^p))`$-dependence, general $`d \ge 3`$ $`\gamma_{d,p}`$ blow-up, and the $`p > d`$ uniform decoupling iff equivalence (necessity + dual-side Pramanik--Seeger sufficiency) |
| **Thm. 1.4(a)-(b)** | `ProjectionObstructions.lean` (740 lines): auxiliary finite-ring 3D Plancherel/Parseval frequency-partition identities (not continuous cone decoupling); real-analytic strict-beat inequalities over Kaufman and Falconer--Mattila for planes, unconditional $`\ell^2 L^6`$ lines, and conditional `(WE)` lines | Sec. 5: self-contained $`p > d`$ moment-curve decoupling, $`p \ge 3`$ curved-cone $`\ell^2 L^6`$ decoupling, conditional `(WE)` small-cap $`L^4`$ bridge, and Hausdorff-dimension exceptional-set estimates for quotient planes and lines |
| **Thm. 1.4(c)** | `ProjectionObstructions.lean`: exact finite-ring 100%-direction cardinality collapses for $`p = 2`$, $`(1,\theta,\theta^{p+1})`$, $`F(\theta^p)+\theta G(\theta^p)`$, and exact image-cardinality equalities on subfield cubes $`\mathcal{O}_F^3`$ | Sec. 5: continuous Hausdorff-dimension evaluation of all collapse and subfield sets in $`\mathcal{O}_K^3`$ |

Root driver `lean/CharpPontryaginDecoupling.lean` (95 lines) imports all five modules and executes `#print axioms` on all 64 flagship theorems.

---

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                          # Pure-ASCII pdfLaTeX manuscript (amsart)
│   └── charp_pontryagin_decoupling.md    # Synchronized Markdown companion
├── lean/
│   ├── lean-toolchain                    # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                     # Portable Lake package manifest (depends on mathlib & charp_sumproduct_fourier)
│   ├── lake-manifest.json                # Reproducible pinned dependency lockfile
│   ├── CharpPontryaginDecoupling.lean    # Root module & 64-theorem #print axioms audit
│   └── CharpPontryaginDecoupling/
│       ├── CartierShear.lean             # 850 lines (Theorem 1.1)
│       ├── Char2Quadrics.lean            # 1,286 lines (Theorem 1.2)
│       ├── HasseWronskian.lean           # 452 lines (Theorem 1.3(c) differential core)
│       ├── MomentAndCurveCollapse.lean   # 2,634 lines (Theorem 1.3(a),(b),(c)(iii))
│       └── ProjectionObstructions.lean   # 740 lines (Theorem 1.4(c) & baselines)
├── scripts/
│   ├── verify_charp_pontryagin_decoupling.py  # Deterministic C1-C10 dual-litmus suite (requires numpy)
│   └── verify_lean_audit.py                   # Live lake build, #print axioms, LaTeX, Markdown, & privacy audit
├── .github/workflows/ci.yml              # Three-job GitHub Actions CI (Python numerics, fresh Lean 4 build, pdfLaTeX)
├── LICENSE                               # MIT License
└── README.md
```

---

## Reproducing All Checks

### 1. Deterministic Finite-Ring Dual-Litmus Suite (C1-C10)

Requires Python 3.10+ and `numpy`:

```bash
pip install numpy
python scripts/verify_charp_pontryagin_decoupling.py
```

All ten deterministic controls (`C1`-`C10`, zero random sampling, runtime under 3 seconds) verify:
- `C1`: Cartier shear character identity and sharp valuation bound across $`\mathbb{F}_2`$ ($`k=1,2`$), $`\mathbb{F}_3`$, $`\mathbb{F}_5`$, and non-prime $`\mathbb{F}_4, \mathbb{F}_9`$ (`4096/4096` each).
- `C2`: Exact constant-1 moment-curve collapse for $`(p,d) \in \{(2,2), (2,3), (2,4), (3,3)\}`$ vs. zero-collapse stability for $`(3,2)`$ and $`(5,3)`$.
- `C3`: Exhaustive Artin--Schreier anisotropy on $`\mathbb{F}_2[t]/(t^4)`$ and $`\mathbb{F}_4[t]/(t^2)`$, exact $`L^2, L^4, L^6`$ saddle isometry (`0.00e+00` diff), exact $`R^{1/8}`$ / $`R^{1/4}`$ ratios, additive vs. odd-char contrasts, general $`(n=3, k=1)`$ quadric ratio $`R^{(n-k)/8}`$, and non-unimodular ($`a_1 = 1`$) $`x^2 + txy + y^2`$ vs. weighted saddle $`txy`$ (`0.00e+00` diff, canonical $`R^{1/8}`$, small-cap $`32^{1/4}`$).
- `C4`: Universal $`p = 2, d = 2`$ analytic-curve collapse at $`s_0 = 1 + t`$ (exact $`\delta^{-1/9}`$) and $`D^{(1)}\gamma \equiv 0`$ curve $`(s^2, s^4)`$ (exact $`\delta^{-1/6}`$).
- `C5`-`C6`: Characteristic-3 $`(s, s^4)`$ ($`\delta^{-1/6}`$ at all $`s_0`$) and characteristic-5 $`(s, s^6)`$ ($`5^{1/3}`$) collapse vs. $`(s, s^2)`$ stability and $`(s, s^2 + s^3)`$ exact shear isometry.
- `C7`-`C8`: 100%-direction restricted-projection collapses ($`p = 2`$, $`p = 3`$ cubic, $`p = 3`$ non-additive curve $`(1,\theta,\theta^4)`$) vs. $`p = 3`$ non-degenerate $`(1,\theta,\theta^2)`$, plus subfield-cube $`\mathcal{O}_F^3`$ sharpness.
- `C9`-`C10`: Finite-ring 3D ultrametric high--low algebraic sanity check on $`R_2^3`$ (not a test of continuous cone decoupling) and dense rational-grid elementary-baseline audit (`14751/14751` plane points, `11076/11076` unconditional $`\ell^2 L^6`$ line points, `14801/14801` conditional `(WE)` line points).

### 2. Live Lean 4.36.0 Build, `#print axioms`, and Full Repository Audit

Requires `elan` / Lean `v4.36.0` (automatically selected via `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get
lake build
cd ..
python scripts/verify_lean_audit.py
```

The audit script verifies static forbidden-token hygiene across all `.lean` files, runs `lake build` and `lake env lean CharpPontryaginDecoupling.lean` to inspect all 64 `#print axioms` declarations, validates pure-ASCII `pdfLaTeX` safety and `\label`/`\ref`/`\cite`/`\bibitem` closure in `paper/main.tex`, checks Markdown formatting hygiene, and confirms zero host-path or PII leaks.
