# Pontryagin--Cartier Frobenius Shears, $\ell^2$ Decoupling Collapse, Characteristic-2 Quadratic Hypersurface Isometries, and Restricted Projections over $\mathbb{F}_q((t))^d$

**Author:** FWB1997  
**AI Authorship and Verification Disclosure:** The mathematical proofs, Lean 4.36.0 formalization, deterministic finite-ring verification suite, and manuscript drafting were developed predominantly by Gemini 4 Neon under the problem formulation, methodological direction, and adversarial review protocol of FWB1997. See Table 1 for the exact boundary between machine-verified finite-ring theorems and paper-verified continuous analytic theorems.

**MSC 2020:** Primary 42B10, 42B20; Secondary 11S80, 11T55, 28A78.  
**Companion LaTeX Manuscript:** [`main.tex`](./main.tex)

---

## Abstract

Over positive-characteristic local fields $K = \mathbb{F}_q((t))$ ($q = p^f$), the $k$-th iterate of the Cartier operator $\mathcal{C}^k$ under the residue pairing acts as a Pontryagin--Cartier dual Frobenius shear satisfying $\psi(w s^{p^k}) = \psi(\mathcal{C}^k(w) s)$ and the sharp ultrametric valuation bound $v_t(\mathcal{C}^k(w)) \ge \lfloor v_t(w)/p^k \rfloor$. Consequently, $\mathcal{C}^k$ maps every ultrametric ball $B_R$ ($R = q^M \ge 1$) into itself and generates Haar-measure-preserving triangular shears and finite-quotient nilpotent bijections acting by exact $L^r(B_R^d)$ isometries on Fourier extension operators. We establish four sharp structural consequences:

1. **Arf-independent classification of all characteristic-2 quadratic hypersurfaces** $z = Q(x_1,\dots,x_n)$ over $\mathbb{F}_{2^f}((t))^{n+1}$ ($Q \in \mathcal{O}_K[x_1,\dots,x_n]$), proving via PID symplectic Smith Normal Form ($0 \le a_1 \le \dots \le a_k$) that every such hypersurface of alternating rank $2k$ is $L^r(B_R^{n+1})$ isometric to the weighted split hyperbolic saddle $H_{k,\mathbf{a}}(y) = \sum_{j=1}^k t^{a_j} y_{2j-1} y_{2j}$ and violates elliptic $\ell^2 L^r$ decoupling by at least $R^{\beta(n-k)(1/2-1/r)}$ with exact constant 1---in particular, the strictly anisotropic Artin--Schreier elliptic paraboloid $z = x^2 + xy + \alpha y^2$ (containing no affine lines, $\det \mathrm{Hess}(Q) = 1$, non-additive) is $L^r(B_R^3)$ isometric to $z = xy$ and fails canonical $\ell^2 L^4$ decoupling by $R^{1/8}$;
2. **Exact constant-1 $\ell^2 L^r$ decoupling collapse** $\delta^{-(1/2 - D_{\mathrm{red}}/r)}$ for the moment curve across all $p \le d$, all $R = q^M \ge \delta^{-d}$, and all real $r \in [1,\infty)$ (giving $\delta^{-S_{\mathrm{kill}}(d,p)/(d(d+1))} \ge \delta^{-p/(d(d+1))}$ at $r = d(d+1)$);
3. **Universal analytic plane-curve collapse in characteristic 2** (covering both $D^{(1)}\gamma \not\equiv 0$ via finite-quotient nilpotency with exact constant 1 and $D^{(1)}\gamma \equiv 0$) together with an **exact Hasse--Schmidt Wronskian non-degeneracy dichotomy for $p > d$ (for curves of osculating rank $d - 1$)**, refuted as an $\mathbb{F}_p$-additive-independence criterion by the infinite non-additive family $\gamma_{d,p}(s) = (s,\dots,s^{d-1},s^{p+1})$ (starting with $(s,s^4)$ in characteristic 3, which collapses by $\delta^{-1/6} = R^{1/12}$ at every basepoint); and
4. **In the tame regime**, a self-contained positive-characteristic proof of $p > d$ moment-curve decoupling (ultrametric Guo--Li--Yung--Zorin-Kranich induction), unconditional $p \ge 3$ curved-cone $\ell^2 L^6$ decoupling without $\mathrm{SO}(3)$ symmetry, unconditional sharp exceptional-set bounds for quotient-plane restricted projections ($\max(0, 1 + u - \alpha)$) and unconditional $\ell^2 L^6$ bounds for line projections ($\max(0, \frac{2}{3}(2 + u - \alpha))$, upgraded to sharp $\max(0, 1 + (u-\alpha)/2)$ conditionally on the 3D non-Archimedean curved-cone wave-envelope hypothesis `(WE)`), 100%-direction projection collapses for $p = 2$ and $(1,\theta,\theta^{p+1})$, and limiting pointwise sharpness on subfield cubes $\mathcal{O}_F^3$.

The finite-ring Cartier-shear, characteristic-2 quadric isometry, moment- and curve-collapse (including non-graph nilpotent curves), Hasse--Schmidt Wronskian, and projection-obstruction core is machine-verified in Lean 4.36.0 (6 files, 6,058 lines, 64 `#print axioms`-audited theorems, zero `sorry`, zero custom axioms), corroborated by ten deterministic finite-ring controls.

---

## 1. Main Theorems

Let $K = \mathbb{F}_q((t))$ ($q = p^f$), $\mathcal{O}_K = \mathbb{F}_q[[t]]$, $\lvert x\rvert = q^{-v_t(x)}$, $\psi(x) = \exp(2\pi i \mathrm{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\mathrm{Res}(x\,dt))/p)$, $B_R = t^{-M}\mathcal{O}_K$ ($R = q^M \ge 1$), $R_M = \mathcal{O}_K/(t^M)$, and $G_M = t^{-M}\mathcal{O}_K/\mathcal{O}_K$. For $\Phi : \mathcal{O}_K^m \to \mathcal{O}_K^d$, set $E_\Phi g(\xi) = \int_{\mathcal{O}_K^m} g(x)\psi(\xi \cdot \Phi(x))\,dx$, and let $\mathrm{Dec}_\Phi(r,\delta,R)$ denote the optimal $\ell^2 L^r(B_R^d)$ decoupling constant over $\delta$-caps $\theta \in \mathcal{P}_\delta$.

### Theorem 1.1 (Pontryagin--Cartier Dual Frobenius Shear and Finite-Quotient Nilpotency)

1. **(i)** For each $k \ge 1$, there is a unique $\mathbb{F}_p$-linear ($\mathrm{Frob}_p^{-k}$-semilinear over $\mathbb{F}_q$) operator

$$\mathcal{C}^k(w) = \sum_{m \in \mathbb{Z}} w_{-1 - p^k m}^{p^{-k}}\,t^{-1-m}, \qquad w = \sum_{n \in \mathbb{Z}} w_n t^n \in K,$$

such that $\psi(w s^{p^k}) = \psi(\mathcal{C}^k(w) s)$ for all $w, s \in K$. Under $\Omega^1_{K/\mathbb{F}_q}$, $\mathcal{C}$ is literally the coordinate action of the classical Cartier operator (Cartier 1957, Tate 1968).

2. **(ii)** For every $w \in K$ and $k \ge 1$,

$$v_t(\mathcal{C}^k(w)) \ge \left\lfloor \frac{v_t(w)}{p^k} \right\rfloor, \qquad \lvert \mathcal{C}^k(w)\rvert \le q^{1 - 1/p^k}\lvert w\rvert^{1/p^k} < q \lvert w\rvert^{1/p^k},$$

with equality in both the valuation bound and the first norm bound whenever $w \neq 0$ and $v_t(w) \equiv -1 \pmod{p^k}$.

3. **(iii)** For every $M \ge 0$ ($R = q^M \ge 1$) and $k \ge 1$, $\mathcal{C}^k(B_R) \subseteq B_{q^{\lceil M/p^k \rceil}} \subseteq B_R$. Triangular Cartier shears with $\mathcal{O}_K$-bounded coefficients are Haar-measure-preserving bijections $B_R^d \to B_R^d$ descending to $\mathbb{F}_p$-linear bijections on $G_M^d$.

4. **(iv)** Let $J_{\mathrm{red}} \subseteq \{1,\dots,d\}$ have cardinality $r$, let $c_{m,\ell} : K^r \to K$ have operator norm $\le 1$, and let $b_{m,\ell} \in K$ satisfy $\lvert b_{m,\ell}\rvert \le q^{c_0}$ ($c_0 \in \mathbb{Z}_{\ge 0}$). Set the floor $e := 2c_0 + 2$, and suppose $L \ge e$ and $R = q^M \ge q^L$. Then

$$T_m(y) = t^{-mL} \sum_{\substack{\ell \ge 1 \\ m p^\ell \le d}} b_{m,\ell}\,\mathcal{C}^\ell\!\left(c_{m,\ell}(y)\,t^{m p^\ell L}\right)$$

preserves $B_{q^e}^r$ and $B_R^r$, induces a strictly nilpotent endomorphism $\overline{T}$ on the finite $\mathbb{F}_p$-vector space $V = (B_R / B_{q^e})^r$, and makes $\mathrm{Id}_V + \overline{T}$ an exact bijection preserving integrals over $B_R^r$ of $B_{q^e}^r$-locally constant functions with constant 1.

### Theorem 1.2 (Arf-Independent Classification of All Characteristic-2 Quadratic Hypersurfaces)

Let $K = \mathbb{F}_{2^f}((t))$ and $Q(x_1,\dots,x_n) = \sum_{i=1}^n c_i x_i^2 + \sum_{1 \le i < j \le n} b_{ij} x_i x_j \in \mathcal{O}_K[x_1,\dots,x_n]$ be any characteristic-2 quadratic polynomial whose alternating polar form $B_Q(x,y) = Q(x+y) + Q(x) + Q(y)$ has symplectic rank $2k$ ($0 \le 2k \le n$) and PID symplectic Smith Normal Form invariant-factor valuations $0 \le a_1 \le \dots \le a_k$ over $\mathcal{O}_K$.

- **(a) Exact $L^r(B_R^{n+1})$ isometry:** The Cartier shear $\Sigma_Q(u,w) = (u_1 + \mathcal{C}(c_1 w),\dots, u_n + \mathcal{C}(c_n w), w)$ followed by a symplectic normal form $T \in \mathrm{GL}_n(\mathcal{O}_K)$ and a second diagonal-annihilating shear $\Sigma_d$ induces an exact $L^r(B_R^{n+1})$ isometry for all $R = q^M \ge 1$, $g \in L^1(\mathcal{O}_K^n)$, measurable $\theta \subseteq \mathcal{O}_K^n$, and $r \in (0,\infty]$ between $E_Q$ and the weighted split hyperbolic saddle $H_{k,\mathbf{a}}(y) = \sum_{j=1}^k t^{a_j} y_{2j-1} y_{2j}$ (equal to $H_k(y) = y_1 y_2 + \dots + y_{2k-1} y_{2k}$ when $a_k = 0$), annihilating all diagonal squares and the Arf invariant.
- **(b) Exact constant-1 $\ell^2 L^r$ breakdown:** On $B_R^{n+1}$ ($R = q^{2N}$, $N \ge 1$) with small square caps ($\beta \in [1/2, 1]$, $2\beta N \in \mathbb{Z}$) and $m_j := \max(0, 2N - a_j)$, the flat-subspace test $g = \mathbf{1}_{\mathcal{O}_K^{n-k} \times \prod_{j=1}^k t^{m_j}\mathcal{O}_K}$ achieves exact ratio

$$A(N,\beta,\mathbf{a})^{1/2 - 1/r}, \qquad A(N,\beta,\mathbf{a}) := R^{\beta(n-k)}\,q^{\sum_{j=1}^k \max(0,\, 2\beta N - m_j)}$$

for all $r \in (0,\infty)$. This equals $R^{\beta(n-k)(1/2 - 1/r)}$ identically whenever $2(1-\beta)N \ge a_k$ and is unconditionally $\ge R^{\beta(n-k)(1/2 - 1/r)}$ for all $N \ge 1$ and $r \ge 2$; at $r = 2(n+2)/n$ ($\beta = 1/2$), it yields at least $R^{(n-k)/(2(n+2))} \ge R^{\lceil n/2 \rceil/(2(n+2))}$. Hence no quadratic hypersurface $Q \in \mathcal{O}_K[x_1,\dots,x_n]$ over $\mathbb{F}_{2^f}((t))^{n+1}$ satisfies elliptic $\ell^2$ decoupling.
- **(c) Flagship case $n = 2, k = 1, a_1 = 0$:** For $\alpha \in \mathcal{O}_K$ with $\mathrm{Tr}_{\mathbb{F}_{2^f}/\mathbb{F}_2}(\alpha_0) = 1$, the strictly anisotropic Artin--Schreier elliptic paraboloid $Q(x,y) = x^2 + xy + \alpha y^2$ satisfies $\lvert Q(x,y)\rvert = \max(\lvert x\rvert,\lvert y\rvert)^2$ (zero affine lines), $\det\mathrm{Hess}(Q) = 1$, and is non-additive, yet is $L^r(B_R^3)$ isometric to $z = xy$. It gives exact $\ell^2 L^4$ blow-up $R^{1/8}$ on canonical $R^{-1/2}$ caps (matching Bourgain--Demeter 2017, Theorem 2) and $R^{1/4}$ on $R^{-1}$ small caps, while preserving exact $\ell^4 L^4$ scaling $R^{1/4}$ (Bourgain--Demeter 2017, Theorem 1).

| Field $K$ | Model $Q(x,y)$ | Affine lines | Regime | $\ell^2 L^4$ at $\beta = 1/2$ |
| :--- | :--- | :--- | :--- | :--- |
| $\mathbb{F}_3((t))$ | $x^2 + y^2$ | $0$ (elliptic anisotropic) | Elliptic paraboloid | $O_\varepsilon(R^\varepsilon)$ |
| $\mathbb{F}_2((t))$ | $x^2 + xy + \alpha y^2$ | $0$ (strictly anisotropic) | Cartier-saddle ($2k=2$) | $R^{1/8}$ (exact) |
| $\mathbb{F}_2((t))$ | $x^2 + y^2$ | $\infty$ (additive, $H_Q = 0$) | Cartier-plane ($2k=0$) | $R^{1/4}$ (exact) |
| $\mathbb{F}_5((t))$, $\mathbb{Q}_5$ | $x^2 + y^2$ | $\infty$ (isotropic) | Linear-saddle (Johnsrude 2025) | $R^{1/8}$ |

### Theorem 1.3 (All $p \le d$ Curve Collapse and $p > d$ Hasse--Schmidt Wronskian Dichotomy)

- **(a) Moment curve for $p \le d$:** With $J_{\mathrm{kill}} = \{j \le d : p \mid j\}$, $J_{\mathrm{red}} = \{1,\dots,d\} \setminus J_{\mathrm{kill}}$, $k = \lfloor d/p \rfloor$, $S_{\mathrm{kill}}(d,p) = p k(k+1)/2 \ge p$, and $D_{\mathrm{red}} = d(d+1)/2 - S_{\mathrm{kill}}(d,p)$, the flat test $g = \mathbf{1}_{\mathcal{O}_K}$ gives the exact constant-1 lower bound $\mathrm{Dec}_\gamma(r,\delta,R) \ge \delta^{-(1/2 - D_{\mathrm{red}}/r)}$ for all $\delta = q^{-N} \le 1$, $R = q^M \ge \delta^{-d}$, and all real $r \in [1,\infty)$. At $r = d(d+1)$, this equals $\delta^{-S_{\mathrm{kill}}(d,p)/(d(d+1))} \ge \delta^{-p/(d(d+1))}$.
- **(b) Universal analytic-curve collapse for $p \le d$:** When $p = 2, d = 2$, no non-constant convergent analytic curve $\gamma : \mathcal{O}_K \to \mathcal{O}_K^2$ satisfies canonical $\ell^2 L^6$ decoupling: at any regular point $s_0$ with $v_t(D^{(1)}\gamma(s_0)) = c_0 < \infty$, finite-quotient nilpotency yields exact constant-1 blow-up $\mathrm{Dec}_\gamma(6,\delta,R) \ge \delta^{-1/9}$ for all $M \ge c_0 + 1$ ($\delta = q^{-3M}, R = q^{6M}$); if $D^{(1)}\gamma \equiv 0$, factoring maximal $s^{2^k}$ ($k \ge 1$) yields $\gtrsim_{s_0} \delta^{-1/6}$ along even scales $N = 2M$ for $k = 1$ (exact constant 1 when $v_t(D^{(1)}\tilde{\gamma}(s_0^2)) = 0$), and $\ge q^{-1/2}\delta^{-(1 - 2^{1-k})/2}$ for $k \ge 2$ (exact constant 1, $\ge \delta^{-1/4}$, whenever $2^{k-1} \mid N$). For general $p \le d$, full-rank non-Frobenius jets with SNF defect $c_0$ fail with exact constant 1 by $\delta^{-S_{\mathrm{kill}}(d,p)/(d(d+1)^2)}$ for all $M \ge c_0 + 1$ ($\delta = q^{-(d+1)M}, R = q^{d(d+1)M}$).
- **(c) $p > d$ Hasse--Schmidt Wronskian dichotomy and $\gamma_{d,p}$:**
  - **(i)** Convergent $\mathbb{F}_p$-additive perturbations added to a distinct coordinate ($j \neq i$) preserve both $\|E_\gamma g\|_{L^r(B_R^d)}$ and $W_{\mathrm{HS}}(\gamma)$ identically.
  - **(ii)** For curves whose $(d-1)$-osculating frame has rank $d - 1$ everywhere on $\mathcal{O}_K$ (every immersed curve when $d = 2$), uniform canonical $\ell^2 L^{d(d+1)}$ decoupling holds if and only if $\inf_{s \in \mathcal{O}_K} \lvert W_{\mathrm{HS}}(\gamma)(s)\rvert > 0$ (proved via dual-side box tiling + Minkowski for sufficiency and SNF + $(d-1)$-moment-curve decoupling for necessity).
  - **(iii)** $W_{\mathrm{HS}}(\gamma) \equiv 0$ iff $1, \gamma_1,\dots,\gamma_d$ are linearly dependent over $K((s^p))$ (for $d = 2, p \ge 3$: $D^{(2)}\phi \equiv 0 \iff \phi(s) = F(s^p) + s G(s^p)$). For every $p > d \ge 2$, $\gamma_{d,p}(s) = (s,\dots,s^{d-1}, s^{p+1})$ is linearly non-degenerate and $\mathbb{F}_p$-additive-polynomial independent, yet has $W_{\mathrm{HS}}(\gamma_{d,p}) \equiv 0$ and fails $\ell^2 L^{d(d+1)}$ decoupling at every basepoint $s_0 \in \mathcal{O}_K$ with exact constant-1 factor $\delta^{-(p+1-d)/((p+1)(d+1))}$ (for characteristic-3 $(s,s^4)$: exact $\delta^{-1/6} = R^{1/12}$).

### Theorem 1.4 ($p > d$ Decoupling, $p \ge 3$ Curved-Cone $\ell^2 L^6$ Decoupling, and $\mathbb{F}_q((t))^3$ Restricted Projections)

Define quotient plane projections intrinsically by $\pi_\theta : K^3 \to K^3/K\Gamma(\theta)$ (avoiding isotropic dot-product degeneracy) and line projections by $\rho_\theta(x) = x \cdot \Gamma(\theta)$.

- **(a)** For $p > d \ge 2$, the moment curve satisfies $\mathrm{Dec}_\gamma(d(d+1),\delta,\delta^{-d}) \le C_{d,q,\varepsilon}\delta^{-\varepsilon}$ (proved self-containedly in Section 5 via ultrametric Guo--Li--Yung--Zorin-Kranich induction). For $p \ge 3$ and any convergent analytic $\Gamma : \mathcal{O}_K \to \mathbb{S}_K^2$ with $\inf_\theta \lvert\det(\Gamma(\theta), D^{(1)}\Gamma(\theta), D^{(2)}\Gamma(\theta))\rvert > 0$, the curved cone $\mathcal{C}_\Gamma$ satisfies unconditional canonical $\ell^2 L^6$ decoupling over $K^3$ (via Bourgain--Demeter parabola-to-cone bootstrapping + Pramanik--Seeger induction). Conditionally on the 3D non-Archimedean curved-cone wave-envelope hypothesis `(WE)` (Section 5.2), $\mathcal{C}_\Gamma$ satisfies the $\tau$-spaced fractal small-cap $L^4$ estimate

$$\|g\|_{L^4(K^3)}^4 \le C_{\Gamma,\varepsilon} C_1^2 \delta^{-\varepsilon - \tau} \left(\max_{\gamma \in \Gamma_g} \|g_\gamma\|_{L^\infty(K^3)}^2\right) \sum_{\gamma \in \Gamma_g} \|g_\gamma\|_{L^2(K^3)}^2.$$

- **(b)** For $p \ge 3$ and Borel $A \subseteq \mathcal{O}_K^3$ of Hausdorff dimension $\alpha \in (0, 3)$:
  - **Quotient planes (unconditional):** For $0 < u < \min(\alpha, 2)$, $\dim_{\mathrm{H}}(E_u^{\mathrm{plane}}(A)) \le \max(0, 1 + u - \alpha)$ (proved via the unimodular dual frame $[e_1^*, e_2^*, e_3^*] = (M_\Gamma^{-1})^\top$ satisfying $\det(e_3^*, D^{(1)}e_3^*, D^{(2)}e_3^*) = 2(\det M_\Gamma)^{-1} \in \mathcal{O}_K^\times$ and $\lambda$-middle $\ell^2 L^6$ cone decoupling with uniform branching and $K_1$-subball overlap); hence $\dim_{\mathrm{H}}(\pi_\theta(A)) = \min(2, \alpha)$ for Haar-a.e. $\theta \in \mathcal{O}_K$.
  - **Lines (unconditional $\ell^2 L^6$ bound):** For $0 < u \le \min(\alpha, 1)$, $\dim_{\mathrm{H}}(E_u^{\mathrm{line}}(A)) \le \max(0, \frac{2}{3}(2 + u - \alpha))$ (with $u = 1$ via countable stability $u \uparrow 1$); hence $\dim_{\mathrm{H}}(\rho_\theta(A)) = 1$ for Haar-a.e. $\theta$ whenever $\alpha > 3/2$.
  - **Lines (conditional on `(WE)`):** Assuming Hypothesis `(WE)`, for $0 < u \le \min(\alpha, 1)$, $\dim_{\mathrm{H}}(E_u^{\mathrm{line}}(A)) \le \max(0, 1 + (u - \alpha)/2)$, yielding $\dim_{\mathrm{H}}(\rho_\theta(A)) = \min(1, \alpha)$ for Haar-a.e. $\theta \in \mathcal{O}_K$ across all $\alpha \in (0, 3)$.
- **(c) Sharp characteristic and subfield dichotomy:**
  - **(i)** For $p = 2$, $\Gamma(\theta) = (1,\theta,\theta^2)$ collapses $A_1 = \mathcal{O}_{K^2} \times \{0\} \times \mathcal{O}_{K^2}$ ($\dim_{\mathrm{H}} 1 \to 1/2$) and $A_2 = \mathcal{O}_{K^2} \times \mathcal{O}_K \times \mathcal{O}_{K^2}$ ($\dim_{\mathrm{H}} 2 \to 3/2$) for 100% of $\theta \in \mathcal{O}_K$.
  - **(ii)** For $p \ge 3$, $(1,\theta,\theta^{p+1})$ collapses lines on $\{0\} \times \mathcal{O}_{K^p}^2$ ($2/p \to \le 1/p$) and planes on $\mathcal{O}_K \times \mathcal{O}_{K^p}^2$ ($1+2/p \to \le 1+1/p$) for 100% of $\theta$, and every $(1,\theta, F(\theta^p)+\theta G(\theta^p))$ collapses lines on $\mathcal{O}_{K^p}^3$ ($3/p \to \le 2/p$) for 100% of $\theta$.
  - **(iii)** For every $p \ge 3$, on $A = \mathcal{O}_F^3$ with $F = \mathbb{F}_q((t^2))$ ($\alpha = 3/2$), $\mathcal{O}_F \subseteq E_{1+\varepsilon}^{\mathrm{plane}}(A)$ and $\mathcal{O}_F \subseteq E_{1/2+\varepsilon}^{\mathrm{line}}(A)$ for all $\varepsilon > 0$, attaining the unconditional plane bound $1 + 1 - 3/2 = 1/2$ and conditional line bound $1 + (1/2 - 3/2)/2 = 1/2$ with zero slack.

| Family | Kaufman Baseline | Falconer--Mattila Parseval | Theorem 1.4(b) | Exact Strict-Beat Region |
| :--- | :--- | :--- | :--- | :--- |
| Quotient planes $\pi_\theta$ (uncond.) | $\min(u, 1)$ | $\min(1, 2(1 + u - \alpha))$ | $\max(0, 1 + u - \alpha)$ | $\alpha \in (1, 3)$, $\max(0, \alpha - 1) < u < \min(\alpha, 2)$ |
| Lines $\rho_\theta$ (uncond. $\ell^2 L^6$) | $\min(1, 2u)$ | $\min(1, 2 + u - \alpha)$ | $\max(0, \frac{2}{3}(2 + u - \alpha))$ | $\alpha \in (1, 3)$, $\max(0, 1 - \alpha/2, \alpha - 2) < u < \min(\alpha - 1/2, 1)$ |
| Lines $\rho_\theta$ (cond. on `(WE)`) | $\min(1, 2u)$ | $\min(1, 2 + u - \alpha)$ | $\max(0, 1 + (u - \alpha)/2)$ | $\alpha \in (1/2, 3)$, $\max(0, (2-\alpha)/3, \alpha - 2) < u < \min(\alpha, 1)$ |
| Sub-half $\alpha \in (0, 1/2]$ | $u$ (planes), $2u$ (lines) | Trivial ($= 1$) | Does not beat Kaufman | Honest boundary (Remark 1.5 and Open Problem 1(a)) |

**Remark 1.5 (Sub-half boundary $\alpha \in (0, 1/2]$):** Curved-cone decoupling does not beat Kaufman on $\alpha \in (0, 1/2]$. For the model curve $(1,\theta,\theta^2)$ and $\sigma$-Frostman projections $\Pi_{12}(A)$ ($\sigma \in (0, 1/2]$), locally $\mathcal{P}$-avoiding direction sets $\Theta$ of dimension $\tau \le \sigma/2$ admit a positive gain over Kaufman via the 2D $\mathbb{F}_q((t))$ Bourgain projection theorem; unconditional $\dim_{\mathrm{H}}(E_u^{\mathrm{line}}(A)) \le u$ without Euclidean Jordan-curve lens cutting remains Open Problem 1(a).

---

## 2. Table 1: Honest Verification Boundary (Tier 1 vs. Tier 2)

The Lean 4.36.0 package `CharpPontryaginDecoupling` spans **6 files**, **6,058 lines**, and **64 `#print axioms`-audited theorems** (`autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`/`admit`/`native_decide`/custom axioms, axioms strictly within `{propext, Classical.choice, Quot.sound}`).

| Result | Tier 1: Machine-Verified in Lean 4.36.0 | Tier 2: Continuous Analytic Proof (`main.tex`) |
| :--- | :--- | :--- |
| Thm. 1.1(i)-(iii) | `CartierShear.lean` (850 lines): inverse-Frobenius trace duality, $\psi(w s^{p^k}) = \psi(\mathcal{C}^k(w) s)$, ideal containment and valuation bound on $R_m = \mathbb{F}_q[t]/(t^m)$ | Sec. 2: $K = \mathbb{F}_q((t))$ Laurent uniqueness, exact equality at $v_t(w) \equiv -1 \pmod{p^k}$, Haar-measure Fubini bijection on $B_R^d$ |
| Thm. 1.1(iv) | `CartierShear.lean`: abstract level-dropping bijection `finiteQuotient_nilpotent_add_bijective` on any finite group $V$; 1-variable weighted Cartier quotient bijections on $R_{m-e}$ (instantiated on non-graph curves in `MomentAndCurveCollapse.lean`) | Sec. 2: $r$-dimensional outer-weighted perturbation ($\lvert b_{m,\ell}\rvert \le q^{c_0}$, floor $e = 2c_0 + 2$) and $B_{q^e}^r$-locally constant Haar integral invariance |
| Thm. 1.2(a)-(c) | `Char2Quadrics.lean` (1,286 lines): diagonal-square Cartier-shear $L^r$ isometry for arbitrary $B(x)$ and all $r \in \mathbb{R}$; exact $(n,k)$ blow-up for unimodular $\sum c_i x_i^2 + H_k(x)$ ($r > 0$); Artin--Schreier strict anisotropy on $R_m$, zero affine lines ($a = b = c = 0$) over finite $F$ with $\lvert F\rvert > 2$, symbolic `MvPolynomial.pderiv` Hessian $\det H_Q = 1$, non-additivity, exact $z = xy$ isometry, and exact $R^{1/8}$ / $R^{1/4}$ ratios | Sec. 3: PID symplectic Smith Normal Form $T \in \mathrm{GL}_n(\mathcal{O}_K)$ for arbitrary (including non-unimodular) $B_Q$, weighted saddle $H_{k,\mathbf{a}}$, general $A(N,\beta,\mathbf{a})^{1/2-1/r}$ blow-up, zero affine lines over infinite $K$ including $q = 2$, and continuous $L^r(B_R^{n+1})$ isometry for $g \in L^1(\mathcal{O}_K^n)$, $r \in (0,\infty]$ |
| Thm. 1.3(a) | `MomentAndCurveCollapse.lean` (2,634 lines): $2(D_{\mathrm{red}} + S_{\mathrm{kill}}) = d(d+1)$, $S_{\mathrm{kill}} \ge p$, global Cartier reduction, cap inequality, exact constant-1 $\ell^2 L^r$ collapse for all $p \le d$, $r > 0$, and both critical $S_{\mathrm{kill}}(d,p)$ and $p$ bounds at $r = d(d+1)$ | Sec. 4: continuous $L^r(B_R^d)$ Haar formulation for all $R = q^M \ge \delta^{-d}$ and all real $r \in [1,\infty)$ |
| Thm. 1.3(b) | `MomentAndCurveCollapse.lean`: exact constant-1 $p = 2, d = 2$ regular-point collapse for both graphs $(s,\phi(s))$ and non-graph self-coupled curves $(\gamma_1,\gamma_2)$ via `truncPoly_cartier_weighted_quotient_bijective` ($\delta^{-1/9}$ at $r = 6$), plus $D^{(1)}\gamma \equiv 0$ model curve $(s^2, s^4)$ ($\delta^{-1/6}$ at $r = 6$) | Sec. 4: arbitrary regular defect $c_0 > 0$, general $D^{(1)}\gamma \equiv 0$ maximal $s^{2^k}$ extraction ($k \ge 1$), and general $p \le d$ ($d \ge 3$) full-rank jet collapse with SNF defect $c_0$ |
| Thm. 1.3(c) | `HasseWronskian.lean` (452 lines) + `MomentAndCurveCollapse.lean`: $D^{(n)}(f^{p^k}) = 0$ ($n < p$), finite-sum additive invariance of $W_{\mathrm{HS}}$, $d = 2$ ($p > 2$) $D^{(2)}\phi = 0$ Frobenius-module iff, $W_{\mathrm{HS}}(\gamma_{d,p}) = 0$ and $\mathbb{F}_p$-additive independence for all $2 \le d < p$, and exact all-basepoint collapse for $\gamma_{2,p}$ ($p \ge 3$) and characteristic-3 $(s, s^4)$ ($\delta^{-1/6}$) | Sec. 4-5: convergent infinite additive sums, general $d \ge 3$ Bostan--Dumas $K((s^p))$-dependence, general $d \ge 3$ $\gamma_{d,p}$ blow-up, and the $p > d$ uniform decoupling iff equivalence (necessity + dual-side Pramanik--Seeger sufficiency) |
| Thm. 1.4(a)-(b) | `ProjectionObstructions.lean` (741 lines): auxiliary finite-ring 3D Plancherel/Parseval frequency-partition identities (not continuous cone decoupling); real-analytic strict-beat inequalities over Kaufman and Falconer--Mattila for planes, unconditional $\ell^2 L^6$ lines, and conditional `(WE)` lines | Sec. 5: self-contained $p > d$ moment-curve decoupling, $p \ge 3$ curved-cone $\ell^2 L^6$ decoupling, conditional `(WE)` small-cap $L^4$ bridge, and Hausdorff-dimension exceptional-set estimates for quotient planes and lines |
| Thm. 1.4(c) | `ProjectionObstructions.lean`: exact finite-ring 100%-direction cardinality collapses for $p = 2$, $(1,\theta,\theta^{p+1})$, $F(\theta^p)+\theta G(\theta^p)$, and exact image-cardinality equalities on subfield cubes $\mathcal{O}_F^3$ | Sec. 5: continuous Hausdorff-dimension evaluation of all collapse and subfield sets in $\mathcal{O}_K^3$ |

---

## 3. Deterministic Finite-Ring Dual-Litmus Verification (`C1`-`C10`)

Executed deterministically by `scripts/verify_charp_pontryagin_decoupling.py` (zero random sampling, requires `numpy`, runtime under 3 seconds). Note explicitly that `C9` is a finite-ring algebraic sanity check on $R_2^3$ and `C10` is a dense rational-grid inequality audit; neither numerically verifies continuous cone decoupling or Hausdorff dimension over $\mathbb{F}_q((t))^3$.

| ID | Target / Regime | Deterministic Verification Output |
| :--- | :--- | :--- |
| `C1` | Cartier shear (Thm. 1.1) | $\mathbb{F}_2$ ($k=1,2$), $\mathbb{F}_3$, $\mathbb{F}_5$, and non-prime $\mathbb{F}_4, \mathbb{F}_9$: `4096/4096` exact character matches each; valuation bound verified & sharp. |
| `C2` | Moment curve $p \le d$ vs. $p > d$ | Collapse: $(2,2)$, $N=1,2,3$: `1.259921`, `1.587401`, `2.000000`; $(2,3)$: `1.189497 >= 1.122462`; $(2,4)$: `1.231146 >= 1.231144` ($2^{6/20}$); $(3,3)$: `1.316085 >= 1.316074` ($3^{1/4}$); cap spread $\le 2.22 \times 10^{-16}$. Positive controls: $(3,2)$ (`1.044201`, `1.048575`) and $(5,3)$ (`1.030495`). |
| `C3` | Characteristic-2 quadrics (Thm. 1.2) | Anisotropy on $\mathbb{F}_2[t]/(t^4)$ and $\mathbb{F}_4[t]/(t^2)$: `0` isotropic vectors. $L^2, L^4, L^6$ diff `0.00e+00`; canon $\ell^2 L^4$ `1.189207` ($R=4$) and `1.414214` ($R=16$) $= R^{1/8}$; $\ell^4 L^4$ and small-cap $\ell^2 L^4 = R^{1/4}$; additive $x^2+y^2$ gives `2.000000` $= R^{1/4}$; odd-char $\mathbb{F}_3((t))$ control `0.939104`. General $(n=3,k=1)$ $Q = x_1^2+x_1 x_2+x_2^2+x_3^2$ vs. $x_1 x_2$: diff `0.00e+00`, canon $\ell^2 L^4$ `1.414214` $= R^{(n-k)/8}$. Non-unimodular ($a_1=1$) $x^2+txy+y^2$ vs. $txy$: diff `0.00e+00`, canon `1.414214` $= R^{1/8}$, small-cap `2.378414` $= 32^{1/4}$. |
| `C4` | Characteristic-2 planar curves (Thm. 1.3(b)) | Universal collapse at $s_0 = 1+t$ on $(s,s^3)$, $(s,s^3+s^5)$, and $(s,s^3+ts^2+s^7)$: `1.259921` $= \delta^{-1/9}$ exact. Degenerate $D^{(1)}\gamma \equiv 0$ case $(s^2, s^4)$: `1.259921` $= \delta^{-1/6}$ exact. |
| `C5` | Characteristic-3 planar curves | $(s, s^4)$ at all $s_0 \in \{0,1,2\}$: `1.442250` $= \delta^{-1/6}$. Positive controls $(s,s^2)$ and sheared $(s, s^2+s^3)$: `1.044201`, $L^6$ diff `0.00e+00`. |
| `C6` | Characteristic-5 planar curves | $(s, s^6)$ collapse `1.709976` $= 5^{1/3}$ vs. $(s,s^2)$ control `1.029705`; active $t^5 u^5$ shear exact on `250/250` evaluations. |
| `C7` | Restricted-projection collapse | 100% collapse on $p=2$ lines (`16 -> 4`, `16/16`) and planes (`256 -> 64`, `16/16`); $p=3$ cubic (`9 -> 3`, `27/27`); $p=3$ non-additive $(1,\theta,\theta^4)$ lines (`9 -> 3`, `27/27`) and planes (`243 -> 81`, `27/27`). Positive control: $p=3$ non-degenerate $(1,\theta,\theta^2)$ achieves `22/27` (81.5%) full image. |
| `C8` | Subfield-cube $\mathcal{O}_F^3$ sharpness | $p=3, M=4$: $\lvert A\rvert = 729$, $\lvert E_{\mathrm{line}}\rvert = \lvert E_{\mathrm{plane}}\rvert = 9 = \lvert \mathcal{O}_F\rvert$; $p=5, M=2$: $\lvert A\rvert = 125$, $\lvert E_{\mathrm{line}}\rvert = \lvert E_{\mathrm{plane}}\rvert = 5 = \lvert \mathcal{O}_F\rvert$. |
| `C9` | 3D ultrametric high--low check | Finite-ring algebraic sanity check on $R_2^3$ (not continuous cone decoupling): Parseval & HL orth diff `0.00e+00`, reconstruction `5.19e-15`, ball constancy `5.94e-18`. |
| `C10` | Algebraic baseline-region audit | Dense rational-grid inequality check (not continuous cone decoupling): `14751/14751` plane points, `11076/11076` unconditional $\ell^2 L^6$ line points, and `14801/14801` conditional `(WE)` line points pass; sub-half boundary verified. |

---

## 4. Open Problems

1. **Sub-half Pramanik--Yang--Zahl bound and 3D non-Archimedean curved-cone wave envelopes:**
   - **(a)** For $p \ge 3$ and Borel $A \subset \mathbb{F}_q((t))^3$ with $\dim_{\mathrm{H}}(A) = \alpha \in (0, 1/2]$, prove $\dim_{\mathrm{H}}(E_u^{\mathrm{line}}(A)) \le u$ for all $0 < u < \alpha$ along $\rho_\theta(x) = x \cdot (1,\theta,\theta^2)$ without Euclidean Jordan-curve lens cutting.
   - **(b)** Extend the 2D non-Archimedean parabola wave-envelope estimate (Johnsrude 2024) and the 3D Euclidean cone estimate (Guth--Wang--Zhang 2020) to prove Hypothesis `(WE)` for arbitrary non-degenerate analytic cones $\mathcal{C}_\Gamma \subset \mathbb{F}_q((t))^3$ ($p \ge 3$), rendering the sharp line-projection bound $\max(0, 1 + (u-\alpha)/2)$ in Theorem 1.4(b) unconditional.
2. **Sharp $\ell^2$ decoupling threshold for the reduced moment curve ($p \le d$):** Determine the critical exponent $r_c^{\mathrm{red}}$ of $\gamma^{\mathrm{red}}(s) = (s^m)_{1 \le m \le d,\, p \nmid m}$, and decide whether $r_c^{\mathrm{red}} = 2 D_{\mathrm{red}}$ whenever $W_{\mathrm{HS}}(\gamma^{\mathrm{red}}) \neq 0$ (simplest case: $(s, s^3)$ in characteristic 2, conjecturally $r = 8$).
3. **Cartier-shear $L^r$ isometry classification of higher-degree hypersurfaces ($k \ge 3$, $p \le k$):** Classify degree $k$ hypersurfaces and varieties over $\mathbb{F}_q((t))^d$ modulo Pontryagin--Cartier shears $\psi(w f^{p^\ell}) = \psi(\mathcal{C}^\ell(w) f)$ and characterize their sharp $\ell^2$ decoupling exponents via residual Hasse--Schmidt invariants.

---

## 5. Primary References

Complete bibliographic entries (26 primary-source verified references, including Cartier 1957, Tate 1968, Kaufman 1968, Mattila 1975, Falconer 1982, Pramanik--Seeger 2007, Bostan--Dumas 2010, Liu--Wooley 2010, Fässler--Orponen 2014, Bourgain--Demeter 2015 (*Ann. of Math.*) & 2017 (*J. Anal. Math.* 133, 279-311, `arXiv:1409.1634`), Bourgain--Demeter--Guth 2016, Demeter--Guth--Wang 2020, Guth--Wang--Zhang 2020, Guo--Li--Yung--Zorin-Kranich 2021 (*Amer. J. Math.* 143, 1983-1998, `arXiv:1912.09798`), Hickman--Wright 2022, Pramanik--Yang--Zahl 2022, Gan--Guo--Guth--Harris--Maldague--Wang `arXiv:2207.13844`, Gan--Guth--Maldague `arXiv:2209.15152`, Gan--Guo--Wang `arXiv:2211.09508`, Johnsrude--Lin `arXiv:2406.19473`, Johnsrude `arXiv:2409.09163` & `arXiv:2503.20015`, Ham--Hoang--Hung--Koh--Pham `arXiv:2510.05522`, and upstream positive-characteristic local-field packages) are provided in [`paper/main.tex`](./main.tex).
