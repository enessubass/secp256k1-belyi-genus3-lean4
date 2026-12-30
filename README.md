# Belyi–Lattès Dynamics, Smooth Genus-3 Covers, 18-Term $j=0$ Semaev $f_4$, and Machine-Verified Barriers on `secp256k1` / `secq256k1`

[![CI](https://github.com/enessubass/secp256k1-belyi-genus3-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/enessubass/secp256k1-belyi-genus3-lean4/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(44%20theorems%2C%200%20sorry)-brightgreen.svg)](lean4/AuditAxioms.lean)
[![Python](https://img.shields.io/badge/Python-3.12%20Zero--Dep%2010%2F10-orange.svg)](src/verify_core_theorems.py)
[![Paper](https://img.shields.io/badge/Paper-PDF%20(AMS%20LaTeX)-informational.svg)](paper/paper.pdf)

This repository accompanies the paper:

> **Belyi–Lattès Arithmetic Dynamics, Smooth Genus-3 Covers, 18-Term $j=0$ Semaev $f_4$, and Machine-Verified Barrier Theorems on the Self-Amicable `secp256k1` / `secq256k1` Cycle**  
> Enes Subas (2026) — [PDF](paper/paper.pdf) | [LaTeX Source](paper/paper.tex)

---

## Overview & Key Contributions

On the $j$-invariant $0$ Mordell curve `secp256k1` ($E_7(\mathbb{F}_p): y^2 = x^3 + 7$, $p \equiv 7 \pmod{12}$) and its self-amicable mirror curve `secq256k1` ($E_7(\mathbb{F}_n)$, $n = |E_7(\mathbb{F}_p)| \equiv 1 \pmod{12}$), we establish and machine-verify four interconnected pillars in pure **Lean 4.36.0** (**44 theorems**, zero Mathlib, `0 sorry`, `0 native_decide`, `0` custom axioms) together with a zero-dependency **256–2,048-bit Python verifier** (`10/10` exact checks in `< 1.1s`):

1. **5-Generator Commutative Belyi–Lattès Semigroup & 6-Twist Bijectivity Dichotomy:**
   Under $\beta(P) = -x(P)^3/7$, the five prime-norm Eisenstein operators $\{L_2, L_{\sqrt{-3}}, L_{\alpha_7}, L_{\alpha_{13}}, L_{\alpha_{19}}\}$ satisfy exact semigroup closure, pairwise commutation, and a sharp 6-twist dichotomy on both $\mathbb{F}_p$ and $\mathbb{F}_n$ (`60/60` cells verified):
   - $\ker(\alpha) \cap E_B(\mathbb{F}_q) = \{\mathcal{O}\} \iff L_\alpha^{-1}(v)$ has **exactly 1 $\mathbb{F}_q$-root** for every $v \in \beta_B(E_B(\mathbb{F}_q))$ (group-order-free, branch-free rational inversion; Hensel-liftable to **1,024-bit $\bmod\, p^4$**).
   - $\ker(\alpha) \subset E_B(\mathbb{F}_q) \iff L_\alpha^{-1}(v)$ splits into $\{0, N(\alpha)\}$ roots.
   - **Pole–Period-2 Identity (Lean 4 verified):** On `secp256k1`, the unique common 2-period pair $(u_a, u_b)$ of $L_2$ and $L_{\sqrt{-3}}$ is the `E_twist` 13-torsion orbit and coincides identically with the pole roots $D_2(u) = 0$ of $L_{3-\phi_2}$. Moreover $L_{2-\phi_2}(u) = u$ (deg. 7) splits `7/7` completely over $\mathbb{F}_p$. On the mirror curve `secq256k1`, the 2-periods separate completely (4-torsion vs. 21-torsion) and both $L_{\sqrt{-3}}^3$ and $L_2^3$ have `0` pure 3-cycles.

2. **Smooth Genus-3 Plane Quartic $C_3: Y^4 = X^3 + B \to E_B$ & Exact 768-Bit Jacobian Order:**
   - For the superelliptic cover family $C_{2k}: Y^{2k} = X^3 + B \to E_B$, the exact Riemann–Hurwitz genus formula $g(C_{2k}) = \frac{4k - 1 - \gcd(k, 3)}{2}$ is formally proved for **all $k \ge 1$** in Lean 4.
   - For every prime $p \equiv 7 \pmod{12}$ and $B \in \mathbb{F}_p^\times$ (`60/60` exact across 10 primes $\times$ 6 values of $B$), $\mathrm{Jac}(C_3) \sim E_B^{\text{ord}} \times A_2^{\text{ss}}$ has mixed $p$-rank $1$ with supersingular complementary factor:

     ```math
     L_{A_2}(T) = \begin{cases}
       (1 - p T^2)^2, & B^{(p-1)/3} \equiv 1 \pmod p, \\
       1 + p T^2 + p^2 T^4, & B^{(p-1)/3} \not\equiv 1 \pmod p.
     \end{cases}
     ```

   - For real 256-bit `secp256k1` ($7^{(p-1)/3} \not\equiv 1$), $|C_3(\mathbb{F}_p)| = n$, $G$ lifts directly via $+y_G$ (`genus3_G_lift_exact` in Lean 4), and the exact 768-bit Jacobian order is $|\mathrm{Jac}(C_3)(\mathbb{F}_p)| = n \cdot (p^2 + p + 1)$.

3. **Symbolic 18-Term $j=0$ Semaev $f_4$, Universal Elliptic ODE, & $p$-Adic Tower (512–2,048-bit):**
   - **Full Symbolic Lean 4 Proof (`semaev_f4_exact_18terms`):** For **all** $x_1, x_2, x_3, x_4, B \in \mathbb{Z}$, the degree-12 Sylvester resultant $\operatorname{Res}_x(f_3(x_1,x_2,x), f_3(x_3,x_4,x))$ equals an exact 18-term weight-12 symmetric polynomial whose $B^0$ block collapses to $(e_3^2 - 4 e_2 e_4)^2 - 64 e_4^3$.
   - Universal short-Weierstrass ODE $y'y'' + \frac{1}{3}y y''' = 1$, $x(2P) = x - y y''$, $y(2P) = -\frac{1}{3}y^2 y'''$, radical-free $(y', y'') \leftrightarrow (x, y)$ recovery, 512-bit Belyi–Buium chain rule $\delta_p(L(\hat{u})) \equiv L'(u)\delta_p(\hat{u}) + \Delta_p(L)(u)$, 2× height reduction via $\mathbb{Z}[\omega]$ Voronoi lifting (`760 -> 379` bit, GLV-6 single-curve collapse), and 2,048-bit formal group logarithm $\log_{\hat{E}}(t) \equiv t + 3t^7 \pmod{p^8}$.

4. **7 Machine-Verified Impossibility (No-Go) Barriers (`lean4/FermatImpossibility.lean`):**
   - Strict Fermat descent impossibility on any finite cycle (`no_strict_descent_on_cycle`),
   - Telescopic zero-drift / stochastic descent impossibility (`cycle_zero_average_drift`), paired with exact 256-bit cycle lengths ($\sqrt{-3}, \alpha_7, \alpha_{13}$ are full primitive roots mod $n_{\text{secp}}$, forming single 256-bit closed cycles),
   - Symmetric $x$-coordinate parity blindness (`secp256k1_no_x_parity`),
   - All-precision ($\forall m \ge 1$) non-anomalous $p$-adic formal-group blindness (`secp256k1_padic_blindness_all_precisions`, `padic_arbitrary_lift_depends_only_on_error`),
   - Supersingular $A_2$ isolation inside $\mathrm{Jac}(C_3)$: $\gcd(n, p^2 + p + 1) = 1$ (`secp256k1_coprime_N_A2`, `secp256k1_A2_kills_N_torsion`),
   - Exponential Semaev–Coppersmith gap $\forall m \ge 2,\; m\cdot 2^{m-1} \ge 2m$ (`semaev_coppersmith_gap`).

---

## Verified Summary (`data/metrics.json` & Lean 4.36.0)

| Verification Layer | Scope | Result | Command |
| :--- | :--- | :--- | :--- |
| `src/verify_core_theorems.py` | 10 flagship theorems (256–2,048-bit `secp256k1` & `secq256k1`) | **`10/10 PASS` (`~1.0s`)** | `make verify` |
| `lean4/BelyiAmicableCore.lean` | 27 structural & symbolic theorems (incl. Riemann–Hurwitz & 18-term $f_4$) | **`27/27 PASS` (`0 sorry`)** | `make lean` |
| `lean4/FermatImpossibility.lean` | 17 theorems / 7 core impossibility barriers | **`17/17 PASS` (`0 sorry`)** | `make audit-lean` |
| `paper/paper.tex` | AMS LaTeX manuscript (Unicode XeTeX / Tectonic) | **Clean PDF (`0` overfull)** | `make paper` |

---

## Honest Scope & Security Boundaries

- **No sub-generic classical ECDLP breakthrough:** All empirical and formal results confirm that `secp256k1` retains its generic $O(\sqrt{n/6}) \approx 2^{126.7}$ classical complexity barrier.
- **Exact obstructions quantified:**
  - Plane-quartic line intersections on $C_3: Y^4 = X^3 + 7$ generate exact 4-point Semaev $f_4$ relations (`20/20` live on 256-bit `secp256k1`) and solve toy curves end-to-end (`4/4` exact), but require factor base $M \sim p^{2/3}$ ($\tilde{O}(p)$ / $O(p^{4/3})$ vs. $O(p^{1/2})$ Pollard rho), while $A_2^{\text{ss}}$ is completely decoupled by $\gcd(n, p^2 + p + 1) = 1$.
  - $\mathbb{Z}[\omega]$ Voronoi lifting halves Mordell lift height (`2.01×`), yet $\frac{\log |x_i|}{\log |\pi|} = \frac{\log M}{\log p}$ leaves the Coppersmith small-root ratio invariant and keeps global lift height above $\log p$.
- **Lean 4 scope honesty:** `AuditAxioms.lean` verifies `0 sorryAx`, `0 ofReduceBool`, and `0` custom axioms on all 44 formalized statements. Classical arithmetic-geometry background theorems (e.g., Hasse–Weil / Tate isogeny / Jacobian scheme construction) remain standard literature citations rather than formalized Mathlib imports.

---

## Quickstart

```bash
# Run everything: 10/10 Python verifier + 44/44 Lean 4.36.0 axiom audit + PDF build
make all

# Or individually:
make verify
make audit-lean
make paper
```

---

## Repository Layout

```text
.
├── .github/workflows/ci.yml   # 3-job CI: Python 10/10 + Lean 4.36.0 Axiom Audit + Tectonic PDF
├── CITATION.cff               # Citation metadata
├── LICENSE                    # MIT License (Copyright 2026 Enes Subas)
├── Makefile                   # Reproducible build & audit targets
├── README.md
├── data/
│   └── metrics.json           # Generated verification snapshot
├── lean4/
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── BelyiAmicableCore.lean # 27 formal theorems (0 sorry)
│   ├── FermatImpossibility.lean # 17 formal theorems / 7 no-go barriers (0 sorry)
│   └── AuditAxioms.lean       # Complete #print axioms audit across all 44 theorems
├── paper/
│   ├── paper.tex              # AMS LaTeX source
│   └── paper.pdf              # Compiled PDF
└── src/
    └── verify_core_theorems.py # Zero-dependency 256–2,048-bit verification engine
```
