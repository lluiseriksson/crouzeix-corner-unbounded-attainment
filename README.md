# Attainment of Crouzeix's Scalar and Completely Bounded Constants on Sectors, Strips, and Classes of Cornered Convex Domains

**Author:** Lluis Eriksson

Verification, formalization, and LaTeX source repository for the paper *Attainment of Crouzeix's Scalar and Completely Bounded Constants on Sectors, Strips, and Classes of Cornered Convex Domains*, addressing Michel Crouzeix (2016), *Some constants related to numerical ranges* (SIAM J. Matrix Anal. Appl. 37(1), Section 11, Open Problem 11, p. 441, and Section 5).

## Summary of Results

1. **Theorem 1 (Unbounded Model Domains):** All-dimension ($d \ge 2$) interior-spectrum attainment of both $C(\Omega, d)$ and $C_{\mathrm{cb}}(\Omega, d)$ on every infinite sector $S_\alpha = \{|\arg z| < \alpha\}$ ($\alpha \in (0, \pi/2)$) and on the infinite strip $S_0 = \{|\operatorname{Im} z| < 1\}$.
2. **Theorem 2 (Strict Domain Monotonicity):** Strict inequalities $\psi_{\Omega_2}(A) < \psi_{\Omega_1}(A)$ and $\psi_{\mathrm{cb}, \Omega_2}(A) < \psi_{\mathrm{cb}, \Omega_1}(A)$ whenever $\Omega_1 \subsetneq \Omega_2 \subsetneq \mathbb{C}$ are convex open sets with $\Omega_1$ bounded, $\sigma(A) \subset \Omega_1$, and $\psi_{\Omega_1}(A) > 1$ (resp. $\psi_{\mathrm{cb}, \Omega_1}(A) > 1$).
3. **Theorem 3 (Sharp Local Corner-Collapse Characterization):** Exact boundary-collapse limits equal $C(S_{\alpha_\zeta}, d)$ and $C_{\mathrm{cb}}(S_{\alpha_\zeta}, d)$ at every boundary point $\zeta \in \partial\Omega$ of interior angle $2\alpha_\zeta \in (0, \pi]$, yielding a universal attainment criterion.
4. **Theorem 4 (Straight-Sided Corners, Lenses, and Circular Segments):** Complete all-dimension attainment for all bounded convex domains with locally straight-sided corners (all convex polygons and ice-cream cones), all circular convex lenses $L_\alpha$ ($\alpha \in (0, \pi/2)$), and all circular convex segments $K_\gamma$ ($\gamma \in (0, \pi)$, including half-disks).
5. **Theorem 5 (CB Sector Bound, Exact $C(S_{\pi/4}, 2) = \sqrt{2}$, and Wide-Corner Attainment):** Explicit subtracted double-layer bound $C_{\mathrm{cb}}(S_\alpha) \le K_{\mathrm{cb}}(\alpha) = \frac{1}{2}(1 + \beta + \sqrt{1 + 6\beta + \beta^2})$ ($\beta = 1 - 2\alpha/\pi$, exact $K_{\mathrm{cb}}(7\pi/20) = 3/2$), self-contained proof of $C(\Omega, 2) = C_{\mathrm{cb}}(\Omega, 2) > 3/2$ (Lemma 4.2 + Proposition 4.3), exact algebraic proof of $C(S_{\pi/4}, 2) = \sqrt{2}$, and Schwarz-Pick strict monotonicity of $\alpha \mapsto C(S_\alpha, 2)$ on $(0, \pi/2)$, yielding unconditional attainment for $2\alpha_{\min} \ge 126^\circ$ (all $d \ge 2$) and $2\alpha_{\min} \ge 90^\circ$ ($d = 2$), plus exact-Q acute lower bounds $\alpha_* \in [0.53717, \pi/4)$ (Proposition 8.1).
6. **Proposition 9.1 (Hadamard Variational Analysis):** Rigorous compactly supported $C^\infty$ Hadamard variation on $S_\alpha$, with exact power-law ratio $> \frac{\tan\alpha}{\alpha} > 1$ and universal tail factor $\ge \frac{16}{5\pi} > 1$ at $\alpha = \pi/4$.

## Verification Layers

- **Layer 1 (Zero-Float Exact-Q):** `python -W error verify/verify_zero_float.py` (AST `(0, 0, 0)` pure `fractions.Fraction`)
- **Layer 2 (60-Digit High Precision):** `python -W error verify/hp_check.py` (`HP_ALL_PASS`)
- **Layer 3 (Pytest + Negative Controls):** `pytest -W error -v` (23 tests)
- **Layer 4 (Lean 4.36.0 Init-Only Algebraic Core):** `cd lean && lake build && lake env lean AuditAxioms.lean` (`-DwarningAsError=true`, axioms subset of `{propext, Quot.sound}`; formalizes core integer-algebraic inequalities, not the analytic theorems)
- **Layer 5 (Cross-Check + LaTeX PDF):** `python -W error verify/check_paper_constants.py` and `paper/main.pdf` (0 warnings, 0 overfull/underfull boxes)

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.