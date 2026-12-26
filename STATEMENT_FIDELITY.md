# Statement Fidelity Audit

Every crown target in `Challenge.lean` matches the mathematical statements in `paper/main.tex` verbatim:

1. `Target_AllM_Phi2_27` & `Target_AllM_Phi2_Phi3_97` — exact all-$m$ `ℓ¹`-squared upper bounds from Theorem 1.2 (`AsymptoticOBryantBreakthrough.lean`).
2. `Target_Adaptive_Vandermonde_5_12` & `Target_Leibniz_L1_Bound` — exact universal all-$n$ triangular saving `n^2 <= 12 * sumAdaptiveExp n + 36 * n` and combinatorial Leibniz monomial-sum bound from Theorem 1.1 (`AsymptoticOBryantBreakthrough.lean`).
3. `Target_Open_Interval_Annihilation` & `Target_Universal_Bezout_Quasipoly` — exact cleared-denominator versions of Steps 1–2 of Theorem 1.3 (`QuasipolynomialLifting.lean`).
4. `Target_Stage2_Ternary_ThreeQuarters` — exact cleared-denominator version of the carry-alphabet theorem up to $U = 3/4$ in Theorem 1.4 (`Stage2Core.lean`).
5. `Target_Uniform_AllK_And_963_Sweep` — exact all-$k \ge 62$ dominance, all-$963$ strict sweep (`62..1024`), and all-$24$ flagship rational interval ceilings matching Table 2 of `paper/main.tex` (`RankinSweep963.lean`).
