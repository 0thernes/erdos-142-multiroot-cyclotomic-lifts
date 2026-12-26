# Explicit Limitations & Non-Claims

1. **Erdős Problem #142 remains open.** The power $1/n$ ($n = \lceil \log_2 k \rceil$) of $\log_2 N$ in Rankin's lower bound $r_k(N) \ge N \cdot 2^{-(C_k + o(1))(\log_2 N)^{1/n}}$ is unchanged.
2. **Analytic bridge lives in the paper, not Lean.** The real/complex confluent-Vandermonde inversion, Lagrange no-wrap lift, classical determinant factorization $\prod_{a<b}(z^b - z^a) = \det(z^{ab})$ for arbitrary $N$, and Rankin–Lewis composition formula (Eq. 1) are proved mathematically in `paper/main.tex`, while all discrete algebraic, SOS, polynomial-norm, tree-soundness, and rational-interval steps are machine-checked in Lean 4.36.0.
3. **Stage-2 exhaustive trees (`19/30` through `3/4`)** are verified by the exact zero-float Python 3 oracle (`scripts/verify_multiroot_lifts.py`) whose pruning rules (`checkPrune4`, `checkPrune8`) and ternary/binary alphabet bounds are proved sound in `MultiRootLifts/Stage2Core.lean`.
4. **No external peer review.** This repository and preprint have not been peer reviewed.
5. **AI-assistance disclosure.** AI assistants were used during exploration, Lean 4 authoring, Python oracle implementation, and LaTeX drafting; all mathematical results and verification runs are the sole responsibility of Alexander Stephen Donahue.
