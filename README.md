# Exact tensorization for weighted quantum erasure

Zirun Nie · Qiuzhen College, Tsinghua University · 17 December 2026 · Version 2.0

[Paper](paper.pdf) · [Web page](https://ghoulrabbit.github.io/quantum-erasure-hypercontractivity/) · [TeX](paper.tex) · [Formal verification](lean/README.md) · [Citation](CITATION.cff)

## What is the sharp hypercontractivity threshold of a biased quantum erasure channel?

Retain each site independently with probability η and reveal the erasure flags. The erased output is evaluated in the input state σ. For finite 1 < p ≤ 2 ≤ q and any full-rank state, the weighted Schatten p-to-q norm multiplies with the norm of every complex linear partner. Only the smallest eigenvalue m matters in the erasure factor.

Let M(u) = 1−m + m r^u. The qth power of the norm is the maximum of

    [η M(q) + (1−η) M(1)^q] / M(p)^(q/p)

over r ≥ 1 including the limit at infinity. It suffices to take r = 1 and r ≥ ((1−m)/m)^(2/p). For m < 1/2 and p < q, the minimizing ratio in the threshold formula is characterized by the unique root of equation (10) above one. Theorem 1.3 gives uniform asymptotics also for 2 < p ≤ q. The all-power 3-to-6 threshold on uniform qubits remains open.

## 量子擦除的保留概率最高可以是多少？

对于任意有限维满秩输入态，1 < p ≤ 2 ≤ q < ∞ 时，带标记的擦除通道的超压缩阈值只依赖最小特征值。第 3 节给出精确求根方法，第 5 节处理两个接触点之间的区间，第 6 节处理输入指数趋近 1 等联合极限。采用输入态与擦除后的对应权重。

## Questions and scope

- [Bao, Dong, Ou and Yao, Section 1.3](https://arxiv.org/abs/2311.14321v2), Questions 1, 3 and 4. The reference measures here are the pair in equation (1).
- [Dong et al., Section 1.4](https://arxiv.org/abs/2606.17729v3) and [Yi Yu on qubit erasure](https://doi.org/10.5281/zenodo.24658452).
- The proof uses the [weighted block comparison, Theorem 3.1](https://github.com/GhoulRabbit/separated-quantum-depolarization/tree/v3.0).
- [Version 1.0](https://github.com/GhoulRabbit/quantum-erasure-hypercontractivity/tree/v1.0), released 16 December 2026 in Beijing, contains the earlier gap condition and a separate asymptotic proof. [Version 2.0](https://github.com/GhoulRabbit/quantum-erasure-hypercontractivity/tree/v2.0) removes the gap condition, treats arbitrary linear partners, and locates the nonconstant extremizer. The integer moment comparison remains in the appendix.

## Checking the results

- With Python 3.10 or later run `python checks/contact.py` for the [rational bracket](checks/contact-results.txt) in Section 3.3. No dependencies.
- With NumPy run `python checks/erasure.py` for independent scans of the scalar optimum and tests of the two comparisons, including rectangular transposition. See [results](checks/erasure-results.txt).
- The first version's independent checks are retained. Run `python verify.py` and compare [verification.txt](verification.txt). The logged environment for both numerical scripts was Python 3.12.14 and NumPy 2.3.5.
- [Lean 4](lean/README.md) verifies the secant comparison for q > 2. Matrix estimates, the binary maximizer classification and asymptotics have analytic proofs in the paper. Numerical checks are diagnostics.
- For the PDF use XeLaTeX with Times New Roman and TeX Gyre Termes Math installed. Run `xelatex paper.tex` three times.

Zirun Nie. “Exact tensorization for weighted quantum erasure.” Version 2.0, 17 December 2026. https://github.com/GhoulRabbit/quantum-erasure-hypercontractivity/tree/v2.0