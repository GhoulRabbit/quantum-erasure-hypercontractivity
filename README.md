# Sharp asymptotics for quantum erasure hypercontractivity

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Preprint](paper.pdf) · [TeX source](paper.tex) · [Finite tests](verify.py) · [Recorded run](verification.txt)

## How often may a quantum system be retained under erasure?

Bao, Dong, Ou and Yao ask about hypercontractivity above exponent two, sharp thresholds and tensorization for qudits in [Section 1.3, Questions 1–4](https://arxiv.org/pdf/2311.14321v2#page=11). We use distinct weights at input and output. A site is retained with probability η and replaced by its mean with the remaining probability.

Let σ be a faithful density matrix with least eigenvalue m. Write a(p,q;σ) for the largest η such that every tensor power contracts the sandwiched Schatten p-norm into the corresponding q-norm.

* **Uniform asymptotics.** For 1 < p ≤ q < ∞ and q ≥ 2, the ratio a(p,q;σ) / m^(q/p−1) tends to one when m tends to zero, q/p tends to infinity or q/p tends to one, uniformly over p bounded away from one. For p ≤ 2 ≤ q the asymptotic is unchanged in the presence of any completely positive auxiliary map normalized in the same induced norm.
* **Exact regimes.** The one-site norm, even with an identity factor, is the scalar erasure norm on masses m and 1−m. It multiplies with the norm of every completely positive auxiliary map when p ≤ 2 ≤ q and σ is tracial. This case follows from [Fang’s block comparison](https://arxiv.org/abs/2610.00187v2). Theorem 1.2 extends it to separated spectra.
* **Entrywise positive maps.** If p′ = p/(p−1) and q are integers at least two with at least one even, exact multiplicativity holds for all σ. Theorem 6.2 proves a general statement for completely positive maps with one factor entrywise positive. If both integers are even no complete positivity assumption is needed. The proof allows a scalar majorant to exceed individual block norms. Proposition 6.3 shows where this step fails for other dual exponents.

[Yu’s November 2026 note](https://doi.org/10.5281/zenodo.24571399) identifies the obstruction to the unrestricted correlation boundary and gives the corrected qubit result across two. The three-qubit boundary test (p,q,η) = (3,6,2/5) and exact tensorization at arbitrary real exponents for general nontracial states remain open here.

## 量子擦除通道在多大保留概率下仍具有超收缩性？

设参考态的最小特征值为 m。每个量子系统以概率 η 保留，否则输出擦除标记。对 q ≥ 2、1 < p ≤ q，在 p 与 1 保持正距离时，若 m 趋于零、q/p 趋于无穷或趋于一，任意张量幂的最优保留概率都渐近等于 m^(q/p−1)。实数指数跨过 2 时，论文给出均匀态及一类非均匀态的精确阈值。另一条一般乘法定理覆盖任意参考态上的一族离散指数，包括 4/3→3 和 3/2→4。

## Verification

Run `python verify.py` with NumPy. The recorded run covers 6,318 finite tests of identities, inequalities, sampled products and counterexamples to the scalar majorant step. The two-point grid search gives sampled lower bounds. The proofs and limiting arguments are analytic. No Lean verification is claimed. The acknowledgment states the contributions of Astra, an OpenAI Codex assistant.

## Citation

Zirun Nie. *Sharp asymptotics for quantum erasure hypercontractivity*. Version 1.0, 15 December 2026. [Preprint page](https://ghoulrabbit.github.io/quantum-erasure-hypercontractivity/).
