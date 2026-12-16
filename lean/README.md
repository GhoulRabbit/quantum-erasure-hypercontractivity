# The secant comparison in Lean

The final result [Flag.increases](Erasure/Secant.lean) is the strict part of Lemma 5.1. For real 0 < m < 1, 0 < c ≤ 1 and q > 2 it proves strict increase on 1 < r ≤ contact m c. This interval is nonempty only for m < 1/2. In the paper c is γₚ.

- `mean m r` is t = 1 + m(r−1).
- `size m c r` is S = t² + c m(1−m)(r−1)².
- `contact m c` is R(c), and `Flag.contactFormula` evaluates it at the indicated coefficient.
- `quotient m c q r` is (1−m + m r^q − t^q)/(S^(q/2) − t^q). The implementation uses exp(log(v) x) for positive v raised to x.

The proof proceeds through real differentiability, the logarithmic comparison on both sides of the harmonic mean, a five-exponential sign lemma with repeated lower frequencies allowed, and the derivative factorization. The files are listed in build order in [verification.txt](verification.txt). The aggregate import is [Erasure.lean](Erasure.lean).

The equality for q = 2 follows in the text by expanding the variance. This development covers the scalar monotonicity lemma. The block inequality, identification of the Schatten norms, optimality on the binary space and limiting estimates are in the paper.

## Reproduction

Lean 4.19.0 with the mathlib revision pinned in [lakefile.toml](lakefile.toml) and Python 3.10 or later. From this directory with elan and Lake available run

    lake update
    lake exe cache get
    lake env python verify.py --report local-report.txt

The script compiles the sources in a fresh directory with warnings treated as errors. It checks the list of theorem names, inspects dependencies with `#print axioms`, and allows only propext, Quot.sound and Classical.choice. It also rejects placeholder proofs and native evaluation shortcuts. The recorded report includes source hashes. On a prebuilt installation the same script accepts `--lean PATH` when LEAN_PATH supplies mathlib and its dependencies.