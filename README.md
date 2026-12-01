# Symbolic Rigidity, Edit-Distance Lower Bounds, and String-Attractor Uncertainty for Piecewise-Affine Integer Maps

Paper and dual-engine exact rational verification suite for **Symbolic Rigidity, Edit-Distance Lower Bounds, and String-Attractor Uncertainty for Piecewise-Affine Integer Maps**.

- **Manuscript (PDF, 23 pages):** [`Symbolic_Rigidity_Piecewise_Affine_Maps.pdf`](./Symbolic_Rigidity_Piecewise_Affine_Maps.pdf)
- **LaTeX Source:** [`Symbolic_Rigidity_Piecewise_Affine_Maps.tex`](./Symbolic_Rigidity_Piecewise_Affine_Maps.tex)
- **Verification Script:** [`Symbolic_Rigidity_Verifier.py`](./Symbolic_Rigidity_Verifier.py)

## Overview

We establish a combinatorial-arithmetic rigidity framework connecting periodic and bounded-drawdown orbits of two-branch $q$-adic piecewise-affine integer maps $T: D \to \mathbb{Z}_{\ge 1}$ (total for $q=2$, partial for $q \ge 3$) to dictionary compression, Levenshtein edit distance, and linear forms in logarithms:

1. **String-Attractor, LZ77, and Local-Minima Uncertainty (`Theorem 1.3`, `Proposition 3.4`):** Via a seam-pinning lemma for Kempa–Prezza string attractors $\gamma(w)$ and a cyclic run-transition bound for the ascending-run (local-minima) count $K_{01}(w)$, we prove the range–complexity uncertainty relations $(\gamma(w)+1)(1+\lfloor\log_q(M-m)\rfloor) \ge t$ and $2K_{01}(w)\lfloor\log_q(M-m)\rfloor \ge t-2$, yielding $\gamma(w), z(w), g(w), K_{01}(w) = \Omega(t/\log t)$ whenever $M/m$ is polynomially bounded in $t$.
2. **Levenshtein Edit-Distance Rigidity (`Theorem 1.4`):** Using monotone Wagner–Fischer traces, we lift Hamming bounds to full Levenshtein edit distance (allowing unequal word lengths) and prove $d_{\mathrm{edit}}(w,v) \ge \sqrt{2t/\kappa} - O(1+\log t)$ against every mechanical word $v$ of slope $s/t$, together with $\Omega(\sqrt{t/\kappa})$ bounds against linear-complexity two-sided balanced tame words and block cut-and-paste edits.
3. **Narrow-Band Dimer Bijection & Bounded-Drawdown Trichotomy (`Theorem 1.5`):** We determine the exact dimer bijection horizon $H_{\mathrm{bij}} = (p_1/p_0)\min(q/p_0, p_1/q)$, derive explicit topological entropy $b$, and establish a growth trichotomy for divergent orbits with bounded drawdown $\max_{i\le j} x_i \le H x_j$, testing the cycle framework on genuine nontrivial cycles of $5x+1$ ($M/m=16$ and $108/17$).
4. **Effective Salikhov Bound & Collatz Certificate (`Theorem 1.6`, `Corollary 6.2`):** Specializing to the shortcut Collatz map $(p_0,q,p_1)=(1,2,3)$, we give a computer-free effective Salikhov homogeneous lower bound $t\ln 2 - s\ln 3 > t^{-4.1624}$ for $t \ge 2^{70000}$ via Schoenfeld's Chebyshev estimate, deduce constant-free complexity and local-minima bounds, and certify via dual-engine cross-audited rational continued fractions ($20{,}522$ upper convergents) that every nontrivial positive integer Collatz cycle satisfies $M/m > 3711/1000 = 3.711$.

- **2020 Mathematics Subject Classification:** `11B83`, `11J86`, `68R15`, `37B10`, `11Y16`

## Reproducing the Finite Checks

`Symbolic_Rigidity_Verifier.py` uses only the Python 3 standard library. Run it from the repository root **with assertions enabled** (i.e., without `-O`):

```bash
python Symbolic_Rigidity_Verifier.py
```

Expected output (6 verification modules including independent Machin-basis dual-engine audit):

```text
[1/6] Verifying Wagner-Fischer trace discrepancy & cut-and-paste lemmas...
      PASSED 54654 exhaustive (2<=t<=8, all phases) + 3000 random pairs + 400 cut-and-paste trials (max excess eq=1.0000 < 1.5, arb=1.3333 < 2.0).
[2/6] Verifying string-attractor seam-pinning, LZ77, and local-minima bounds...
      PASSED 2040 exhaustive binary words (t<=10 exact gamma & Prop 3.4) + 1000 random words (t<=45 LZ77 & run-transition bounds).
[3/6] Verifying general narrow-band dimer counts and 5x+1 real cycles...
      PASSED 3x+1 counts (13,20,136,192), 5x+1 counts (11,46,124), Ostrowski bounds, and 5x+1 cycles.
[4/6] Verifying Salikhov p-adic valuations, integrality, and residue formula...
      PASSED exact Salikhov valuations, Q_n/p_{i,n} integrality, and residue formula (n=1..4).
[5/6] Verifying effective Salikhov constants and full-length M/m > 3.711...
      PASSED rational Salikhov & full-length Collatz certificate M/m > 3711/1000 (precision=140096 bits, upper convergents=20522, max partial quotient=59599).
[6/6] Running independent Machin-basis cross-audit & SHA-256 transcript check...
      PASSED independent Machin audit (140256 bits, 41045 quotients match, SHA-256=82f061a92f5c10db...).
ALL 6 VERIFICATION MODULES (INCLUDING INDEPENDENT DUAL-ENGINE AUDIT) PASSED WITH EXIT CODE 0.
```

Deterministic continued-fraction transcript checkpoint for $\log_2 3 = [a_0; a_1, \dots, a_{41044}]$ (comma-separated ASCII integers):

```text
SHA-256: 82f061a92f5c10dbdf5bfed32a61cb1946a6b0cba9ecde987c588e39b5b940d0
```

## Building the Paper

To compile the PDF from the LaTeX source:

```bash
pdflatex Symbolic_Rigidity_Piecewise_Affine_Maps.tex
pdflatex Symbolic_Rigidity_Piecewise_Affine_Maps.tex
```

Or using Tectonic:

```bash
tectonic Symbolic_Rigidity_Piecewise_Affine_Maps.tex
```

## License

- **Code & Workflows** ([`Symbolic_Rigidity_Verifier.py`](./Symbolic_Rigidity_Verifier.py), [`.github/workflows/verify.yml`](./.github/workflows/verify.yml)): [MIT License](./LICENSE).
- **Manuscript** ([`Symbolic_Rigidity_Piecewise_Affine_Maps.tex`](./Symbolic_Rigidity_Piecewise_Affine_Maps.tex), [`Symbolic_Rigidity_Piecewise_Affine_Maps.pdf`](./Symbolic_Rigidity_Piecewise_Affine_Maps.pdf)): [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
