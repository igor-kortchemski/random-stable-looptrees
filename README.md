# Random stable looptrees

[![CI](https://github.com/igor-kortchemski/random-stable-looptrees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/random-stable-looptrees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: a local run of the Comparator tools (statement comparison, axiom check,
`leanchecker` and NanoDa replay) on release `v1.0.0` passed; the official Palomar preflight has
not been run. The CI badge above shows the build of the current `main`.

Lean 4 formalization of *Random stable looptrees* by Nicolas Curien and Igor Kortchemski
([arXiv:1304.1044v2](https://arxiv.org/abs/1304.1044v2)), published in *Electron. J. Probab.*
19 (2014), no. 108, 1–35, [doi:10.1214/EJP.v19-2732](https://doi.org/10.1214/EJP.v19-2732), with
the same numbering. **All 19 numbered statements of the paper (3 theorems, 6 propositions,
6 lemmas, 4 corollaries) are proved and Definition 2.3 is formalized; Corollary 1.3 and
Proposition 3.6 are proved in corrected form, and Proposition 3.1(i) with a restricted index
set. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenge.**
Links: [statements](Looptrees/Statements.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

For $\alpha\in(1,2)$, the stable looptree $\mathcal L_\alpha$ is coded by the normalized excursion
$X^{\mathrm{exc},(\alpha)}$ of the spectrally positive $\alpha$-stable Lévy process: every jump
of the excursion becomes a loop of that length (Definition 2.3). The paper computes its Hausdorff
dimension, finds its limits as $\alpha\to1$ and $\alpha\to2$, and obtains it as the scaling limit
of discrete looptrees and of Boltzmann dissections. Convergence of random spaces is in distribution
for the Gromov–Hausdorff topology.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`hausdorffDimension`](Looptrees/Statements.lean#L37) | almost surely, $\mathcal L_\alpha$ is compact and $\dim_H\mathcal L_\alpha=\alpha$ |
| Theorem 1.2(i) | [`tendsto_looptreeLaw_one`](Looptrees/Statements.lean#L45) | $\mathcal L_\alpha\to\mathcal C_1$, the circle of length $1$, as $\alpha\downarrow1$ |
| Theorem 1.2(ii) | [`tendsto_looptreeLaw_two`](Looptrees/Statements.lean#L53) | $\mathcal L_\alpha\to\frac12\mathcal T_2$ as $\alpha\uparrow2$, where $\mathcal T_2$ is the tree coded by $X^{\mathrm{exc},(2)}$, equal in law to $\sqrt2\,\mathbf e$ |
| Corollary 1.3, corrected | [`tendsto_dissectionGHLaw`](Looptrees/StatementsAux.lean#L64) | Boltzmann dissections: $n^{-1/\alpha}\mathcal D_n^\mu\to(c\lvert\Gamma(1-\alpha)\rvert/\mu_0)^{1/\alpha}\,\mathcal L_\alpha$, along the $n$ for which $\mathcal D_n^\mu$ is defined |
| Proposition 3.1 | [`descentPointMeasure_law`](Looptrees/StatementsAux.lean#L131), [`isPoissonRandomMeasure_supremumJumpPointMeasure`](Looptrees/StatementsAux.lean#L145) | (i) the descents of $0$ with $x_s^0>0$ in the two-sided stable process have the law of the record jumps of the supremum; (ii) the record jumps, marked by $(L_s,x_s/u_s,u_s)$, form a Poisson point measure with intensity $dl\,x\Pi(dx)\,\mathbf 1_{[0,1]}(r)dr$ |
| Proposition 3.6, corrected | [`tendsto_levyExcLaw_reversedPath_at_one`](Looptrees/StatementsAux.lean#L216) | as $\alpha\downarrow1$, the time-reversed excursion converges to $t\,\mathbf 1_{t<1}$ in $D([0,2],\mathbb R)$, both paths extended by their value at time $1$ |
| Proposition 3.10 | [`integral_maxJump_levyExcLaw`](Looptrees/StatementsAux.lean#L252) | the largest jump $\Delta^*$ of $X^{\mathrm{exc},(\alpha)}$ is integrable and $E[\Delta^*]=\Gamma(1-1/\alpha)\,\beta$, with $\beta>0$ the unique root of $\sum_{n\ge0}(-1)^n\beta^n/((n-\alpha)\,n!)=0$ |
| Theorem 4.1 | [`invariancePrinciple`](Looptrees/Statements.lean#L64) | if the rescaled Łukasiewicz paths of $\tau_n$ converge to $X^{\mathrm{exc},(\alpha)}$ and $H(\tau_n)/B_n\to0$ in probability, then $B_n^{-1}\,\mathrm{Loop}(\tau_n)\to\mathcal L_\alpha$ |
| Corollary 4.4 | [`ae_exists_segment_codedLooptree`](Looptrees/StatementsAux.lean#L289) | almost surely, any two points of $\mathcal L_\alpha$ are joined by a geodesic segment; hence $\mathcal L_\alpha$ is a length space (stronger than the printed length-space statement) |
| Proposition 4.5 | [`dualTree_dissectionPMF_eq_cond`](Looptrees/StatementsAux.lean#L308) | for $\mu$ on $\{0,2,3,\dots\}$ and $n\ge2$ with $\mathrm{GW}_\mu(\lambda=n)>0$, the dual tree of $\mathcal D_n^\mu$ is a Galton–Watson tree conditioned to have $n$ leaves |

Two statements are false as printed and are proved in corrected form: in Corollary 1.3 the paper
prints the constant $(c\mu_0\lvert\Gamma(1-\alpha)\rvert)^{-1/\alpha}$, and for periodic $\mu$
the dissection $\mathcal D_n^\mu$ is undefined for infinitely many $n$; in Proposition 3.6 no
excursion is J1-close on $[0,1]$ to a path that jumps at the endpoint $1$. Proposition 3.1(i) is
proved with the descent times restricted to those with $x_s^0>0$. Theorems 1.1, 1.2 and 4.1 hold
as printed; the paper's proofs of Theorem 1.2(i) and Corollary 4.4 need repairs, and both are
proved here by other routes. See the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). The remarks are
not formalized. The [correspondence record](FORMALIZATION_REPORT.md) maps all 19 statements to
Lean and lists the encodings, proof-route differences and steps of the paper not checked in Lean.

## Where to start

- [Challenge.lean](Challenge.lean): Theorems 1.1, 1.2(i), 1.2(ii) and 4.1 with every definition
  they reach (Skorokhod space, stable excursion law, coded looptree, plane trees and
  $\mathrm{Loop}(\tau)$), importing only Mathlib. Its `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean): the four statements, construction facts used inside
  definitions, and the J1 metric instance, which a compared theorem fixes by its distance.
- [Statements.lean](Looptrees/Statements.lean) and [StatementsAux.lean](Looptrees/StatementsAux.lean):
  the main results and the other numbered results, with the library's definitions.
- [Defs.lean](Looptrees/Defs.lean): the definitions added here (two-sided stable process and its
  descents, reversed excursion, law of Boltzmann dissections).
- [Proofs/](Looptrees/Proofs): one module per result (`Theorem1_1.lean`, `Proposition3_10.lean`, …).
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): looptrees, stable processes and excursions, Skorokhod space, plane trees.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/random-stable-looptrees.git
cd random-stable-looptrees
lake exe cache get
lake build --wfail Looptrees Solution
```

Do not run `lake update`. To print the axioms of the main results (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import Looptrees'
  printf '#print axioms Looptrees.%s\n' hausdorffDimension tendsto_looptreeLaw_one \
    tendsto_looptreeLaw_two invariancePrinciple; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds `Challenge` and `Solution`, exports
both with the toolchain's `leanexport`, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, replays the Solution
in `leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the 23 declarations that state the 19 numbered results; it
does not run Comparator.
To browse the code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code with Claude Opus 5.5 as coordinator, and workers that wrote
and audited proofs from several model families: Claude (Opus 5.5, Sonnet 5.5), Kimi K3.1 Pro
through Open Math OS, and Gemini 4 Carbon; GPT-6.2 Astra reviewed statements. The author
reviewed and approved the statements before proof work; they were then fixed, and every proof
was checked against them. Every proof, including the direct applications of library theorems,
was re-audited by a reviewer from a different model family than its author. The Lean kernel
checks the proofs;
no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/random-stable-looptrees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
