# Formalization report

Lean 4 formalization of *Random stable looptrees* by Nicolas Curien and Igor Kortchemski.

## Purpose and scope

This report records the coverage of the numbered results of the paper and the substantive
differences between the written and the formal arguments. It is the coverage and
correspondence record of the formalization, not a log of Lean edits.

- **Paper and version:** N. Curien and I. Kortchemski, *Random stable looptrees*,
  arXiv:1304.1044v2 (the reference version). The statements were written from the arXiv
  e-print (main file `108.tex`; e-print archive SHA-256
  `de4a8012c86780c266d12a5ed18882a0340ce63075f2cf34c70094a308674468`) and checked against
  arXiv's PDF (SHA-256 `5778af4d213310148310ebb909490d2736f4d9d898918bcbcfffde0547c13f37`),
  which is the journal's typeset version. Results are cited by their printed numbers in that
  version.
- **Publication status:** published, Electron. J. Probab. 19 (2014), no. 108,
  DOI 10.1214/EJP.v19-2732. A corrigendum keyed to arXiv v2 is in preparation (see
  "Corrections to the paper").
- **Declared formalization scope:** every numbered statement of the paper: Theorems 1.1, 1.2,
  4.1; Propositions 2.2, 3.1, 3.5, 3.6, 3.10, 4.5; Lemmas 2.1, 3.3, 3.8, 3.9, 3.12, 3.13;
  Corollaries 1.3, 3.2, 3.4, 4.4; and Definition 2.3 (19 statements and one definition).
  The numbered remarks (3.7, 3.11, 4.2, 4.3, 4.6) are expository and outside the scope.
- **Lean repository and revision:** `igor-kortchemski/random-stable-looptrees`, library and
  namespace `Looptrees`; revision: [revision] (set at publication).
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib tag `v4.35.0`; random-trees library
  `igor-kortchemski/random-trees-lean` (Lake package `bgw`, namespace `BGW`) pinned at tag
  `v1.0.1`; all dependencies locked in `lake-manifest.json`.

Every in-scope result is covered by a proved Lean declaration (table below): all 23 frozen
Lean statements (the four main declarations and 19 others) are proved. No main result is
unproved. Three statements are proved in a corrected form: Corollary 1.3 and Proposition 3.6,
which are false as printed (D1, D2, D5), and Proposition 3.1 (i), whose printed index set must
be restricted (D11).

### Layout

- `Looptrees/Statements.lean`: the main results (Theorems 1.1, 1.2 (i), 1.2 (ii), 4.1), the
  Comparator targets.
- `Looptrees/StatementsAux.lean`: the other numbered results.
- `Looptrees/Defs.lean`: definitions introduced here beyond those of the random-trees library
  (two-sided stable process and its descents, reversed excursion, Gromov–Hausdorff law of
  Boltzmann dissections, continuous version of a path).
- `Looptrees/Proofs/<Result>.lean` (and `<Result>Aux*.lean`): the proof of each result. The
  statement in `Statements.lean` or `StatementsAux.lean` is proved by the declaration
  `Looptrees.Proofs.<Result>.main` of its module, or directly from the library when the proof is
  a short wrapper (the module is then empty).
- `Challenge.lean` (Mathlib only) and `Solution.lean`: the Comparator pair (see "Comparator
  targets and Challenge").

## Result correspondence

"Library" means the random-trees library at `v1.0.1`; library names are given without their
namespace (mostly `BGW.Looptrees`, `BGW.StableTrees`, `BGW.Skorokhod`). "New here" means
the proof was written for this formalization (possibly calling library results, which are
named). Lean declarations are in the namespace `Looptrees`.

| ID | Paper result | Source location | Lean declaration | Coverage | Proof correspondence | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Th 1.1 | a.s. `𝓛_α` compact, `dim_H 𝓛_α = α` | §1; proof §3.3 | `hausdorffDimension`; modules `Theorem1_1`, `Theorem1_1AuxPath`, `Theorem1_1AuxGeom` | Complete | Compactness and lower bound: library (`CodedLooptree.instCompactSpace`, `ae_stableLooptree_dimH_ge`). Upper bound: new here, the paper's covering argument with another transfer step (D8) | Comparator target |
| Th 1.2 (i) | `𝓛_α → 𝒞₁` as `α ↓ 1` | §1; proof §3.2 | `tendsto_looptreeLaw_one`; proof is the library theorem (module `Theorem1_2` holds part (ii) only) | Complete | Alternative proof (library `tendsto_looptreeLaw_at_one`), not through Proposition 3.6 (D6) | Comparator target; the paper's proof needs a repair (D7) |
| Th 1.2 (ii) | `𝓛_α → ½·𝒯₂` as `α ↑ 2` | §1; proof §3.2 | `tendsto_looptreeLaw_two`; module `Theorem1_2` | Complete | Library `tendsto_looptreeLaw_at_two`; its limit rewritten with `BrownianIdentification.excLaw_two_map_snd` and `BrownianIdentification.levyExcLaw_two` | `½·𝒯₂` coded by `½·X^{exc,(2)}` (encoding E5); Comparator target |
| Cor 1.3 | `n^{-1/α}·𝒟ₙ^μ → C·𝓛_α` | §1; proof §4.3 | `tendsto_dissectionGHLaw`; modules `Corollary1_3`, `Corollary1_3AuxTail`, `…AuxDist`, `…AuxFace`, `…AuxGeom` | Complete, corrected constant, along admissible `n` | New here; same main strategy with local adaptations (D4). Library: `tendsto_leafTree_loop_laws_deterministic` (leaf-conditioned invariance principle, periodic `μ` allowed), `map_dissectionPMF_dualLeafTree`, `map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent`, the stable-attraction results (`Attraction.*`) | Constant `(c|Γ(1−α)|/μ₀)^{1/α}` (D1); D2, D3 |
| Lem 2.1 (i) | `s ≺ r ≺ t ⇒ d(s,t) ≥ min(x_r^t, Δ_r − x_r^t)` | §2.3 | `min_le_excursionLoopDist` | Complete | Library `min_le_excursionLoopDist_of_strictAncestor` | Hypothesis `r ≠ t` kept, unused (D13) |
| Lem 2.1 (ii) | `s < t ⇒ d(s,t) ≤ X_s + X_{t−} − 2I_s^t` | §2.3 | `excursionLoopDist_le` | Complete | Library `excursionLoopDist_le_control` | |
| Prop 2.2 | a.s. `d` is a continuous pseudo-distance | §2.3 | `ae_excursionLoopDist_isContinuousPseudoDist` (a.s. form); `excursionLoopDist_isContinuousPseudoDist` (for every loop excursion) | Complete | Library `continuous_excursionLoopDist`, `excursionLoopDist_nonneg`, `excursionLoopDist_self`, `excursionLoopDist_comm`, `excursionLoopDist_triangle`, `levyExcLaw_goodLoopExcursions` | The triangle inequality, left to the reader in the paper, is proved |
| Def 2.3 | `𝓛_α = ([0,1]/∼, d)` | §2.3 | library `CodedLooptree`, `looptreeGH`, `looptreeLaw` | Definition | Encoding E1–E3 | Restated in the Challenge |
| Prop 3.1 (i) | law of the descent of `0` in the two-sided process | §3.1 | `descentPointMeasure_law`; modules `Proposition3_1`, `Proposition3_1Aux` | Complete, corrected (restricted) form | New here; same strategy as the paper (duality `X̂_s = −X_{(−s)−}`, done pathwise: a.s. the descent point measure equals the record point measure of the second half) | Descent times with `x_s^0 = 0` excluded (D11) |
| Prop 3.1 (ii) | record jumps of `X̄` form a Poisson point measure | §3.1 | `isPoissonRandomMeasure_supremumJumpPointMeasure`; module `Proposition3_1` | Complete | New here: library `isTimeSimpleLevy_supremumJumpPointMeasure`, `isFiniteRate_supremumJumpPointMeasure`, `markRate_supremumJumpPointMeasure`, promoted to a Poisson random measure by a characterization proved here (with the library's `PoissonCharacterizationLaw`); the paper cites Bertoin 1992 | |
| Cor 3.2 | `P(A_ε^c) ≤ Cε^γ` | §3.1 | `measure_descentSplitEvent_compl_le`; module `Corollary3_2` | Complete | Same strategy: reduction to a one-sided event through the duality of Prop 3.1 (i), then library `measure_descentSplit_compl_le` | Library bound is for `ε ≤ 1`; `ε > 1` handled by enlarging `C` |
| Lem 3.3 | `X_t − inf_{[0,t]} X = Σ_{0 ≤ s ≼ t} x_s^t` | §3.1 | `ae_hasSum_descentCoord`; module `Lemma3_3` | Complete | Library `Exhaustion.ae_exhausts`, reindexed | |
| Cor 3.4 | `X^exc_t = Σ_{0 ≼ s ≼ t} x_s^t(X^exc)` | §3.1 | `ae_hasSum_excursionAncestorCoord` | Complete | Library `ae_levyExcLaw_excursionExhaustion`, `excursionTotalCoord_spec`, `levyExcLaw_goodLoopExcursions` | Details left to the reader in the paper; proved |
| Prop 3.5 | `X^{exc,(α)} → √2·𝐞` as `α ↑ 2` | §3.1 | `tendsto_levyExcLaw_sqrt_two_brownianExcursion` | Complete | Library `tendsto_levyExcLaw_at_two`, `BrownianIdentification.levyExcLaw_two` | Skorokhod J1 topology (D15) |
| Prop 3.6 | reversed excursion `→ t·1_{t≠1}` as `α ↓ 1` | §3.1 | `tendsto_levyExcLaw_reversedPath_at_one`; module `Proposition3_6` | Complete, corrected statement | New here: library alignment result `ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one` and a deterministic J1 estimate (time change `t ↦ t/(1−s)`) | False as printed (D5) |
| Lem 3.8 | uniform convergence to `1 − t` on `[ε,1]` in probability | §3.1 | `tendsto_levyExcLaw_uniform_at_one` | Complete | Library `tendsto_stableExcursionLaw_uniform_at_one` | |
| Lem 3.9 | one-big-jump criterion | §3.1 | `tendsto_uniformSingleJumpLaw_at_one`; module `Lemma3_9` | Complete | Library `Skorokhod.tendsto_uniformSingleJumpLaw_of_exchangeableBlocks` (sequences), turned into the limit `α ↓ 1` by the sequential characterization | Processes given by their laws; `J(B,ε)` is the library's `bridgeWindowEvent ε` |
| Prop 3.10 | `E[Δ*(X^{exc,(α)})] = Γ(1−1/α)β` | §3.1 | `integral_maxJump_levyExcLaw`; modules `Proposition3_10`, `…AuxSeries`, `…AuxKilled`, `…AuxCompensation`, `…AuxExcursion`, `…AuxScaling` | Complete, with integrability | New here; the cited input on the Itô measure is proved by another route (D9) | Integrability added (D10) |
| Lem 3.12 | `p_1^{(α)} ≤ C` for `α ∈ (3/2,2]` | §3.1 | `stableDensity_le`; module `Lemma3_12` | Complete | Proof of the library's private `uniformly_bounded_stableDensity`, ported (Fourier inversion, domination uniform in `α ∈ [3/2,2]`); library `stableLaw_eq_withDensity` identifies `Scalar.stableDensity α` with the density of `X_1` | Constant independent of `α` (D14) |
| Lem 3.13 | a.s. jump times `T_ε` for all small `ε` | §3.3 | `ae_eventually_looptreeJumpBarrier`; module `Lemma3_13` | Complete | Library `ae_eventually_dyadic_looptreeJumpBarrier` (dyadic `ε`, `η < 1`), extended to all small `ε` here by monotonicity of the barrier | `U` uniform independent (product law); "as `ε → 0`" read as "for all small `ε > 0`"; (iii) stated with a witness time, equivalent |
| Th 4.1 | invariance principle for `Loop(τₙ)` | §4.2 | `invariancePrinciple` | Complete | Library `tendsto_scaledLoop_laws_deterministic` (its `Loop` component) | Comparator target; encoding E4 |
| Cor 4.4 | a.s. `𝓛_α` is a length space | §4.2 | `ae_exists_segment_codedLooptree`; module `Corollary4_4` | Complete, stronger form | Library `ae_exists_isSegment_codedLooptree` (from `ae_hasMidpoints_codedLooptree` and compactness), transferred from `bundledLevyExcLaw` | Geodesic segments (D12); the paper's proof needs a repair (D16) |
| Prop 4.5 | dual tree of `𝒟ₙ^μ` is `GW_μ(· | λ(τ) = n)` | §4.3 | `dualTree_dissectionPMF_eq_cond` | Complete | Library `map_dissectionPMF_dualLeafTree`, `map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent`, `leafOnlyNormalizer_pos_of_leafCountEvent_pos` | Mean-one hypothesis kept, unused; holds for non-critical `μ` (D13) |

### Statement notes

- **Theorem 1.1:** `∀ᵐ f ∂ levyExcLaw α, ∃ hf : IsLoopExcursion f, CompactSpace … ∧ dimH univ =
  α` (Hausdorff dimension in `ℝ≥0∞`).
- **Theorem 1.2:** convergence of `looptreeLaw α` in `ProbabilityMeasure GHSpace` (weak
  convergence of laws on the Gromov–Hausdorff space) along `α → 1⁺` and `α → 2⁻`.
- **Theorem 4.1:** the trees `τₙ` are given by their laws `P n` on plane trees, the scales
  `Bₙ > 0` are deterministic; hypothesis (i) is the convergence in law, in `D([0,1],ℝ)` with
  the J1 topology, of `t ↦ W_{⌊|τₙ| t⌋}(τₙ)/Bₙ` (`stepPath τ.increments Bₙ`) to
  `X^{exc,(α)}`; hypothesis (ii) is `P(H(τₙ)/Bₙ > ε) → 0` for every `ε > 0`.
- **Corollary 1.3:** `μ` is a `PMF ℕ` with `μ 1 = 0` (support in `{0,2,3,…}`), mean one, and
  `μ([k,∞)) ∼ c k^{-α}`. The limit is taken along `n → ∞` with `n ≥ 2` and positive
  Boltzmann normalizer, equivalently `GW_μ(λ(τ) = n) > 0` (`dissectionNormalizer_pos_iff`);
  these `n` are infinitely many (`frequently_admissible`), so the filter is not trivial.
- **Proposition 2.2:** stated twice: for every loop excursion (deterministic) and almost surely
  for `X^exc` (the paper's form).
- **Proposition 4.5:** for `n ≥ 2` (a dissection of the `(n+1)`-gon); the extra hypothesis that
  the Boltzmann normalizer is positive follows from `GW_μ(λ(τ) = n) > 0` and is needed to write
  the law `ℙₙ^μ`.

## Definitions and encoding

The statements use the definitions of the random-trees library. The definitions below are
those the main statements rest on; they are restated, with Mathlib imports only, in
`Challenge.lean`.

- **E1 — The normalized excursion `X^{exc,(α)}`.** `levyExcLaw α`, a law on the Skorokhod space
  `D 1 ℝ` (càdlàg paths on `[0,1]`, J1 metric, Borel σ-algebra): the law, restricted to
  `[0,1]`, of the excursion above the infimum of the spectrally positive `α`-stable process with
  `E[exp(−λX_t)] = exp(tλ^α)`, normalized to lifetime one (from the Itô excursion measure,
  through the excursions of lifetime greater than one). The
  paper defines `X^exc` by normalizing the excursion straddling time `1`; the library's
  `map_straddling_restrict_eq_levyExcLaw` proves that this construction has law
  `levyExcLaw α`. The process itself is `stableLocalLaw α`, a law on càdlàg paths on `ℝ₊`.
- **E2 — The distance `d`.** `excursionLoopDist f s t`, defined as a sum over all times `r` of the
  contribution of the loop of `r` (the cycle distance, on the cycle of length `Δ_r`, between the
  coordinates of `s` and `t` on it). The paper's formula (eq. (def2) of §2.3, through the last
  common ancestor `s ∧ t`) is proved equal to it (`excursionLoopDist_eq_lca`). The ancestry
  relation `s ≼ t`, the coordinates `x_s^t`, the jumps `Δ_s` and the infima `I_s^t` are
  `excursionAncestor`, `excursionAncestorCoord`, `excursionJump`, `excursionInf`. A *loop
  excursion* (`IsLoopExcursion`) is a càdlàg `f` with `f 0 = f 1 = 0`, `f ≥ 0` and no negative
  jumps; `levyExcLaw α` is supported on loop excursions.
- **E3 — The looptree `𝓛_α` and its law.** `CodedLooptree e` is the metric quotient of
  `[0,1]` by the pseudo-distance `excursionLoopDist` (Definition 2.3). `looptreeGH f` is its
  Gromov–Hausdorff class (Mathlib's `GHSpace`), and the one-point space when `f` is not a loop
  excursion (a null set). `looptreeLaw α` is the image of `levyExcLaw α` under `looptreeGH`,
  on `GHSpace` with its Borel σ-algebra. "Convergence in distribution for the
  Gromov–Hausdorff topology" is convergence in `ProbabilityMeasure GHSpace`. The circle `𝒞₁`
  is `AddCircle 1` with its quotient metric (a circle of length `1`).
- **E4 — Discrete looptrees `Loop(τ)`.** `LoopPoint τ` with the graph `loopGraph τ`: the points
  are the non-root vertices of `τ` (equivalently its edges), and the one vertex of a one-vertex
  tree; consecutive siblings are joined, a non-root vertex is joined to its first and last
  children (its cycle runs through its parent edge), and the first and last children of the root
  are joined (closing the root cycle). This is the paper's graph, where each vertex is replaced
  by a cycle of length its degree. `scaledLoopGH (τ, B)` is the class of `B⁻¹·Loop(τ)`. The
  library also has `Loop′(τ)` (`LoopPrimePoint`, on all vertices), used in the proof of
  Corollary 1.3.
- **E5 — `½·𝒯₂`.** The paper's `𝒯₂` is the 2-stable tree, coded by the height process of the
  excursion; at `α = 2` the height process is the excursion itself, so `𝒯₂` is the tree coded
  by `X^{exc,(2)}`, equal in law to `√2·𝐞`. The statement of Theorem 1.2 (ii) codes `½·𝒯₂` by
  `½·X^{exc,(2)}` under `levyExcLaw 2`, through `continuousPath` (the path as a continuous
  function, the zero function if it is not continuous: a null event) and the library's
  real-tree coding `ContinuumTrees.Coding.Space`. This avoids the height process and Brownian
  motion in the Challenge. The library's limit is stated with the joint law `excLaw 2`
  (excursion and height process); the two are identified by
  `BrownianIdentification.excLaw_two_map_snd` and `BrownianIdentification.levyExcLaw_two`.
- **E6 — Dissections.** `dissectionPMF μ n` (library) is the Boltzmann law `ℙₙ^μ` on
  dissections of the `(n+1)`-gon. `dissectionGraph` joins two vertices of the polygon when they
  are joined by a side or a diagonal. `dissectionGHLaw μ n c` is the law of the class of
  `c·𝒟ₙ^μ` with the graph distance, and `ghScale c` multiplies all distances by `c`
  (`Defs.lean`).
- **E7 — Section 3 objects.** The two-sided process is a pair of independent copies of the
  process (`twoSidedStableLaw α`), read through `twoSidedPath` (`X_t = X¹_t` for `t ≥ 0`,
  `X_t = −X²_{(−t)−}` for `t < 0`, as in §3.1); `DescentPrec`, `descentCoord`,
  `descentPointMeasure`, `recordPointMeasure` encode `≼`, `x_s^t` and the two point measures
  of Proposition 3.1 (i). `reversedPath f` is `t ↦ f((1−t)−)`; `tIndicatorPath` is
  `t ↦ t·1_{t≠1}`; `extendConst` extends a path on `[0,1]` to `[0,2]` by its value at `1`.
  `maxJump` is the largest jump `Δ*`.

## Substantive differences

### D1 — Corollary 1.3: the constant

- **Paper:** `n^{-1/α}·𝒟ₙ^μ → (c μ₀ |Γ(1−α)|)^{-1/α}·𝓛_α` (also `Bₙ = n^{1/α}/(|Γ(1−α)| μ₀ c)^{1/α}`
  in the proof).
- **Formalization:** the limit is `(c |Γ(1−α)| / μ₀)^{1/α}·𝓛_α`.
- **Reason:** with `μ([k,∞)) ∼ c k^{-α}`, the step law `μ(·+1)` has Laplace exponent
  `c|Γ(1−α)|λ^α` near `0`, so the walk normed by `(c|Γ(1−α)| m)^{1/α}` is attracted to the
  stable law of the paper's normalization (Laplace exponent `λ^α`); a tree with `n` leaves has
  about `n/μ₀` vertices, which gives `(c|Γ(1−α)| n/μ₀)^{1/α}`. This is consistent with the
  introduction's convergence `n^{-1/α}·Loop(τₙ) → 𝓛_α` when `μ([k,∞)) ∼ |Γ(1−α)|^{-1} k^{-α}`.
  The printed constant has the factors `c|Γ(1−α)|` inverted relative to `μ₀`.
- **Classification:** error in the paper (statement: wrong constant; the same error is in `Bₙ`
  in the proof).
- **Mathematical effect:** correction; the Lean statement proves the corrected constant.
- **Paper argument checked:** yes, apart from the bound of D4.
- **Manuscript action:** corrigendum (corrected statement and `Bₙ`).

### D2 — Corollary 1.3: the limit along admissible `n`

- **Paper:** the convergence is stated as `n → ∞`.
- **Formalization:** the limit is taken along the `n ≥ 2` with `GW_μ(λ(τ) = n) > 0`, for which
  `𝒟ₙ^μ` is defined.
- **Reason:** when `μ` is periodic, `𝒟ₙ^μ` is undefined for infinitely many `n`. For example,
  if the support of `μ` is `{0,3,5,7,…}`, every tree has an odd number of leaves. The paper's
  remark that `𝒟ₙ^μ` is defined for every large `n` "under mild assumptions" is not ensured by
  the hypotheses of the corollary.
- **Classification:** error in the paper (statement, minor).
- **Mathematical effect:** restricted form, which is the intended statement; for aperiodic `μ`
  it agrees with the printed one.
- **Paper argument checked:** yes.
- **Manuscript action:** corrigendum (part of the corrected Corollary 1.3, with D1).

### D3 — Corollary 1.3, proof: `Bₙ²/n → 0`

- **Paper:** "`H(τₙ)/Bₙ` converges in probability to `0` … since `Bₙ²/n → 0`".
- **Formalization:** the step needed is `n/Bₙ² → 0`: `H(τₙ)/Bₙ = (Bₙ H(τₙ)/n)·(n/Bₙ²)`. Since
  `Bₙ ≍ n^{1/α}` with `α < 2`, `Bₙ²/n → ∞`.
- **Classification:** error in the paper (proof step: wrong limit; the statement is unaffected).
- **Mathematical effect:** none on the statement. The formal proof gets `H(τₙ)/Bₙ → 0` in
  probability from the library (`tendsto_height_div_det`).
- **Paper argument checked:** yes.
- **Manuscript action:** corrigendum (local correction).

### D4 — Corollary 1.3, proof: comparison of `𝒟ₙ^μ` with a discrete looptree

- **Paper:** applies Theorem 4.1 with the leaf-conditioned invariance principle of Kortchemski
  (2012), then `d_GH(𝒟ₙ^μ, Loop(τₙ)) ≤ H(τₙ) + 2`.
- **Formalization:** uses the library's leaf-conditioned invariance principle for `Loop′`
  (`tendsto_leafTree_loop_laws_deterministic`, periodic `μ` allowed), and proves
  `d_GH(c·𝒟, c·Loop′(τ)) ≤ c(3H(τ) + 1)` (`ghDist_dissection_loopPrime_le`, module
  `Corollary1_3AuxDist`): a correspondence sending each polygon vertex to the leaf dual to the
  side it starts, with `d_D ≤ d_{Loop′} + 1`, `d_{Loop′} ≤ d_D + 4H`, and every point of `Loop′`
  within `H` of a leaf. The stable attraction with the corrected norming is derived from the tail
  hypothesis (module `Corollary1_3AuxTail`).
- **Reason:** any bound `O(H)` suffices, since `H(τₙ)/Bₙ → 0`.
- **Classification:** formalization choice.
- **Mathematical effect:** different bound, same conclusion.
- **Paper argument checked:** partly; the paper's bound `H + 2` was not formalized.
- **Manuscript action:** none.

### D5 — Proposition 3.6: false as printed; corrected statement

- **Paper:** `(X^{exc,(α)}_{(1−t)−})_{0≤t≤1} → (t·1_{t≠1})_{0≤t≤1}` in distribution in
  `D([0,1],ℝ)` as `α ↓ 1`.
- **Formalization:** both paths are extended to `[0,2]` by their value at time `1`, and the
  convergence holds in `D([0,2],ℝ)` (J1) to the extension of `t ↦ t·1_{t<1}` (`t·1_{t≠1}` on
  `[0,1]`, `0` on `[1,2]`).
- **Reason:** every reversed excursion `g` satisfies `g(1−) = g(1) = 0`, while the limit has a
  jump of size `1` at the endpoint `1`. The time changes of the J1 topology on `[0,1]` fix `1`, so
  the J1 distance between `g` and `t·1_{t≠1}` is at least `1` (compare left limits at `1`), and
  the printed convergence cannot hold. On `[0,2]` the jump is interior.
- **Classification:** error in the paper (false statement).
- **Mathematical effect:** correction. The proof uses the library's alignment result
  (`ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one`: with high probability the
  excursion is uniformly close to a ramp `1_{s≤t} − t` with `s` small) and the time change
  `t ↦ t/(1−s)`.
- **Paper argument checked:** not in Lean; the formal proof goes through the library's alignment
  result, not through the paper's argument from Lemmas 3.8 and 3.9. The paper's proof is
  unaffected up to its last step (the Vervaat transform), which must be completed by a
  continuity property of the reversed Vervaat transform at the limit bridge; the corrigendum
  gives this completion. It was checked by an independent correction audit, not in Lean.
- **Manuscript action:** corrigendum (corrected statement). The paper derives Theorem 1.2 (i)
  from Proposition 3.6 as printed (D7). Theorem 1.2 (i) is proved here without it (D6), so the
  theorem is unaffected.

### D6 — Theorem 1.2 (i) without Proposition 3.6

- **Paper:** (i) is "an immediate consequence" of Proposition 3.6, through the uniform
  convergence of the distances `d^{(α)}`.
- **Formalization:** library `tendsto_looptreeLaw_at_one`: a deterministic estimate
  `d_GH(𝓛, 𝒞₁) ≤ 2R + |L − 1|/4`, where `L` is the largest jump and `R` the residual carried
  by the other loops, together with `L → 1` and `R → 0` in probability as `α ↓ 1`.
- **Reason:** library reuse.
- **Classification:** formalization choice (alternative proof).
- **Mathematical effect:** different proof route; same statement.
- **Paper argument checked:** no (see D7).
- **Manuscript action:** none.

### D7 — Theorem 1.2 (i), proof: the limit of the distances

- **Paper:** `d^{(α)}(s,t)` converges uniformly in probability to `|s − t|`, because the three
  terms of the distance (the contribution of the loop of `s ∧ t` and the two terms `d₀`)
  converge separately; this rests on Proposition 3.6 as printed.
- **Formalization:** not used (D6). The limit should be the distance of the circle of length
  `1`, `min(|s−t|, 1−|s−t|)`: for every excursion, `d(0,1) = 0` (Lemma 2.1 (ii)), while
  `|0 − 1| = 1`. Moreover the separate convergences fail: for `s = 0`, `s ∧ t = 0` and
  `Δ₀ = 0`, so `d(0,t) = d₀(0,t)`, which tends to `min(t, 1−t)`, not `0`. The argument as
  written does not prove Theorem 1.2 (i).
- **Classification:** error in the paper (proof; the statement is unaffected).
- **Mathematical effect:** none on the statement, which is proved here by another route (D6).
- **Paper argument checked:** this step only. The corrigendum gives a replacement proof that
  uses only the corrected Proposition 3.6, Lemma 2.1 (ii) and the description of the loops; it
  was checked by an independent correction audit, not in Lean.
- **Manuscript action:** corrigendum (repair of the proof).

### D8 — Theorem 1.1, upper bound: transfer from the process to the excursion

- **Paper:** the covering of `𝓛_α` by the images of the intervals between large jumps, with the
  amplitude estimate (vers1bis) proved for the unconditioned process in probability, then
  transferred to `X^exc` "by standard arguments".
- **Formalization:** the covering argument is the paper's (Lemma 2.1 (ii) bounds the diameter
  of each piece by twice the amplitude, giving at most `9·2^{k(1+η)}` sets of diameter at most
  `2·2^{−k(1/α−η)}`, hence `dim_H 𝓛_α ≤ (1+η)/(1/α−η)`, and `η → 0`). The transfer is made
  explicit: the event of (vers1bis) holds almost surely at all small dyadic scales
  (Borel–Cantelli, `ae_eventually_partitionGood`); it is transferred to windows of length `3/4`
  of the cyclic shift of the excursion at a uniform time (`ae_ae_windowGood`); two good
  anchors, in `(0,1/8)` and `(5/8,3/4)`, give windows that, with the time `0`, cover `[0,1]`
  (`univ_subset_windows`).
- **Reason:** the paper's "standard arguments" are not spelled out.
- **Classification:** formalization choice (different route for one step).
- **Mathematical effect:** none on the statement.
- **Paper argument checked:** partly (the covering argument and (vers1bis); the omitted transfer
  is replaced).
- **Manuscript action:** none.

### D9 — Proposition 3.10: the input on the Itô measure

- **Paper:** cites "[Ber11, Corollary 2]" for `n(Δ* > x) = β/x`, then computes `E[Δ*]` by
  scaling of the Itô measure.
- **Formalization:** proves `n(Δ* > 1) = β`, and the scaling of the Itô measure gives
  `E[Δ*(X^exc)] = Γ(1−1/α)·n(Δ* > 1)`, as in the paper. The series is shown equal to
  `F(b) = ∫₀¹ (e^{−bu} − 1 + bu) u^{−1−α} du + b/(α−1) − 1/α`, which is strictly increasing,
  hence the existence and uniqueness of `β`, and `b^α − φ(b) = c_α F(b)` with
  `φ(b) = ∫_{(1,∞)} e^{−bz} Π(dz)`. With `δ` the first jump larger than `1` and `T₁` the first
  passage below `−1`, the compensation formula and a Volterra equation give
  `E[e^{−bX_t}; t < δ] = e^{t(b^α − φ(b))}`; for `b = β` the killed exponential
  `e^{−βX_t}1{t<δ}` is a martingale, and optional sampling gives `P(T₁ < δ) = e^{−β}` (Bertoin
  2011, Lemma 1, at level one). The Poisson structure of the excursions above the infimum gives
  `P(T₁ < δ) = exp(−n(Δ* > 1))`.
- **Reason:** the cited result is not in the library, and Bertoin (2011) has a single corollary.
  The fact used follows from its Lemma 1 and the Poisson structure of the excursions, which is
  the route formalized.
- **Classification:** formalization choice (route); in the paper, a bibliographical error (wrong
  citation).
- **Mathematical effect:** none on the statement. The formal proof uses the paper's equation for
  `β`, so it confirms that this equation defines the right constant.
- **Paper argument checked:** yes for the scaling computation; the cited input is proved here.
- **Manuscript action:** corrigendum (bibliographical: the fact used follows from Bertoin 2011,
  Lemma 1, and the Poisson structure of the excursions).

### D10 — Proposition 3.10: integrability and `β` in the statement

- **Paper:** `E[Δ*(X^{exc,(α)})] = Γ(1−1/α)β`, with `β` "the unique solution" (existence and
  uniqueness are sketched after the statement).
- **Formalization:** the statement asserts the existence and uniqueness of `β > 0`, and, for
  this `β`, that `Δ*` is integrable under `levyExcLaw α` and has mean `Γ(1−1/α)β`.
- **Reason:** in Lean the integral of a non-integrable function is `0`, so the equality alone
  would not assert finiteness.
- **Classification:** formalization choice (added content).
- **Mathematical effect:** stronger statement.
- **Paper argument checked:** yes.
- **Manuscript action:** none.

### D11 — Proposition 3.1 (i): the index set

- **Paper:** `{(−s, x_s^0(X), u_s^0(X)) : s ≼ 0}` has the law of
  `{(s, 𝗑_s, 𝗎_s) : s ≥ 0, X̄_s > X̄_{s−}}`.
- **Formalization:** the left-hand collection is restricted to the descent times with
  `x_s^0 > 0`; both sides are point measures on `ℝ³`.
- **Reason:** the descent times with `x_s^0 = 0` are a.s. uncountably many and have no
  counterpart on the right, which is countable; for them `u_s^0 = x_s^0/ΔX_s` is undefined when
  `ΔX_s = 0` (in particular at `s = 0`, where it reads `0/0`).
- **Classification:** error in the paper (statement), with matching slips in its proof and in
  the definition of `u_s^t`.
- **Mathematical effect:** corrected (restricted) form, which is the content used (Corollary 3.2
  concerns `x_s^0 ≥ ε^{1/α+η} > 0`).
- **Paper argument checked:** yes.
- **Manuscript action:** corrigendum (corrected statement; `u_s^t` defined only when
  `ΔY_s > 0`).

### D12 — Corollary 4.4: geodesic segments

- **Paper:** almost surely, `𝓛_α` is a length space (from Theorem 4.1 and Burago–Burago–Ivanov,
  Theorem 7.5.1).
- **Formalization:** almost surely, any two points `x, y` of `𝓛_α` are joined by a geodesic
  segment: an isometric embedding `γ` of `[0, d(x,y)]` with `γ 0 = x`, `γ(d(x,y)) = y`.
- **Reason:** Mathlib has no notion of length space; the segment property implies it.
- **Classification:** formalization choice (stronger statement).
- **Mathematical effect:** stronger result. The library proves it from a midpoint property
  (`ae_hasMidpoints_codedLooptree`) and compactness.
- **Paper argument checked:** not compared with the library proof. The paper's argument does not
  apply as written (D16).
- **Manuscript action:** none for the statement; see D16 for the proof.

### D13 — Unused hypotheses kept: Lemma 2.1 (i) and Proposition 4.5

- **Paper:** Lemma 2.1 (i) assumes `s ≺ r ≺ t`, which includes `r ≠ t`; Proposition 4.5
  assumes that `μ` has mean `1`.
- **Formalization:** both hypotheses are kept, so that the statements follow the paper, under
  the names `_hrt'` and `_hmean`, marked unused. Neither is needed. In Lemma 2.1 (i), for
  `r = t` the bound reads `0 ≤ d(s,t)` (`x_t^t = 0`). **Proposition 4.5 holds for non-critical
  `μ` too:** the identity holds for every probability `μ` on `{0,2,3,…}` and every `n ≥ 2` with
  `GW_μ(λ(τ) = n) > 0`, critical or not.
- **Reason:** decision of the author to keep the paper's hypotheses.
- **Classification:** formalization choice.
- **Mathematical effect:** none (the proved results are stronger than stated).
- **Paper argument checked:** yes.
- **Manuscript action:** none.

### D14 — Lemma 3.12: reading of the constant

- **Paper:** "There exist a constant `C > 0`, which does depend on `α`, such that for all
  `α ∈ (3/2,2]` and `x ∈ ℝ`, `p_1^{(α)}(x) ≤ C`."
- **Formalization:** `∃ C > 0, ∀ α ∈ (3/2,2], ∀ x, p_1^{(α)}(x) ≤ C`: the constant does not
  depend on `α`, as the order of the quantifiers and the use of the lemma require. The density
  is the library's `Scalar.stableDensity α` (Fourier inversion of the characteristic
  function), identified with the density of `X_1` by `stableLaw_eq_withDensity`.
- **Classification:** typographical ("does depend" for "does not depend").
- **Mathematical effect:** none.
- **Paper argument checked:** yes (Fourier bound with uniform domination).
- **Manuscript action:** corrigendum (typographical).

### D15 — Proposition 3.5: topology

- **Paper:** convergence in distribution for the topology of uniform convergence on compacts.
- **Formalization:** convergence of `levyExcLaw α` in `ProbabilityMeasure (D 1 ℝ)` with the J1
  topology, to the law of `√2·𝐞`.
- **Reason:** weak convergence for the uniform topology on `D` raises measurability issues; the
  two notions agree here because the limit is continuous.
- **Classification:** formalization choice.
- **Mathematical effect:** none.
- **Paper argument checked:** not compared (library theorem).
- **Manuscript action:** none.

### D16 — Corollary 4.4, proof: the cited theorem

- **Paper:** `𝓛_α` is a length space because it is the Gromov–Hausdorff limit of the spaces
  `Bₙ⁻¹·Loop(τₙ)` (Theorem 4.1), by Burago–Burago–Ivanov, Theorem 7.5.1.
- **Formalization:** not used; the library proves the geodesic-segment form from a midpoint
  property and compactness (D12).
- **Reason:** the cited theorem concerns Gromov–Hausdorff limits of length spaces, and finite
  metric spaces with at least two points are not length spaces; being a Gromov–Hausdorff limit
  of finite metric spaces is no restriction, since every compact metric space is one. The
  conclusion is true: the metric graph of `Loop(τₙ)` with edges of length `1` is a compact length
  space, and its vertex set is an isometric `½`-net of it, so after scaling by `Bₙ⁻¹` these graphs
  have the same limit and the cited theorem applies to them.
- **Classification:** error in the paper (proof; the statement is unaffected).
- **Mathematical effect:** none on the statement.
- **Paper argument checked:** this step, by an independent correction audit; not in Lean.
- **Manuscript action:** corrigendum (repair of the proof).

### Cited works

No error in a work cited by the paper was found within the reviewed scope. The incorrect
citation in D9 is a reference imprecision of the paper, not an error of the cited work.

## Corrections to the paper

A corrigendum keyed to arXiv v2 is in preparation. Each of the items below was confirmed by an
independent correction audit. The confirmed items, by class:

- **Corrections to statements** (the corrected forms are proved in Lean):
  - Corollary 1.3: the constant is `(c|Γ(1−α)|/μ₀)^{1/α}`, not `(cμ₀|Γ(1−α)|)^{−1/α}` (D1),
    and the limit is taken along the `n` for which `𝒟ₙ^μ` is defined (D2).
  - Proposition 3.1 (i): the descent times are restricted to `x_s^0 > 0`, and `u_s^t` is
    defined only when `ΔY_s > 0` (D11).
  - Proposition 3.6: false as printed; corrected by extending the paths to `[0,2]` (D5).
- **Repairs to proofs** (the statements hold as printed and are proved in Lean by other routes;
  the repairs themselves are not formalized):
  - Theorem 1.2 (i): the limit of the distances is the circle distance, the separate
    convergences fail, and the proof relies on Proposition 3.6 as printed; a replacement proof
    from the corrected Proposition 3.6 is given (D7).
  - Corollary 4.4: the cited theorem on limits of length spaces does not apply to finite metric
    spaces; the repair goes through the metric graphs of `Loop(τₙ)` (D16).
- **Local correction:** proof of Corollary 1.3, `n/Bₙ² → 0` for `Bₙ²/n → 0` (D3).
- **Typographical and bibliographical corrections:**
  - the citation of Bertoin 2011 in the proof of Proposition 3.10 (D9);
  - "does depend" for "does not depend" in Lemma 3.12 (D14);
  - cross-references in the PDF that print "Theorem" for every numbered statement whatever its
    type (for example Definition 2.3, Propositions 3.5 and 3.6, Corollary 1.3, Remark 4.6);
    references to Theorems 1.1, 1.2, 4.1 and to other works are correct;
  - four further misprints in proofs: `X_s` for the record jump `𝗑_s` in the proof of
    Corollary 3.2; a reference to §3.1.2 for §3.1.1 in the proof of Proposition 3.10;
    `(α−1)/Γ(α−2)` for `(α−1)/Γ(2−α)` in (3.29) and in the parameter of the exponential variable
    that follows; a garbled `s ∉ [U−ε, U+ε^{1−η}]` (twice) in the proof of the lower bound in
    §3.3.

None of these items affects Theorems 1.1, 1.2 and 4.1, which hold as stated.

## Verification and assumptions

- **Checked revision:** [revision] (set at publication). Lean `v4.35.0`, Mathlib `v4.35.0`,
  random-trees `v1.0.1`, as pinned in `lakefile.toml` and `lake-manifest.json`.
- **Build:** passed: `lake build --wfail Looptrees Solution` (warnings are errors) builds the
  library and the Solution with no warnings. The Challenge is elaborated in the Comparator run
  below.
- **Axioms:** passed: every one of the 23 frozen statements depends exactly on the axioms
  `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`); no `sorryAx` and no other
  axiom. Checked in the full freeze check and again in the Comparator run.
- **Semantic dependencies:** E1–E7 above.
- **Statement preservation:** passed. The statements (the full set as listed, the four main
  declarations as Comparator targets, Corollary 1.3 with the corrected constant, Proposition 3.6
  in corrected form) were approved by I. Kortchemski, then frozen. A successor freeze record
  was made after renaming the two unused binders of D13 (types equal up to binder names), as
  decided by the author. All 23 frozen statements are proved, and the full freeze check
  against the successor record (statements unchanged, no holes left, axioms as above) passes,
  also after the final cleanup.
- **Source-fidelity review:** passed, after the corrections D1 and D5. Statements: blind
  read-backs of the four main statements; three statement audits covering all statements and
  definitions (one found D1); two further independent fidelity audits, one of the main
  declarations and one of all statements (the latter found D5 and confirmed D1 and D2); then
  approval by the author. Proofs: every proof written for this formalization was re-audited
  by an independent reviewer from a different model family than its author: Theorem 1.1
  (two re-audits), Theorem 1.2 (ii), Corollary 1.3, Propositions 3.1 and 3.6, Corollary 3.2,
  Lemmas 3.3, 3.9, 3.12 and 3.13, Proposition 3.10 and Corollary 4.4. The one-line library
  wrappers of the main results, Theorems 1.2 (i) and 4.1, were re-audited in the same way (the
  re-audit confirmed that Theorem 1.2 (i) does not rely on Proposition 3.6). All re-audits
  passed. Lemma 2.1, Proposition 2.2, Corollary 3.4, Proposition 3.5, Lemma 3.8 and
  Proposition 4.5, proved by direct application of library theorems, were re-audited in the
  same way, and passed. After the re-audits, the proof
  files of Corollary 1.3 received mechanical changes only (deprecated names, linter
  suggestions), and the freeze check passed after them.
- **Comparator:** passed (local run). The Mathlib-only `Challenge.lean` was compared with
  `Solution.lean` under the configuration `comparator.json`: the four main statements, the
  theorem `BGW.Skorokhod.dist_eq_j1Dist`, the 91 construction holes, and one definition hole
  (the metric space structure of `D 1 ℝ`). The statements and all reachable constants match,
  and only permitted axioms are used. This is a local run of the same tools, not the official
  Palomar report, which is to be produced at publication.
- **Kernel replay:** passed: the Comparator run replayed the declarations in the kernel with
  `leanchecker` and with NanoDa, both without error. The official deposit verification is to
  be run at publication.

Building and kernel checking show that the Lean statements are proved from the listed axioms;
they do not show that the statements say what the paper says, and a Challenge and a Solution
can share a misreading of the paper.

## Comparator targets and Challenge

The Comparator targets are the main theorems, as four declarations:

| Paper | Declaration |
| --- | --- |
| Theorem 1.1 | `Looptrees.hausdorffDimension` |
| Theorem 1.2 (i) | `Looptrees.tendsto_looptreeLaw_one` |
| Theorem 1.2 (ii) | `Looptrees.tendsto_looptreeLaw_two` |
| Theorem 4.1 | `Looptrees.invariancePrinciple` |

`Challenge.lean` imports Mathlib only. It restates every definition reached by the four
statements, under the names and with the bodies of the formalization: the Skorokhod space
`D 1 ℝ` with the J1 metric; the stable laws, the local stable law, its Itô excursion point
measure and the normalized excursion law `levyExcLaw α`; the coded looptree
`CodedLooptree e = ([0,1]/∼, d)` (Definition 2.3) and `looptreeLaw α`; the tree coded by a
continuous function; plane trees, their Łukasiewicz paths and heights, and `Loop(τ)`. Its holes
are the four statements; 91 construction holes (well-definedness facts used inside
definitions, not part of the claims); and one definition hole, the metric space structure of
`D 1 ℝ`, whose value is not compared and which the extra compared theorem
`BGW.Skorokhod.dist_eq_j1Dist` pins down (its distance is the J1 distance). The Comparator
configuration `comparator.json` lists these: the four statements, `dist_eq_j1Dist` and the 91
construction holes as compared theorems, and the definition hole. `Solution.lean` imports `Looptrees.Statements` and
exports the proved declarations; it does not import the Challenge. The other numbered results
are proved in the library `Looptrees` (`Looptrees.lean`) and mapped in the table above; they
are not Comparator targets.

## How the formalization was produced

The author, I. Kortchemski, made the human decisions: the scope (every numbered statement,
including Proposition 3.10), the form of Corollary 4.4, the rule that a statement false as
printed is proved in corrected form and reported in the corrigendum, the approval of the
statements (including D1 and D5), and keeping the paper's unused hypotheses (D13). The
statements and proofs were written with AI assistance: AI systems of several families drafted
statements, wrote proofs, and served as independent reviewers (statement read-backs, audits,
re-audits of proofs), under a coordinating agent. Each proof passed the freeze check; the
proofs written for this formalization and the library wrappers of Theorems 1.2 (i) and 4.1
were also re-audited independently (see "Verification and assumptions"). The proofs reuse the
random-trees library by I. Kortchemski. The proof of Lemma 3.12 is ported from a private lemma
of that library. The corrections to the paper were drafted with AI assistance from the errors
recorded here, and each was confirmed by an independent correction audit.

A different Lean proof can verify a result without verifying the written argument it bypasses.
The alternative routes are recorded in D6, D8, D9 and D12, and the steps of the paper not
checked in Lean in D4, D5, D7 and D16.

## Unresolved coverage or correspondence obligations

No coverage obligation remains: every in-scope result has a proved declaration. Remaining
items:

1. **Comparator:** the official Palomar run on the published revision (the local run passed).
2. **Corrigendum:** in preparation; link it here once it is published.
3. **Paper arguments not checked in Lean:** the bound `d_GH(𝒟ₙ^μ, Loop(τₙ)) ≤ H(τₙ) + 2` (D4);
   the paper's proof of Proposition 3.6 through Lemmas 3.8 and 3.9, with the completion of its
   last step given in the corrigendum (D5); the corrigendum's replacement proof of
   Theorem 1.2 (i) (D7) and its repair of the proof of Corollary 4.4 (D16), checked by an
   independent correction audit only; the route of the library's proof of Theorem 1.2 (ii), not
   compared with the paper's step by step.
4. **Release:** set the revision in this report ("[revision]").
5. **Remarks** 3.7, 3.11, 4.2, 4.3 and 4.6 are outside the scope. Remark 4.6 states a re-rooting
   property without proof; it is not formalized.
