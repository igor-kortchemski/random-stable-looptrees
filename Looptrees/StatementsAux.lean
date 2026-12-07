module

public import Looptrees.Defs
public import Looptrees.Proofs.Corollary1_3
public import Looptrees.Proofs.Lemma2_1
public import Looptrees.Proofs.Proposition2_2
public import Looptrees.Proofs.Proposition3_1
public import Looptrees.Proofs.Corollary3_2
public import Looptrees.Proofs.Lemma3_3
public import Looptrees.Proofs.Corollary3_4
public import Looptrees.Proofs.Proposition3_5
public import Looptrees.Proofs.Proposition3_6
public import Looptrees.Proofs.Lemma3_8
public import Looptrees.Proofs.Lemma3_9
public import Looptrees.Proofs.Proposition3_10
public import Looptrees.Proofs.Lemma3_12
public import Looptrees.Proofs.Lemma3_13
public import Looptrees.Proofs.Corollary4_4
public import Looptrees.Proofs.Proposition4_5

/-!
# Other numbered statements of *Random stable looptrees*

Declarations of the numbered statements of Curien and Kortchemski, *Random stable
looptrees*, other than Theorems 1.1, 1.2 and 4.1 (see `Looptrees.Statements`): Corollaries 1.3,
3.2, 3.4, 4.4, Lemmas 2.1, 3.3, 3.8, 3.9, 3.12, 3.13 and Propositions 2.2, 3.1, 3.5, 3.6, 3.10,
4.5. They are stated with the definitions of the random-trees library (`bgw`):

* `BGW.StableTrees.stableLocalLaw α` is the law, on local càdlàg paths `DLoc`, of the
  spectrally positive `α`-stable Lévy process `X` with `E[exp(-λ X_t)] = exp(t λ^α)`;
* `BGW.StableTrees.levyExcLaw α` is the law of its normalized excursion `X^exc` on `D 1 ℝ`;
* for a càdlàg excursion `f`, `excursionAncestor f s t` is `s ≼ t`, `excursionAncestorCoord f r t`
  is `x_r^t`, `excursionJump f r` is `Δ_r`, `excursionInf f s t` is `I_s^t`, and
  `excursionLoopDist f` is the distance `d` of Section 2.3.

The statements are frozen: each proof refers to the declarations of the matching module
`Looptrees.Proofs.*`, where the proof is developed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-! ## Section 1 -/

/-- **Corollary 1.3** (Scaling limits of Boltzmann dissections). Fix `α ∈ (1,2)` and let `μ` be a
probability measure on `{0, 2, 3, …}` of mean `1` with `μ([k, ∞)) ∼ c k^{-α}` as `k → ∞`, for some
`c > 0`. Then, along the `n` for which `𝒟ₙ^μ` is defined, `n^{-1/α} · 𝒟ₙ^μ` converges in
distribution, for the Gromov–Hausdorff topology, to `(c |Γ(1-α)| / μ₀)^{1/α} · 𝓛_α`. The paper
prints the constant `(c μ₀ |Γ(1-α)|)^{-1/α}`, which is incorrect (see the formalization report): with
`μ([k,∞)) ∼ c k^{-α}` the step law has Laplace exponent `c |Γ(1-α)| λ^α`. -/
-- library: tendsto_leafTree_loop_laws_deterministic (LeafConvergencePeriodic) and
-- tendsto_ghDist_clockwiseDissection_of_boundaryDistortion (MetricTransport), differs in:
-- stated there for leaf-conditioned trees under an attraction hypothesis, along sequences;
-- the library's `clockwiseDissectionGH` / `scaleGH` would replace `dissectionGH` / `ghScale`.
theorem tendsto_dissectionGHLaw {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) {μ : PMF ℕ}
    (hμ1 : μ 1 = 0) (hmean : offspringMean μ.toMeasure = 1)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    Tendsto (fun n => dissectionGHLaw μ n (posScaleOrOne ((n : ℝ) ^ (-(1 / α)))))
      (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < dissectionNormalizer μ n})
      (𝓝 ((looptreeLaw α).map (ghScale (posScaleOrOne
        ((c * |Real.Gamma (1 - α)| / (μ 0).toReal) ^ (1 / α)))))) := by
  exact Proofs.Corollary1_3.main hα hc hμ1 hmean htail

/-! ## Section 2 -/

/-- **Lemma 2.1** (i) (Lower bound on `d`). If `s ≺ r ≺ t`, then
`d(s,t) ≥ min(x_r^t, Δ_r - x_r^t)`. The hypothesis `r ≠ t` (`_hrt'`) is not needed: for `r = t`
the bound reads `0 ≤ d(s,t)`. It is kept so that the statement follows the paper. -/
-- library: min_le_excursionLoopDist_of_strictAncestor (MassBounds).
@[nolint unusedArguments]
theorem min_le_excursionLoopDist (f : D 1 ℝ) (hf : IsLoopExcursion f) {r s t : unitInterval}
    (hsr : excursionAncestor f s r) (hsr' : s ≠ r) (hrt : excursionAncestor f r t)
    (_hrt' : r ≠ t) :
    min (excursionAncestorCoord f r t) (excursionJump f r - excursionAncestorCoord f r t) ≤
      excursionLoopDist f s t := by
  exact min_le_excursionLoopDist_of_strictAncestor f hf hsr hsr' hrt

/-- **Lemma 2.1** (ii) (Upper bound on `d`). If `s < t`, then
`d(s,t) ≤ X_s + X_{t-} - 2 I_s^t`. -/
-- library: excursionLoopDist_le_control (ExcursionCoding).
theorem excursionLoopDist_le (f : D 1 ℝ) (hf : IsLoopExcursion f) {s t : unitInterval}
    (hst : s < t) :
    excursionLoopDist f s t ≤ f s + Function.leftLim f t - 2 * excursionInf f s t := by
  exact excursionLoopDist_le_control f hf s t hst

/-- **Proposition 2.2** (deterministic form). For every loop excursion, the function
`d : [0,1] × [0,1] → ℝ₊` is a continuous pseudo-distance. -/
-- library: continuous_excursionLoopDist, excursionLoopDist_nonneg, excursionLoopDist_self,
-- excursionLoopDist_comm, excursionLoopDist_triangle.
theorem excursionLoopDist_isContinuousPseudoDist (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    Continuous (fun p : unitInterval × unitInterval => excursionLoopDist f p.1 p.2) ∧
      (∀ s t, 0 ≤ excursionLoopDist f s t) ∧ (∀ s, excursionLoopDist f s s = 0) ∧
      (∀ s t, excursionLoopDist f s t = excursionLoopDist f t s) ∧
      (∀ s t u, excursionLoopDist f s u ≤ excursionLoopDist f s t + excursionLoopDist f t u) := by
  exact ⟨continuous_excursionLoopDist f hf, excursionLoopDist_nonneg f hf, excursionLoopDist_self f hf,
    excursionLoopDist_comm f hf, excursionLoopDist_triangle f hf⟩

/-- **Proposition 2.2**. Almost surely, `X^exc` is a loop excursion and the function
`d : [0,1] × [0,1] → ℝ₊` is a continuous pseudo-distance. -/
-- library: levyExcLaw_goodLoopExcursions (StableCoding) and the facts listed above.
theorem ae_excursionLoopDist_isContinuousPseudoDist {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), IsLoopExcursion f ∧
      Continuous (fun p : unitInterval × unitInterval => excursionLoopDist f p.1 p.2) ∧
      (∀ s t, 0 ≤ excursionLoopDist f s t) ∧ (∀ s, excursionLoopDist f s s = 0) ∧
      (∀ s t, excursionLoopDist f s t = excursionLoopDist f t s) ∧
      (∀ s t u, excursionLoopDist f s u ≤ excursionLoopDist f s t + excursionLoopDist f t u) := by
  have hgood : ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
    (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr (levyExcLaw_goodLoopExcursions hα)
  filter_upwards [hgood] with f hf
  exact ⟨hf.1, excursionLoopDist_isContinuousPseudoDist f hf.1⟩

/-! ## Section 3 -/

/-- **Proposition 3.1** (i). Let `X` be a two-sided spectrally positive `α`-stable process. The
collection `{(-s, x_s^0(X), u_s^0(X)) : s ≼ 0}` (descent times with `x_s^0 > 0`) has the same
distribution as `{(s, x̄_s, ū_s) : s ≥ 0, X̄_s > X̄_{s-}}`, both seen as point measures. -/
-- library: none (the library avoids the two-sided process, using finite-prefix reversal).
-- Divergence: the paper indexes the left side by all `s ≼ 0`; the descent times with
-- `x_s^0 = 0` (uncountably many) have no counterpart on the right side, and `u_s^0` needs
-- `ΔX_s > 0`, so they are excluded.
theorem descentPointMeasure_law {α : ℝ} (hα : 1 < α ∧ α < 2) :
    AEMeasurable descentPointMeasure (twoSidedStableLaw α) ∧
      AEMeasurable recordPointMeasure (stableLocalLaw α : Measure DLoc) ∧
      (twoSidedStableLaw α).map descentPointMeasure =
        (stableLocalLaw α : Measure DLoc).map recordPointMeasure := by
  exact Proofs.Proposition3_1.main_i hα

/-- **Proposition 3.1** (ii). With `L` the local time at `0` of `X̄ - X`, normalized by
`E[exp(-λ X̄_{L^{-1}(t)})] = exp(-t λ^{α-1})`, the point measure
`∑_{X̄_s > X̄_{s-}} δ_{(L_s, x̄_s/ū_s, ū_s)}` is a Poisson point measure with intensity
`dl · x Π(dx) · 1_{[0,1]}(r) dr` (`dl` is Lebesgue measure on `ℝ₊`). -/
-- library: isTimeSimpleLevy_supremumJumpPointMeasure and markRate_supremumJumpPointMeasure
-- (LadderJumpEstimate) give the structural properties and the intensity, not the full
-- `IsPoissonRandomMeasure` structure.
theorem isPoissonRandomMeasure_supremumJumpPointMeasure {α : ℝ} (hα : 1 < α ∧ α < 2) :
    BGW.Probability.IsPoissonRandomMeasure (stableLocalLaw α : Measure DLoc)
      (supremumJumpPointMeasure α) ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).prod (ladderMarkMeasure α)) := by
  exact Proofs.Proposition3_1.main_ii hα

/-- **Corollary 3.2**. Fix `η > 0` and let `X` be a two-sided `α`-stable process. For `ε > 0`, let
`A_ε` be the event that some `s ∈ [-ε, 0]` with `s ≼ 0` has `x_s^0(X) ≥ ε^{1/α+η}` and
`ΔX_s - x_s^0(X) ≥ ε^{1/α+η}`. Then `P(A_ε^c) ≤ C ε^γ` for constants `C, γ > 0` depending on `α`
and `η`. -/
-- library: measure_descentSplit_compl_le (LadderJumpEstimate), differs in: one-sided
-- finite-prefix event `localDescentSplitEvent` (the time reversal of `A_ε`), and `ε ≤ 1`.
theorem measure_descentSplitEvent_compl_le {α η : ℝ} (hα : 1 < α ∧ α < 2) (hη : 0 < η) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ ε : ℝ, 0 < ε →
      (twoSidedStableLaw α).real {p | ∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
        ε ^ (1 / α + η) ≤ descentCoord (twoSidedPath p) s 0 ∧
        ε ^ (1 / α + η) ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
          descentCoord (twoSidedPath p) s 0}ᶜ ≤ C * ε ^ γ := by
  exact Proofs.Corollary3_2.main hα hη

/-- **Lemma 3.3**. Almost surely, for every `t ≥ 0`,
`X_t - inf_{[0,t]} X = ∑_{0 ≤ s, s ≼ t} x_s^t(X)`. -/
-- library: ae_exhausts (ExhaustionFinal), differs in: `Exhausts` sums `ancestralResidual`,
-- indexed by `s ∈ (0,t] ⊆ ℝ` (the term `s = 0` vanishes).
theorem ae_hasSum_descentCoord {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(stableLocalLaw α : Measure DLoc), ∀ t : ℝ≥0,
      HasSum (fun s : ℝ≥0 =>
          if s ≤ t ∧ Function.leftLim f.1 s ≤ futureInf f t s then
            futureInf f t s - Function.leftLim f.1 s else 0)
        (f.1 t - futureInf f t 0) := by
  exact Proofs.Lemma3_3.main hα

open scoped Classical in
/-- **Corollary 3.4**. Almost surely, for every `t ∈ [0,1]`,
`X^exc_t = ∑_{0 ≼ s ≼ t} x_s^t(X^exc)`. -/
-- library: ae_levyExcLaw_excursionExhaustion (StableCoding), differs in: `ExcursionExhaustion`
-- sums the truncated coordinates `excursionTotalCoord`, equal to `x_s^t` on ancestors and to
-- `0` elsewhere (`excursionTotalCoord_spec`).
theorem ae_hasSum_excursionAncestorCoord {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ t : unitInterval,
      HasSum (fun s : unitInterval =>
        if excursionAncestor f s t then excursionAncestorCoord f s t else 0) (f t) := by
  have hgood : ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
    (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr (levyExcLaw_goodLoopExcursions hα)
  filter_upwards [hgood] with f hf t
  convert hf.2 t using 1
  funext s
  split_ifs with h
  · exact ((excursionTotalCoord_spec f hf.1 s t).2.1 h).symm
  · exact ((excursionTotalCoord_spec f hf.1 s t).2.2.1 h).symm

/-- **Proposition 3.5**. As `α ↑ 2`, `X^{exc,(α)}` converges in distribution to `√2 · 𝐞`, where
`𝐞` is the normalized Brownian excursion. -/
-- library: tendsto_levyExcLaw_at_two (ParameterTwo) with levyExcLaw_two (BrownianExcursion).
-- Divergence: the paper's topology is uniform convergence; this is the Skorokhod (J₁)
-- topology of `D 1 ℝ`, equivalent here since the limit is continuous (weak convergence for the
-- uniform topology on `D` raises measurability issues).
theorem tendsto_levyExcLaw_sqrt_two_brownianExcursion :
    Tendsto levyExcLaw (𝓝[<] (2 : ℝ))
      (𝓝 ((BGW.ContinuumTrees.VervaatBridge.law).map
        (fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)))) := by
  convert tendsto_levyExcLaw_at_two using 2
  apply ProbabilityMeasure.toMeasure_injective
  rw [BrownianIdentification.levyExcLaw_two, ProbabilityMeasure.toMeasure_map]

/-- **Proposition 3.6** (corrected). As `α ↓ 1`, the reversed excursion
`(X^{exc,(α)}_{(1-t)-})_{0 ≤ t ≤ 1}`, extended to `[0,2]` by its value at time `1`, converges in
distribution in `D([0,2], ℝ)` (Skorokhod J₁) to `t ↦ t 1_{t < 1}`. The paper states the
convergence in `D([0,1], ℝ)` to `t 1_{t ≠ 1}`, which is false (see the formalization report): every
reversed excursion `g` has `g(1-) = g(1) = 0`, the limit jumps at the endpoint `1`, and J₁ time
changes fix `1`, so the J₁ distance is at least `1`. Extending past `1` makes the limiting jump
interior. -/
theorem tendsto_levyExcLaw_reversedPath_at_one :
    Tendsto (fun α => (levyExcLaw α).map
        (fun f => extendConst (T := 2) zero_le_one one_le_two (reversedPath f)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (extendConst (T := 2) zero_le_one one_le_two tIndicatorPath))) := by
  exact Proofs.Proposition3_6.main

/-- **Lemma 3.8**. For every `ε ∈ (0,1)`, `(X^{exc,(α)}_t)_{ε ≤ t ≤ 1}` converges in probability,
for the uniform norm, to `(1 - t)_{ε ≤ t ≤ 1}` as `α ↓ 1`. -/
-- library: tendsto_stableExcursionLaw_uniform_at_one (ParameterOne).
theorem tendsto_levyExcLaw_uniform_at_one {ε : ℝ} (hε : ε ∈ Ioo 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun α => (levyExcLaw α : Measure (D 1 ℝ)).real
      {f | δ < ⨆ t : unitInterval, if ε ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  exact tendsto_stableExcursionLaw_uniform_at_one hε hδ

/-- **Lemma 3.9**. For every `α ∈ (1,2)` let `B^{(α)}` be a càdlàg process on `[0,1]` with
`B_0 = B_1 = 0` such that (i) `P(J(B^{(α)}, ε)) → 1` as `α ↓ 1` for every `ε > 0`, and (ii) for
every `n ≥ 1` the `n` increments `(B_{t+i/n} - B_{i/n})_{0 ≤ t ≤ 1/n}` are exchangeable. Then
`B^{(α)}` converges in distribution, for the Skorokhod topology, to `(1_{U ≤ t} - t)_{0 ≤ t ≤ 1}`
with `U` uniform on `[0,1]`. -/
-- library: tendsto_uniformSingleJumpLaw_of_exchangeableBlocks (ExchangeableBlockBridge),
-- differs in: ℕ-indexed sequence instead of the limit α ↓ 1.
theorem tendsto_uniformSingleJumpLaw_at_one (B : ℝ → ProbabilityMeasure (D 1 ℝ))
    (hendpoints : ∀ α ∈ Ioo (1 : ℝ) 2, ∀ᵐ b ∂(B α : Measure (D 1 ℝ)), b ∈ bridgeEndpoints)
    (hexchangeable : ∀ α ∈ Ioo (1 : ℝ) 2, ∀ n : ℕ, 1 ≤ n → ∀ π : Equiv.Perm (Fin n),
      (((B α).map (fun b => recenteredBlocks b n)).map (permuteBlocks π)) =
        (B α).map (fun b => recenteredBlocks b n))
    (hwindow : ∀ ε > 0, Tendsto (fun α => (B α : Measure (D 1 ℝ)).real (bridgeWindowEvent ε))
      (𝓝[>] (1 : ℝ)) (𝓝 1)) :
    Tendsto B (𝓝[>] (1 : ℝ)) (𝓝 uniformSingleJumpLaw) := by
  exact Proofs.Lemma3_9.main B hendpoints hexchangeable hwindow

/-- **Proposition 3.10**. `E[Δ*(X^{exc,(α)})] = Γ(1 - 1/α) β`, where `Δ*` is the largest jump and
`β > 0` is the unique solution of `∑_{n ≥ 0} (-1)^n β^n / ((n - α) n!) = 0`. -/
-- library: none.
theorem integral_maxJump_levyExcLaw {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (∃! β : ℝ, 0 < β ∧
      ∑' n : ℕ, (-1 : ℝ) ^ n * β ^ n / (((n : ℝ) - α) * (n.factorial : ℝ)) = 0) ∧
    ∀ β : ℝ, 0 < β →
      ∑' n : ℕ, (-1 : ℝ) ^ n * β ^ n / (((n : ℝ) - α) * (n.factorial : ℝ)) = 0 →
      Integrable maxJump (levyExcLaw α : Measure (D 1 ℝ)) ∧
        ∫ f, maxJump f ∂(levyExcLaw α : Measure (D 1 ℝ)) = Real.Gamma (1 - 1 / α) * β := by
  exact Proofs.Proposition3_10.main hα

/-- **Lemma 3.12**. Let `p_1^{(α)}` be the density of `X_1^{(α)}`. There is a constant `C > 0`,
not depending on `α`, such that `p_1^{(α)}(x) ≤ C` for every `α ∈ (3/2, 2]` and `x ∈ ℝ`. -/
-- library: uniformly_bounded_stableDensity (private, ParameterTwoAuxBridge), on `[3/2, 2]`;
-- `stableLaw_eq_withDensity` identifies `Scalar.stableDensity α` as the density of `X_1`.
theorem stableDensity_le :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Ioc (3 / 2 : ℝ) 2, ∀ x : ℝ, Scalar.stableDensity α x ≤ C := by
  exact Proofs.Lemma3_12.main

/-- **Lemma 3.13**. Fix `η > 0` and let `U` be uniform on `[0,1]`, independent of `X^exc`.
Almost surely, for every `ε > 0` small enough, there is a jump time `T_ε` of `X^exc` with
(i) `T_ε ∈ (U - ε, U)`, (ii) `min(x_{T_ε}^U, Δ_{T_ε} - x_{T_ε}^U) > ε^{1/α+η}`, and
(iii) `inf_{[U, U + ε^{1-η}]} X^exc < X^exc_{T_ε-}`. -/
-- library: ae_eventually_dyadic_looptreeJumpBarrier (StableBallLowerBound), differs in: only
-- dyadic `ε = 2^{-k}`, and `η < 1`. `IsLooptreeJumpBarrier` encodes (i)–(iii), with (iii) in
-- witness form on the window clipped to `[0,1]` (equivalent by `excursionInf_lt_iff`).
theorem ae_eventually_looptreeJumpBarrier {α η : ℝ} (hα : 1 < α ∧ α < 2) (hη : 0 < η) :
    ∀ᵐ p ∂(levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T : unitInterval,
        IsLooptreeJumpBarrier p.1 p.2 T ε (ε ^ (1 - η)) (ε ^ (1 / α + η)) := by
  exact Proofs.Lemma3_13.main hα hη

/-! ## Section 4 -/

/-- **Corollary 4.4** (Length space). Almost surely, any two points `x, y` of `𝓛_α` are joined by a
geodesic segment: an isometric embedding `γ` of `[0, d(x,y)]` with `γ 0 = x` and
`γ (d(x,y)) = y`. In particular `𝓛_α` is a length space. -/
-- library: ae_exists_isSegment_codedLooptree (LengthSpace), differs in: stated for
-- `bundledLevyExcLaw` on bundled excursions.
theorem ae_exists_segment_codedLooptree {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      ∀ x y : CodedLooptree ⟨f, hf⟩, ∃ γ : ℝ → CodedLooptree ⟨f, hf⟩,
        γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc 0 (dist x y), dist (γ a) (γ b) = |a - b| := by
  exact Proofs.Corollary4_4.main hα

/-- **Proposition 4.5** (Kortchemski 2011, Proposition 1.4). Let `μ` be a probability
distribution on `{0, 2, 3, …}` of mean `1`. For every `n ≥ 2` such that
`GW_μ(λ(τ) = n) > 0`, the dual tree `φ(𝒟ₙ^μ)` of a random dissection of the `(n+1)`-gon with law
`ℙₙ^μ` has law `GW_μ( · | λ(τ) = n)`. -/
-- library: map_dissectionPMF_dualLeafTree (Dissection/Law) and
-- map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent (MarkedConditioning/LeafOnly).
-- The hypothesis `hD` (positivity of the Boltzmann normalizer) follows from `h`; it is needed
-- to write `ℙₙ^μ`.
-- The mean-one hypothesis (`_hmean`) is not needed: the identity holds for every `μ` with
-- `μ 1 = 0` and `GW_μ(λ(τ) = n) > 0`, critical or not. It is kept so that the statement follows
-- the paper.
@[nolint unusedArguments]
theorem dualTree_dissectionPMF_eq_cond {μ : PMF ℕ} (hμ1 : μ 1 = 0)
    (_hmean : offspringMean μ.toMeasure = 1) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < bienaymeLaw μ.toMeasure (leafCountEvent n)) (hD : 0 < dissectionNormalizer μ n) :
    ((dissectionPMF μ n hD).map fun D => (dualTree hn D).toLocallyFinite).toMeasure =
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] := by
  have hT := leafOnlyNormalizer_pos_of_leafCountEvent_pos μ hμ1 h
  rw [← map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent μ hμ1 n hT,
    ← map_dissectionPMF_dualLeafTree μ hn hT, PMF.map_comp]
  rfl

end Looptrees
