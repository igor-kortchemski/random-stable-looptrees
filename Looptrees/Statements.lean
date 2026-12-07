module

public import Looptrees.Defs
public import Looptrees.Proofs.Theorem1_1
public import Looptrees.Proofs.Theorem1_2
public import Looptrees.Proofs.Theorem4_1

/-!
# Main statements of *Random stable looptrees*

Declarations of Theorems 1.1, 1.2 and 4.1 of Curien and Kortchemski, *Random stable
looptrees*, stated with the definitions of the random-trees library (`bgw`):

* `BGW.StableTrees.levyExcLaw α` is the law of the normalized excursion `X^exc` of the
  spectrally positive `α`-stable Lévy process with `E[exp(-λ X_t)] = exp(t λ^α)`, on the
  Skorokhod space `D 1 ℝ`;
* for a loop excursion `e` (Section 2.3), `BGW.Looptrees.CodedLooptree e` is the quotient
  `([0,1]/∼, d)` of Definition 2.3;
* `BGW.Looptrees.looptreeLaw α` is the law of the Gromov–Hausdorff class of `𝓛_α`.

The statements are frozen: each proof refers to the declarations of the matching module
`Looptrees.Proofs.*`, where the proof is developed.
-/

@[expose] public section

open MeasureTheory Filter Topology Set GromovHausdorff
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- **Theorem 1.1** (Dimension). For every `α ∈ (1,2)`, almost surely, `𝓛_α` is a compact
metric space of Hausdorff dimension `α`. -/
theorem hausdorffDimension {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      CompactSpace (CodedLooptree ⟨f, hf⟩) ∧
        dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) = ENNReal.ofReal α := by
  exact Proofs.Theorem1_1.main hα

/-- **Theorem 1.2** (i). As `α ↓ 1`, `𝓛_α` converges in distribution, for the
Gromov–Hausdorff topology, to the circle `𝒞₁` of length `1`. -/
theorem tendsto_looptreeLaw_one :
    Tendsto looptreeLaw (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (toGHSpace (AddCircle (1 : ℝ))))) := by
  exact tendsto_looptreeLaw_at_one

/-- **Theorem 1.2** (ii). As `α ↑ 2`, `𝓛_α` converges in distribution, for the
Gromov–Hausdorff topology, to `½ · 𝒯₂`, where `𝒯₂` is the tree coded by the normalized excursion
`X^{exc,(2)}` (equal in law to `√2 𝐞`, with `𝐞` the normalized Brownian excursion). -/
theorem tendsto_looptreeLaw_two :
    Tendsto looptreeLaw (𝓝[<] (2 : ℝ))
      (𝓝 ((levyExcLaw 2).map (fun f =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • continuousPath f))))) := by
  exact Proofs.Theorem1_2.main

/-- **Theorem 4.1** (Invariance principle). Let `τₙ` be random plane trees (with laws `P n`) and
`Bₙ > 0` such that (i) the rescaled Łukasiewicz paths `(W_{⌊|τₙ| t⌋}(τₙ) / Bₙ)_{0 ≤ t ≤ 1}`
converge in distribution to `X^{exc,(α)}` in the Skorokhod space, and (ii) `H(τₙ) / Bₙ → 0` in
probability. Then `Bₙ⁻¹ · Loop(τₙ)` converges in distribution to `𝓛_α` for the
Gromov–Hausdorff topology. -/
theorem invariancePrinciple {α : ℝ} (hα : 1 < α ∧ α < 2)
    (P : ℕ → ProbabilityMeasure PlaneTree) (B : ℕ → Ioi (0 : ℝ))
    (hpath : Tendsto (fun n => (P n).map (fun τ => stepPath τ.increments (B n))) atTop
      (𝓝 (levyExcLaw α)))
    (hheight : ∀ ε > 0, Tendsto (fun n => (P n : Measure PlaneTree).real
      {τ | ε < (τ.treeHeight : ℝ) / (B n : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (fun τ => scaledLoopGH (τ, B n))) atTop
      (𝓝 (looptreeLaw α)) := by
  exact (tendsto_scaledLoop_laws_deterministic hα P B hpath hheight).2

end Looptrees
