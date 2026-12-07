module

public import Looptrees.Defs
public import Looptrees.Proofs.Proposition3_10AuxScaling

/-!
# Proof of Proposition 3.10

Helper declarations for the proof of Proposition 3.10 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The proof follows the paper, with the fact `n(Δ* > 1) = β` (cited there from Bertoin 2011)
proved along the way:

* `Proposition3_10AuxSeries`: the series equals `F(b) = ∫₀¹ (e^{-bu} - 1 + bu) u^{-1-α} du +
  b/(α-1) - 1/α`, which is strictly increasing, so `β` exists and is unique; and
  `b^α - φ(b) = c_α F(b)` with `φ(b) = ∫_{(1,∞)} e^{-bz} Π(dz)`;
* `Proposition3_10AuxKilled`, `Proposition3_10AuxCompensation`: with `δ` the first jump larger
  than one and `T₁` the first passage below `-1`, `E[e^{-b X_t}; t < δ] = e^{t (b^α - φ(b))}`
  (compensation formula and a Volterra equation), so for `b = β` the killed exponential
  `e^{-β X_t} 1{t < δ}` is a martingale and optional sampling gives `P(T₁ < δ) = e^{-β}`
  (Bertoin 2011, Lemma 1, at level one);
* `Proposition3_10AuxExcursion`: `P(T₁ < δ) = exp(-n(Δ* > 1))` by the Poisson structure of the
  excursions above the running infimum, hence `n(Δ* > 1) = β`;
* `Proposition3_10AuxScaling`: the scaling of the Itô measure gives
  `E[Δ*(X^exc)] = Γ(1 - 1/α) n(Δ* > 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Proposition3_10

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- **Proposition 3.10**. `E[Δ*(X^{exc,(α)})] = Γ(1 - 1/α) β`, where `Δ*` is the largest jump and
`β > 0` is the unique solution of `∑_{n ≥ 0} (-1)^n β^n / ((n - α) n!) = 0`. -/
theorem main {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (∃! β : ℝ, 0 < β ∧
      ∑' n : ℕ, (-1 : ℝ) ^ n * β ^ n / (((n : ℝ) - α) * (n.factorial : ℝ)) = 0) ∧
    ∀ β : ℝ, 0 < β →
      ∑' n : ℕ, (-1 : ℝ) ^ n * β ^ n / (((n : ℝ) - α) * (n.factorial : ℝ)) = 0 →
      Integrable maxJump (levyExcLaw α : Measure (D 1 ℝ)) ∧
        ∫ f, maxJump f ∂(levyExcLaw α : Measure (D 1 ℝ)) = Real.Gamma (1 - 1 / α) * β := by
  refine ⟨existsUnique_bertoinSeries_eq_zero hα, fun β hβ hS => ?_⟩
  have hF : bertoinF α β = 0 := by
    rw [← bertoinSeries_eq_bertoinF hα]
    exact hS
  have hα0 : 0 < α := by linarith
  have hΓ : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one hα0).mpr hα.1))
  have hlint : ∫⁻ f, ENNReal.ofReal (maxJump f) ∂(levyExcLaw α : Measure (D 1 ℝ)) =
      ENNReal.ofReal (Real.Gamma (1 - 1 / α) * β) := by
    rw [lintegral_maxJump_levyExcLaw hα, excursionMeasure_one_lt_excMaxJump hα hβ hF,
      ← ENNReal.ofReal_mul hΓ.le]
  have hnn : 0 ≤ᵐ[(levyExcLaw α : Measure (D 1 ℝ))] maxJump :=
    Eventually.of_forall maxJump_nonneg
  have hmeas : AEStronglyMeasurable maxJump (levyExcLaw α : Measure (D 1 ℝ)) :=
    lipschitzWith_two_maxJump.continuous.aestronglyMeasurable
  have hint : Integrable maxJump (levyExcLaw α : Measure (D 1 ℝ)) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (by rw [hlint]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint,
    ENNReal.toReal_ofReal (mul_nonneg hΓ.le hβ.le)]

end Looptrees.Proofs.Proposition3_10
