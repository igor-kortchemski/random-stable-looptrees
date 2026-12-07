module

public import Looptrees.Defs

/-!
# Proof of Lemma 3.12

Helper declarations for the proof of Lemma 3.12 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The proof is the one of the library's private `uniformly_bounded_stableDensity`
(`BGW.Looptrees.LooptreeBrownianLimit`, Apache-2.0, same author), ported here: the density is
bounded by the Fourier inversion integral of the characteristic function, which is dominated
uniformly in `α ∈ [3/2, 2]` by an integrable function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Lemma3_12

theorem uniformly_bounded_stableDensity :
    ∃ M : ℝ, ∀ θ ∈ Icc (3 / 2 : ℝ) 2, ∀ x, Scalar.stableDensity θ x ≤ M := by
  let θ₀ : ℝ := 3 / 2
  let G (u : ℝ) := ‖Scalar.stableCF θ₀ u‖ +
    (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u
  have h₀ : 1 < θ₀ ∧ θ₀ ≤ 2 := by norm_num [θ₀]
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) :=
    integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne
  have hG : Integrable G :=
    (Scalar.integrable_stableCF h₀).norm.add (hI.integrable_indicator measurableSet_Icc)
  refine ⟨(1 / (2 * Real.pi)) * ∫ u, G u, ?_⟩
  intro θ hθ x
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨by linarith [hθ.1], hθ.2⟩
  refine (le_abs_self _).trans ((Scalar.abs_stableDensity_le x).trans ?_)
  refine mul_le_mul_of_nonneg_left
    (integral_mono (Scalar.integrable_stableCF hθ').norm hG fun u => ?_) (by positivity)
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact (Scalar.norm_stableCF_le_one hθ' u).trans (by
      simp only [G, indicator_of_mem hu]
      linarith [norm_nonneg (Scalar.stableCF θ₀ u)])
  have habs : 1 ≤ |u| := by
    by_contra! h
    exact hu ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  simp only [G, indicator_of_notMem hu, add_zero]
  rw [Scalar.norm_stableCF (by linarith [hθ'.1]), Scalar.norm_stableCF (by norm_num [θ₀])]
  apply Real.exp_le_exp.mpr
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * θ₀ / 2 by dsimp [θ₀]; positivity)
    (show Real.pi * θ / 2 ≤ Real.pi by nlinarith [Real.pi_pos, hθ.2])
    (show Real.pi * θ₀ / 2 ≤ Real.pi * θ / 2 by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.1 Real.pi_pos.le)
        (by norm_num))
  exact (mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg (abs_nonneg _) _)).trans
    (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le habs hθ.1)
      (Scalar.cos_pi_mul_div_two_neg h₀).le)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Ioc (3 / 2 : ℝ) 2, ∀ x : ℝ, Scalar.stableDensity α x ≤ C := by
  obtain ⟨M, hM⟩ := uniformly_bounded_stableDensity
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun α hα x => ?_⟩
  exact (hM α ⟨hα.1.le, hα.2⟩ x).trans (le_max_left _ _)

end Looptrees.Proofs.Lemma3_12
