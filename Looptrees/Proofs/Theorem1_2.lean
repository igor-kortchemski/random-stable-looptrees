module

public import Looptrees.Defs

/-!
# Proof of Theorem 1.2

Helper declarations for the proof of Theorem 1.2 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

Part (ii) is the library's `tendsto_looptreeLaw_at_two`, whose limit is rewritten through the
Brownian identification `excLaw_two_map_snd`, `levyExcLaw_two`; the map `continuousPath` is only
almost surely measurable, and this is handled through the closed embedding `ofContinuous`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set GromovHausdorff
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Theorem1_2

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

theorem continuousPath_ofContinuous (g : C(unitInterval, ℝ)) :
    Looptrees.continuousPath (ofContinuous (T := 1) g) = g := by
  have h : Continuous (fun t : unitInterval => (ofContinuous (T := 1) g) t) := g.continuous
  unfold Looptrees.continuousPath
  simp only [h, ↓reduceDIte]
  rfl

theorem measurable_half :
    Measurable (fun g : C(unitInterval, ℝ) =>
      toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • g))) :=
  (BGW.ContinuumTrees.Coding.lipschitzWith_two_toGHSpace.continuous.comp
    (continuous_id.const_smul (1 / 2 : ℝ))).measurable

theorem main :
    Tendsto looptreeLaw (𝓝[<] (2 : ℝ))
      (𝓝 ((levyExcLaw 2).map (fun f =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • continuousPath f))))) := by
  have key : ((levyExcLaw 2).map (fun f =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • Looptrees.continuousPath f)))) =
      ((excLaw 2).map (fun p =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • p.2)))) := by
    apply Subtype.ext
    change Measure.map _ (levyExcLaw 2 : Measure (D 1 ℝ)) =
      Measure.map _ (excLaw 2 : Measure (D 1 ℝ × C(unitInterval, ℝ)))
    have hs : Measurable (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e) :=
      (continuous_id.const_smul (Real.sqrt 2)).measurable
    have hemb : MeasurableEmbedding (ofContinuous (T := 1) (E := ℝ)) :=
      (isClosedEmbedding_ofContinuous (T := 1) (E := ℝ)).measurableEmbedding
    have hcomp : ((fun f : D 1 ℝ =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • Looptrees.continuousPath f))) ∘
          ofContinuous (T := 1) (E := ℝ)) = fun g : C(unitInterval, ℝ) =>
          toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • g)) := by
      funext g
      simp only [Function.comp]
      rw [show Looptrees.continuousPath (ofContinuous (T := 1) g) = g from
        continuousPath_ofContinuous g]
    have hF : AEMeasurable (fun f : D 1 ℝ =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • Looptrees.continuousPath f)))
        (Measure.map (ofContinuous (T := 1) (E := ℝ))
          (Measure.map (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e)
            (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)))) := by
      rw [hemb.aemeasurable_map_iff, hcomp]
      exact measurable_half.aemeasurable
    have hL : (levyExcLaw 2 : Measure (D 1 ℝ)) =
        Measure.map (ofContinuous (T := 1) (E := ℝ))
          (Measure.map (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e)
            (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ))) := by
      rw [BrownianIdentification.levyExcLaw_two,
        Measure.map_map measurable_ofContinuous hs]
      rfl
    rw [hL, AEMeasurable.map_map_of_aemeasurable hF hemb.measurable.aemeasurable]
    have hR : (Measure.map (fun p : D 1 ℝ × C(unitInterval, ℝ) =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • p.2)))
          (excLaw 2 : Measure (D 1 ℝ × C(unitInterval, ℝ)))) =
        Measure.map (fun g : C(unitInterval, ℝ) =>
          toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • g)))
          (Measure.map Prod.snd (excLaw 2 : Measure (D 1 ℝ × C(unitInterval, ℝ)))) := by
      rw [Measure.map_map measurable_half measurable_snd]
      rfl
    rw [hR]
    have h2 := congrArg (fun μ : ProbabilityMeasure C(unitInterval, ℝ) =>
      (μ : Measure C(unitInterval, ℝ))) BrownianIdentification.excLaw_two_map_snd
    simp only [ProbabilityMeasure.toMeasure_map] at h2
    rw [h2, Measure.map_map measurable_half hs]
    rw [hcomp, Measure.map_map measurable_half hs]
  rw [key]
  exact tendsto_looptreeLaw_at_two

end Looptrees.Proofs.Theorem1_2
