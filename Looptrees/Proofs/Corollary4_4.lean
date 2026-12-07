module

public import Looptrees.Defs

/-!
# Proof of Corollary 4.4

Helper declarations for the proof of Corollary 4.4 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The library proves the segment property for the law `bundledLevyExcLaw` on bundled excursions;
since the subtype inclusion is a measurable embedding, the almost sure property transfers back
to `levyExcLaw`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Corollary4_4

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

theorem main {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      ∀ x y : CodedLooptree ⟨f, hf⟩, ∃ γ : ℝ → CodedLooptree ⟨f, hf⟩,
        γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc 0 (dist x y), dist (γ a) (γ b) = |a - b| := by
  have hb := ae_exists_isSegment_codedLooptree hα
  have hemb : MeasurableEmbedding (Subtype.val : LoopExcursion → D 1 ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_isLoopExcursion
  rw [← map_val_bundledLevyExcLaw hα, hemb.ae_map_iff]
  filter_upwards [hb] with e he
  exact ⟨e.2, he⟩

end Looptrees.Proofs.Corollary4_4
