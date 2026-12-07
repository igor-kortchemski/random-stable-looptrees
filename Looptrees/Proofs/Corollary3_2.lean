module

public import Looptrees.Defs
import Looptrees.Proofs.Proposition3_1Aux

/-!
# Proof of Corollary 3.2

Helper declarations for the proof of Corollary 3.2 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Corollary3_2

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

open Looptrees.Proofs.Proposition3_1

private theorem mem_twoSidedSplitEvent_iff_ladder (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
        a ≤ descentCoord (twoSidedPath p) s 0 ∧
        a ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
          descentCoord (twoSidedPath p) s 0) ↔
      p.2 ∈ ladderTimeSplitEvent ε.toNNReal a := by
  constructor
  · rintro ⟨s, ⟨hsε, hs0⟩, hdesc, ha1, ha2⟩
    have hpos : 0 < descentCoord (twoSidedPath p) s 0 := ha.trans_le ha1
    have hsneg : s < 0 := neg_of_descentCoord_pos p h1 h2 hs0 hpos
    let u : ℝ≥0 := (-s).toNNReal
    have hu0 : 0 < u := Real.toNNReal_pos.mpr (neg_pos.mpr hsneg)
    have huT : u ≤ ε.toNNReal :=
      Real.toNNReal_le_toNNReal (by linarith)
    have hsu : -(u : ℝ) = s := by
      rw [Real.coe_toNNReal (-s) (by linarith), neg_neg]
    rw [← hsu] at hdesc hpos ha1 ha2
    have hrec : u ∈ recordJumpSet p.2 :=
      (descent_neg_iff_mem_recordJumpSet p h1 h2 u).mp ⟨hdesc, hpos⟩
    have hcj := descentCoord_and_jump_neg_of_pos p h1 h2 hu0
    have hcoord : descentCoord (twoSidedPath p) (-(u : ℝ)) 0 =
        supremumRecordIncrement p.2 u := by
      rw [hcj.1, supremumRecordIncrement, supRunning_eq_eval_of_mem_recordJumpSet hrec]
    rw [hcoord] at ha1 ha2
    rw [hcj.2] at ha2
    exact ⟨u, huT, hrec, ha1, ha2⟩
  · rintro ⟨u, huT, hrec, ha1, ha2⟩
    have hu0 : 0 < u := pos_of_mem_recordJumpSet hrec
    have hd := (descent_neg_iff_mem_recordJumpSet p h1 h2 u).mpr hrec
    have hcj := descentCoord_and_jump_neg_of_pos p h1 h2 hu0
    have hcoord : descentCoord (twoSidedPath p) (-(u : ℝ)) 0 =
        supremumRecordIncrement p.2 u := by
      rw [hcj.1, supremumRecordIncrement, supRunning_eq_eval_of_mem_recordJumpSet hrec]
    have huε : (u : ℝ) ≤ ε := by
      have hle : (u : ℝ) ≤ (ε.toNNReal : ℝ) := by exact_mod_cast huT
      rwa [Real.coe_toNNReal ε hε.le] at hle
    refine ⟨-(u : ℝ), ⟨neg_le_neg huε, neg_nonpos.mpr u.2⟩, hd.1, ?_, ?_⟩
    · rwa [hcoord]
    · rwa [hcoord, hcj.2]

/-- **Corollary 3.2**. -/
theorem main {α η : ℝ} (hα : 1 < α ∧ α < 2) (hη : 0 < η) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ ε : ℝ, 0 < ε →
      (twoSidedStableLaw α).real {p | ∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
        ε ^ (1 / α + η) ≤ descentCoord (twoSidedPath p) s 0 ∧
        ε ^ (1 / α + η) ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
          descentCoord (twoSidedPath p) s 0}ᶜ ≤ C * ε ^ γ := by
  obtain ⟨C, hC, hbound⟩ := measure_descentSplit_compl_le hα hη
  let γ : ℝ := descentSplitExponent α η
  have hγ : 0 < γ := div_pos (mul_pos hη (sub_pos.mpr hα.1)) (by norm_num)
  refine ⟨max C 1, γ, lt_max_of_lt_left hC, hγ, ?_⟩
  intro ε hε
  let P : Measure DLoc := stableLocalLaw α
  have : IsProbabilityMeasure (twoSidedStableLaw α) := by
    unfold twoSidedStableLaw
    infer_instance
  by_cases hε1 : ε ≤ 1
  · let T : ℝ≥0 := ε.toNNReal
    have hT0 : 0 < T := Real.toNNReal_pos.mpr hε
    have hT1 : T ≤ 1 := Real.toNNReal_le_one.mpr hε1
    have hTcoe : (T : ℝ) = ε := Real.coe_toNNReal ε hε.le
    let a : ℝ := ε ^ (1 / α + η)
    have ha : 0 < a := Real.rpow_pos_of_pos hε _
    have hae : ({p : DLoc × DLoc | ∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
        a ≤ descentCoord (twoSidedPath p) s 0 ∧
        a ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
          descentCoord (twoSidedPath p) s 0}ᶜ : Set (DLoc × DLoc)) =ᵐ[twoSidedStableLaw α]
        univ ×ˢ (ladderTimeSplitEvent T a)ᶜ := by
      filter_upwards [ae_eval_zero_twoSidedStableLaw ⟨hα.1, hα.2.le⟩] with p hp
      apply propext
      simp only [mem_compl_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and, T]
      exact (mem_twoSidedSplitEvent_iff_ladder p hp.1 hp.2 hε ha).not
    have hmeas : (twoSidedStableLaw α)
        {p : DLoc × DLoc | ∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
          a ≤ descentCoord (twoSidedPath p) s 0 ∧
          a ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
            descentCoord (twoSidedPath p) s 0}ᶜ =
        P (localDescentSplitEvent T a)ᶜ := by
      rw [measure_congr hae]
      change (P.prod P) (univ ×ˢ (ladderTimeSplitEvent T a)ᶜ) = _
      rw [Measure.prod_prod, measure_univ, one_mul,
        measure_descentSplit_compl_eq_ladder hα T a ha]
    have hreal : (twoSidedStableLaw α).real
        {p : DLoc × DLoc | ∃ s ∈ Icc (-ε) 0, DescentPrec (twoSidedPath p) s 0 ∧
          a ≤ descentCoord (twoSidedPath p) s 0 ∧
          a ≤ (twoSidedPath p s - Function.leftLim (twoSidedPath p) s) -
            descentCoord (twoSidedPath p) s 0}ᶜ =
        P.real (localDescentSplitEvent T a)ᶜ :=
      congrArg ENNReal.toReal hmeas
    rw [hreal]
    have hb := hbound T hT0 hT1
    rw [hTcoe] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hε.le γ))
  · have h1ε : 1 ≤ ε := (lt_of_not_ge hε1).le
    calc
      (twoSidedStableLaw α).real _ ≤ (twoSidedStableLaw α).real univ :=
        measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 1 * ε ^ γ := by
        rw [one_mul]
        exact Real.one_le_rpow h1ε hγ.le
      _ ≤ max C 1 * ε ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_right C 1) (Real.rpow_nonneg hε.le γ)

end Looptrees.Proofs.Corollary3_2
