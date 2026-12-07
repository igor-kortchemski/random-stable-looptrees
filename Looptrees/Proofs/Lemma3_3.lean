module

public import Looptrees.Defs

/-!
# Proof of Lemma 3.3

Helper declarations for the proof of Lemma 3.3 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The library's `ae_exhausts` sums the real-indexed residuals `ancestralResidual f t`, supported
in `(0,t]`; the frozen form sums over `s : ℝ≥0` the indicator of `s ≼ t`. The two sums agree
through the injection `ℝ≥0 → ℝ`, the term `s = 0` vanishing because `0` is a continuity point
(`X_{0-} = X_0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Lemma3_3

theorem leftLim_zero (f : DLoc) : Function.leftLim f.1 (0 : ℝ≥0) = f.1 0 :=
  leftLim_eq_of_isBot isBot_zero

theorem main {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(stableLocalLaw α : Measure DLoc), ∀ t : ℝ≥0,
      HasSum (fun s : ℝ≥0 =>
          if s ≤ t ∧ Function.leftLim f.1 s ≤ futureInf f t s then
            futureInf f t s - Function.leftLim f.1 s else 0)
        (f.1 t - futureInf f t 0) := by
  filter_upwards [Exhaustion.ae_exhausts hα] with f hf t
  have h := hf t
  unfold Exhaustion.ExhaustsAt at h
  rw [← NNReal.coe_injective.hasSum_iff (f := Exhaustion.ancestralResidual f t)
    (fun x hx => ?_)] at h
  · convert h using 2 with s
    simp only [Function.comp, Exhaustion.ancestralResidual, Exhaustion.Ancestral,
      Real.toNNReal_coe]
    by_cases hs : s = 0
    · subst hs
      have h0 : futureInf f t 0 ≤ f.1 0 :=
        futureInf_le_eval f t 0 0 ⟨min_le_left _ _, zero_le⟩
      simp only [NNReal.coe_zero, lt_self_iff_false, false_and, ite_false, leftLim_zero]
      split_ifs with hc
      · exact sub_eq_zero.mpr (le_antisymm h0 hc.2)
      · rfl
    · have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
      have : (s : ℝ) ≤ (t : ℝ) ↔ s ≤ t := NNReal.coe_le_coe
      simp only [hs', true_and, this, and_self_left]
  · apply Exhaustion.ancestralResidual_off_window
    rintro ⟨h1, -⟩
    exact hx ⟨⟨x, h1.le⟩, rfl⟩

end Looptrees.Proofs.Lemma3_3
