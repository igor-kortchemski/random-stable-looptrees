module

public import Looptrees.Defs

/-!
# Proof of Lemma 3.13

Helper declarations for the proof of Lemma 3.13 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The library proves the barrier along the dyadic scales `ε = 2^{-k}` with an exponent `η < 1`
(`ae_eventually_dyadic_looptreeJumpBarrier`). For a general small `ε`, we use the dyadic scale
`δ = 2^{-k}` just below `ε` (`δ < ε ≤ 2δ`) with the smaller exponent `η' = min η 1 / 2`: the
barrier is monotone (larger windows, smaller radius), and each of the three conditions moves in the
right direction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Lemma3_13

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- The jump barrier is monotone: larger left and right windows, smaller radius. -/
theorem isLooptreeJumpBarrier_mono {f : D 1 ℝ} {u T : unitInterval} {l r ρ l' r' ρ' : ℝ}
    (hB : IsLooptreeJumpBarrier f u T l r ρ) (hl : l ≤ l') (hr : r ≤ r') (hρ : ρ' ≤ ρ) :
    IsLooptreeJumpBarrier f u T l' r' ρ' := by
  obtain ⟨v, h1, h2, h3⟩ := hB.exists_lt_leftLim
  exact ⟨by linarith [hB.sub_left_lt], hB.lt_center, hρ.trans_lt hB.radius_lt_coord,
    hρ.trans_lt hB.radius_lt_jump_sub_coord, ⟨v, h1, by linarith, h3⟩⟩

/-- Deterministic step: a barrier at the dyadic scale `δ` (exponent `η'`) gives a barrier at every
scale `ε ∈ (δ, 2δ]` (exponent `η ≥ η'`), as soon as `ε ≤ 1` and `ε^{η - η'} ≤ 1/4`. -/
theorem isLooptreeJumpBarrier_of_dyadic {f : D 1 ℝ} {u T : unitInterval} {α η η' δ ε : ℝ}
    (hα : 1 < α) (hη' : 0 < η') (hη'1 : η' ≤ 1 / 2) (hηη' : η' < η)
    (hδ : 0 < δ) (hδε : δ < ε) (hεδ : ε ≤ 2 * δ) (hε1 : ε ≤ 1)
    (hsmall : ε ^ (η - η') ≤ 1 / 4)
    (hB : IsLooptreeJumpBarrier f u T δ (δ ^ (1 - η')) (δ ^ (1 / α + η'))) :
    IsLooptreeJumpBarrier f u T ε (ε ^ (1 - η)) (ε ^ (1 / α + η)) := by
  have hε : 0 < ε := hδ.trans hδε
  have hα' : 0 < 1 / α := by positivity
  have hα1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; exact hα.le
  refine isLooptreeJumpBarrier_mono hB hδε.le ?_ ?_
  · calc δ ^ (1 - η') ≤ ε ^ (1 - η') :=
          Real.rpow_le_rpow hδ.le hδε.le (by linarith)
      _ ≤ ε ^ (1 - η) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  · have hsplit : ε ^ (1 / α + η) = ε ^ (η - η') * ε ^ (1 / α + η') := by
      rw [← Real.rpow_add hε]; ring_nf
    have h2 : (2 : ℝ) ^ (1 / α + η') ≤ 4 := by
      calc (2 : ℝ) ^ (1 / α + η') ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hpow : ε ^ (1 / α + η') ≤ 4 * δ ^ (1 / α + η') := by
      calc ε ^ (1 / α + η') ≤ (2 * δ) ^ (1 / α + η') :=
            Real.rpow_le_rpow hε.le hεδ (by linarith)
        _ = (2 : ℝ) ^ (1 / α + η') * δ ^ (1 / α + η') := Real.mul_rpow (by norm_num) hδ.le
        _ ≤ 4 * δ ^ (1 / α + η') := by gcongr
    have hpos : 0 ≤ ε ^ (1 / α + η') := Real.rpow_nonneg hε.le _
    rw [hsplit]
    calc ε ^ (η - η') * ε ^ (1 / α + η') ≤ 1 / 4 * (4 * δ ^ (1 / α + η')) := by
          gcongr
      _ = δ ^ (1 / α + η') := by ring

/-- **Lemma 3.13** (all small `ε`, every `η > 0`). -/
theorem main {α η : ℝ} (hα : 1 < α ∧ α < 2) (hη : 0 < η) :
    ∀ᵐ p ∂(levyExcLaw α : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T : unitInterval,
        IsLooptreeJumpBarrier p.1 p.2 T ε (ε ^ (1 - η)) (ε ^ (1 / α + η)) := by
  set η' : ℝ := min η 1 / 2 with hη'def
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 / 2 := by have := min_le_right η 1; linarith
  have hηη' : η' < η := by have := min_le_left η 1; linarith
  have hdy := ae_eventually_dyadic_looptreeJumpBarrier hα ⟨hη'0, by linarith⟩
  -- smallness of `ε ^ (η - η')` near `0`
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ (η - η') < 1 / 4 := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ (η - η')) 0 :=
      Real.continuousAt_rpow_const 0 (η - η') (Or.inr (by linarith))
    have h0 : (0 : ℝ) ^ (η - η') = 0 := Real.zero_rpow (by linarith)
    exact hc.eventually (gt_mem_nhds (by simp only [h0]; norm_num))
  filter_upwards [hdy] with p hp
  obtain ⟨K, hK⟩ := eventually_atTop.mp hp
  have hKpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (2 : ℝ)⁻¹ ^ K ∧ ε ^ (η - η') < 1 / 4 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hKpos))
      (nhdsWithin_le_nhds hsmall)
  filter_upwards [hnear, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : (0 : ℝ) < ε := hε0
  have hK1 : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε1 : ε ≤ 1 := (hε.1.trans_le hK1).le
  obtain ⟨n, hn1, hn2⟩ :=
    exists_nat_pow_near_of_lt_one hε0 hε1 (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hkK : K ≤ n + 1 := by
    by_contra h
    push Not at h
    have : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
    linarith [hε.1]
  obtain ⟨T, hT⟩ := hK (n + 1) hkK
  refine ⟨T, isLooptreeJumpBarrier_of_dyadic hα.1 hη'0 hη'1 hηη' (by positivity) hn1 ?_ hε1
    hε.2.le hT⟩
  rw [pow_succ]
  linarith

end Looptrees.Proofs.Lemma3_13
