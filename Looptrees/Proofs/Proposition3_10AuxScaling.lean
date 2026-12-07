module

public import Looptrees.Proofs.Proposition3_10AuxExcursion
public import BGW.StableTrees.UnitExcursionLawMixture
public import BGW.StableTrees.UnitExcursionLawRectangles
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proposition 3.10: scaling

The Itô measure is the mixture `n = ∫ n_(u) ρ(u) du` of the laws `n_(u)` of the excursions of
lifetime `u`, with `ρ(u) = (1/α)/Γ(1-1/α) u^{-1-1/α}`, and `Δ*` scales as `u^{1/α}` under
`n_(u)`. Hence `n(Δ* > 1) = E[Δ*(X^exc)] / Γ(1-1/α)`, that is
`E[Δ*(X^exc)] = Γ(1-1/α) n(Δ* > 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees

namespace Looptrees.Proofs.Proposition3_10

theorem maxJump_nonneg {T : ℝ} (f : D T ℝ) : 0 ≤ maxJump f :=
  Real.iSup_nonneg fun _ => le_max_right _ _

/-- Scaling of the largest jump: `Δ*(S_c e) = c^{1/θ} Δ*(e)`. -/
theorem excMaxJump_excursionScale (θ : ℝ) (c : Ioi (0 : ℝ)) (e : Excursion) :
    excMaxJump θ (excursionScale θ c e) = (c : ℝ) ^ (1 / θ) * excMaxJump θ e := by
  unfold excMaxJump
  rw [normalizeExc_excursionScale, excursionScale_lifetime,
    Real.mul_rpow c.2.le (NNReal.coe_nonneg _)]
  ring

/-- Under the unit excursion law, `Δ*(e)` is the largest jump of `e` on `[0,1]`. -/
theorem ae_excMaxJump_unitExcursionLaw {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ e ∂(unitExcursionLaw α : Measure Excursion),
      excMaxJump α e = maxJump (excursionRestrict 1 e) := by
  filter_upwards [ae_lifetime_unitExcursionLaw ⟨hα.1, hα.2.le⟩] with e he
  have hnorm : normalizeExc α e = e := by
    have hc : (⟨((e.lifetime : ℝ≥0) : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 e.lifetime_pos)⟩ :
        Ioi (0 : ℝ)) = ⟨1, mem_Ioi.2 one_pos⟩ := Subtype.ext (by simp [he])
    unfold normalizeExc
    rw [hc, excursionScale_one]
  unfold excMaxJump
  rw [hnorm, he]
  simp

/-- `∫_{u > 0} 1{1 < u^{1/α} j} ρ(u) du = j / Γ(1-1/α)` (zero when `j ≤ 0`). -/
theorem lintegral_lifetimeDensity_indicator {α : ℝ} (hα : 1 < α ∧ α < 2) (j : ℝ) :
    ∫⁻ u : Ioi (0 : ℝ), (if 1 < (u : ℝ) ^ (1 / α) * j then lifetimeDensity α u else 0)
      ∂volIoi = ENNReal.ofReal (j / Real.Gamma (1 - 1 / α)) := by
  have hα0 : 0 < α := by linarith
  have hΓ : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one hα0).mpr hα.1))
  have h1 : ∫⁻ u : Ioi (0 : ℝ), (if 1 < (u : ℝ) ^ (1 / α) * j then lifetimeDensity α u else 0)
      ∂volIoi = ∫⁻ x in Ioi (0 : ℝ),
        (if 1 < x ^ (1 / α) * j then lifetimeDensity α x else 0) := by
    rw [volIoi, lintegral_subtype_comap measurableSet_Ioi
      (fun x : ℝ => if 1 < x ^ (1 / α) * j then lifetimeDensity α x else 0)]
  rw [h1]
  rcases le_or_gt j 0 with hj | hj
  · have hzero : ∀ x ∈ Ioi (0 : ℝ),
        (if 1 < x ^ (1 / α) * j then lifetimeDensity α x else 0) = 0 := by
      intro x hx
      rw [ite_eq_right]
      have : x ^ (1 / α) * j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.le _) hj
      linarith
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hj hΓ.le)]
  · set a : ℝ := j⁻¹ ^ α with ha_def
    have ha : 0 < a := Real.rpow_pos_of_pos (inv_pos.mpr hj) α
    have hiff : ∀ x ∈ Ioi (0 : ℝ), (1 < x ^ (1 / α) * j ↔ a < x) := by
      intro x hx
      rw [← div_lt_iff₀ hj, one_div j, one_div α,
        Real.lt_rpow_inv_iff_of_pos (inv_nonneg.mpr hj.le) hx.le hα0]
    have h2 : ∀ x ∈ Ioi (0 : ℝ),
        (if 1 < x ^ (1 / α) * j then lifetimeDensity α x else 0) =
          (Ioi a).indicator (fun x => lifetimeDensity α x) x := by
      intro x hx
      by_cases hax : a < x
      · rw [ite_eq_left ((hiff x hx).mpr hax), indicator_of_mem (show x ∈ Ioi a from hax)]
      · rw [ite_eq_right (fun h => hax ((hiff x hx).mp h)),
          indicator_of_notMem (show x ∉ Ioi a from hax)]
    rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ha.le]
    have hint : IntegrableOn (fun x : ℝ => (1 / α) / Real.Gamma (1 - 1 / α) *
        x ^ (-1 - 1 / α)) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by have : 0 < 1 / α := by positivity
                                       linarith) ha).const_mul _
    unfold lifetimeDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := ha.trans hx
      positivity)]
    congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by
      have : 0 < 1 / α := by positivity
      linarith) ha]
    have hpow : a ^ (-1 - 1 / α + 1) = j := by
      rw [show -1 - 1 / α + 1 = -(1 / α) by ring, ha_def, ← Real.rpow_mul (inv_nonneg.mpr hj.le),
        show α * -(1 / α) = -1 by field_simp, Real.rpow_neg_one, inv_inv]
    rw [hpow, show -1 - 1 / α + 1 = -(1 / α) by ring]
    field_simp

/-- **Scaling**: `E[Δ*(X^exc)] = Γ(1-1/α) n(Δ* > 1)`. -/
theorem lintegral_maxJump_levyExcLaw {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∫⁻ f, ENNReal.ofReal (maxJump f) ∂(levyExcLaw α : Measure (D 1 ℝ)) =
      ENNReal.ofReal (Real.Gamma (1 - 1 / α)) *
        excursionMeasure α {e | 1 < excMaxJump α e} := by
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  have hα0 : 0 < α := by linarith
  have hΓ : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one hα0).mpr hα.1))
  let U : Measure Excursion := unitExcursionLaw α
  let J : Excursion → ℝ := fun e => maxJump (excursionRestrict 1 e)
  have hJ : Measurable J :=
    lipschitzWith_two_maxJump.continuous.measurable.comp (measurable_excursionRestrict 1)
  have hlaw : (levyExcLaw α : Measure (D 1 ℝ)) = U.map (excursionRestrict 1) := rfl
  have hX : ∫⁻ f, ENNReal.ofReal (maxJump f) ∂(levyExcLaw α : Measure (D 1 ℝ)) =
      ∫⁻ e, ENNReal.ofReal (J e) ∂U := by
    rw [hlaw]
    exact lintegral_map (f := fun g => ENNReal.ofReal (maxJump g))
      (ENNReal.measurable_ofReal.comp lipschitzWith_two_maxJump.continuous.measurable)
      (measurable_excursionRestrict 1)
  set B : Set Excursion := {e | 1 < excMaxJump α e} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_excMaxJump α)
  -- the mixture
  have hmix := lintegral_excursionMeasure_eq_mixture hα' (measurable_one.indicator hBm)
  rw [lintegral_indicator_one hBm] at hmix
  let K : Ioi (0 : ℝ) × Excursion → ℝ≥0∞ := fun p =>
    if 1 < (p.1 : ℝ) ^ (1 / α) * J p.2 then lifetimeDensity α p.1 else 0
  have hK : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_const
      ((((measurable_subtype_coe.comp measurable_fst).pow_const _)).mul
        (hJ.comp measurable_snd))) ((measurable_lifetimeDensity α).comp measurable_fst)
      measurable_const
  have hinner : ∀ u : Ioi (0 : ℝ),
      (∫⁻ e, B.indicator 1 e ∂(excursionAt α u)) * lifetimeDensity α u = ∫⁻ e, K (u, e) ∂U := by
    intro u
    rw [lintegral_indicator_one hBm, excursionAt, Measure.map_apply
      (measurable_excursionScale α u) hBm]
    have hset : excursionScale α u ⁻¹' B =ᵐ[U] {e | 1 < (u : ℝ) ^ (1 / α) * J e} := by
      filter_upwards [ae_excMaxJump_unitExcursionLaw hα] with e he
      change (1 < excMaxJump α (excursionScale α u e)) = (1 < (u : ℝ) ^ (1 / α) * J e)
      rw [excMaxJump_excursionScale, he]
    rw [measure_congr hset]
    have hS : MeasurableSet {e | 1 < (u : ℝ) ^ (1 / α) * J e} :=
      measurableSet_lt measurable_const (measurable_const.mul hJ)
    rw [show (fun e => K (u, e)) = {e | 1 < (u : ℝ) ^ (1 / α) * J e}.indicator
      (fun _ => lifetimeDensity α u) from funext fun e => by
        simp only [K, indicator, mem_ofPred_eq]]
    rw [lintegral_indicator_const hS, mul_comm]
  simp only [hinner] at hmix
  have := sigmaFinite_volIoi
  have hsw : Measurable (Function.uncurry fun (u : Ioi (0 : ℝ)) (e : Excursion) => K (u, e)) :=
    hK
  rw [lintegral_lintegral_swap hsw.aemeasurable] at hmix
  simp only [K] at hmix
  simp only [lintegral_lifetimeDensity_indicator hα] at hmix
  have hdiv : ∀ e, ENNReal.ofReal (J e / Real.Gamma (1 - 1 / α)) =
      ENNReal.ofReal (J e) * ENNReal.ofReal (Real.Gamma (1 - 1 / α))⁻¹ := by
    intro e
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (maxJump_nonneg _),
      ENNReal.ofReal_inv_of_pos hΓ]
  simp only [hdiv] at hmix
  have hJm : Measurable fun e => ENNReal.ofReal (J e) := ENNReal.measurable_ofReal.comp hJ
  rw [lintegral_mul_const _ hJm] at hmix
  rw [hX, hmix, mul_comm, mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le),
    inv_mul_cancel₀ hΓ.ne', ENNReal.ofReal_one, mul_one]

end Looptrees.Proofs.Proposition3_10
