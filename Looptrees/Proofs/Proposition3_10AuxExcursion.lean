module

public import Looptrees.Proofs.Proposition3_10AuxCompensation
public import BGW.StableTrees.MarkedExcursionsSupport
public import BGW.StableTrees.MarkedExcursionsMeasurable
public import BGW.StableTrees.StableExcursionSupport
public import BGW.StableTrees.ExcursionMeasureLaplace
public import BGW.StableTrees.UnitExcursionDensityTransfer
public import BGW.Skorokhod.Jump

/-!
# Proposition 3.10: the excursion measure of a large jump

For an excursion `e` of lifetime `ζ`, `Δ*(e) = ζ^{1/α} Δ*(e_norm)` is its largest jump. Almost
surely, no excursion of `X - I` above the running infimum started at a local-time level
`x ∈ (0,1]` has a jump larger than one iff `T₁ < δ` (`T₁` the first passage below `-1`, `δ` the
first jump larger than one). The Poisson structure of the excursions (Itô) then gives
`P(T₁ < δ) = exp(-n(Δ* > 1))`, and with `P(T₁ < δ) = e^{-β}` we get `n(Δ* > 1) = β`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees

namespace Looptrees.Proofs.Proposition3_10

/-! ## The largest jump of an excursion -/

/-- The largest jump of an excursion, `ζ^{1/θ} · Δ*(normalized excursion on [0,1])`. -/
noncomputable def excMaxJump (θ : ℝ) (e : Excursion) : ℝ :=
  (e.lifetime : ℝ) ^ (1 / θ) * maxJump (excursionRestrict 1 (normalizeExc θ e))

theorem measurable_excMaxJump (θ : ℝ) : Measurable (excMaxJump θ) :=
  (measurable_excursion_lifetime.coe_nnreal_real.pow_const _).mul
    (lipschitzWith_two_maxJump.continuous.measurable.comp
      ((measurable_excursionRestrict 1).comp (measurable_normalizeExc θ)))

theorem lt_maxJump_excursionRestrict_iff (E : Excursion) {y : ℝ} (hy : 0 ≤ y) :
    y < maxJump (excursionRestrict 1 E) ↔
      ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ y < physicalJumpSize E.path s := by
  unfold maxJump
  have : Nonempty (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) := ⟨⟨0, le_rfl, by simp⟩⟩
  rw [lt_ciSup_iff (bddAbove_maxJump _)]
  constructor
  · rintro ⟨t, ht⟩
    let s : ℝ≥0 := ⟨t.1, t.2.1⟩
    have hs1 : s ≤ 1 := by
      change (t.1 : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
      exact t.2.2
    have ht_eq : t = ⟨(s : ℝ), s.2, hs1⟩ := Subtype.ext rfl
    by_cases hs0 : s = 0
    · exfalso
      have hbot : IsBot t := by
        intro u
        change (t : ℝ) ≤ u
        have : (t : ℝ) = 0 := congrArg Subtype.val hs0
        rw [this]
        exact u.2.1
      rw [leftLim_eq_of_isBot hbot, sub_self, max_self] at ht
      linarith
    · have hpos : 0 < s := pos_iff_ne_zero.mpr hs0
      rw [ht_eq, leftLim_excursionRestrict 1 s hpos hs1 E] at ht
      refine ⟨s, hpos, hs1, ?_⟩
      rcases lt_max_iff.mp ht with h | h
      · exact h
      · linarith
  · rintro ⟨s, hs0, hs1, hj⟩
    refine ⟨⟨(s : ℝ), s.2, by exact_mod_cast hs1⟩, ?_⟩
    rw [leftLim_excursionRestrict 1 s hs0 hs1 E]
    exact lt_max_of_lt_left hj

theorem physicalJumpSize_normalizeExc (θ : ℝ) (e : Excursion) {s : ℝ≥0} (hs : 0 < s) :
    physicalJumpSize (normalizeExc θ e).path s =
      ((e.lifetime : ℝ)⁻¹) ^ (1 / θ) * physicalJumpSize e.path (e.lifetime * s) := by
  set ζ := e.lifetime with hζdef
  have hζ : 0 < ζ := e.lifetime_pos
  set c : ℝ := ((ζ : ℝ)⁻¹) ^ (1 / θ) with hc
  have hinv : (((ζ : ℝ)⁻¹).toNNReal) = ζ⁻¹ := by rw [← NNReal.coe_inv, Real.toNNReal_coe]
  have hpath : ∀ v : ℝ≥0, (normalizeExc θ e).path.1 v = c * e.path.1 (ζ * v) := by
    intro v
    change ((ζ : ℝ)⁻¹) ^ (1 / θ) * e.path.1 (v / (((ζ : ℝ)⁻¹).toNNReal)) = _
    rw [hinv, div_inv_eq_mul, mul_comm v ζ]
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hleft : Function.leftLim (normalizeExc θ e).path.1 s =
      c * Function.leftLim e.path.1 (ζ * s) := by
    apply leftLim_eq_of_tendsto
    have hclock : Tendsto (fun v : ℝ≥0 => ζ * v) (𝓝[<] s) (𝓝[<] (ζ * s)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact mul_lt_mul_of_pos_left hv hζ
    have := ((e.path.2.tendsto_nhdsLT_leftLim (ζ * s)).comp hclock).const_mul c
    refine this.congr' ?_
    filter_upwards with v
    simp only [Function.comp_apply, hpath]
  unfold physicalJumpSize
  rw [hpath, hleft]
  ring

/-- `Δ*(e) > 1` iff the path of `e` has a jump larger than one in `(0, ζ]`. -/
theorem one_lt_excMaxJump_iff (θ : ℝ) (e : Excursion) :
    1 < excMaxJump θ e ↔
      ∃ t : ℝ≥0, 0 < t ∧ t ≤ e.lifetime ∧ 1 < physicalJumpSize e.path t := by
  set ζ := e.lifetime with hζdef
  have hζ : 0 < ζ := e.lifetime_pos
  have hζr : (0 : ℝ) < ζ := hζ
  set c : ℝ := ((ζ : ℝ)⁻¹) ^ (1 / θ) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hζr) _
  have hprod : (ζ : ℝ) ^ (1 / θ) * c = 1 := by
    rw [hcdef, ← Real.mul_rpow hζr.le (inv_nonneg.mpr hζr.le), mul_inv_cancel₀ hζr.ne',
      Real.one_rpow]
  have hstep : 1 < excMaxJump θ e ↔ c < maxJump (excursionRestrict 1 (normalizeExc θ e)) := by
    unfold excMaxJump
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h hc
      rwa [mul_one, ← mul_assoc, mul_comm c, hprod, one_mul] at this
    · intro h
      have := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hζr (1 / θ))
      rwa [hprod] at this
  rw [hstep, lt_maxJump_excursionRestrict_iff _ hc.le]
  constructor
  · rintro ⟨s, hs0, hs1, hj⟩
    rw [physicalJumpSize_normalizeExc θ e hs0] at hj
    refine ⟨ζ * s, mul_pos hζ hs0, ?_, (lt_mul_iff_one_lt_right hc).mp hj⟩
    calc ζ * s ≤ ζ * 1 := mul_le_mul_of_nonneg_left hs1 ζ.2
      _ = ζ := mul_one ζ
  · rintro ⟨t, ht0, htζ, hj⟩
    refine ⟨t / ζ, div_pos ht0 hζ, (div_le_one hζ).mpr htζ, ?_⟩
    rw [physicalJumpSize_normalizeExc θ e (div_pos ht0 hζ)]
    have : ζ * (t / ζ) = t := by field_simp
    rw [this]
    exact (lt_mul_iff_one_lt_right hc).mpr hj

theorem physicalJumpSize_excursionCut {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f) {t : ℝ≥0}
    (ht0 : 0 < t) (htd : g + t < d) :
    physicalJumpSize (excursionCut g d f).path t = physicalJumpSize f (g + t) := by
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hleft : Function.leftLim (excursionCut g d f).path.1 t =
      Function.leftLim f.1 (g + t) - f.1 g := by
    apply leftLim_eq_of_tendsto
    have hclock : Tendsto (fun v : ℝ≥0 => g + v) (𝓝[<] t) (𝓝[<] (g + t)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.add continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact (add_lt_add_iff_left g).mpr hv
    have := ((f.2.tendsto_nhdsLT_leftLim (g + t)).comp hclock).sub_const (f.1 g)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [Function.comp_apply]
    rw [excursionCut_eval h, min_eq_left]
    exact ((add_lt_add_iff_left g).mpr (show v < t from hv)).le.trans htd.le
  unfold physicalJumpSize
  rw [excursionCut_eval h, min_eq_left htd.le, hleft]
  ring

theorem physicalJumpSize_lifetime_nonpos (e : Excursion) :
    physicalJumpSize e.path e.lifetime ≤ 0 := by
  have : NeBot (𝓝[<] e.lifetime) := nhdsLT_neBot_of_exists_lt ⟨0, e.lifetime_pos⟩
  have h0 : 0 ≤ Function.leftLim e.path.1 e.lifetime :=
    ge_of_tendsto (e.path.2.tendsto_nhdsLT_leftLim _) (Eventually.of_forall fun v => e.2.2.1 v)
  unfold physicalJumpSize
  rw [excursion_path_zero_at_lifetime]
  linarith

/-- For a valid cut, `Δ* > 1` iff the host path jumps by more than one strictly inside the cut. -/
theorem one_lt_excMaxJump_excursionCut_iff (θ : ℝ) {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f) :
    1 < excMaxJump θ (excursionCut g d f) ↔
      ∃ u : ℝ≥0, g < u ∧ u < d ∧ 1 < physicalJumpSize f u := by
  rw [one_lt_excMaxJump_iff, excursionCut_lifetime h]
  constructor
  · rintro ⟨t, ht0, htζ, hj⟩
    rcases htζ.lt_or_eq with hlt | heq
    · have hgt : g + t < d := by
        have := (add_lt_add_iff_left g).mpr hlt
        rwa [add_tsub_cancel_of_le h.1.le] at this
      rw [physicalJumpSize_excursionCut h ht0 hgt] at hj
      exact ⟨g + t, lt_add_of_pos_right g ht0, hgt, hj⟩
    · exfalso
      have := physicalJumpSize_lifetime_nonpos (excursionCut g d f)
      rw [excursionCut_lifetime h, ← heq] at this
      linarith
  · rintro ⟨u, hgu, hud, hj⟩
    refine ⟨u - g, tsub_pos_of_lt hgu, tsub_le_tsub_right hud.le g, ?_⟩
    rw [physicalJumpSize_excursionCut h (tsub_pos_of_lt hgu)
      (by rwa [add_tsub_cancel_of_le hgu.le])]
    rwa [add_tsub_cancel_of_le hgu.le]

/-! ## Pathwise identification -/

theorem passageTime_le_passageTimeMinus {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0)) {x y : ℝ≥0}
    (hyx : y < x) : passageTime y f ≤ passageTimeMinus x f := by
  have hle : (⨆ z : Iio x, firstPassageBelow (z : ℝ≥0) f) ≤ firstPassageBelow x f :=
    iSup_le fun z => firstPassageBelow_mono f z.2.le
  rw [hT x] at hle
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hy : firstPassageBelow y f ≤ ⨆ z : Iio x, firstPassageBelow (z : ℝ≥0) f :=
    le_iSup (fun z : Iio x => firstPassageBelow (z : ℝ≥0) f) ⟨y, hyx⟩
  rw [← hr, hT y] at hy
  have hm : passageTimeMinus x f = r := by
    unfold passageTimeMinus
    rw [← hr]
    rfl
  rw [hm]
  exact_mod_cast hy

theorem passageTime_mono {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0)) {x y : ℝ≥0}
    (hxy : x ≤ y) : passageTime x f ≤ passageTime y f := by
  have := firstPassageBelow_mono f hxy
  simp only [hT] at this
  exact_mod_cast this

/-- **Pathwise**: no excursion at a level in `(0,1]` has a jump larger than one iff `T₁ < δ`. -/
theorem excursionPointMeasure_eq_zero_iff (α : ℝ) {f : DLoc}
    (hcount : (passageJumpSet f).Countable)
    (hcut : ∀ x ∈ passageJumpSet f, cutValid (passageTimeMinus x f) (passageTime x f) f)
    (hpos : {t : ℝ≥0 | 0 < (reflectedFrom 0 f).1 t} =
      ⋃ x ∈ passageJumpSet f, Ioo (passageTimeMinus x f) (passageTime x f))
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    (hc : f.1 (passageTime 1 f) = -1) :
    excursionPointMeasure f (Ioc 0 1 ×ˢ {e | 1 < excMaxJump α e}) = 0 ↔
      ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1 := by
  have hA : MeasurableSet (Ioc (0 : ℝ≥0) 1 ×ˢ {e | 1 < excMaxJump α e}) :=
    measurableSet_Ioc.prod (measurableSet_lt measurable_const (measurable_excMaxJump α))
  rw [excursionPointMeasure_apply hcount hA]
  simp only [ENat.toENNReal_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
    mem_ofPred_eq, mem_prod, mem_Ioc, not_and]
  constructor
  · intro hno
    by_contra hge
    rw [not_lt] at hge
    have hne : firstLargeJumpTime f 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hge
    set u := (firstLargeJumpTime f 1).toNNReal with hu
    have huδ : (u : ℝ≥0∞) = firstLargeJumpTime f 1 := ENNReal.coe_toNNReal hne
    have hjump := one_lt_physicalJumpSize_firstLargeJumpTime hne
    have hu0 : 0 < u := by
      have := firstLargeJumpTime_pos f
      rw [← huδ] at this
      exact_mod_cast this
    have huT : u ≤ passageTime 1 f := by
      rw [← ENNReal.coe_le_coe, huδ]
      exact hge
    have hT1 : firstPassageBelow 1 f = DLoc.strictPassageBelow (-1) f := by
      simp [firstPassageBelow]
    have hlower : ∀ v : ℝ≥0, v < passageTime 1 f → -1 ≤ f.1 v := by
      intro v hv
      apply le_eval_of_lt_strictPassageBelow
      rw [← hT1, hT 1]
      exact_mod_cast hv
    have hult : u < passageTime 1 f := by
      refine lt_of_le_of_ne huT fun heq => ?_
      have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0, hu0⟩
      have hl : -1 ≤ Function.leftLim f.1 u := by
        apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim u)
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact hlower v (heq ▸ hv)
      have : physicalJumpSize f u ≤ 0 := by
        unfold physicalJumpSize
        rw [heq, hc]
        rw [heq] at hl
        linarith
      linarith
    have hR : 0 < (reflectedFrom 0 f).1 u := by
      have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0, hu0⟩
      have hI : runningInfLoc f u ≤ Function.leftLim f.1 u := by
        apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim u)
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact runningInfLoc_le_eval f u ⟨v, le_of_lt hv⟩
      change 0 < (0 : ℝ≥0) + f.1 u - min 0 ((0 : ℝ≥0) + runningInfLoc f u)
      have hmin : min 0 ((0 : ℝ≥0) + runningInfLoc f u) ≤ runningInfLoc f u := by
        simp only [NNReal.coe_zero, zero_add]
        exact min_le_right _ _
      unfold physicalJumpSize at hjump
      simp only [NNReal.coe_zero, zero_add] at hmin ⊢
      linarith
    have hmem : u ∈ {t : ℝ≥0 | 0 < (reflectedFrom 0 f).1 t} := hR
    rw [hpos] at hmem
    simp only [mem_iUnion, mem_Ioo] at hmem
    obtain ⟨x, hxJ, hgx, hxd⟩ := hmem
    have hx1 : x ≤ 1 := by
      by_contra hx1
      rw [not_le] at hx1
      have := passageTime_le_passageTimeMinus hT hx1
      exact absurd (this.trans_lt (hgx.trans hult)) (lt_irrefl _)
    refine hno x hxJ ⟨hxJ.1, hx1⟩ ?_
    change 1 < excMaxJump α (excursionCut (passageTimeMinus x f) (passageTime x f) f)
    exact (one_lt_excMaxJump_excursionCut_iff α (hcut x hxJ)).mpr ⟨u, hgx, hxd, hjump⟩
  · intro hlt x hxJ hx hbig
    change 1 < excMaxJump α (excursionCut (passageTimeMinus x f) (passageTime x f) f) at hbig
    obtain ⟨u, hgu, hud, hj⟩ := (one_lt_excMaxJump_excursionCut_iff α (hcut x hxJ)).mp hbig
    have hu0 : 0 < u := lt_of_le_of_lt bot_le hgu
    have hd1 : passageTime x f ≤ passageTime 1 f := passageTime_mono hT hx.2
    have huδ : (u : ℝ≥0∞) < firstLargeJumpTime f 1 :=
      lt_trans (by exact_mod_cast hud.trans_le hd1) hlt
    exact absurd hj (not_lt.mpr (physicalJumpSize_le_one_of_lt hu0 huδ))

/-! ## Poisson structure -/

/-- **`P(T₁ < δ) = exp(-n(Δ* > 1))`.** -/
theorem measure_passage_lt_bigJump_eq_expNeg {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableLocalLaw α : Measure DLoc)
      {f | ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1} =
      expNeg (excursionMeasure α {e | 1 < excMaxJump α e}) := by
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  have := sigmaFinite_excursionMeasure hα'
  let P : Measure DLoc := stableLocalLaw α
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_modification_excursionPointMeasure hα'
  set B : Set Excursion := {e | 1 < excMaxJump α e} with hB
  set A : Set (ℝ≥0 × Excursion) := Ioc (0 : ℝ≥0) 1 ×ˢ B with hAdef
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_excMaxJump α)
  have hA : MeasurableSet A := measurableSet_Ioc.prod hBm
  let g : ℝ≥0 × Excursion → ℝ≥0∞ := A.indicator (fun _ => ⊤)
  have hg : Measurable g := measurable_const.indicator hA
  have hL := excursion_laplaceFunctional hα' hξm hξ hg
  have hlhs : ∀ f, expNeg (∫⁻ p, g p ∂ξ f) = {f | ξ f A = 0}.indicator 1 f := by
    intro f
    rw [lintegral_indicator_const hA]
    by_cases h : ξ f A = 0
    · simp [h, expNeg]
    · simp [h, ENNReal.top_mul h, expNeg]
  have hrhs : ∀ p, 1 - expNeg (g p) = A.indicator 1 p := by
    intro p
    by_cases hp : p ∈ A <;> simp [g, hp, expNeg]
  simp only [hlhs, hrhs] at hL
  have hξA : Measurable fun f => ξ f A := (Measure.measurable_coe hA).comp hξm
  have hS : MeasurableSet {f | ξ f A = 0} := hξA (measurableSet_singleton 0)
  rw [lintegral_indicator_one hS, lintegral_indicator_one hA, hAdef, Measure.prod_prod,
    lebNN_Ioc] at hL
  simp only [tsub_zero, ENNReal.coe_one, one_mul] at hL
  rw [← hL]
  apply measure_congr
  filter_upwards [hξ, ae_passageJumpSet_countable hα', ae_jumpExcursion_spec hα',
    ae_pos_set_eq_iUnion_jump_intervals hα', ae_passageTime_eq_firstPassageBelow hα',
    ae_creeping_passageTime hα'] with f hf hcount hspec hpos hT hc
  have hc1 : f.1 (passageTime 1 f) = -1 := by rw [hc 1]; simp
  have key := excursionPointMeasure_eq_zero_iff α hcount (fun x hx => (hspec x hx).1) hpos
    hT.1 hc1
  change (((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1) = (ξ f A = 0)
  rw [hf]
  exact propext key.symm

/-- **`n(Δ* > 1) = β`.** -/
theorem excursionMeasure_one_lt_excMaxJump {α : ℝ} (hα : 1 < α ∧ α < 2) {β : ℝ} (hβ : 0 < β)
    (hF : bertoinF α β = 0) :
    excursionMeasure α {e | 1 < excMaxJump α e} = ENNReal.ofReal β := by
  have h := (measure_passage_lt_bigJump_eq_expNeg hα).symm.trans
    (measure_passage_lt_bigJump_of_root hα hβ hF)
  unfold expNeg at h
  split_ifs at h with htop
  · exact absurd h.symm (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · have h1 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp h
    have h2 := Real.exp_injective h1
    rw [← ENNReal.ofReal_toReal htop]
    congr 1
    linarith

end Looptrees.Proofs.Proposition3_10
