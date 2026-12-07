module

public import Looptrees.Proofs.Proposition3_10AuxKilled
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Proposition 3.10: the mean of the killed exponential

For `b ≥ 0`, with `M_s = e^{-b X_s - s b^α}` (a martingale), optional sampling at `δ ∧ t` and the
predictable compensation formula for the jumps of `X` give, for `V(t) = E[M_t; t < δ]`,
`V(t) + φ(b) ∫₀ᵗ V(s) ds = 1`, where `φ(b) = ∫_{(1,∞)} e^{-bz} Π(dz)`; hence
`V(t) = e^{-φ(b) t}` (Grönwall), that is `E[e^{-b X_t}; t < δ] = e^{t (b^α - φ(b))}`. When
`F(β) = 0`, `β^α = φ(β)` and the killed exponential has mean one, so `P(T₁ < δ) = e^{-β}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees

namespace Looptrees.Proofs.Proposition3_10

/-! ## Predictable measurability -/

/-- Left grid index used to approximate a time from the left. -/
noncomputable def leftIndex (n : ℕ) (s : ℝ≥0) : ℕ := ⌈s * (n + 1 : ℝ≥0)⌉₊ - 1

/-- The grid time `k / (n + 1)`. -/
noncomputable def gridTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℝ≥0)

theorem mem_gridWindow (n : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    s ∈ Ioc (gridTime n (leftIndex n s)) (gridTime n (leftIndex n s + 1)) := by
  have hpos : 0 < ⌈s * (n + 1 : ℝ≥0)⌉₊ := by
    apply Nat.lt_ceil.mpr
    simpa only [Nat.cast_zero] using mul_pos hs (show 0 < (n + 1 : ℝ≥0) by positivity)
  have he : ((leftIndex n s + 1 : ℕ) : ℝ≥0) = ⌈s * (n + 1 : ℝ≥0)⌉₊ := by
    have he' : leftIndex n s + 1 = ⌈s * (n + 1 : ℝ≥0)⌉₊ :=
      Nat.sub_add_cancel hpos
    exact_mod_cast he'
  have hh := Nat.ceil_lt_add_one (show 0 ≤ s * (n + 1 : ℝ≥0) from bot_le)
  rw [← he, Nat.cast_add, Nat.cast_one, add_lt_add_iff_right] at hh
  exact ⟨(div_lt_iff₀ (by positivity)).mpr hh,
    (le_div_iff₀ (by positivity)).mpr (he ▸ Nat.le_ceil _)⟩

theorem gridWindow_unique {n j k : ℕ} {s : ℝ≥0}
    (hj : s ∈ Ioc (gridTime n j) (gridTime n (j + 1)))
    (hk : s ∈ Ioc (gridTime n k) (gridTime n (k + 1))) : j = k := by
  have hjk : (j : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mp (hj.1.trans_le hk.2)
  have hkj : (k : ℝ≥0) < ((j + 1 : ℕ) : ℝ≥0) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mp (hk.1.trans_le hj.2)
  have hjk' : j < k + 1 := by exact_mod_cast hjk
  have hkj' : k < j + 1 := by exact_mod_cast hkj
  omega

theorem tendsto_gridTime_left {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n => gridTime n (leftIndex n s)) atTop (𝓝[<] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
    Eventually.of_forall fun n => (mem_gridWindow n hs).1⟩
  have hlow : Tendsto (fun n : ℕ => (s : ℝ) - 1 / (n + 1 : ℝ)) atTop (𝓝 (s : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (s : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have hn : (s : ℝ) ≤ ((leftIndex n s : ℝ) + 1) / (n + 1 : ℝ) := by
      have hn := (mem_gridWindow n hs).2
      dsimp only [gridTime] at hn
      exact_mod_cast hn
    rw [add_div] at hn
    change (s : ℝ) - 1 / (n + 1 : ℝ) ≤ (leftIndex n s : ℝ) / (n + 1 : ℝ)
    linarith
  · intro n
    exact_mod_cast (mem_gridWindow n hs).1.le

theorem measurable_grid_process {H : ℝ≥0 → DLoc → ℝ}
    (hH : ∀ s, Measurable[DLoc.filtration s] (H s)) (n : ℕ) :
    Measurable[DLoc.filtration.predictable]
      (fun p : ℝ≥0 × DLoc => H (gridTime n (leftIndex n p.1)) p.2) := by
  apply measurable_of_Ioi
  intro c
  have he : (fun p : ℝ≥0 × DLoc => H (gridTime n (leftIndex n p.1)) p.2) ⁻¹' Ioi c =
      ({0} ×ˢ (H 0 ⁻¹' Ioi c)) ∪ ⋃ k : ℕ,
        Ioc (gridTime n k) (gridTime n (k + 1)) ×ˢ (H (gridTime n k) ⁻¹' Ioi c) := by
    ext p
    by_cases hp : p.1 = 0
    · have hzero : gridTime n (leftIndex n 0) = 0 := by simp [leftIndex, gridTime]
      simp only [mem_preimage, mem_union, mem_prod, hp, hzero, mem_singleton_iff,
        true_and, mem_iUnion, mem_Ioc]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨k, hk⟩ => (not_lt_of_ge bot_le hk.1.1).elim)⟩
    · have hs : 0 < p.1 := pos_iff_ne_zero.mpr hp
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, hp,
        false_and, false_or, mem_iUnion]
      refine ⟨fun h => ⟨leftIndex n p.1, mem_gridWindow n hs, h⟩, ?_⟩
      rintro ⟨k, hk, hc⟩
      rwa [gridWindow_unique (mem_gridWindow n hs) hk]
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod (hH 0 measurableSet_Ioi)).union
    (MeasurableSet.iUnion fun k => measurableSet_predictable_Ioc_prod _ _
      (hH (gridTime n k) measurableSet_Ioi))

/-- The left limit `(s, f) ↦ f(s-)` is predictable. -/
theorem measurable_leftLim_predictable :
    Measurable[DLoc.filtration.predictable]
      (fun p : ℝ≥0 × DLoc => Function.leftLim p.2.1 p.1) := by
  let : MeasurableSpace (ℝ≥0 × DLoc) := DLoc.filtration.predictable
  apply measurable_of_tendsto_metrizable
    (measurable_grid_process (H := fun s (f : DLoc) => f.1 s) (fun s => DLoc.adapted_eval s))
  apply tendsto_pi_nhds.mpr
  rintro ⟨s, f⟩
  by_cases hs : s = 0
  · subst s
    simpa only [leftIndex, gridTime, zero_mul, Nat.ceil_zero, Nat.zero_sub, Nat.cast_zero,
      zero_div, leftLim_eq_of_isBot isBot_zero] using
      (tendsto_const_nhds (x := f.1 0) (f := (atTop : Filter ℕ)))
  · exact (f.2.tendsto_nhdsLT_leftLim s).comp (tendsto_gridTime_left (pos_iff_ne_zero.mpr hs))

theorem measurable_time_predictable :
    Measurable[DLoc.filtration.predictable] (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) := by
  apply measurable_of_Ioi
  intro s
  have he : (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) ⁻¹' Ioi s = Ioi s ×ˢ univ := by
    ext p
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [he]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- `{(s, f) : s ≤ δ(f)}` is predictable. -/
theorem measurableSet_le_bigJump_predictable :
    MeasurableSet[DLoc.filtration.predictable]
      {p : ℝ≥0 × DLoc | (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1} := by
  have heq : {p : ℝ≥0 × DLoc | (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1} =
      (⋃ q : ℚ, Ioi (q : ℝ).toNNReal ×ˢ
        {f | firstLargeJumpTime f 1 < (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞)})ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_prod, mem_Ioi, not_exists, not_and]
    constructor
    · intro h q hq hlt
      exact absurd (h.trans_lt hlt) (not_lt.mpr (by exact_mod_cast hq.le))
    · intro h
      by_contra hc
      rw [not_le] at hc
      obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hc
      exact h q (by exact_mod_cast h2) h1
  rw [heq]
  exact (MeasurableSet.iUnion fun q =>
    measurableSet_predictable_Ioi_prod (isStoppingTime_bigJump.measurableSet_lt _)).compl

theorem predictable_le_prod :
    (DLoc.filtration.predictable : MeasurableSpace (ℝ≥0 × DLoc)) ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × DLoc)) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact (measurableSet_singleton _).prod (DLoc.filtration.le _ A hA)
  · intro i A hA
    exact measurableSet_Ioi.prod (DLoc.filtration.le _ A hA)

/-! ## The compensation identity -/

/-- The predictable part of the test function: `1{s ≤ t, s ≤ δ} e^{-b X_{s-} - s b^α}`. -/
noncomputable def compensatorTest (α b : ℝ) (t : ℝ≥0) (p : ℝ≥0 × DLoc) : ℝ≥0∞ :=
  {p : ℝ≥0 × DLoc | p.1 ≤ t ∧ (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1}.indicator
    (fun p => ENNReal.ofReal (Real.exp (-b * Function.leftLim p.2.1 p.1 - (p.1 : ℝ) * b ^ α))) p

/-- The mark part of the test function: `1{x > 1} e^{-bx}`. -/
noncomputable def markTest (b x : ℝ) : ℝ≥0∞ :=
  (Ioi (1 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-(b * x)))) x

theorem measurable_markTest (b : ℝ) : Measurable (markTest b) :=
  (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(b * x)))).indicator
    measurableSet_Ioi

theorem measurable_compensatorTest_predictable (α b : ℝ) (t : ℝ≥0) :
    Measurable[DLoc.filtration.predictable] (compensatorTest α b t) := by
  let : MeasurableSpace (ℝ≥0 × DLoc) := DLoc.filtration.predictable
  have hS : MeasurableSet
      {p : ℝ≥0 × DLoc | p.1 ≤ t ∧ (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1} :=
    (measurable_time_predictable measurableSet_Iic).inter measurableSet_le_bigJump_predictable
  refine Measurable.indicator ?_ hS
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul measurable_leftLim_predictable).sub
      (measurable_time_predictable.coe_nnreal_real.mul measurable_const)))

theorem measurable_compensatorTest (α b : ℝ) (t : ℝ≥0) :
    Measurable (compensatorTest α b t) :=
  (measurable_compensatorTest_predictable α b t).mono predictable_le_prod le_rfl

theorem pos_of_mem_physicalJumpSet {f : DLoc} {s : ℝ≥0} (hs : s ∈ physicalJumpSet f) : 0 < s :=
  pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet f (h ▸ hs)

/-- The value `M_δ 1{δ ≤ t}` of the exponential martingale at the first large jump. -/
noncomputable def jumpValue (α b : ℝ) (t : ℝ≥0) (f : DLoc) : ℝ≥0∞ :=
  if firstLargeJumpTime f 1 ≤ t then
    ENNReal.ofReal (Real.exp (-b * f.1 (firstLargeJumpTime f 1).toNNReal -
      ((firstLargeJumpTime f 1).toNNReal : ℝ) * b ^ α))
  else 0

/-- Pathwise: the sum over jumps of the test function only sees the first large jump. -/
theorem lintegral_physicalJumpMeasure_test (α b : ℝ) (t : ℝ≥0) (f : DLoc) :
    ∫⁻ p, compensatorTest α b t (p.1, f) * markTest b p.2 ∂physicalJumpMeasure f =
      jumpValue α b t f := by
  rw [physicalJumpMeasure, lintegral_sum_measure]
  simp only [lintegral_dirac]
  have hzero : ∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) < firstLargeJumpTime f 1 →
      markTest b (physicalJumpSize f s) = 0 := by
    intro s hs hlt
    have hj := physicalJumpSize_le_one_of_lt hs hlt
    simp [markTest, indicator_of_notMem (show physicalJumpSize f s ∉ Ioi (1 : ℝ) from
      not_lt.mpr hj)]
  have hzero' : ∀ s : ℝ≥0, ¬ (s : ℝ≥0∞) ≤ firstLargeJumpTime f 1 →
      compensatorTest α b t (s, f) = 0 := by
    intro s hs
    simp only [compensatorTest]
    exact indicator_of_notMem (fun h => hs h.2) _
  unfold jumpValue
  split_ifs with hδ
  · have hne : firstLargeJumpTime f 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hδ
    set r := (firstLargeJumpTime f 1).toNNReal with hr
    have hrδ : (r : ℝ≥0∞) = firstLargeJumpTime f 1 := ENNReal.coe_toNNReal hne
    have hjump := one_lt_physicalJumpSize_firstLargeJumpTime hne
    have hmem : r ∈ physicalJumpSet f :=
      (mem_physicalJumpSet f r).mpr (zero_lt_one.trans hjump)
    rw [tsum_eq_single ⟨r, hmem⟩]
    · have hrt : r ≤ t := by rw [← ENNReal.coe_le_coe, hrδ]; exact hδ
      simp only [compensatorTest, markTest]
      rw [indicator_of_mem (show (r, f) ∈ {p : ℝ≥0 × DLoc | p.1 ≤ t ∧
          (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1} from ⟨hrt, hrδ.le⟩),
        indicator_of_mem (show physicalJumpSize f r ∈ Ioi (1 : ℝ) from hjump),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      unfold physicalJumpSize
      ring
    · intro s hs
      have hs0 := pos_of_mem_physicalJumpSet s.2
      by_cases hle : (s : ℝ≥0∞) ≤ firstLargeJumpTime f 1
      · have hlt : (s : ℝ≥0∞) < firstLargeJumpTime f 1 := by
          refine lt_of_le_of_ne hle fun h => hs (Subtype.ext ?_)
          rw [← ENNReal.coe_inj, hrδ]
          exact h
        rw [hzero s hs0 hlt, mul_zero]
      · rw [hzero' s hle, zero_mul]
  · apply ENNReal.tsum_eq_zero.mpr
    intro s
    have hs0 := pos_of_mem_physicalJumpSet s.2
    by_cases hst : (s : ℝ≥0) ≤ t
    · have hlt : (s : ℝ≥0∞) < firstLargeJumpTime f 1 :=
        lt_of_le_of_lt (by exact_mod_cast hst) (not_le.mp hδ)
      rw [hzero s hs0 hlt, mul_zero]
    · simp only [compensatorTest]
      rw [indicator_of_notMem (fun h => hst h.1), zero_mul]

/-- `V(s) = E[e^{-b X_s - s b^α}; s < δ]`. -/
noncomputable def killedMean (α b : ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ f, ENNReal.ofReal (killedExp b s f * Real.exp (-((s : ℝ) * b ^ α)))
    ∂(stableLocalLaw α : Measure DLoc)

theorem measurable_killedExp_uncurry (b : ℝ) :
    Measurable (fun p : ℝ≥0 × DLoc => killedExp b p.1 p.2) := by
  unfold killedExp
  refine Measurable.ite (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
    (measurable_firstLargeJumpTime.comp measurable_snd)) ?_ measurable_const
  exact Real.measurable_exp.comp
    (measurable_const.mul (DLoc.measurable_eval₂.comp measurable_swap))

theorem measurable_killedMean (α b : ℝ) : Measurable (killedMean α b) := by
  have h : Measurable (fun p : ℝ≥0 × DLoc =>
      ENNReal.ofReal (killedExp b p.1 p.2 * Real.exp (-((p.1 : ℝ) * b ^ α)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_killedExp_uncurry b).mul
      (Real.measurable_exp.comp (measurable_fst.coe_nnreal_real.mul measurable_const).neg))
  exact h.lintegral_prod_right'

/-- For a fixed time, the predictable test equals the killed exponential almost surely. -/
theorem lintegral_compensatorTest_time {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) (t s : ℝ≥0) :
    ∫⁻ f, compensatorTest α b t (s, f) ∂(stableLocalLaw α : Measure DLoc) =
      (Iic t).indicator (killedMean α b) s := by
  by_cases hst : s ≤ t
  · rw [indicator_of_mem (show s ∈ Iic t from hst), killedMean]
    apply lintegral_congr_ae
    filter_upwards [ae_continuousAt_stableLocalLaw ⟨hα.1, hα.2.le⟩ s] with f hf
    have hleft : Function.leftLim f.1 s = f.1 s := by
      by_cases hs : s = 0
      · subst s; exact leftLim_eq_of_isBot isBot_zero
      · exact hf.continuousWithinAt.leftLim_eq
    have hiff : (s : ℝ≥0∞) ≤ firstLargeJumpTime f 1 ↔
        (s : ℝ≥0∞) < firstLargeJumpTime f 1 := by
      refine ⟨fun h => lt_of_le_of_ne h fun heq => ?_, le_of_lt⟩
      have hne : firstLargeJumpTime f 1 ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
      have hj := one_lt_physicalJumpSize_firstLargeJumpTime hne
      rw [← heq, ENNReal.toNNReal_coe, physicalJumpSize, hleft, sub_self] at hj
      exact absurd hj (by norm_num)
    simp only [compensatorTest, killedExp, indicator, mem_ofPred_eq, hst, true_and, hiff, hleft]
    split_ifs
    · rw [← Real.exp_add]
      congr 2
    · simp
  · rw [indicator_of_notMem (show s ∉ Iic t from hst)]
    simp only [compensatorTest]
    simp [indicator_of_notMem (show (s, _) ∉ {p : ℝ≥0 × DLoc | p.1 ≤ t ∧
      (p.1 : ℝ≥0∞) ≤ firstLargeJumpTime p.2 1} from fun h => hst h.1)]

/-- **Compensation**: `E[M_δ; δ ≤ t] = φ(b) ∫₀ᵗ V(s) ds`. -/
theorem lintegral_jumpValue {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    ∫⁻ f, jumpValue α b t f ∂(stableLocalLaw α : Measure DLoc) =
      ENNReal.ofReal (bigJumpLaplace α b) *
        ∫⁻ s in Iic t, killedMean α b s ∂lebNN := by
  have : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  have hH : @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _
      (fun q : (ℝ≥0 × DLoc) × ℝ => compensatorTest α b t q.1 * markTest b q.2) :=
    ((measurable_compensatorTest_predictable α b t).comp measurable_fst).mul
      ((measurable_markTest b).comp measurable_snd)
  have hcomp := physicalJump_compensation_predictable hα hH
  simp only [lintegral_physicalJumpMeasure_test] at hcomp
  rw [hcomp]
  have hinner : ∀ f s, ∫⁻ x, compensatorTest α b t (s, f) * markTest b x
      ∂(stableLevyMeasure α) =
        compensatorTest α b t (s, f) * ENNReal.ofReal (bigJumpLaplace α b) := by
    intro f s
    rw [lintegral_const_mul _ (measurable_markTest b)]
    congr 1
    exact lintegral_indicator_exp_stableLevyMeasure hα hb
  simp only [hinner]
  have hmeas : ∀ f, Measurable fun s => compensatorTest α b t (s, f) := fun f =>
    (measurable_compensatorTest α b t).comp (measurable_id.prodMk measurable_const)
  simp only [lintegral_mul_const _ (hmeas _)]
  have hmf : Measurable fun f : DLoc =>
      ∫⁻ s, compensatorTest α b t (s, f) ∂lebNN :=
    ((measurable_compensatorTest α b t).comp measurable_swap).lintegral_prod_right'
  rw [lintegral_mul_const _ hmf, mul_comm]
  congr 1
  have hsw : Measurable (Function.uncurry fun (f : DLoc) (s : ℝ≥0) =>
      compensatorTest α b t (s, f)) :=
    (measurable_compensatorTest α b t).comp measurable_swap
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  simp only [lintegral_compensatorTest_time hα b t]
  rw [lintegral_indicator measurableSet_Iic]

/-! ## Volterra -/

/-- The `lebNN`-lintegral over `[0,t]` of a function bounded by one, as an interval integral. -/
theorem lintegral_Iic_lebNN_eq {V : ℝ≥0 → ℝ≥0∞} (hV : Measurable V) (hle : ∀ t, V t ≤ 1)
    (t : ℝ≥0) :
    ∫⁻ s in Iic t, V s ∂lebNN =
      ENNReal.ofReal (∫ y in (0 : ℝ)..t, (V y.toNNReal).toReal) := by
  have hg : Measurable fun y : ℝ => (V y.toNNReal).toReal :=
    (hV.comp measurable_real_toNNReal).ennreal_toReal
  rw [← lintegral_indicator measurableSet_Iic]
  have h1 : ∫⁻ s, (Iic t).indicator V s ∂lebNN =
      ∫⁻ y in Ici (0 : ℝ), (Iic t).indicator V y.toNNReal := by
    unfold lebNN BGW.Probability.lebNN
    rw [← lintegral_subtype_comap measurableSet_Ici]
    change (∫⁻ s : Ici (0 : ℝ), (Iic t).indicator V s ∂Measure.comap Subtype.val volume) = _
    apply lintegral_congr
    intro s
    congr 1
    exact (Subtype.ext (Real.coe_toNNReal _ s.2)).symm
  rw [h1, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    have hnull : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
      exact measure_singleton 0
    filter_upwards [hnull] with y hy0
    by_cases hy : 0 < y
    · by_cases hyt : y ≤ t
      · have h1 : y.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hyt
        simp only [indicator_apply, mem_Ici, mem_Iic, mem_Ioc, hy.le, h1, hy, hyt, and_self,
          ite_true]
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle _))]
      · have h1 : ¬ y.toNNReal ≤ t := fun h => hyt (Real.toNNReal_le_iff_le_coe.mp h)
        simp [indicator_apply, hy.le, h1, hyt]
    · have hneg : ¬ 0 ≤ y := fun h => hy (lt_of_le_of_ne h (Ne.symm hy0))
      simp [indicator_apply, hneg, hy]
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) hg.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle _)
  · filter_upwards with y
    exact ENNReal.toReal_nonneg

/-- **Uniqueness for the Volterra equation** `V(t) + φ ∫₀ᵗ V = 1`. -/
theorem eq_exp_of_volterra {V : ℝ≥0 → ℝ≥0∞} {φ : ℝ} (hφ : 0 ≤ φ) (hV : Measurable V)
    (h : ∀ t, V t + ENNReal.ofReal φ * ∫⁻ s in Iic t, V s ∂lebNN = 1)
    (t : ℝ≥0) : V t = ENNReal.ofReal (Real.exp (-(φ * t))) := by
  have hle : ∀ t, V t ≤ 1 := fun t => (h t).symm ▸ le_self_add
  let g : ℝ → ℝ := fun y => (V y.toNNReal).toReal
  have hgm : Measurable g := (hV.comp measurable_real_toNNReal).ennreal_toReal
  have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y =>
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle _)⟩
  have hgint : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    refine (intervalIntegrable_iff).mpr (Measure.integrableOn_of_bounded (M := 1)
      (by simp) hgm.aestronglyMeasurable ?_)
    filter_upwards with y
    rw [Real.norm_of_nonneg (hg01 y).1]
    exact (hg01 y).2
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hGc : Continuous G := intervalIntegral.continuous_primitive hgint 0
  have hkey : ∀ x : ℝ, 0 ≤ x → g x = 1 - φ * G x := by
    intro x hx
    have h' := h x.toNNReal
    rw [lintegral_Iic_lebNN_eq hV hle, Real.coe_toNNReal x hx] at h'
    have hfin : V x.toNNReal ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle _)
    have h'' := congrArg ENNReal.toReal h'
    rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, ENNReal.toReal_one] at h''
    have hGnn : 0 ≤ G x := intervalIntegral.integral_nonneg hx (fun y _ => (hg01 y).1)
    rw [ENNReal.toReal_ofReal hGnn] at h''
    change g x = 1 - φ * G x
    linarith
  let w : ℝ → ℝ := fun x => g x - Real.exp (-(φ * x))
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt w (-φ * g x + φ * Real.exp (-(φ * x))) (Ici x) x := by
    intro x hx
    have hcongr : ∀ y ∈ Ici x, g y = 1 - φ * G y := fun y hy => hkey y (hx.trans hy)
    have hgc : ContinuousWithinAt g (Ici x) x := by
      have : ContinuousWithinAt (fun y => 1 - φ * G y) (Ici x) x :=
        (continuous_const.sub (continuous_const.mul hGc)).continuousWithinAt
      exact this.congr hcongr (hcongr x self_mem_Ici)
    have hG' : HasDerivWithinAt G (g x) (Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi x) (hgint 0 x)
        hgm.stronglyMeasurable.stronglyMeasurableAtFilter (hgc.mono Ioi_subset_Ici_self)
    have hg' : HasDerivWithinAt g (-φ * g x) (Ici x) x := by
      have := (hG'.const_mul φ).const_sub 1
      refine (this.congr hcongr (hcongr x self_mem_Ici)).congr_deriv ?_
      ring
    have he : HasDerivWithinAt (fun y => Real.exp (-(φ * y))) (-φ * Real.exp (-(φ * x)))
        (Ici x) x := by
      have hlin : HasDerivAt (fun y => -(φ * y)) (-φ) x := by
        simpa [neg_mul] using (hasDerivAt_id x).const_mul (-φ)
      refine hlin.exp.hasDerivWithinAt.congr_deriv ?_
      ring
    refine (hg'.sub he).congr_deriv ?_
    ring
  have hT := norm_le_gronwallBound_of_norm_deriv_right_le (f := w)
    (f' := fun x => -φ * g x + φ * Real.exp (-(φ * x))) (δ := 0) (K := φ) (ε := 0)
    (a := 0) (b := t)
    (by
      have : ContinuousOn (fun y => (1 - φ * G y) - Real.exp (-(φ * y))) (Icc 0 (t : ℝ)) :=
        ((continuous_const.sub (continuous_const.mul hGc)).sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
      refine this.congr (fun y hy => ?_)
      simp only [w, hkey y hy.1])
    (fun x hx => hderiv x hx.1)
    (by
      simp only [w, hkey 0 le_rfl, G, intervalIntegral.integral_same, mul_zero, sub_zero,
        neg_zero, Real.exp_zero, sub_self, norm_zero, le_refl])
    (by
      intro x hx
      simp only [w, add_zero]
      rw [show -φ * g x + φ * Real.exp (-(φ * x)) = -φ * (g x - Real.exp (-(φ * x))) by ring,
        norm_mul, norm_neg, Real.norm_of_nonneg hφ])
    t ⟨t.2, le_rfl⟩
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hT
  have hVt : V t = ENNReal.ofReal (g t) := by
    simp only [g, Real.toNNReal_coe]
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle _))]
  rw [hVt, hT]

/-! ## The killed exponential has exponential mean -/

/-- **Optional sampling at `δ ∧ t`** for `M_s = e^{-b X_s - s b^α}`, combined with the
compensation identity: `V(t) + φ(b) ∫₀ᵗ V = 1`. -/
theorem killedMean_add_eq_one {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    killedMean α b t + ENNReal.ofReal (bigJumpLaplace α b) *
      ∫⁻ s in Iic t, killedMean α b s ∂lebNN = 1 := by
  let P : Measure DLoc := stableLocalLaw α
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  let M : ℝ≥0 → DLoc → ℝ := fun s f => Real.exp (-b * DLoc.eval s f - (s : ℝ) * b ^ α)
  have hM : Martingale M DLoc.filtration P := martingale_exp_stableLocalLaw hα' hb
  have hprog : IsStronglyProgressive DLoc.filtration M := by
    apply IsProgressive.isStronglyProgressive
    intro T
    exact Real.measurable_exp.comp ((measurable_const.mul
      (DLoc.isStronglyProgressive_eval.isProgressive T)).sub
      ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.mul measurable_const))
  have hright : ∀ f r, ContinuousWithinAt (fun s => M s f) (Ici r) r := by
    intro f r
    apply continuousWithinAt_Ioi_iff_Ici.mp
    apply Real.continuous_exp.continuousAt.comp_continuousWithinAt
    apply ContinuousWithinAt.sub
    · exact (continuousWithinAt_const.mul (f.2.isRightContinuous r))
    · exact continuous_subtype_val.continuousWithinAt.mul continuousWithinAt_const
  let τ : DLoc → WithTop ℝ≥0 := fun f => min (firstLargeJumpTime f 1 : WithTop ℝ≥0)
    (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime DLoc.filtration τ := isStoppingTime_bigJump.min_const t
  have hτle : ∀ f, τ f ≤ t := fun f => min_le_right _ _
  have hos := stoppedValue_ae_eq_condExp_of_ae_rightContinuous hM hprog
    (Eventually.of_forall hright) hτ hτle
  have hMt : ∫ f, M t f ∂P = 1 := by
    have hM0 : M 0 =ᵐ[P] fun _ => 1 := by
      filter_upwards [ae_eval_zero_stableLocalLaw hα'] with f hf
      change Real.exp (-b * f.1 0 - ((0 : ℝ≥0) : ℝ) * b ^ α) = 1
      rw [hf]
      simp
    have hc := hM.condExp_ae_eq (show (0 : ℝ≥0) ≤ t from bot_le)
    calc ∫ f, M t f ∂P = ∫ f, P[M t | DLoc.filtration 0] f ∂P :=
          (integral_condExp (DLoc.filtration.le 0)).symm
      _ = ∫ f, M 0 f ∂P := integral_congr_ae hc
      _ = 1 := by rw [integral_congr_ae hM0]; simp
  have hint : Integrable (stoppedValue M τ) P := integrable_condExp.congr hos.symm
  have hnn : 0 ≤ᵐ[P] stoppedValue M τ := Eventually.of_forall fun f => (Real.exp_pos _).le
  have hone : ∫⁻ f, ENNReal.ofReal (stoppedValue M τ f) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_congr_ae hos,
      integral_condExp hτ.measurableSpace_le, hMt, ENNReal.ofReal_one]
  have hsplit : ∀ f, ENNReal.ofReal (stoppedValue M τ f) =
      ENNReal.ofReal (killedExp b t f * Real.exp (-((t : ℝ) * b ^ α))) +
        jumpValue α b t f := by
    intro f
    change ENNReal.ofReal (M ((τ f).untopA) f) = _
    by_cases hδ : firstLargeJumpTime f 1 ≤ t
    · have hne : firstLargeJumpTime f 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hδ
      have hτf : τ f = ((firstLargeJumpTime f 1).toNNReal : WithTop ℝ≥0) :=
        (min_eq_left hδ).trans (ENNReal.coe_toNNReal hne).symm
      rw [hτf, untopA_coe]
      simp only [killedExp, jumpValue, ite_eq_left hδ, ite_eq_right (not_lt.mpr hδ), zero_mul,
        ENNReal.ofReal_zero, zero_add]
      rfl
    · have hτf : τ f = (t : WithTop ℝ≥0) := min_eq_right (not_le.mp hδ).le
      rw [hτf, untopA_coe]
      simp only [killedExp, jumpValue, ite_eq_right hδ, ite_eq_left (not_le.mp hδ), add_zero]
      rw [← Real.exp_add]
      congr 2
  simp only [hsplit] at hone
  rw [lintegral_add_left ((measurable_killedExp b t).mul_const _).ennreal_ofReal,
    lintegral_jumpValue hα hb t] at hone
  exact hone

theorem bigJumpLaplace_nonneg {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) :
    0 ≤ bigJumpLaplace α b :=
  mul_nonneg (BGW.Probability.Stable.levyConst_pos hα.1 hα.2).le
    (setIntegral_nonneg measurableSet_Ioi fun _ hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_lt_one.trans hx).le _))

/-- **`E[e^{-b X_t}; t < δ] = e^{t (b^α - φ(b))}`.** -/
theorem integral_killedExp {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    ∫ f, killedExp b t f ∂(stableLocalLaw α : Measure DLoc) =
      Real.exp ((t : ℝ) * (b ^ α - bigJumpLaplace α b)) := by
  have hV := eq_exp_of_volterra (bigJumpLaplace_nonneg hα b) (measurable_killedMean α b)
    (killedMean_add_eq_one hα hb) t
  rw [killedMean, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_killedExp hα hb t).mul_const _)
    (Eventually.of_forall fun f => mul_nonneg (killedExp_nonneg b t f) (Real.exp_pos _).le),
    integral_mul_const] at hV
  have h := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (integral_nonneg fun f =>
    killedExp_nonneg b t f) (Real.exp_pos _).le) (Real.exp_pos _).le).mp hV
  calc ∫ f, killedExp b t f ∂(stableLocalLaw α : Measure DLoc)
      = ((∫ f, killedExp b t f ∂(stableLocalLaw α : Measure DLoc)) *
          Real.exp (-((t : ℝ) * b ^ α))) * Real.exp ((t : ℝ) * b ^ α) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (-(bigJumpLaplace α b * t)) * Real.exp ((t : ℝ) * b ^ α) := by rw [h]
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Bertoin's Lemma 1 at level one**: if `F(β) = 0` then `P(T₁ < δ) = e^{-β}`. -/
theorem measure_passage_lt_bigJump_of_root {α : ℝ} (hα : 1 < α ∧ α < 2) {β : ℝ} (hβ : 0 < β)
    (hF : bertoinF α β = 0) :
    (stableLocalLaw α : Measure DLoc)
      {f | ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1} =
      ENNReal.ofReal (Real.exp (-β)) := by
  have hκ : β ^ α = bigJumpLaplace α β := by
    have := rpow_sub_bigJumpLaplace hα hβ.le
    rw [hF, mul_zero] at this
    linarith
  refine measure_passage_lt_bigJump hα hβ.le fun t => ?_
  rw [integral_killedExp hα hβ.le, hκ, sub_self, mul_zero, Real.exp_zero]

end Looptrees.Proofs.Proposition3_10
