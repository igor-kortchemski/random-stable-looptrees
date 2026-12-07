module

public import Looptrees.Proofs.Proposition3_10AuxSeries
public import BGW.StableTrees.LargeJumpAmplitude
public import BGW.StableTrees.StableJumpCompensation
public import BGW.StableTrees.SupremumCorrectionSampling
public import BGW.StableTrees.StableFirstPassage

/-!
# Proposition 3.10: the killed exponential martingale

Let `δ` be the first time the stable process `X` makes a jump larger than one, and `T₁` its first
passage time below `-1`. For `b ≥ 0`, the process `Y_t = e^{-b X_t} 1{t < δ}` satisfies
`Y_{s+r} = Y_s · (Y_r ∘ θ_s)`; if its mean is one at every time, the Markov property makes it a
martingale, and optional sampling at `T₁ ∧ n` (creeping: `X_{T₁} = -1`) gives
`P(T₁ < δ) = e^{-b}` (J. Bertoin, *On the maximal offspring in a critical branching process with
infinite variance*, J. Appl. Probab. 48 (2011), Lemma 1, at level one).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees

namespace Looptrees.Proofs.Proposition3_10

/-! ## The first jump larger than one -/

theorem firstLargeJumpTime_pos (f : DLoc) : 0 < firstLargeJumpTime f 1 := by
  by_cases h : firstLargeJumpTime f 1 = ⊤
  · rw [h]; exact ENNReal.zero_lt_top
  · exact (nextLargeJumpTime_attained one_pos f 0 h).1

theorem one_lt_physicalJumpSize_firstLargeJumpTime {f : DLoc} (h : firstLargeJumpTime f 1 ≠ ⊤) :
    1 < physicalJumpSize f (firstLargeJumpTime f 1).toNNReal :=
  (nextLargeJumpTime_attained one_pos f 0 h).2

theorem physicalJumpSize_le_one_of_lt {f : DLoc} {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < firstLargeJumpTime f 1) : physicalJumpSize f s ≤ 1 :=
  physicalJumpSize_le_of_lt_nextLargeJumpTime f 0 (by exact_mod_cast hs0) hs

theorem lt_firstLargeJumpTime_iff (f : DLoc) (T : ℝ≥0) :
    (T : ℝ≥0∞) < firstLargeJumpTime f 1 ↔
      ∀ s : ℝ≥0, 0 < s → s ≤ T → physicalJumpSize f s ≤ 1 := by
  constructor
  · intro h s hs0 hsT
    exact physicalJumpSize_le_one_of_lt hs0 (lt_of_le_of_lt (by exact_mod_cast hsT) h)
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hne : firstLargeJumpTime f 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hpos := firstLargeJumpTime_pos f
    have hjump := one_lt_physicalJumpSize_firstLargeJumpTime hne
    have h1 : 0 < (firstLargeJumpTime f 1).toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hne]
      exact_mod_cast hpos
    have h2 : (firstLargeJumpTime f 1).toNNReal ≤ T := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
      exact hle
    exact absurd (h _ h1 h2) (not_le.mpr hjump)

theorem add_lt_firstLargeJumpTime_iff (f : DLoc) (s r : ℝ≥0) :
    ((s + r : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1 ↔
      (s : ℝ≥0∞) < firstLargeJumpTime f 1 ∧
        (r : ℝ≥0∞) < firstLargeJumpTime (DLoc.shift s f) 1 := by
  simp only [lt_firstLargeJumpTime_iff]
  constructor
  · intro h
    refine ⟨fun u hu hus => h u hu (hus.trans le_self_add), fun u hu hur => ?_⟩
    rw [physicalJumpSize_shift f s hu]
    exact h _ (add_pos_of_nonneg_of_pos s.2 hu) ((add_le_add_iff_left s).mpr hur)
  · rintro ⟨h1, h2⟩ u hu hur
    by_cases hus : u ≤ s
    · exact h1 u hu hus
    · have hsu : s < u := lt_of_not_ge hus
      have hpos : 0 < u - s := tsub_pos_of_lt hsu
      have := h2 (u - s) hpos (by
        rw [tsub_le_iff_left]; exact hur)
      rwa [physicalJumpSize_shift f s hpos, add_tsub_cancel_of_le hsu.le] at this

theorem isStoppingTime_bigJump :
    IsStoppingTime DLoc.filtration (fun f => firstLargeJumpTime f 1) :=
  isStoppingTime_firstLargeJumpTime one_pos

theorem measurableSet_lt_firstLargeJumpTime (t : ℝ≥0) :
    MeasurableSet[DLoc.filtration t] {f | (t : ℝ≥0∞) < firstLargeJumpTime f 1} := by
  have h := (isStoppingTime_bigJump.measurableSet_le t).compl
  convert h using 1
  ext f
  simp only [mem_ofPred_eq, mem_compl_iff]
  exact not_le.symm

theorem measurable_firstLargeJumpTime : Measurable (fun f => firstLargeJumpTime f 1) :=
  measurable_largeJumpTime one_pos 1

/-! ## The killed exponential process -/

/-- `Y_t = e^{-b X_t} 1{t < δ}` with `δ` the first jump larger than `1`. -/
noncomputable def killedExp (b : ℝ) (t : ℝ≥0) (f : DLoc) : ℝ :=
  if (t : ℝ≥0∞) < firstLargeJumpTime f 1 then Real.exp (-b * f.1 t) else 0

theorem killedExp_nonneg (b : ℝ) (t : ℝ≥0) (f : DLoc) : 0 ≤ killedExp b t f := by
  unfold killedExp
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The multiplicative structure `Y_{s+r} = Y_s · (Y_r ∘ θ_s)`. -/
theorem killedExp_add (b : ℝ) (s r : ℝ≥0) (f : DLoc) :
    killedExp b (s + r) f = killedExp b s f * killedExp b r (DLoc.shift s f) := by
  unfold killedExp
  by_cases h : ((s + r : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1
  · obtain ⟨h1, h2⟩ := (add_lt_firstLargeJumpTime_iff f s r).mp h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, ← Real.exp_add]
    congr 1
    change -b * f.1 (s + r) = -b * f.1 s + -b * (f.1 (s + r) - f.1 s)
    ring
  · rw [ite_eq_right h]
    have h' := mt (add_lt_firstLargeJumpTime_iff f s r).mpr h
    rw [not_and_or] at h'
    rcases h' with h' | h'
    · rw [ite_eq_right h', zero_mul]
    · rw [ite_eq_right h', mul_zero]

theorem measurable_killedExp_filtration (b : ℝ) (t : ℝ≥0) :
    Measurable[DLoc.filtration t] (killedExp b t) := by
  unfold killedExp
  refine Measurable.ite (measurableSet_lt_firstLargeJumpTime t) ?_ measurable_const
  exact Real.measurable_exp.comp (measurable_const.mul (DLoc.adapted_eval t))

theorem measurable_killedExp (b : ℝ) (t : ℝ≥0) : Measurable (killedExp b t) :=
  (measurable_killedExp_filtration b t).mono (DLoc.filtration.le t) le_rfl

theorem stronglyAdapted_killedExp (b : ℝ) : StronglyAdapted DLoc.filtration (killedExp b) :=
  fun t => (measurable_killedExp_filtration b t).stronglyMeasurable

theorem integrable_exp_eval {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    Integrable (fun f : DLoc => Real.exp (-b * f.1 t)) (stableLocalLaw α : Measure DLoc) := by
  have hM := (martingale_exp_stableLocalLaw ⟨hα.1, hα.2.le⟩ hb).integrable t
  have h := hM.const_mul (Real.exp ((t : ℝ) * b ^ α))
  refine h.congr (Eventually.of_forall fun f => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  change (t : ℝ) * b ^ α + (-b * f.1 t - (t : ℝ) * b ^ α) = -b * f.1 t
  ring

theorem integrable_killedExp {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    Integrable (killedExp b t) (stableLocalLaw α : Measure DLoc) := by
  refine (integrable_exp_eval hα hb t).mono (measurable_killedExp b t).aestronglyMeasurable
    (Eventually.of_forall fun f => ?_)
  rw [Real.norm_of_nonneg (killedExp_nonneg b t f), Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold killedExp
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem integrable_comp_shift {α : ℝ} (hα : 1 < α ∧ α < 2) (s : ℝ≥0)
    {F : DLoc → ℝ} (hF : Integrable F (stableLocalLaw α : Measure DLoc)) :
    Integrable (fun f => F (DLoc.shift s f)) (stableLocalLaw α : Measure DLoc) := by
  have hmap := map_shift_stableLocalLaw ⟨hα.1, hα.2.le⟩ s
  have h1 : Integrable F ((stableLocalLaw α : Measure DLoc).map (DLoc.shift s)) := by
    rw [hmap]; exact hF
  have h2 : AEStronglyMeasurable F ((stableLocalLaw α : Measure DLoc).map (DLoc.shift s)) := by
    rw [hmap]; exact hF.aestronglyMeasurable
  exact (integrable_map_measure h2 (DLoc.measurable_shift_fixed s).aemeasurable).1 h1

/-- **The killed exponential martingale** (given its expectation is one). -/
theorem martingale_killedExp {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b)
    (hone : ∀ t, ∫ f, killedExp b t f ∂(stableLocalLaw α : Measure DLoc) = 1) :
    Martingale (killedExp b) DLoc.filtration (stableLocalLaw α : Measure DLoc) := by
  let P : Measure DLoc := stableLocalLaw α
  refine ⟨stronglyAdapted_killedExp b, ?_⟩
  intro s t hst
  let d : ℝ≥0 := t - s
  have hsd : s + d = t := add_tsub_cancel_of_le hst
  let F : DLoc → ℝ := killedExp b d
  have hFM : Measurable F := measurable_killedExp b d
  have hFshift_int : Integrable (fun f => F (DLoc.shift s f)) P :=
    integrable_comp_shift hα s (integrable_killedExp hα hb d)
  have hdecomp : ∀ f, killedExp b t f = killedExp b s f * F (DLoc.shift s f) := by
    intro f
    rw [← hsd]
    exact killedExp_add b s d f
  have hshift : Measurable[MeasurableSpace.comap (DLoc.shift s) inferInstance] (DLoc.shift s) :=
    Measurable.of_comap_le le_rfl
  have hstrong : StronglyMeasurable[MeasurableSpace.comap (DLoc.shift s) inferInstance]
      (fun f => F (DLoc.shift s f)) := (hFM.comp hshift).stronglyMeasurable
  have hcond : P[fun f => F (DLoc.shift s f) | DLoc.filtration s] =ᵐ[P]
      fun _ => ∫ g, F g ∂P := by
    have hc := condExp_indep_eq (DLoc.measurable_shift_fixed s).comap_le
      (DLoc.filtration.le s) hstrong
      (indep_filtration_shift_stableLocalLaw ⟨hα.1, hα.2.le⟩ s).symm
    have hint : (∫ f, F (DLoc.shift s f) ∂P) = ∫ g, F g ∂P := by
      calc
        _ = ∫ g, F g ∂(P.map (DLoc.shift s)) := by
          rw [integral_map (DLoc.measurable_shift_fixed s).aemeasurable hFM.aestronglyMeasurable]
        _ = _ := by rw [map_shift_stableLocalLaw ⟨hα.1, hα.2.le⟩]
    filter_upwards [hc] with f hf
    rw [hf, hint]
  calc
    P[killedExp b t | DLoc.filtration s] =ᵐ[P]
        P[fun f => killedExp b s f * F (DLoc.shift s f) | DLoc.filtration s] :=
      condExp_congr_ae (Eventually.of_forall hdecomp)
    _ =ᵐ[P] fun f => killedExp b s f *
        P[fun g => F (DLoc.shift s g) | DLoc.filtration s] f := by
      have hprod : Integrable (fun f => killedExp b s f * F (DLoc.shift s f)) P := by
        rw [show (fun f => killedExp b s f * F (DLoc.shift s f)) = killedExp b t from
          funext fun f => (hdecomp f).symm]
        exact integrable_killedExp hα hb t
      exact condExp_mul_of_stronglyMeasurable_left (stronglyAdapted_killedExp b s) hprod
        hFshift_int
    _ =ᵐ[P] fun f => killedExp b s f * ∫ g, F g ∂P := by
      filter_upwards [hcond] with f hf
      rw [hf]
    _ =ᵐ[P] killedExp b s := by
      filter_upwards [] with f
      rw [show (∫ g, F g ∂P) = 1 from hone d, mul_one]

theorem isStronglyProgressive_killedExp (b : ℝ) :
    IsStronglyProgressive DLoc.filtration (killedExp b) := by
  apply IsProgressive.isStronglyProgressive
  intro T
  let τ : DLoc → ℝ≥0∞ := fun f => min (firstLargeJumpTime f 1) (T : ℝ≥0∞)
  have hτ : Measurable[DLoc.filtration T] τ :=
    (isStoppingTime_bigJump.min_const T).measurable_of_le (fun _ => min_le_right _ _)
  have hle : MeasurableSet[DLoc.filtration T] {f | firstLargeJumpTime f 1 ≤ (T : ℝ≥0∞)} :=
    isStoppingTime_bigJump.measurableSet_le T
  let m : MeasurableSpace (Iic T × DLoc) := Subtype.instMeasurableSpace.prod (DLoc.filtration T)
  have hset : MeasurableSet[m] {p : Iic T × DLoc |
      ((p.1 : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime p.2 1} := by
    have h1 : MeasurableSet[m] {p : Iic T × DLoc | τ p.2 ≤ ((p.1 : ℝ≥0) : ℝ≥0∞)} :=
      measurableSet_le (hτ.comp measurable_snd)
        (measurable_coe_nnreal_ennreal.comp (measurable_subtype_coe.comp measurable_fst))
    have h2 : MeasurableSet[m] {p : Iic T × DLoc | firstLargeJumpTime p.2 1 ≤ (T : ℝ≥0∞)} :=
      measurable_snd hle
    convert (h1.inter h2).compl using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, τ]
    have hpT : ((p.1 : ℝ≥0) : ℝ≥0∞) ≤ T := by exact_mod_cast p.1.2
    constructor
    · rintro h ⟨hmin, hδT⟩
      rw [min_eq_left hδT] at hmin
      exact absurd h (not_lt.mpr hmin)
    · intro h
      by_contra hc
      rw [not_lt] at hc
      exact h ⟨by rw [min_eq_left (hc.trans hpT)]; exact hc, hc.trans hpT⟩
  unfold killedExp
  refine Measurable.ite hset ?_ measurable_const
  exact Real.measurable_exp.comp (measurable_const.mul
    (DLoc.isStronglyProgressive_eval.isProgressive T))

theorem continuousWithinAt_killedExp (b : ℝ) (f : DLoc) (r : ℝ≥0) :
    ContinuousWithinAt (fun s => killedExp b s f) (Ici r) r := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  by_cases hr : (r : ℝ≥0∞) < firstLargeJumpTime f 1
  · have hev : ∀ᶠ s in 𝓝[Ioi r] r, killedExp b s f = Real.exp (-b * f.1 s) := by
      have : ∀ᶠ s : ℝ≥0 in 𝓝 r, (s : ℝ≥0∞) < firstLargeJumpTime f 1 :=
        (ENNReal.continuous_coe.tendsto r).eventually (eventually_lt_nhds hr)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s hs
      simp only [killedExp, ite_eq_left hs]
    have hval : killedExp b r f = Real.exp (-b * f.1 r) := by
      simp only [killedExp, ite_eq_left hr]
    rw [ContinuousWithinAt, hval]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    exact (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -b)).mul (f.2.isRightContinuous r))
  · have hzero : ∀ s ∈ Ioi r, killedExp b s f = 0 := by
      intro s hs
      simp only [killedExp]
      rw [ite_eq_right]
      intro h
      exact hr (lt_trans (by exact_mod_cast hs) h)
    have hval : killedExp b r f = 0 := by simp only [killedExp, ite_eq_right hr]
    rw [ContinuousWithinAt, hval]
    exact tendsto_nhdsWithin_congr (fun s hs => (hzero s hs).symm) tendsto_const_nhds

theorem measurableSet_passage_lt_bigJump :
    MeasurableSet {f | ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1} :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_passageTime 1))
    measurable_firstLargeJumpTime

theorem untopA_coe (r : ℝ≥0) : ((r : WithTop ℝ≥0).untopA) = r := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  exact (WithTop.untop_eq_iff _).2 rfl

/-- **Bertoin's identity at level one**: `P(T₁ < δ) = e^{-b}`, when the killed exponential process
has mean one. -/
theorem measure_passage_lt_bigJump {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b)
    (hone : ∀ t, ∫ f, killedExp b t f ∂(stableLocalLaw α : Measure DLoc) = 1) :
    (stableLocalLaw α : Measure DLoc)
      {f | ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1} =
      ENNReal.ofReal (Real.exp (-b)) := by
  let P : Measure DLoc := stableLocalLaw α
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  have hM := martingale_killedExp hα hb hone
  let T : DLoc → WithTop ℝ≥0 := firstPassageBelow 1
  have hT : IsStoppingTime DLoc.filtration T := isStoppingTime_firstPassageBelow 1
  let τ : ℕ → DLoc → WithTop ℝ≥0 := fun n f => min (T f) (((n : ℝ≥0)) : WithTop ℝ≥0)
  have hτ : ∀ n, IsStoppingTime DLoc.filtration (τ n) := fun n => hT.min_const (n : ℝ≥0)
  have hτle : ∀ n f, τ n f ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun n f => min_le_right _ _
  have hos : ∀ n, stoppedValue (killedExp b) (τ n) =ᵐ[P]
      P[killedExp b (n : ℝ≥0) | (hτ n).measurableSpace] :=
    fun n => stoppedValue_ae_eq_condExp_of_ae_rightContinuous hM
      (isStronglyProgressive_killedExp b)
      (Eventually.of_forall fun f r => continuousWithinAt_killedExp b f r) (hτ n) (hτle n)
  have hint : ∀ n : ℕ, ∫ f, stoppedValue (killedExp b) (τ n) f ∂P = 1 := by
    intro n
    rw [integral_congr_ae (hos n), integral_condExp (hτ n).measurableSpace_le]
    exact hone (n : ℝ≥0)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (stoppedValue (killedExp b) (τ n)) P := fun n =>
    (stronglyMeasurable_condExp.mono (hτ n).measurableSpace_le).aestronglyMeasurable.congr
      (hos n).symm
  let S : Set DLoc := {f | ((passageTime 1 f : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime f 1}
  let L : DLoc → ℝ := S.indicator (fun _ => Real.exp b)
  have hgood : ∀ᵐ f ∂P, f.1 0 = 0 ∧ (∀ t : ℝ≥0, Function.leftLim f.1 t ≤ f.1 t) ∧
      T f = (passageTime 1 f : WithTop ℝ≥0) ∧ f.1 (passageTime 1 f) = -1 := by
    filter_upwards [ae_eval_zero_stableLocalLaw hα', ae_leftLim_le_stableLocalLaw hα',
      ae_passageTime_eq_firstPassageBelow hα', ae_creeping_passageTime hα'] with f h0 hn hT hc
    refine ⟨h0, hn, hT.1 1, ?_⟩
    rw [hc 1]
    simp
  have hval_le : ∀ f, (∀ t : ℝ≥0, Function.leftLim f.1 t ≤ f.1 t) → f.1 0 = 0 →
      ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ T f → -1 ≤ f.1 r := by
    intro f hn h0 r hr
    have hT' : T f = DLoc.strictPassageBelow (-1) f := by
      simp [T, firstPassageBelow]
    rcases hr.lt_or_eq with hlt | heq
    · rw [hT'] at hlt
      exact le_eval_of_lt_strictPassageBelow hlt
    · rw [hT'] at heq
      exact (eval_eq_of_strictPassageBelow_eq_coe hn heq.symm (by rw [h0]; norm_num)).ge
  have hbound : ∀ n : ℕ, ∀ᵐ f ∂P, ‖stoppedValue (killedExp b) (τ n) f‖ ≤ Real.exp b := by
    intro n
    filter_upwards [hgood] with f hf
    change ‖killedExp b ((τ n f).untopA) f‖ ≤ Real.exp b
    have hfin : τ n f ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτle n f)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hr, untopA_coe, Real.norm_of_nonneg (killedExp_nonneg b r f)]
    have hrT : (r : WithTop ℝ≥0) ≤ T f := hr ▸ min_le_left _ _
    have h1 := hval_le f hf.2.1 hf.1 r hrT
    unfold killedExp
    split_ifs
    · exact Real.exp_le_exp.mpr (by nlinarith)
    · exact (Real.exp_pos b).le
  have hlim : ∀ᵐ f ∂P, Tendsto (fun n => stoppedValue (killedExp b) (τ n) f) atTop
      (𝓝 (L f)) := by
    filter_upwards [hgood] with f hf
    obtain ⟨N, hN⟩ := exists_nat_ge (passageTime 1 f : ℝ)
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro n hn
    have hτn : τ n f = (passageTime 1 f : WithTop ℝ≥0) := by
      simp only [τ]
      rw [hf.2.2.1]
      apply min_eq_left
      exact_mod_cast (show (passageTime 1 f : ℝ) ≤ (n : ℝ) from
        hN.trans (by exact_mod_cast hn))
    change killedExp b ((τ n f).untopA) f = L f
    rw [hτn, untopA_coe]
    simp only [killedExp, L, S, indicator, mem_ofPred_eq, hf.2.2.2]
    split_ifs <;> simp
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : DLoc => Real.exp b)
    hmeas (integrable_const _) hbound hlim
  have hL : ∫ f, L f ∂P = 1 := by
    apply tendsto_nhds_unique hDCT
    simp only [hint]
    exact tendsto_const_nhds
  rw [integral_indicator_const _ measurableSet_passage_lt_bigJump, smul_eq_mul] at hL
  have hreal : P.real S = Real.exp (-b) := by
    rw [Real.exp_neg]
    field_simp
    linarith
  change P S = _
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)]

end Looptrees.Proofs.Proposition3_10
