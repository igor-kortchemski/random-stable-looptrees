module

public import Looptrees.Defs
import BGW.Skorokhod.ScalingTimeChange
import BGW.Looptrees.ParameterOneAuxBridge

/-!
# Proof of Proposition 3.6

Helper declarations for the proof of Proposition 3.6 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

Route. The library's alignment engine `ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one`
shows that, as `α ↓ 1`, the excursion is with high probability uniformly within `e` of a ramp
`t ↦ 1_{s ≤ t} - t` with a jump at some time `s > 0`. For a nonnegative path this forces `s ≤ e`.
Deterministically, the reversed path extended to `[0,2]` is then J1-close to the extension of
`t 1_{t < 1}`, through the time change `t ↦ t / (1 - s)` on `[0,1]`, which sends the reversed jump
time `1 - s` to `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Proposition3_6

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- The extension map `D 1 ℝ → D 2 ℝ` by the terminal value. -/
noncomputable abbrev extendTwo : D 1 ℝ → D 2 ℝ :=
  extendConst (E := ℝ) (T := 2) zero_le_one one_le_two

/-- Left limits of a càdlàg path close to `c - u` on a left neighbourhood. -/
theorem abs_leftLim_sub_le_of_eventually (f : D 1 ℝ) (t : unitInterval)
    [NeBot (𝓝[<] t)] (c e : ℝ)
    (h : ∀ᶠ u in 𝓝[<] t, |f u - (c - (u : ℝ))| ≤ e) :
    |Function.leftLim f t - (c - (t : ℝ))| ≤ e := by
  have hc : Continuous (fun u : unitInterval => c - (u : ℝ)) :=
    continuous_const.sub continuous_subtype_val
  exact isClosed_Iic.mem_of_tendsto
    (((isCadlag f).tendsto_nhdsLT_leftLim t).sub
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs h

/-- Left limits of a path aligned with the ramp `1_{s ≤ t} - t` (`s > 0`) are aligned with
`1_{s < t} - t`, including at `t = 0` (where the left limit is the value). -/
theorem abs_leftLim_sub_le_of_aligned (f : D 1 ℝ) (s : unitInterval) (hs : 0 < (s : ℝ)) {e : ℝ}
    (h : ∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e)
    (x : unitInterval) :
    |Function.leftLim f x - ((if s < x then 1 else 0) - (x : ℝ))| ≤ e := by
  rcases eq_or_neBot (𝓝[<] x) with hz | hn
  · rw [leftLim_eq_of_eq_bot _ hz]
    have hx0 : (x : ℝ) = 0 := by
      by_contra hx
      have hpos : (0 : unitInterval) < x :=
        lt_of_le_of_ne unitInterval.nonneg' (fun h' => hx (by rw [← h']; rfl))
      have : NeBot (𝓝[<] x) := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      exact this.ne hz
    have h1 : ¬ s ≤ x := fun h' => by
      have : (s : ℝ) ≤ x := h'
      linarith
    have h2 : ¬ s < x := fun h' => h1 h'.le
    simpa only [h1, h2, ite_false] using h x
  · by_cases hsx : s < x
    · rw [ite_eq_left hsx]
      apply abs_leftLim_sub_le_of_eventually f x 1 e
      have hnear : ∀ᶠ u in 𝓝[<] x, s < u :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hsx)
      filter_upwards [hnear] with u hu
      simpa only [ite_eq_left hu.le] using h u
    · rw [ite_eq_right hsx]
      apply abs_leftLim_sub_le_of_eventually f x 0 e
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hus : ¬ s ≤ u := fun h' => hsx (lt_of_le_of_lt h' hu)
      simpa only [ite_eq_right hus] using h u

/-- For a nonnegative path aligned with error `e` at a jump time `s`, `s ≤ e`. -/
theorem le_of_aligned_of_nonneg (f : D 1 ℝ) (hf : ∀ t, 0 ≤ f t) (s : unitInterval) {e : ℝ}
    (h : ∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e) :
    (s : ℝ) ≤ e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (h s)
  by_contra hlt
  push Not at hlt
  let t : unitInterval := ⟨(e + s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
  have hts : ¬ s ≤ t := by
    intro h'
    have : (s : ℝ) ≤ (e + s) / 2 := h'
    linarith
  have hb := (abs_le.mp (by simpa only [ite_eq_right hts] using h t :
    |f t - (0 - (t : ℝ))| ≤ e)).2
  have : (t : ℝ) = (e + s) / 2 := rfl
  linarith [hf t]

/-- Time changes of `[0,2]` which are the linear scaling `t ↦ t / (1 - s)` on `[0,1]`, with
displacement at most `ε`, exist for every small `s > 0`. -/
theorem exists_timeChange_two_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → s ≤ 1 / 2 →
      ∃ γ : TimeChange 2, (∀ t : Icc (0 : ℝ) 2, (t : ℝ) ≤ 1 → (γ t : ℝ) = (1 - s)⁻¹ * t) ∧
        ∀ t : Icc (0 : ℝ) 2, |(γ t : ℝ) - t| ≤ ε := by
  have hpos (i : ℝ) : 0 < 1 - min i (1 / 2) := by
    have := min_le_right i (1 / 2); linarith
  let sc : ℝ → Ioi (0 : ℝ) := fun i => ⟨(1 - min i (1 / 2))⁻¹, inv_pos.mpr (hpos i)⟩
  have hcont : Continuous (fun i : ℝ => (1 - min i (1 / 2))⁻¹) :=
    (continuous_const.sub (continuous_id.min continuous_const)).inv₀ (fun i => (hpos i).ne')
  have hlim : Tendsto (fun i => (sc i : ℝ)) (𝓝 0) (𝓝 1) := by
    have := hcont.tendsto 0
    norm_num at this
    exact this
  have hev := eventually_exists_timeChange_scale (T := 2) (a := 1) zero_lt_one one_lt_two
    hlim hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun s hs hsδ hs2 => ?_⟩
  have hd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsδ
  obtain ⟨γ, hγ, hdisp⟩ := hball hd
  refine ⟨γ, fun t ht => ?_, hdisp⟩
  rw [hγ t ht]
  simp only [sc, min_eq_left hs2]

/-- The reversed time `1 - min t 1 ∈ [0,1]` of a time `t ∈ [0,2]`. -/
def revTime (t : Icc (0 : ℝ) 2) : unitInterval :=
  ⟨1 - min (t : ℝ) 1, by
    have h1 := min_le_right (t : ℝ) 1
    have h2 := le_min t.2.1 (zero_le_one' ℝ)
    exact ⟨by linarith, by linarith⟩⟩

theorem coe_revTime (t : Icc (0 : ℝ) 2) : (revTime t : ℝ) = 1 - min (t : ℝ) 1 := rfl

/-- Pointwise value of the extended reversed path. -/
theorem extendTwo_reversedPath_apply (f : D 1 ℝ) (t : Icc (0 : ℝ) 2) :
    extendTwo (reversedPath f) t = Function.leftLim f (revTime t) := by
  change -(reverseBridge f _) = _
  rw [reverseBridge_apply, neg_neg]
  rfl

/-- Pointwise value of the extended limit path: `t` before `1`, zero after. -/
theorem extendTwo_tIndicatorPath_apply (t : Icc (0 : ℝ) 2) :
    extendTwo tIndicatorPath t = if 1 ≤ (t : ℝ) then 0 else (t : ℝ) := by
  change -(singleJumpBridge 1 _) = _
  rw [singleJumpBridge_apply]
  by_cases ht : 1 ≤ (t : ℝ)
  · have h1 : (1 : unitInterval) ≤ ⟨min (t : ℝ) 1, le_min t.2.1 zero_le_one,
        min_le_right _ _⟩ := by
      change (1 : ℝ) ≤ min (t : ℝ) 1
      rw [min_eq_right ht]
    rw [ite_eq_left h1, ite_eq_left ht]
    change -(1 - min (t : ℝ) 1) = 0
    rw [min_eq_right ht]; ring
  · have h1 : ¬ (1 : unitInterval) ≤ ⟨min (t : ℝ) 1, le_min t.2.1 zero_le_one,
        min_le_right _ _⟩ := by
      intro h'
      have : (1 : ℝ) ≤ min (t : ℝ) 1 := h'
      exact ht (this.trans (min_le_left _ _))
    rw [ite_eq_right h1, ite_eq_right ht]
    change -(0 - min (t : ℝ) 1) = _
    rw [min_eq_left (le_of_not_ge ht)]; ring

/-- The deterministic estimate: a path aligned with error `e` at a jump time `s ∈ (0, 1/2]`
has its extended reversed path within `max (displacement γ) (e + s)` of the extended limit. -/
theorem dist_extendTwo_le_of_aligned (f : D 1 ℝ) (s : unitInterval)
    (hs : 0 < (s : ℝ)) (hs2 : (s : ℝ) ≤ 1 / 2) {e : ℝ}
    (h : ∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e)
    (γ : TimeChange 2)
    (hγ : ∀ t : Icc (0 : ℝ) 2, (t : ℝ) ≤ 1 → (γ t : ℝ) = (1 - (s : ℝ))⁻¹ * t) :
    dist (extendTwo (reversedPath f)) (extendTwo tIndicatorPath) ≤
      max (⨆ t, |(γ t : ℝ) - t|) (e + s) := by
  rw [dist_eq_j1Dist]
  refine (j1Dist_le_timeChange_cost zero_le_two _ _ γ).trans (max_le_max le_rfl ?_)
  have : Nonempty (Icc (0 : ℝ) 2) := ⟨⟨0, le_rfl, zero_le_two⟩⟩
  apply ciSup_le
  intro t
  rw [Real.dist_eq, extendTwo_reversedPath_apply, extendTwo_tIndicatorPath_apply]
  set x : unitInterval := revTime t with hxdef
  have hx := abs_le.mp (abs_leftLim_sub_le_of_aligned f s hs h x)
  have hxv : (x : ℝ) = 1 - min (t : ℝ) 1 := coe_revTime t
  have h1s : 0 < 1 - (s : ℝ) := by linarith
  by_cases ht1 : (t : ℝ) ≤ 1
  · have hm : min (t : ℝ) 1 = t := min_eq_left ht1
    have hγt := hγ t ht1
    by_cases hts : (t : ℝ) < 1 - s
    · -- before the reversed jump: `G t ≈ t` and `H (γ t) = t / (1 - s)`
      have hsx : s < x := by
        change (s : ℝ) < x
        rw [hxv, hm]; linarith
      rw [ite_eq_left hsx] at hx
      have hlt : (γ t : ℝ) < 1 := by
        rw [hγt, inv_mul_lt_iff₀ h1s]; linarith
      rw [ite_eq_right (not_le.mpr hlt), hγt]
      have hdiff : |(t : ℝ) - (1 - (s : ℝ))⁻¹ * t| ≤ s := by
        have heq : (t : ℝ) - (1 - (s : ℝ))⁻¹ * t = -(s * ((1 - (s : ℝ))⁻¹ * t)) := by
          field_simp; ring
        rw [heq, abs_neg, abs_of_nonneg (by have := t.2.1; positivity)]
        have hq : (1 - (s : ℝ))⁻¹ * t ≤ 1 := by
          rw [inv_mul_le_iff₀ h1s]; linarith
        have hq0 : 0 ≤ (1 - (s : ℝ))⁻¹ * t := by have := t.2.1; positivity
        nlinarith
      rw [hxv, hm] at hx
      have := abs_le.mp hdiff
      rw [abs_le]; constructor <;> linarith
    · -- after the reversed jump, up to time `1`: `G t ≈ -(1 - t)` and `H (γ t) = 0`
      have hsx : ¬ s < x := by
        intro h'
        have : (s : ℝ) < x := h'
        rw [hxv, hm] at this; linarith
      rw [ite_eq_right hsx] at hx
      have hge : (1 : ℝ) ≤ γ t := by
        rw [hγt, le_inv_mul_iff₀ h1s]; linarith
      rw [ite_eq_left hge, sub_zero]
      rw [hxv, hm] at hx
      rw [abs_le]; constructor <;> linarith
  · -- after time `1`: `G t = f 0` and `H (γ t) = 0`
    have hm : min (t : ℝ) 1 = 1 := min_eq_right (le_of_not_ge ht1)
    have hsx : ¬ s < x := by
      intro h'
      have : (s : ℝ) < x := h'
      rw [hxv, hm] at this; linarith
    rw [ite_eq_right hsx] at hx
    have hγ1 : (1 : ℝ) ≤ (1 - (s : ℝ))⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one h1s]; linarith
    let one : Icc (0 : ℝ) 2 := ⟨1, zero_le_one, one_le_two⟩
    have hmono : γ one ≤ γ t := γ.monotone (by change (1 : ℝ) ≤ t; linarith)
    have hge : (1 : ℝ) ≤ γ t := by
      have h1 : (γ one : ℝ) = (1 - (s : ℝ))⁻¹ * 1 := hγ one le_rfl
      have : (γ one : ℝ) ≤ γ t := hmono
      rw [h1, mul_one] at this
      linarith
    rw [ite_eq_left hge, sub_zero]
    rw [hxv, hm] at hx
    rw [abs_le]; constructor <;> linarith

/-- The extended reversed path, as a measurable map. -/
theorem measurable_extendTwo_reversedPath :
    Measurable (fun f : D 1 ℝ => extendTwo (reversedPath f)) :=
  (lipschitzWith_one_extendConst zero_le_one one_le_two).continuous.measurable.comp
    ((D.measurable_postcomp _).comp measurable_reverseBridge)

/-- The probability that the extended reversed excursion is `ε`-far from the limit vanishes. -/
theorem tendsto_error_at_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
      {f | ε < dist (extendTwo (reversedPath f)) (extendTwo tIndicatorPath)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  set A : Set (D 1 ℝ) :=
    {f | ε < dist (extendTwo (reversedPath f)) (extendTwo tIndicatorPath)} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const
      (measurable_extendTwo_reversedPath.dist measurable_const)
  obtain ⟨δ, hδ, hγ⟩ := exists_timeChange_two_scale (half_pos hε)
  let η : ℝ := min (ε / 4) (min (δ / 2) (1 / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hbad := ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one
    (fun _ ha _ he => tendsto_stableExcursionLaw_uniform_at_one ha he)
    (hA.inter measurableSet_goodLoopExcursions) hη (by
      intro f s e he heη hs halign hfB
      obtain ⟨hfA, hfgood⟩ := hfB
      have hse : (s : ℝ) ≤ e := le_of_aligned_of_nonneg f hfgood.1.2.2.1 s halign
      have hη1 : η ≤ ε / 4 := min_le_left _ _
      have hη2 : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη3 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨γ, hγs, hdisp⟩ := hγ s hs (by linarith) (by linarith)
      have hd := dist_extendTwo_le_of_aligned f s hs (by linarith) halign γ hγs
      have : Nonempty (Icc (0 : ℝ) 2) := ⟨⟨0, le_rfl, zero_le_two⟩⟩
      have hsup : (⨆ t, |(γ t : ℝ) - t|) ≤ ε / 2 := ciSup_le hdisp
      have : dist (extendTwo (reversedPath f)) (extendTwo tIndicatorPath) ≤ ε / 2 :=
        hd.trans (max_le hsup (by linarith))
      exact (not_lt.mpr (this.trans (by linarith))) hfA)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθa hθb
  have hθ : 1 < θ ∧ θ < 2 := ⟨hθa, hθb⟩
  have hg : ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
    (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions hθ)
  rw [measureReal_def, measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hg] with f hf hfA
  exact ⟨hfA, hf⟩

/-- **Proposition 3.6** (corrected). -/
theorem main :
    Tendsto (fun α => (levyExcLaw α).map
        (fun f => extendConst (T := 2) zero_le_one one_le_two (reversedPath f)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (extendConst (T := 2) zero_le_one one_le_two tIndicatorPath))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hconst (n : ℕ) :
      (levyExcLaw (q n)).map (fun _ : D 1 ℝ => extendTwo tIndicatorPath) =
        diracProba (extendTwo tIndicatorPath) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (levyExcLaw (q n) : Measure (D 1 ℝ)).map (fun _ => extendTwo tIndicatorPath) =
      Measure.dirac (extendTwo tIndicatorPath)
    rw [Measure.map_const, measure_univ, one_smul]
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun n => levyExcLaw (q n)) (F := fun _ f => extendTwo (reversedPath f))
    (G := fun _ _ => extendTwo tIndicatorPath)
    (fun _ => measurable_extendTwo_reversedPath) (fun _ => measurable_const)
    (fun ε hε => ?_) ?_
  · exact (tendsto_error_at_one hε).comp hq
  · simpa only [hconst] using tendsto_const_nhds
      (x := diracProba (extendTwo tIndicatorPath)) (f := (atTop : Filter ℕ))

end Looptrees.Proofs.Proposition3_6
