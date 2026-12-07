module

public import Looptrees.Defs
public import BGW.StableTrees.Attraction.CanonicalAttraction
public import BGW.StableTrees.Attraction.LaplaceExpansion
public import BGW.StableTrees.Attraction.QuantileInversion
public import BGW.StableTrees.Attraction.TailTransfer

/-!
# Corollary 1.3, auxiliary: from the offspring tail to stable attraction

If `μ([k, ∞)) ∼ c k^{-α}` with `1 < α < 2`, the step law `μ(· + 1)` has a tail regularly varying
of index `-α` (`isRegVaryAtTop_stepLaw_tail`), hence is attracted to the `α`-stable law with the
canonical norming, which is asymptotic to `(c |Γ(1-α)| m)^{1/α}` (`norming_ratio`).

To match the deterministic amplitude `B_{⌊n/μ₀⌋}` of the leaf-conditioned invariance principle
with `n^{1/α}` exactly, we use the norming `Bmod α c μ₀`, asymptotic to the canonical one, with
`Bmod α c μ₀ ⌊n/μ₀⌋ = (c |Γ(1-α)| / μ₀)^{1/α} n^{1/α}` (`Bmod_floor`); attraction is preserved
under asymptotically equivalent normings (`isRealStableAttracted_of_ratio`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open BGW BGW.StableTrees BGW.StableTrees.Attraction BGW.Analysis.RegularVariation

namespace Looptrees.Proofs.Corollary1_3

/-- Real stable attraction is preserved by asymptotically equivalent normings. -/
theorem isRealStableAttracted_of_ratio {ν : ProbabilityMeasure ℝ} {θ : ℝ} {B B' : ℕ → ℝ}
    (h : IsRealStableAttracted ν θ B) (hr : Tendsto (fun n => B n / B' n) atTop (𝓝 1))
    (hpos : ∀ᶠ n in atTop, 0 < B' n) : IsRealStableAttracted ν θ B' := by
  refine ⟨h.index_mem, hpos, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hm := h.tendsto_charFun_pow_moving (m := id) tendsto_id
    (u := fun n => t * (B n / B' n)) (u₀ := t) (by simpa using hr.const_mul t)
  refine hm.congr' ?_
  filter_upwards [h.pos, hpos] with n hn hn'
  rw [BGW.Probability.RealWalk.charFun_scaledSumLaw]
  simp only [id]
  congr 2
  field_simp

variable {α c : ℝ} {μ : PMF ℕ}

/-- The step-law tail is asymptotic to `c x^{-α}`. -/
theorem tendsto_stepLaw_tail_div (hc : 0 < c)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    Tendsto (fun x : ℝ => (stepLaw μ).real {z : ℤ | x < (z : ℝ)} / (c * x ^ (-α))) atTop
      (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => (μ.toMeasure (Ici k)).toReal / (c * (k : ℝ) ^ (-α))) atTop
      (𝓝 1) := by
    have hnz : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (-α) ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      positivity
    exact (isEquivalent_iff_tendsto_one hnz).mp htail
  let k : ℝ → ℕ := fun x => ⌊x⌋₊ + 2
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_add_right _ _) tendsto_nat_floor_atTop
  have h2 := h1.comp hk
  have h3 : Tendsto (fun x : ℝ => ((k x : ℝ) / x)) atTop (𝓝 1) := by
    have hf := tendsto_nat_floor_div_atTop (R := ℝ)
    have h2x : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := hf.add h2x
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [k, Nat.cast_add, Nat.cast_ofNat]
    field_simp
  have h4 : Tendsto (fun x : ℝ => ((k x : ℝ) / x) ^ (-α)) atTop (𝓝 1) := by
    have := h3.rpow_const (p := -α) (Or.inl one_ne_zero)
    simpa using this
  have h5 := h2.mul h4
  rw [one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [TailTransfer.stepLaw_tail_eq μ hx.le]
  have hkx : (0 : ℝ) < k x := by positivity
  rw [Real.div_rpow hkx.le hx.le]
  have : (0 : ℝ) < (k x : ℝ) ^ (-α) := Real.rpow_pos_of_pos hkx _
  have : (0 : ℝ) < x ^ (-α) := Real.rpow_pos_of_pos hx _
  field_simp
  rfl

/-- The step-law tail is regularly varying of index `-α`. -/
theorem isRegVaryAtTop_stepLaw_tail (hc : 0 < c)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    IsRegVaryAtTop (fun x : ℝ => (stepLaw μ).real {z : ℤ | x < (z : ℝ)}) (-α) := by
  intro l hl
  have h := tendsto_stepLaw_tail_div hc htail
  have h1 := h.comp (tendsto_id.const_mul_atTop hl)
  have h2 := (h1.div h (by norm_num)).const_mul (l ^ (-α))
  rw [div_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_nhds one_pos)] with x hx hx1
  simp only [Pi.div_apply, Function.comp_apply, id]
  rw [Real.mul_rpow hl.le hx.le]
  have : (0 : ℝ) < x ^ (-α) := Real.rpow_pos_of_pos hx _
  have : (0 : ℝ) < l ^ (-α) := Real.rpow_pos_of_pos hl _
  have h0 : (stepLaw μ).real {z : ℤ | x < (z : ℝ)} ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hx1
    exact lt_irrefl _ hx1
  field_simp

/-- The canonical norming is asymptotic to `(c |Γ(1-α)| m)^{1/α}`. -/
theorem norming_ratio (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    Tendsto (fun m : ℕ => norming (stepLaw μ) α m /
      (c * |Real.Gamma (1 - α)| * m) ^ (1 / α)) atTop (𝓝 1) := by
  have hT := isRegVaryAtTop_stepLaw_tail hc htail
  have hα0 : 0 < α := by linarith
  have hQ := QuantileInversion.tailQuantile_tendsto_atTop hα0 hT
  have hnT := QuantileInversion.tailQuantile_mul_tail hα0 hT
  have hratio := (tendsto_stepLaw_tail_div hc htail).comp hQ
  set Q := tailQuantile (stepLaw μ) with hQdef
  set f := fun x : ℝ => (stepLaw μ).real {z : ℤ | x < (z : ℝ)} with hf
  have hX : Tendsto (fun n : ℕ => (n : ℝ) * c * Q n ^ (-α)) atTop (𝓝 1) := by
    have := hnT.div hratio one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hratio.eventually (eventually_gt_nhds one_pos),
      hQ.eventually (eventually_gt_atTop 0)] with n hn hQn
    simp only [Function.comp_apply] at hn ⊢
    have h0 : f (Q n) ≠ 0 := by
      intro h0
      simp only [hf] at h0
      rw [h0, zero_div] at hn
      exact lt_irrefl _ hn
    have : (0 : ℝ) < Q n ^ (-α) := Real.rpow_pos_of_pos hQn _
    simp only [hf] at h0
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  have hY := hX.rpow_const (p := -(1 / α)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hY
  have hGneg := gamma_one_sub_neg hα.1 hα.2
  have hG : 0 < -Real.Gamma (1 - α) := by linarith
  refine hY.congr' ?_
  filter_upwards [hQ.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hQn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [LaplaceExpansion.norming_eq_tailNorming (stepLaw_lt_neg_one μ) hα.1 hα.2 hT,
    LaplaceExpansion.tailNorming, abs_of_neg hGneg]
  rw [show c * -Real.Gamma (1 - α) * n = -Real.Gamma (1 - α) * (c * n) by ring,
    Real.mul_rpow hG.le (by positivity)]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hQn.le _), ← Real.rpow_mul hQn.le,
    show -α * -(1 / α) = 1 by field_simp, Real.rpow_one, mul_comm (n : ℝ) c,
    Real.rpow_neg (by positivity)]
  have : (0 : ℝ) < (-Real.Gamma (1 - α)) ^ (1 / α) := Real.rpow_pos_of_pos hG _
  have : (0 : ℝ) < (c * n) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
  field_simp
  rfl

/-- The step law is attracted to the `α`-stable law, with the canonical norming. -/
theorem isRealStableAttracted_norming_of_tail (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (hcrit : IsCritical μ)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    IsRealStableAttracted (realOffspringStepLaw μ) α (norming (stepLaw μ) α) := by
  have hT := isRegVaryAtTop_stepLaw_tail hc htail
  have h := CanonicalAttraction.isStableAttracted_of_regVary_tail (stepLaw_lt_neg_one μ)
    (integrable_stepLaw hcrit) hα.1 hα.2 hT
  rw [mean_stepLaw hcrit] at h
  exact h.isRealStableAttracted

/-! ### A norming adapted to the floor index `⌊n / μ₀⌋` -/

open Classical in
/-- `rIdx μ₀ m = n / μ₀` when `m = ⌊n / μ₀⌋` (such an `n` is unique when `0 < μ₀ ≤ 1`), and
`m` otherwise. -/
noncomputable def rIdx (μ₀ : ℝ) (m : ℕ) : ℝ :=
  if h : ∃ n : ℕ, ⌊(n : ℝ) / μ₀⌋₊ = m then (Nat.find h : ℝ) / μ₀ else m

theorem floor_div_strictMono {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) :
    StrictMono (fun n : ℕ => ⌊(n : ℝ) / μ₀⌋₊) := by
  intro a b hab
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hle : (a : ℝ) / μ₀ + 1 ≤ (b : ℝ) / μ₀ := by
    rw [div_add_one h0.ne', div_le_div_iff_of_pos_right h0]
    linarith
  have h2 := Nat.floor_mono hle
  rw [Nat.floor_add_one (by positivity)] at h2
  simp only
  omega

theorem rIdx_floor {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) (n : ℕ) :
    rIdx μ₀ ⌊(n : ℝ) / μ₀⌋₊ = (n : ℝ) / μ₀ := by
  classical
  have h : ∃ k : ℕ, ⌊(k : ℝ) / μ₀⌋₊ = ⌊(n : ℝ) / μ₀⌋₊ := ⟨n, rfl⟩
  rw [rIdx, dite_eq_left h]
  have := (floor_div_strictMono h0 h1).injective (Nat.find_spec h)
  rw [this]

theorem rIdx_bounds {μ₀ : ℝ} (h0 : 0 < μ₀) (m : ℕ) :
    (m : ℝ) ≤ rIdx μ₀ m ∧ rIdx μ₀ m < m + 1 := by
  classical
  unfold rIdx
  split_ifs with h
  · have hs := Nat.find_spec h
    have hnn : (0 : ℝ) ≤ (Nat.find h : ℝ) / μ₀ := by positivity
    constructor
    · have := Nat.floor_le hnn
      rw [hs] at this
      exact this
    · have := Nat.lt_floor_add_one ((Nat.find h : ℝ) / μ₀)
      rw [hs] at this
      exact this
  · exact ⟨le_rfl, by linarith⟩

/-- The norming `(c |Γ(1-α)| r(m))^{1/α}`, equal to `(c |Γ(1-α)| / μ₀)^{1/α} n^{1/α}` at
`m = ⌊n / μ₀⌋`. -/
noncomputable def Bmod (α c μ₀ : ℝ) (m : ℕ) : ℝ :=
  (c * |Real.Gamma (1 - α)| * rIdx μ₀ m) ^ (1 / α)

theorem Bmod_floor {μ₀ : ℝ} (hc : 0 < c) (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) (n : ℕ) :
    Bmod α c μ₀ ⌊(n : ℝ) / μ₀⌋₊ =
      (c * |Real.Gamma (1 - α)| / μ₀) ^ (1 / α) * (n : ℝ) ^ (1 / α) := by
  rw [Bmod, rIdx_floor h0 h1, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  ring

theorem tendsto_Bmod_ratio {μ₀ : ℝ} (hc : 0 < c) (hΓ : 0 < |Real.Gamma (1 - α)|)
    (h0 : 0 < μ₀) :
    Tendsto (fun m : ℕ => Bmod α c μ₀ m / (c * |Real.Gamma (1 - α)| * m) ^ (1 / α)) atTop
      (𝓝 1) := by
  have hr : Tendsto (fun m : ℕ => rIdx μ₀ m / m) atTop (𝓝 1) := by
    have hu : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [le_div_iff₀ hm', one_mul]
      exact (rIdx_bounds h0 m).1
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_iff₀ hm', add_mul, one_mul, div_mul_cancel₀ _ hm'.ne']
      exact (rIdx_bounds h0 m).2.le
  have := hr.rpow_const (p := 1 / α) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrpos : 0 < rIdx μ₀ m := hm'.trans_le (rIdx_bounds h0 m).1
  rw [Bmod, Real.mul_rpow (by positivity) hrpos.le, Real.mul_rpow (by positivity) hm'.le,
    Real.div_rpow hrpos.le hm'.le]
  have : (0 : ℝ) < (c * |Real.Gamma (1 - α)|) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
  have : (0 : ℝ) < (m : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hm' _
  field_simp

/-- The step law is attracted to the `α`-stable law with the norming `Bmod α c μ₀`. -/
theorem isRealStableAttracted_Bmod {μ₀ : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (hcrit : IsCritical μ)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) (h0 : 0 < μ₀) :
    IsRealStableAttracted (realOffspringStepLaw μ) α (Bmod α c μ₀) := by
  have hΓ : 0 < |Real.Gamma (1 - α)| := abs_pos.mpr (gamma_one_sub_neg hα.1 hα.2).ne
  refine isRealStableAttracted_of_ratio (isRealStableAttracted_norming_of_tail hα hc hcrit htail)
    ?_ ?_
  · have h := (norming_ratio hα hc htail).div (tendsto_Bmod_ratio hc hΓ h0) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < (c * |Real.Gamma (1 - α)| * m) ^ (1 / α) :=
      Real.rpow_pos_of_pos (by positivity) _
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this.ne']
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hrpos : 0 < rIdx μ₀ m := hm'.trans_le (rIdx_bounds h0 m).1
    exact Real.rpow_pos_of_pos (by positivity) _

end Looptrees.Proofs.Corollary1_3
