module

public import Looptrees.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 3.10: the constant `β`

The series `∑ (-1)^n b^n / ((n - α) n!)` of Proposition 3.10 equals the integral form
`F(b) = ∫₀¹ (e^{-bu} - 1 + bu) u^{-1-α} du + b/(α-1) - 1/α` (Bertoin 2011, (3) ⇔ (5)); `F` is
strictly increasing on `[0,∞)`, negative at `0` and positive at `1`, so the series has a unique
positive zero `β`. With the Lévy measure `Π(dz) = c_α z^{-1-α} dz` of the stable process,
`b^α - ∫_{(1,∞)} e^{-bz} Π(dz) = c_α F(b)` (Lévy–Khintchine with cutoff at one).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Nat

namespace Looptrees.Proofs.Proposition3_10

/-- The series of Proposition 3.10, `∑ (-1)^n b^n / ((n - α) n!)`. -/
noncomputable def bertoinSeries (α b : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * b ^ n / (((n : ℝ) - α) * (n.factorial : ℝ))

/-- The integral form `F(b) = ∫₀¹ (e^{-bu} - 1 + bu) u^{-1-α} du + b/(α-1) - 1/α`. -/
noncomputable def bertoinF (α b : ℝ) : ℝ :=
  (∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α)) +
    b / (α - 1) - 1 / α

theorem min_le_abs_natCast_sub {α : ℝ} (hα : 1 < α ∧ α < 2) (n : ℕ) :
    min (α - 1) (2 - α) ≤ |(n : ℝ) - α| := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
    rw [abs_of_neg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : (2 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

theorem norm_bertoinTerm_le {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) (n : ℕ) :
    ‖(-1 : ℝ) ^ n * b ^ n / (((n : ℝ) - α) * (n.factorial : ℝ))‖ ≤
      (min (α - 1) (2 - α))⁻¹ * (|b| ^ n / n.factorial) := by
  have hm : 0 < min (α - 1) (2 - α) := lt_min (by linarith) (by linarith)
  have hle := min_le_abs_natCast_sub hα n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_of_pos hf, div_le_iff₀ (mul_pos (hm.trans_le hle) hf)]
  calc |b| ^ n = (min (α - 1) (2 - α))⁻¹ * (|b| ^ n / n.factorial) *
        (min (α - 1) (2 - α) * n.factorial) := by field_simp
    _ ≤ (min (α - 1) (2 - α))⁻¹ * (|b| ^ n / n.factorial) * (|(n : ℝ) - α| * n.factorial) := by
        gcongr

theorem summable_bertoinTerm {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) :
    Summable fun n : ℕ => (-1 : ℝ) ^ n * b ^ n / (((n : ℝ) - α) * (n.factorial : ℝ)) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial |b|).mul_left _)
    (norm_bertoinTerm_le hα b)

/-- The tail terms as functions of `u`. -/
noncomputable def tailTerm (α b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (-b) ^ (n + 2) / ((n + 2).factorial : ℝ) * u ^ ((n : ℝ) + 1 - α)

theorem hasSum_tailTerm (α b : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n => tailTerm α b n u) ((Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(b * u) : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h2
  have h3 := h2.mul_right (u ^ (-1 - α))
  convert h3 using 1
  · funext n
    rw [tailTerm, ← neg_mul, mul_pow]
    have : u ^ ((n : ℝ) + 1 - α) = u ^ (n + 2) * u ^ (-1 - α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  · ring

theorem integrableOn_rpow_Ioc {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun u : ℝ => u ^ r) (Ioc 0 1) :=
  (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1

theorem integral_rpow_Ioc {r : ℝ} (hr : -1 < r) :
    ∫ u in Ioc (0 : ℝ) 1, u ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

theorem integral_tailTerm {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) (n : ℕ) :
    ∫ u in Ioc (0 : ℝ) 1, tailTerm α b n u =
      (-1 : ℝ) ^ (n + 2) * b ^ (n + 2) /
        ((((n + 2 : ℕ) : ℝ) - α) * ((n + 2).factorial : ℝ)) := by
  have hr : -1 < (n : ℝ) + 1 - α := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  simp only [tailTerm]
  rw [integral_const_mul, integral_rpow_Ioc hr, neg_pow]
  push_cast
  have h1 : (n : ℝ) + 1 - α + 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) + 2 - α ≠ 0 := by linarith
  have h3 : ((n + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 2).factorial_ne_zero
  field_simp
  ring_nf

/-- **The series equals the integral form**: `∑ (-1)^n b^n / ((n - α) n!) = F(b)`. -/
theorem bertoinSeries_eq_bertoinF {α : ℝ} (hα : 1 < α ∧ α < 2) (b : ℝ) :
    bertoinSeries α b = bertoinF α b := by
  have hs := summable_bertoinTerm hα b
  have hint : ∀ n, Integrable (tailTerm α b n) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro n
    have hr : -1 < (n : ℝ) + 1 - α := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    exact (integrableOn_rpow_Ioc hr).const_mul _
  have hnorm : ∀ n, ∫ u in Ioc (0 : ℝ) 1, ‖tailTerm α b n u‖ =
      ‖(-1 : ℝ) ^ (n + 2) * b ^ (n + 2) /
        ((((n + 2 : ℕ) : ℝ) - α) * ((n + 2).factorial : ℝ))‖ := by
    intro n
    rw [← integral_tailTerm hα b n]
    have : ∀ u ∈ Ioc (0 : ℝ) 1, ‖tailTerm α b n u‖ =
        |(-b) ^ (n + 2) / ((n + 2).factorial : ℝ)| * u ^ ((n : ℝ) + 1 - α) := by
      intro u hu
      rw [tailTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    rw [setIntegral_congr_fun measurableSet_Ioc this, integral_const_mul]
    simp only [tailTerm]
    rw [integral_const_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact Real.rpow_nonneg hu.1.le _))]
  have hsum_norm : Summable fun n => ∫ u in Ioc (0 : ℝ) 1, ‖tailTerm α b n u‖ := by
    simp only [hnorm]
    exact (summable_nat_add_iff 2).mpr hs.norm
  have hswap := integral_tsum_of_summable_integral_norm hint hsum_norm
  have hI : ∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α) =
      ∑' n, ∫ u in Ioc (0 : ℝ) 1, tailTerm α b n u := by
    rw [hswap]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact ((hasSum_tailTerm α b hu.1).tsum_eq).symm
  rw [bertoinSeries, bertoinF, hI, ← hs.sum_add_tsum_nat_add 2]
  simp only [integral_tailTerm hα]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, zero_sub,
    mul_one, zero_add]
  field_simp
  ring

/-- The integrand of `bertoinF` is integrable on `(0,1]`. -/
theorem integrableOn_bertoinIntegrand {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ => (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α)) (Ioc 0 1) := by
  have h := (BGW.Analysis.StableKernel.integral_powKernel_cutoff hα.1 hα.2 hb).1
  refine (h.mono_set Ioc_subset_Ioi_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
  simp only [hu.2, ite_true]

theorem exp_sub_le_sub {x y : ℝ} (hyx : y ≤ x) (hx : x ≤ 0) :
    Real.exp x - Real.exp y ≤ x - y := by
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp x * (y - x + 1) ≤ Real.exp y := by
    calc Real.exp x * (y - x + 1) ≤ Real.exp x * Real.exp (y - x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      _ = Real.exp y := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
  nlinarith [Real.exp_pos x]

/-- `F` is strictly increasing on `[0,∞)`. -/
theorem strictMonoOn_bertoinF {α : ℝ} (hα : 1 < α ∧ α < 2) :
    StrictMonoOn (bertoinF α) (Ici 0) := by
  intro b hb b' hb' hbb'
  have hb0 : (0 : ℝ) ≤ b := hb
  have hb0' : (0 : ℝ) ≤ b' := hb'
  have hI : ∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α) ≤
      ∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(b' * u)) - 1 + b' * u) * u ^ (-1 - α) := by
    apply setIntegral_mono_on (integrableOn_bertoinIntegrand hα hb0)
      (integrableOn_bertoinIntegrand hα hb0') measurableSet_Ioc
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu.1.le _)
    have := exp_sub_le_sub (x := -(b * u)) (y := -(b' * u))
      (by nlinarith [hu.1]) (by nlinarith [hu.1])
    linarith
  have hlt : b / (α - 1) < b' / (α - 1) := div_lt_div_of_pos_right hbb' (by linarith)
  simp only [bertoinF]
  linarith

theorem continuousOn_bertoinSeries {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ContinuousOn (bertoinSeries α) (Icc 0 1) := by
  apply continuousOn_tsum (u := fun n : ℕ => (min (α - 1) (2 - α))⁻¹ * (1 ^ n / n.factorial))
  · intro n
    fun_prop
  · exact (Real.summable_pow_div_factorial 1).mul_left _
  · intro n b hb
    refine (norm_bertoinTerm_le hα b n).trans ?_
    have hm : 0 < min (α - 1) (2 - α) := lt_min (by linarith) (by linarith)
    gcongr
    rw [abs_of_nonneg hb.1]
    exact hb.2

theorem bertoinSeries_zero (α : ℝ) : bertoinSeries α 0 = -(1 / α) := by
  rw [bertoinSeries, tsum_eq_single 0]
  · simp [div_neg]
  · intro n hn
    simp [zero_pow hn]

theorem bertoinF_one_pos {α : ℝ} (hα : 1 < α ∧ α < 2) : 0 < bertoinF α 1 := by
  have hI : 0 ≤ ∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(1 * u)) - 1 + 1 * u) * u ^ (-1 - α) := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro u hu
    apply mul_nonneg _ (Real.rpow_nonneg hu.1.le _)
    have := Real.add_one_le_exp (-(1 * u))
    linarith
  have h : 1 / α < 1 / (α - 1) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  simp only [bertoinF]
  linarith

/-- **Existence and uniqueness of `β`.** -/
theorem existsUnique_bertoinSeries_eq_zero {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∃! β : ℝ, 0 < β ∧ bertoinSeries α β = 0 := by
  have hcont := continuousOn_bertoinSeries hα
  have h0 : bertoinSeries α 0 < 0 := by
    rw [bertoinSeries_zero]
    have : 0 < 1 / α := by have := hα.1; positivity
    linarith
  have h1 : 0 < bertoinSeries α 1 := by
    rw [bertoinSeries_eq_bertoinF hα]
    exact bertoinF_one_pos hα
  obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1.le⟩
  have hβpos : 0 < β := by
    rcases hβ.1.lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd hβ0 h0.ne
  refine ⟨β, ⟨hβpos, hβ0⟩, ?_⟩
  rintro γ ⟨hγ, hγ0⟩
  apply (strictMonoOn_bertoinF hα).injOn (mem_Ici.mpr hγ.le) (mem_Ici.mpr hβpos.le)
  rw [← bertoinSeries_eq_bertoinF hα, ← bertoinSeries_eq_bertoinF hα, hγ0, hβ0]

/-! ## The Laplace transform of the large jumps -/

/-- `φ(b) = ∫_{(1,∞)} e^{-bz} Π(dz)`, with `Π(dz) = c_α z^{-1-α} dz`. -/
noncomputable def bigJumpLaplace (α b : ℝ) : ℝ :=
  BGW.Probability.Stable.levyConst α * ∫ x in Ioi (1 : ℝ), Real.exp (-(b * x)) * x ^ (-1 - α)

theorem integrableOn_exp_rpow_Ioi {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun x : ℝ => Real.exp (-(b * x)) * x ^ (-1 - α)) (Ioi 1) := by
  have hpow := integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith) zero_lt_one
  refine hpow.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hx0.le _))]
  apply mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _)
  rw [Real.exp_le_one_iff]
  nlinarith

/-- **Lévy–Khintchine with cutoff**: `b^α - φ(b) = c_α F(b)`. -/
theorem rpow_sub_bigJumpLaplace {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ} (hb : 0 ≤ b) :
    b ^ α - bigJumpLaplace α b = BGW.Probability.Stable.levyConst α * bertoinF α b := by
  obtain ⟨hint, hval⟩ := BGW.Analysis.StableKernel.integral_powKernel_cutoff hα.1 hα.2 hb
  set k : ℝ → ℝ := fun x =>
    (Real.exp (-(b * x)) - 1 + if x ≤ 1 then b * x else 0) * x ^ (-1 - α) with hk
  have hsplit : ∫ x in Ioi (0 : ℝ), k x =
      (∫ x in Ioc (0 : ℝ) 1, k x) + ∫ x in Ioi (1 : ℝ), k x := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  have h1 : ∫ x in Ioc (0 : ℝ) 1, k x =
      ∫ u in Ioc (0 : ℝ) 1, (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [hk, hu.2, ite_true]
  have hpow := integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith) zero_lt_one
  have h2 : ∫ x in Ioi (1 : ℝ), k x =
      (∫ x in Ioi (1 : ℝ), Real.exp (-(b * x)) * x ^ (-1 - α)) - 1 / α := by
    have : ∀ x ∈ Ioi (1 : ℝ), k x = Real.exp (-(b * x)) * x ^ (-1 - α) - x ^ (-1 - α) := by
      intro x hx
      have : ¬ x ≤ 1 := not_le.mpr hx
      simp only [hk, this, ite_false]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi this,
      integral_sub (integrableOn_exp_rpow_Ioi hα hb) hpow,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    congr 1
    have : (-1 - α + 1) = -α := by ring
    rw [this]
    have hα0 : α ≠ 0 := by linarith
    field_simp
  have hΓ : BGW.Probability.Stable.levyConst α * Real.Gamma (-α) = 1 := by
    rw [BGW.Probability.Stable.levyConst]
    exact inv_mul_cancel₀ (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2).ne'
  have hk' : ∫ x in Ioi (0 : ℝ), k x = Real.Gamma (-α) * b ^ α - b / (α - 1) := hval
  rw [hsplit, h1, h2] at hk'
  rw [bigJumpLaplace, bertoinF]
  have : b ^ α = BGW.Probability.Stable.levyConst α * (Real.Gamma (-α) * b ^ α) := by
    rw [← mul_assoc, hΓ, one_mul]
  rw [this]
  have hk'' : Real.Gamma (-α) * b ^ α = (∫ u in Ioc (0 : ℝ) 1,
      (Real.exp (-(b * u)) - 1 + b * u) * u ^ (-1 - α)) + ((∫ x in Ioi (1 : ℝ),
        Real.exp (-(b * x)) * x ^ (-1 - α)) - 1 / α) + b / (α - 1) := by linarith
  rw [hk'']
  ring

/-- `φ(b)` as a lintegral against the Lévy measure. -/
theorem lintegral_indicator_exp_stableLevyMeasure {α : ℝ} (hα : 1 < α ∧ α < 2) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫⁻ x, (Ioi (1 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-(b * x)))) x
        ∂(BGW.StableTrees.stableLevyMeasure α) = ENNReal.ofReal (bigJumpLaplace α b) := by
  have hc := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  rw [BGW.StableTrees.stableLevyMeasure, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) ((by fun_prop : Measurable fun x : ℝ =>
      ENNReal.ofReal (Real.exp (-(b * x)))).indicator measurableSet_Ioi)]
  simp only [Pi.mul_apply]
  have : ∀ x, ENNReal.ofReal (BGW.Probability.Stable.levyConst α * x ^ (-1 - α)) *
      (Ioi (1 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-(b * x)))) x =
      (Ioi (1 : ℝ)).indicator (fun x => ENNReal.ofReal (BGW.Probability.Stable.levyConst α *
        (Real.exp (-(b * x)) * x ^ (-1 - α)))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
      simp only [indicator_of_mem hx]
      rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hx0.le _))]
      congr 1
      ring
    · simp [indicator_of_notMem hx]
  simp only [this]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, sup_eq_left.mpr zero_le_one, bigJumpLaplace, ← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_rpow_Ioi hα hb).const_mul _)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
  exact mul_nonneg hc.le (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))

end Looptrees.Proofs.Proposition3_10
