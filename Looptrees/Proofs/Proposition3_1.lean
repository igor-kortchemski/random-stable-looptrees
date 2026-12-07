module

public import Looptrees.Defs
import Looptrees.Proofs.Proposition3_1Aux
import BGW.Probability.PoissonCharacterizationLaw

/-!
# Proof of Proposition 3.1

Helper declarations for the proof of Proposition 3.1 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal BigOperators
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Proposition3_1

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-! ## Generic promotion from `IsTimeSimpleLevy` to `IsPoissonRandomMeasure` -/

private noncomputable def lebComap : Measure ℝ≥0 :=
  Measure.comap ((↑) : ℝ≥0 → ℝ) volume

private lemma measurableEmbedding_coe_nnreal : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

private lemma lebComap_singleton_zero : lebComap {0} = 0 := by
  rw [lebComap, measurableEmbedding_coe_nnreal.comap_apply]
  have he : ((↑) : ℝ≥0 → ℝ) '' ({0} : Set ℝ≥0) = {(0 : ℝ)} := image_singleton
  rw [he, Real.volume_singleton]

private lemma lebComap_Iic (a : ℝ≥0) : lebComap (Iic a) = (a : ℝ≥0∞) := by
  rw [lebComap, measurableEmbedding_coe_nnreal.comap_apply]
  have he : ((↑) : ℝ≥0 → ℝ) '' Iic a = Icc (0 : ℝ) (a : ℝ) := by
    ext x
    simp only [mem_image, mem_Iic, mem_Icc]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨hyx ▸ y.2, hyx ▸ hy⟩,
      fun ⟨hx0, hxa⟩ => ⟨⟨x, hx0⟩, hxa, rfl⟩⟩
  rw [he, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

private def lebComap_spanning :
    lebComap.FiniteSpanningSetsIn (range (Iic : ℝ≥0 → Set ℝ≥0)) where
  set n := Iic (n : ℝ≥0)
  set_mem n := mem_range.mpr ⟨n, rfl⟩
  finite n := by rw [lebComap_Iic]; exact ENNReal.coe_lt_top
  spanning := eq_univ_of_forall fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le⟩

private lemma lintegral_timeSimpleLevy_eq_prod
    {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SigmaFinite ν]
    (hξ : BGW.Probability.IsTimeSimpleLevy P ξ)
    (hrate : ∀ A : Set M, MeasurableSet A → ν A < ⊤ →
      BGW.Probability.IsFiniteRate P ξ A ∧ BGW.Probability.markRate P ξ A = ν A)
    {B : Set (ℝ≥0 × M)} (hB : MeasurableSet B) :
    ∫⁻ ω, ξ ω B ∂P = (lebComap.prod ν) B := by
  let μ : Measure (ℝ≥0 × M) := P.bind ξ
  have hμ {S : Set (ℝ≥0 × M)} (hS : MeasurableSet S) :
      μ S = ∫⁻ ω, ξ ω S ∂P :=
    Measure.bind_apply hS hξ.measurable.aemeasurable
  let C₂ : Set (Set M) := {A : Set M | MeasurableSet A ∧ ν A < ⊤}
  have hgen₂ : MeasurableSpace.generateFrom C₂ = (inferInstance : MeasurableSpace M) := by
    apply le_antisymm (MeasurableSpace.generateFrom_le fun A hA => hA.1)
    intro A hA
    have hcover : A = ⋃ n : ℕ, A ∩ spanningSets ν n := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [hcover]
    refine MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom ?_
    exact ⟨hA.inter (measurableSet_spanningSets ν n),
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
  have hpi₂ : IsPiSystem C₂ := fun A₁ h₁ A₂ h₂ _ =>
    ⟨h₁.1.inter h₂.1, (measure_mono inter_subset_left).trans_lt h₁.2⟩
  let ν_span : ν.FiniteSpanningSetsIn C₂ :=
    { set := spanningSets ν
      set_mem := fun n => ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩
      finite := measure_spanningSets_lt_top ν
      spanning := iUnion_spanningSets ν }
  have heq : lebComap.prod ν = μ := by
    apply Measure.prod_eq_generateFrom
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)).symm
      hgen₂ isPiSystem_Iic hpi₂ lebComap_spanning ν_span
    rintro S ⟨a, rfl⟩ A ⟨hA, hAfin⟩
    rw [hμ (measurableSet_Iic.prod hA), lebComap_Iic]
    have hsplit : Iic a ×ˢ A = ({0} ×ˢ A) ∪ (Ioc 0 a ×ˢ A) := by
      ext p
      simp only [mem_prod, mem_Iic, mem_union, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨hp, hpA⟩
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ p.1) with h0 | hpos
        · exact Or.inl ⟨h0.symm, hpA⟩
        · exact Or.inr ⟨⟨hpos, hp⟩, hpA⟩
      · rintro (⟨hp0, hpA⟩ | ⟨⟨_, hp⟩, hpA⟩)
        · exact ⟨hp0 ▸ (zero_le : (0 : ℝ≥0) ≤ a), hpA⟩
        · exact ⟨hp, hpA⟩
    have hdisj : Disjoint (({0} : Set ℝ≥0) ×ˢ A) (Ioc 0 a ×ˢ A) :=
      disjoint_left.mpr fun p hp₁ hp₂ => hp₂.1.1.ne' hp₁.1
    have hae : (fun ω => ξ ω (Iic a ×ˢ A)) =ᵐ[P] (fun ω => ξ ω (Ioc 0 a ×ˢ A)) := by
      filter_upwards [hξ.atZero] with ω hω
      rw [hsplit, measure_union hdisj (measurableSet_Ioc.prod hA)]
      have hz : ξ ω ({0} ×ˢ A) = 0 :=
        measure_mono_null (Set.prod_mono Subset.rfl (subset_univ A)) hω
      rw [hz, zero_add]
    rw [lintegral_congr_ae hae,
      BGW.Probability.lintegral_count_window hξ (hrate A hA hAfin).1 (zero_le : (0 : ℝ≥0) ≤ a),
      tsub_zero, (hrate A hA hAfin).2]
  rw [heq, hμ hB]

private lemma counting_of_isTimeSimpleLevy
    {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SigmaFinite ν]
    (hξ : BGW.Probability.IsTimeSimpleLevy P ξ)
    (hrate : ∀ A : Set M, MeasurableSet A → ν A < ⊤ →
      BGW.Probability.IsFiniteRate P ξ A ∧ BGW.Probability.markRate P ξ A = ν A)
    {B : Set (ℝ≥0 × M)} (hB : MeasurableSet B) (hfin : (lebComap.prod ν) B < ⊤) :
    ∀ᵐ ω ∂P, ∃ points : List (ℝ≥0 × M),
      (ξ ω).restrict B = (points.map Measure.dirac).sum := by
  have hB_ae : ∀ᵐ ω ∂P, ξ ω B < ⊤ := by
    apply ae_lt_top (BGW.Probability.measurable_count hξ.measurable hB)
    rw [lintegral_timeSimpleLevy_eq_prod hξ hrate hB]
    exact hfin.ne
  filter_upwards [hξ.counting, hB_ae] with ω hcount hωfin
  classical
  obtain ⟨S, _, hμ⟩ := hcount
  let T : Set S := {p : S | (p : ℝ≥0 × M) ∈ B}
  have hrest : (ξ ω).restrict B =
      Measure.sum (fun p : T => Measure.dirac ((p : S) : ℝ≥0 × M)) := by
    rw [hμ]
    exact restrict_sum_dirac_subtype (fun p : S => (p : ℝ≥0 × M)) hB
  have hencard : (T.encard : ℝ≥0∞) = ξ ω B := by
    rw [← ENNReal.tsum_set_one T]
    have huniv := congrArg (fun m : Measure (ℝ≥0 × M) => m univ) hrest
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply] at huniv
    exact huniv.symm
  have hTfin : T.Finite := Set.encard_ne_top_iff.mp
    (ENat.toENNReal_ne_top.mp (hencard ▸ hωfin.ne))
  let _ : Fintype T := hTfin.fintype
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨List.ofFn (fun i => ((e i : S) : ℝ≥0 × M)), ?_⟩
  rw [hrest, ← sum_dirac_equiv e (fun _ => rfl), Measure.sum_fintype,
    List.map_ofFn, List.sum_ofFn]
  rfl

private lemma map_natCount_pi_of_isTimeSimpleLevy
    {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SigmaFinite ν]
    (hξ : BGW.Probability.IsTimeSimpleLevy P ξ)
    (hrate : ∀ A : Set M, MeasurableSet A → ν A < ⊤ →
      BGW.Probability.IsFiniteRate P ξ A ∧ BGW.Probability.markRate P ξ A = ν A)
    {k : ℕ} (B : Fin k → Set (ℝ≥0 × M))
    (hB : ∀ j, MeasurableSet (B j))
    (hfin : ∀ j, (lebComap.prod ν) (B j) < ⊤)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun ω j => BGW.Probability.natCount (ξ ω) (B j)) =
      Measure.pi (fun j => poissonMeasure ((lebComap.prod ν) (B j)).toNNReal) := by
  let η : Measure (ℝ≥0 × M) := lebComap.prod ν
  apply BGW.Probability.map_eq_pi_poisson_of_complex_pgf
    (fun j ω => BGW.Probability.natCount (ξ ω) (B j))
    (fun j => BGW.Probability.measurable_natCount hξ.measurable (hB j))
  intro z hz
  let E : ℕ → Set M := fun n => ⋃ m : Fin (n + 1), spanningSets ν m
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.iUnion fun m => measurableSet_spanningSets ν m
  have hEfin (n : ℕ) : ν (E n) < ⊤ := by
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun m _ => measure_spanningSets_lt_top ν m
  have hEmono : Monotone E := by
    intro n₁ n₂ hn x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ m.2 |>.trans hn)⟩, hm⟩
  have hEcover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩⟩
  let W : ℕ → Set (ℝ≥0 × M) := fun n => Ioc 0 (n + 1 : ℝ≥0) ×ˢ E n
  have hWm (n : ℕ) : MeasurableSet (W n) := measurableSet_Ioc.prod (hEm n)
  have hWmono : Monotone W := fun n₁ n₂ hn =>
    Set.prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hn 1)) (hEmono hn)
  have hWunion : ⋃ n, W n = (({0} : Set ℝ≥0) ×ˢ (univ : Set M))ᶜ := by
    ext p
    simp only [W, mem_iUnion, mem_prod, mem_Ioc, mem_compl_iff, mem_singleton_iff,
      mem_univ, and_true]
    constructor
    · rintro ⟨n, ⟨hp0, _⟩, _⟩
      exact hp0.ne'
    · intro hp0
      have hpos : (0 : ℝ≥0) < p.1 := pos_iff_ne_zero.mpr hp0
      obtain ⟨i, hi⟩ := exists_nat_gt p.1
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hEcover ▸ mem_univ p.2)
      refine ⟨max i j, ⟨hpos, hi.le.trans ?_⟩, hEmono (le_max_right i j) hj⟩
      exact_mod_cast (le_max_left i j).trans (Nat.le_succ _)
  have htendsto_meas (μ : Measure (ℝ≥0 × M)) (hzero : μ ({0} ×ˢ univ) = 0)
      (S : Set (ℝ≥0 × M)) :
      Tendsto (fun n => μ (S ∩ W n)) atTop (𝓝 (μ S)) := by
    have hmono : Monotone (fun n => S ∩ W n) := fun n₁ n₂ hn =>
      inter_subset_inter_right S (hWmono hn)
    have hunion : (⋃ n, S ∩ W n) = S \ ({0} ×ˢ univ) := by
      rw [← inter_iUnion, hWunion]
      rfl
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion, measure_sdiff_null hzero] at hlim
    exact hlim
  have hηzero : η ({0} ×ˢ univ) = 0 := by
    have : SigmaFinite lebComap := lebComap_spanning.sigmaFinite
    change (lebComap.prod ν) ({0} ×ˢ univ) = 0
    rw [Measure.prod_prod, lebComap_singleton_zero, zero_mul]
  have hstep (n : ℕ) :
      (∫ ω, ∏ j, z j ^ BGW.Probability.natCount (ξ ω) (B j ∩ W n) ∂P) =
        Complex.exp (∑ j, (((η (B j ∩ W n)).toReal : ℝ) : ℂ) * (z j - 1)) := by
    have hEn : BGW.Probability.IsFiniteRate P ξ (E n) := (hrate (E n) (hEm n) (hEfin n)).1
    have hBm (j : Fin k) : MeasurableSet (B j ∩ W n) := (hB j).inter (hWm n)
    have hsub (j : Fin k) : B j ∩ W n ⊆ Ioc 0 (n + 1 : ℝ≥0) ×ˢ E n := inter_subset_right
    have hd : Pairwise (Function.onFun Disjoint fun j => B j ∩ W n) := fun i j hij =>
      (hdisj hij).mono inter_subset_left inter_subset_left
    rw [BGW.Probability.integral_complex_pgf_subsets hξ hEn (n + 1 : ℝ≥0)
      (fun j => B j ∩ W n) hBm hsub hd z hz]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [BGW.Probability.integral_natCount_subset hξ hEn (hBm j) (hsub j),
      lintegral_timeSimpleLevy_eq_prod hξ hrate (hBm j)]
  have hrhs : Tendsto
      (fun n => Complex.exp (∑ j, (((η (B j ∩ W n)).toReal : ℝ) : ℂ) * (z j - 1)))
      atTop
      (𝓝 (Complex.exp (∑ j, ((((η (B j)).toNNReal : ℝ) : ℂ)) * (z j - 1)))) := by
    simp_rw [ENNReal.coe_toNNReal_eq_toReal]
    apply Complex.continuous_exp.continuousAt.tendsto.comp
    apply tendsto_finsetSum
    intro j _
    refine Tendsto.mul_const (z j - 1) (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
    exact (ENNReal.tendsto_toReal (hfin j).ne).comp (htendsto_meas η hηzero (B j))
  have hBfin_ae (j : Fin k) : ∀ᵐ ω ∂P, ξ ω (B j) < ⊤ := by
    apply ae_lt_top (BGW.Probability.measurable_count hξ.measurable (hB j))
    rw [lintegral_timeSimpleLevy_eq_prod hξ hrate (hB j)]
    exact (hfin j).ne
  have hae_lim : ∀ᵐ ω ∂P, Tendsto
      (fun n => ∏ j, z j ^ BGW.Probability.natCount (ξ ω) (B j ∩ W n))
      atTop
      (𝓝 (∏ j, z j ^ BGW.Probability.natCount (ξ ω) (B j))) := by
    have hcastB : ∀ᵐ ω ∂P, ∀ j,
        (BGW.Probability.natCount (ξ ω) (B j) : ℝ≥0∞) = ξ ω (B j) :=
      ae_all_iff.mpr fun j => BGW.Probability.ae_natCount_cast hξ (hB j) (hBfin_ae j)
    have hcastBW : ∀ᵐ ω ∂P, ∀ n j,
        (BGW.Probability.natCount (ξ ω) (B j ∩ W n) : ℝ≥0∞) = ξ ω (B j ∩ W n) :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun j =>
        BGW.Probability.ae_natCount_cast hξ ((hB j).inter (hWm n))
          ((hBfin_ae j).mono fun _ hω => (measure_mono inter_subset_left).trans_lt hω)
    filter_upwards [hξ.atZero, hcastB, hcastBW] with ω hzero hcB hcBW
    have hev : ∀ j : Fin k, ∀ᶠ n in atTop,
        BGW.Probability.natCount (ξ ω) (B j ∩ W n) =
          BGW.Probability.natCount (ξ ω) (B j) := by
      intro j
      have ht := htendsto_meas (ξ ω) hzero (B j)
      simp_rw [← hcB j, ← hcBW _ j] at ht
      have htR := (ENNReal.tendsto_toReal (ENNReal.natCast_ne_top _)).comp ht
      simp only [Function.comp_def, ENNReal.toReal_natCast] at htR
      let m := BGW.Probability.natCount (ξ ω) (B j)
      have hmem := htR.eventually (Metric.ball_mem_nhds (m : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hmem] with n hn
      rw [Real.dist_eq, abs_lt] at hn
      let c := BGW.Probability.natCount (ξ ω) (B j ∩ W n)
      have h1 : (m : ℝ) < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (c : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1' : m < c + 1 := Nat.cast_lt.mp h1
      have h2' : c < m + 1 := Nat.cast_lt.mp h2
      omega
    apply tendsto_const_nhds.congr'
    filter_upwards [ Filter.eventually_all.mpr hev ] with n hn
    exact Finset.prod_congr rfl fun j _ => by rw [hn j]
  have hlhs : Tendsto
      (fun n => ∫ ω, ∏ j, z j ^ BGW.Probability.natCount (ξ ω) (B j ∩ W n) ∂P)
      atTop
      (𝓝 (∫ ω, ∏ j, z j ^ BGW.Probability.natCount (ξ ω) (B j) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      refine (Finset.measurable_prod Finset.univ fun j _ => ?_).aestronglyMeasurable
      exact (Measurable.of_discrete : Measurable fun m : ℕ => z j ^ m).comp
        (BGW.Probability.measurable_natCount hξ.measurable ((hB j).inter (hWm n)))
    · exact integrable_const 1
    · intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Complex.norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz j)
    · exact hae_lim
  exact tendsto_nhds_unique hlhs (by simpa only [hstep] using hrhs)

private theorem isPoissonRandomMeasure_of_isTimeSimpleLevy
    {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SigmaFinite ν]
    (hξ : BGW.Probability.IsTimeSimpleLevy P ξ)
    (hrate : ∀ A : Set M, MeasurableSet A → ν A < ⊤ →
      BGW.Probability.IsFiniteRate P ξ A ∧ BGW.Probability.markRate P ξ A = ν A) :
    BGW.Probability.IsPoissonRandomMeasure P ξ
      ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).prod ν) := by
  let η : Measure (ℝ≥0 × M) := lebComap.prod ν
  have hpoisson : ∀ A : Set (ℝ≥0 × M), MeasurableSet A → η A < ⊤ →
      P.map (fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) = poissonMeasure (η A).toNNReal := by
    intro A hA hAfin
    have h1 := map_natCount_pi_of_isTimeSimpleLevy hξ hrate (fun _ : Fin 1 => A)
      (fun _ => hA) (fun _ => hAfin) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have hev : Measurable (fun x : Fin 1 → ℕ => x 0) := measurable_pi_apply 0
    have hgm : Measurable (fun ω (_ : Fin 1) => BGW.Probability.natCount (ξ ω) A) :=
      measurable_pi_iff.mpr fun _ => BGW.Probability.measurable_natCount hξ.measurable hA
    have hmap := congrArg (Measure.map (fun x : Fin 1 → ℕ => x 0)) h1
    rw [Measure.map_map hev hgm,
      (measurePreserving_eval (fun _ : Fin 1 => poissonMeasure (η A).toNNReal) 0).map_eq] at hmap
    exact hmap
  refine ⟨hξ.measurable, fun A hA hAfin => counting_of_isTimeSimpleLevy hξ hrate hA hAfin,
    hpoisson, ?_⟩
  intro k A hA hAfin hdisj
  have hm (i : Fin k) : Measurable (fun ω => ⌊ENNReal.toNNReal (ξ ω (A i))⌋₊) :=
    BGW.Probability.measurable_natCount hξ.measurable (hA i)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).mpr ?_
  simp_rw [hpoisson _ (hA _) (hAfin _)]
  exact map_natCount_pi_of_isTimeSimpleLevy hξ hrate A hA hAfin hdisj

/-- Measurability of `recordPointMeasure`. -/
private theorem measurable_recordPointMeasure : Measurable recordPointMeasure := by
  have hP : MeasurableSet {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1} :=
    measurableSet_lt measurable_const measurable_ladder_increments.2
  have hS : Measurable (fun p : DLoc × ℝ≥0 => supRunning p.1 p.2) :=
    measurable_supRunning_uncurry.comp measurable_swap
  have hL : Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) :=
    measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  have hinc : Measurable (fun p : DLoc × ℝ≥0 => supremumRecordIncrement p.1 p.2) :=
    measurable_ladder_increments.2
  have hF : Measurable (fun p : DLoc × ℝ≥0 =>
      ((p.2 : ℝ), supremumRecordIncrement p.1 p.2,
        supremumRecordIncrement p.1 p.2 / (supRunning p.1 p.2 - Function.leftLim p.1.1 p.2))) :=
    measurable_snd.coe_nnreal_real.prodMk (hinc.prodMk (hinc.div (hS.sub hL)))
  apply measurable_sum_dirac_at_jumps (P := fun p => p.2 ∈ recordJumpSet p.1) hP hF
  intro f s hs
  refine ⟨pos_of_mem_recordJumpSet hs, fun heq => ?_⟩
  have he := supremumRecordIncrement_pos_le_jump hs
  have h := he.1.trans_le he.2
  unfold supremumJumpSize at h
  rw [heq, sub_self] at h
  exact lt_irrefl 0 h

/-- Pathwise equality `descentPointMeasure p = recordPointMeasure p.2` when both halves start at
`0`. -/
private theorem descentPointMeasure_eq_recordPointMeasure (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) :
    descentPointMeasure p = recordPointMeasure p.2 := by
  let e : recordJumpSet p.2 ≃
      {s : ℝ // DescentPrec (twoSidedPath p) s 0 ∧
        0 < descentCoord (twoSidedPath p) s 0} :=
    { toFun := fun u =>
        ⟨-((u : ℝ≥0) : ℝ), (descent_neg_iff_mem_recordJumpSet p h1 h2 u).mpr u.2⟩
      invFun := fun s =>
        ⟨(-s.1).toNNReal, by
          have hsneg : s.1 < 0 := neg_of_descentCoord_pos p h1 h2 s.2.1.1 s.2.2
          have hsu : -(((-s.1).toNNReal : ℝ≥0) : ℝ) = s.1 := by
            rw [Real.coe_toNNReal (-s.1) (by linarith), neg_neg]
          exact (descent_neg_iff_mem_recordJumpSet p h1 h2 (-s.1).toNNReal).mp
            (hsu.symm ▸ s.2)⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun s => Subtype.ext (by
        have hsneg : s.1 < 0 := neg_of_descentCoord_pos p h1 h2 s.2.1.1 s.2.2
        change -(((-s.1).toNNReal : ℝ≥0) : ℝ) = s.1
        rw [Real.coe_toNNReal (-s.1) (by linarith), neg_neg]) }
  unfold descentPointMeasure recordPointMeasure
  apply (sum_dirac_equiv e _).symm
  intro u
  have hu0 : 0 < (u : ℝ≥0) := pos_of_mem_recordJumpSet u.2
  have hcj := descentCoord_and_jump_neg_of_pos p h1 h2 hu0
  have heval := supRunning_eq_eval_of_mem_recordJumpSet u.2
  have hcoord : descentCoord (twoSidedPath p) (-((u : ℝ≥0) : ℝ)) 0 =
      supremumRecordIncrement p.2 u := by
    rw [hcj.1, supremumRecordIncrement, heval]
  have hdenom : twoSidedPath p (-((u : ℝ≥0) : ℝ)) -
      Function.leftLim (twoSidedPath p) (-((u : ℝ≥0) : ℝ)) =
      supRunning p.2 u - Function.leftLim p.2.1 u := by
    rw [hcj.2, supremumJumpSize, heval]
  dsimp [e]
  rw [neg_neg, hcoord, hdenom]

/-- **Proposition 3.1** (i). -/
theorem main_i {α : ℝ} (hα : 1 < α ∧ α < 2) :
    AEMeasurable descentPointMeasure (twoSidedStableLaw α) ∧
      AEMeasurable recordPointMeasure (stableLocalLaw α : Measure DLoc) ∧
      (twoSidedStableLaw α).map descentPointMeasure =
        (stableLocalLaw α : Measure DLoc).map recordPointMeasure := by
  have hae : descentPointMeasure =ᵐ[twoSidedStableLaw α]
      (fun p : DLoc × DLoc => recordPointMeasure p.2) := by
    filter_upwards [ae_eval_zero_twoSidedStableLaw ⟨hα.1, hα.2.le⟩] with p hp
    exact descentPointMeasure_eq_recordPointMeasure p hp.1 hp.2
  have hm_comp : Measurable (fun p : DLoc × DLoc => recordPointMeasure p.2) :=
    measurable_recordPointMeasure.comp measurable_snd
  refine ⟨hm_comp.aemeasurable.congr hae.symm, measurable_recordPointMeasure.aemeasurable, ?_⟩
  rw [Measure.map_congr hae]
  change ((stableLocalLaw α : Measure DLoc).prod (stableLocalLaw α : Measure DLoc)).map
    (recordPointMeasure ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_recordPointMeasure measurable_snd]
  change (((stableLocalLaw α : Measure DLoc).prod (stableLocalLaw α : Measure DLoc)).snd).map
    recordPointMeasure = _
  rw [Measure.snd_prod]

/-- **Proposition 3.1** (ii). -/
theorem main_ii {α : ℝ} (hα : 1 < α ∧ α < 2) :
    BGW.Probability.IsPoissonRandomMeasure (stableLocalLaw α : Measure DLoc)
      (supremumJumpPointMeasure α) ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).prod (ladderMarkMeasure α)) := by
  have : SigmaFinite (ladderMarkMeasure α) := by
    let _ := sigmaFinite_stableLevyMeasure α
    unfold ladderMarkMeasure
    infer_instance
  exact isPoissonRandomMeasure_of_isTimeSimpleLevy
    (isTimeSimpleLevy_supremumJumpPointMeasure hα)
    (fun A hA hfin => ⟨isFiniteRate_supremumJumpPointMeasure hα hA hfin,
      markRate_supremumJumpPointMeasure hα hA hfin⟩)

end Looptrees.Proofs.Proposition3_1
