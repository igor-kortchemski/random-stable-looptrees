module

public import Looptrees.Defs
public import Looptrees.Proofs.Corollary1_3AuxDist
public import Looptrees.Proofs.Corollary1_3AuxTail
public import BGW.StableTrees.LeafConditioning.LeafLimits.AmplitudePeriodic
public import BGW.StableTrees.LeafConditioning.LeafMass.Admissible
public import BGW.StableTrees.OffspringMean

/-!
# Proof of Corollary 1.3

Helper declarations for the proof of Corollary 1.3 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The constant is the corrected one, `(c |Γ(1-α)| / μ₀)^{1/α}` (the paper prints
`(c μ₀ |Γ(1-α)|)^{-1/α}`). The proof follows the paper:

* Proposition 4.5 (`map_dissectionPMF_dualTree`): the dual tree of `𝒟ₙ^μ` is a GW tree conditioned
  to have `n` leaves; in particular the admissible sizes are the leaf-admissible ones
  (`dissectionNormalizer_pos_iff`), and there are infinitely many (`frequently_admissible`);
* the tail hypothesis gives stable attraction, with a norming `Bmod` such that the amplitude
  `B_{⌊n/μ₀⌋}` of the leaf-conditioned invariance principle is `(c |Γ(1-α)| / μ₀)^{1/α} n^{1/α}`
  (`Corollary1_3AuxTail`);
* the leaf-conditioned invariance principle for `Loop′` (`tendsto_leafTree_loop_laws_deterministic`,
  periodic offspring laws allowed), mapped by the continuous scaling `ghScale`;
* `d_GH(c · 𝒟, c · Loop′(τ)) ≤ c (3 H(τ) + 1)` (`Corollary1_3AuxDist`) and `H(τ) / B → 0` in
  probability (`tendsto_height_div_det`), assembled with
  `tendsto_probabilityMap_of_error_probability`;
* the limit along the filter of admissible sizes follows from the limit along sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Corollary1_3

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- The discrete σ-algebra on dissections (a local instance). -/
@[instance_reducible] noncomputable def dissectionMeasurableSpace (n : ℕ) :
    MeasurableSpace (PolygonDissection n) := ⊤

attribute [local instance] dissectionMeasurableSpace

theorem measurable_on_dissection {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : PolygonDissection n → β) : Measurable f :=
  fun _ _ => MeasurableSpace.measurableSet_top

/-- Proposition 4.5 in measure form: the dual tree of a Boltzmann dissection has the law of a
Galton–Watson tree conditioned to have `n` leaves. -/
theorem map_dissectionPMF_dualTree {μ : PMF ℕ} (hμ1 : μ 1 = 0) (hμ0 : μ 0 ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (hD : 0 < dissectionNormalizer μ n) :
    StableTrees.LeafConditioning.LeafAdmissible μ n ∧
      (dissectionPMF μ n hD).toMeasure.map (fun D => (dualTree hn D).toLocallyFinite) =
        (StableTrees.LeafConditioning.leafTreeLaw μ n : Measure LocallyFinite.Tree) := by
  have hT : 0 < leafOnlyNormalizer μ n := (leafOnlyNormalizer_pos_iff_dissection μ hμ0 hn).mpr hD
  have hadm : StableTrees.LeafConditioning.LeafAdmissible μ n := by
    show bienaymeLaw μ.toMeasure (leafCountEvent n) ≠ 0
    rw [bienaymeLaw_leafCountEvent μ hμ1 n]
    exact hT.ne'
  refine ⟨hadm, ?_⟩
  rw [StableTrees.LeafConditioning.coe_leafTreeLaw hadm,
    PMF.toMeasure_map _ _ (measurable_on_dissection _)]
  change _ = (bienaymeLaw μ.toMeasure)[|leafCountEvent n]
  rw [← map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent μ hμ1 n hT,
    ← map_dissectionPMF_dualLeafTree μ hn hT, PMF.map_comp]
  rfl

/-- The admissible sizes (`Zₙ > 0`) are exactly the leaf-admissible ones. -/
theorem dissectionNormalizer_pos_iff {μ : PMF ℕ} (hμ1 : μ 1 = 0) (hμ0 : μ 0 ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) :
    0 < dissectionNormalizer μ n ↔ StableTrees.LeafConditioning.LeafAdmissible μ n := by
  refine ⟨fun hD => (map_dissectionPMF_dualTree hμ1 hμ0 hn hD).1, fun h => ?_⟩
  have h' : bienaymeLaw μ.toMeasure (leafCountEvent n) ≠ 0 := h
  rw [bienaymeLaw_leafCountEvent μ hμ1 n] at h'
  exact (leafOnlyNormalizer_pos_iff_dissection μ hμ0 hn).mp (pos_iff_ne_zero.mpr h')

/-- There are infinitely many admissible sizes. -/
theorem frequently_admissible {μ : PMF ℕ} (hμ1 : μ 1 = 0)
    (hmean : offspringMean μ.toMeasure = 1) :
    ∃ᶠ n in atTop, 2 ≤ n ∧ 0 < dissectionNormalizer μ n := by
  have hcrit : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).mpr hmean
  have hne : μ 1 ≠ 1 := by rw [hμ1]; exact zero_ne_one
  have hμ0 : μ 0 ≠ 0 := hcrit.apply_zero_ne_zero hne
  obtain ⟨q, hqtop, hq⟩ :=
    StableTrees.LeafConditioning.LeafMass.Admissible.exists_tendsto_leafAdmissible hcrit hne
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk⟩ := (hqtop.eventually (eventually_ge_atTop (max N 2))).exists
  exact ⟨q k, le_of_max_le_left hk, le_of_max_le_right hk,
    (dissectionNormalizer_pos_iff hμ1 hμ0 (le_of_max_le_right hk)).mpr (hq k)⟩

open StableTrees.LeafConditioning in
/-- Height negligibility with the deterministic amplitude `B_{⌊q k / μ₀⌋}`. -/
theorem tendsto_height_div_det {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hcrit : IsCritical μ)
    (hne : μ 1 ≠ 1) (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ δ > 0, Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      {τ | δ < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B ⌊(q k : ℝ) / (μ 0).toReal⌋₊})
      atTop (𝓝 0) := by
  intro δ hδ
  have hX := tendsto_leafTree_height_div_norming hcrit hne hB hθ hqtop hq (δ / 2) (half_pos hδ)
  have hY := tendsto_leafTree_norming_ratio hcrit hne hB hqtop hq 1 one_pos
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hcrit.apply_zero_ne_zero hne) (PMF.apply_ne_top μ 0)
  have hrTop : Tendsto (fun k => ⌊(q k : ℝ) / (μ 0).toReal⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const hp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
  have hev : ∀ᶠ k in atTop, 0 < B ⌊(q k : ℝ) / (μ 0).toReal⌋₊ ∧ N ≤ q k :=
    (hrTop.eventually hB.pos).and (hqtop.eventually (eventually_ge_atTop N))
  have hsum := hX.add hY
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun k => measureReal_nonneg) ?_ hsum
  filter_upwards [hev] with k hk
  obtain ⟨hb, hkN⟩ := hk
  have hae : ∀ᵐ τ ∂(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree), 0 < B (treeSize τ) := by
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ
    exact hN _ (hkN.trans hτ.2)
  set b := B ⌊(q k : ℝ) / (μ 0).toReal⌋₊ with hbdef
  have hsub : {τ : LocallyFinite.Tree | δ < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / b} ≤ᵐ[
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)]
      {τ | δ / 2 < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)} ∪
        {τ | 1 < |B (treeSize τ) / b - 1|} := by
    filter_upwards [hae] with τ hτ hmem
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
    simp only [finiteTreeOrLeaf_eq_toPlaneTree] at hmem
    have hH : (0 : ℝ) ≤ (toPlaneTree τ).treeHeight := Nat.cast_nonneg _
    have h1 : B (treeSize τ) / b ≤ 2 := by have := (abs_le.mp hn.2).2; linarith
    have h2 : ((toPlaneTree τ).treeHeight : ℝ) / b =
        (((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)) * (B (treeSize τ) / b) := by
      field_simp
    have h3 : ((toPlaneTree τ).treeHeight : ℝ) / b ≤ δ / 2 * 2 := by
      rw [h2]
      exact mul_le_mul hn.1 h1 (div_nonneg hτ.le hb.le) (by linarith)
    linarith
  calc (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | δ < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / b}
      ≤ (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        ({τ | δ / 2 < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)} ∪
          {τ | 1 < |B (treeSize τ) / b - 1|}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ _ := measureReal_union_le _ _

/-- Scaling on GH classes, computed on a compact representative. -/
theorem ghScale_toGHSpace (c : Ioi (0 : ℝ)) (X : Type) [MetricSpace X] [CompactSpace X]
    [Nonempty X] :
    ghScale c (toGHSpace X) = toGHSpace (BGW.MetricMeasure.ScaledMetric c X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace X).toGHSpace_rep
  show toGHSpace (BGW.MetricMeasure.ScaledMetric c (toGHSpace X).Rep) = _
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    ⟨BGW.MetricMeasure.ScaledMetric.isometryEquiv c e⟩

/-- Scaling is continuous (indeed `c`-Lipschitz) on GH classes. -/
theorem continuous_ghScale (c : Ioi (0 : ℝ)) : Continuous (ghScale c) := by
  apply (show LipschitzWith ⟨c, c.property.le⟩ (ghScale c) from
    LipschitzWith.of_dist_le_mul fun p q => ?_).continuous
  rw [dist_ghDist p q]
  exact BrownianLooptreeGluing.ghDist_scaled_le c

/-- Scaling the scaled `Loop′` again multiplies the scales. -/
theorem ghScale_scaledLoopPrimeGH (t : PlaneTree) (K b : Ioi (0 : ℝ)) :
    ghScale K (scaledLoopPrimeGH (t, b)) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric
        ⟨(K : ℝ) * (1 / (b : ℝ)), Set.mem_Ioi.mpr (mul_pos K.2 (one_div_pos.mpr b.2))⟩
        (LoopPrimePoint t)) := by
  show ghScale K (toGHSpace (BGW.MetricMeasure.ScaledMetric
    (BGW.Looptrees.reciprocalScale b b.2) (LoopPrimePoint t))) = _
  rw [ghScale_toGHSpace, toGHSpace_scaledMetric_mul]
  rfl

/-- The error between the scaled dissection and the scaled looptree of its dual tree. -/
theorem dist_dissection_looptree_le {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) {α K : ℝ}
    (hK : 0 < K) :
    dist (dissectionGH D (posScaleOrOne ((n : ℝ) ^ (-(1 / α)))))
      (ghScale (posScaleOrOne K)
        (scaledLoopPrimeGH (dualTree hn D, posScaleOrOne (K * (n : ℝ) ^ (1 / α))))) ≤
      (n : ℝ) ^ (-(1 / α)) * (3 * ((dualTree hn D).treeHeight : ℝ) + 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : 0 < (n : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hn0 _
  have hb : 0 < K * (n : ℝ) ^ (1 / α) := mul_pos hK (Real.rpow_pos_of_pos hn0 _)
  rw [ghScale_scaledLoopPrimeGH]
  have he : (⟨((posScaleOrOne K : Ioi (0 : ℝ)) : ℝ) *
      (1 / ((posScaleOrOne (K * (n : ℝ) ^ (1 / α)) : Ioi (0 : ℝ)) : ℝ)),
      Set.mem_Ioi.mpr (mul_pos (posScaleOrOne K).2
        (one_div_pos.mpr (posScaleOrOne (K * (n : ℝ) ^ (1 / α))).2))⟩ : Ioi (0 : ℝ)) =
      posScaleOrOne ((n : ℝ) ^ (-(1 / α))) := by
    apply Subtype.ext
    simp only [posScaleOrOne_coe_of_pos hK, posScaleOrOne_coe_of_pos hb,
      posScaleOrOne_coe_of_pos hc]
    rw [Real.rpow_neg hn0.le]
    have : (0 : ℝ) < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn0 _
    field_simp
  rw [he]
  have := dist_dissectionGH_le hn (D := D) (posScaleOrOne ((n : ℝ) ^ (-(1 / α))))
  rwa [posScaleOrOne_coe_of_pos hc] at this

open StableTrees.LeafConditioning in
/-- Corollary 1.3 along a sequence of admissible sizes. -/
theorem tendsto_dissectionGHLaw_seq {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) {μ : PMF ℕ}
    (hμ1 : μ 1 = 0) (hmean : offspringMean μ.toMeasure = 1)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α)))
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, 2 ≤ q k ∧ 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => dissectionGHLaw μ (q k) (posScaleOrOne ((q k : ℝ) ^ (-(1 / α))))) atTop
      (𝓝 ((looptreeLaw α).map (ghScale (posScaleOrOne
        ((c * |Real.Gamma (1 - α)| / (μ 0).toReal) ^ (1 / α)))))) := by
  have hcrit : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).mpr hmean
  have hne : μ 1 ≠ 1 := by rw [hμ1]; exact zero_ne_one
  have hμ0 : μ 0 ≠ 0 := hcrit.apply_zero_ne_zero hne
  set μ₀ := (μ 0).toReal with hμ₀
  have h0 : 0 < μ₀ := ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)
  have h1 : μ₀ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one μ 0)
  have hΓ : 0 < |Real.Gamma (1 - α)| :=
    abs_pos.mpr (StableTrees.Attraction.gamma_one_sub_neg hα.1 hα.2).ne
  set K := (c * |Real.Gamma (1 - α)| / μ₀) ^ (1 / α) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  set B := Bmod α c μ₀ with hBdef
  have hB : IsRealStableAttracted (realOffspringStepLaw μ) α B :=
    isRealStableAttracted_Bmod hα hc hcrit htail h0
  have hadm : ∀ k, LeafAdmissible μ (q k) := fun k =>
    (map_dissectionPMF_dualTree hμ1 hμ0 (hq k).1 (hq k).2).1
  have hlaw : ∀ k, (dissectionPMF μ (q k) (hq k).2).toMeasure.map
      (fun D => (dualTree (hq k).1 D).toLocallyFinite) =
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree) := fun k =>
    (map_dissectionPMF_dualTree hμ1 hμ0 (hq k).1 (hq k).2).2
  have hbk : ∀ k, B ⌊(q k : ℝ) / μ₀⌋₊ = K * (q k : ℝ) ^ (1 / α) := fun k =>
    Bmod_floor hc h0 h1 (q k)
  have hlib := (tendsto_leafTree_loop_laws_deterministic hcrit hne hB hα hqtop hadm).2
  have hcont : Continuous (ghScale (posScaleOrOne K)) := continuous_ghScale _
  have hlim0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlib hcont
  let P : ∀ k, ProbabilityMeasure (PolygonDissection (q k)) := fun k =>
    ⟨(dissectionPMF μ (q k) (hq k).2).toMeasure, inferInstance⟩
  let F : ∀ k, PolygonDissection (q k) → GHSpace := fun k D =>
    dissectionGH D (posScaleOrOne ((q k : ℝ) ^ (-(1 / α))))
  let G : ∀ k, PolygonDissection (q k) → GHSpace := fun k D =>
    ghScale (posScaleOrOne K)
      (scaledLoopPrimeGH (dualTree (hq k).1 D, posScaleOrOne (B ⌊(q k : ℝ) / μ₀⌋₊)))
  have hGlaw : ∀ k, (P k).map (G k) = ((leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne (B ⌊(q k : ℝ) / μ₀⌋₊)))).map
        (ghScale (posScaleOrOne K)) := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hg : Measurable (fun τ : LocallyFinite.Tree =>
        scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne (B ⌊(q k : ℝ) / μ₀⌋₊))) :=
      measurable_scaledLoopGH_maps.1.comp (measurable_finiteTreeOrLeaf.prodMk measurable_const)
    rw [Measure.map_map hcont.measurable hg, ← hlaw k,
      Measure.map_map (hcont.measurable.comp hg) (measurable_on_dissection _)]
    congr 1
    funext D
    simp only [Function.comp, G, finiteTreeOrLeaf_toLocallyFinite]
  have hFlaw : ∀ k, (P k).map (F k) =
      dissectionGHLaw μ (q k) (posScaleOrOne ((q k : ℝ) ^ (-(1 / α)))) := by
    intro k
    have hd : dissectionGHLaw μ (q k) (posScaleOrOne ((q k : ℝ) ^ (-(1 / α)))) =
        ⟨((dissectionPMF μ (q k) (hq k).2).map (F k)).toMeasure, inferInstance⟩ :=
      dite_eq_left (hq k)
    rw [hd]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact PMF.toMeasure_map (F k) (dissectionPMF μ (q k) (hq k).2) (measurable_on_dissection _)
  have herr : ∀ ε > 0, Tendsto (fun k => (P k : Measure (PolygonDissection (q k))).real
      {D | ε < dist (F k D) (G k D)}) atTop (𝓝 0) := by
    intro ε hε
    have hH := tendsto_height_div_det hcrit hne hB hα.2 hqtop hadm (ε / (6 * K)) (by positivity)
    have hr : Tendsto (fun k => (q k : ℝ) ^ (-(1 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by have := hα.1; positivity)).comp
        (tendsto_natCast_atTop_atTop.comp hqtop)
    refine squeeze_zero' (Eventually.of_forall fun k => measureReal_nonneg) ?_ hH
    filter_upwards [hr.eventually (gt_mem_nhds (half_pos hε))] with k hk
    have hsub : {D | ε < dist (F k D) (G k D)} ⊆
        (fun D => (dualTree (hq k).1 D).toLocallyFinite) ⁻¹'
          {τ | ε / (6 * K) < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B ⌊(q k : ℝ) / μ₀⌋₊} := by
      intro D hD
      simp only [mem_ofPred_eq, mem_preimage, finiteTreeOrLeaf_toLocallyFinite]
      have hD' : ε < dist (dissectionGH D (posScaleOrOne ((q k : ℝ) ^ (-(1 / α)))))
          (ghScale (posScaleOrOne K) (scaledLoopPrimeGH (dualTree (hq k).1 D,
            posScaleOrOne (K * (q k : ℝ) ^ (1 / α))))) := by
        rw [← hbk k]; exact hD
      have hlt := lt_of_lt_of_le hD' (dist_dissection_looptree_le (hq k).1 D (α := α) hK)
      rw [hbk k]
      have hq2 : (2 : ℝ) ≤ q k := by exact_mod_cast (hq k).1
      have hq0 : (0 : ℝ) < q k := by linarith
      have hs0 : 0 < (q k : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hq0 _
      have hrs : (q k : ℝ) ^ (-(1 / α)) = 1 / (q k : ℝ) ^ (1 / α) := by
        rw [Real.rpow_neg hq0.le, inv_eq_one_div]
      rw [hrs] at hlt hk
      set s := (q k : ℝ) ^ (1 / α) with hs
      set H := ((dualTree (hq k).1 D).treeHeight : ℝ) with hHdef
      have hH0 : 0 ≤ H := Nat.cast_nonneg _
      have h3 : ε / 2 < 3 * H * (1 / s) := by
        have : 1 / s * (3 * H + 1) = 3 * H * (1 / s) + 1 / s := by ring
        linarith
      have h4 : ε / 2 * s < 3 * H := by
        have := (lt_div_iff₀ hs0).mp (show ε / 2 < 3 * H / s by rwa [mul_one_div] at h3)
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (P k : Measure (PolygonDissection (q k))).real {D | ε < dist (F k D) (G k D)}
        ≤ (P k : Measure (PolygonDissection (q k))).real
          ((fun D => (dualTree (hq k).1 D).toLocallyFinite) ⁻¹'
            {τ | ε / (6 * K) < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B ⌊(q k : ℝ) / μ₀⌋₊}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
          {τ | ε / (6 * K) < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B ⌊(q k : ℝ) / μ₀⌋₊} := by
          refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
          rw [← hlaw k]
          exact Measure.le_map_apply (measurable_on_dissection _).aemeasurable _
  have := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (fun k => measurable_on_dissection (F k)) (fun k => measurable_on_dissection (G k)) herr
    (hlim0.congr (fun k => (hGlaw k).symm))
  exact this.congr hFlaw

/-- **Corollary 1.3** (Scaling limits of Boltzmann dissections), with the corrected constant
`(c |Γ(1-α)| / μ₀)^{1/α}`: the statement `Looptrees.tendsto_dissectionGHLaw`. -/
theorem main {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) {μ : PMF ℕ}
    (hμ1 : μ 1 = 0) (hmean : offspringMean μ.toMeasure = 1)
    (htail : (fun k : ℕ => (μ.toMeasure (Ici k)).toReal) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ (-α))) :
    Tendsto (fun n => dissectionGHLaw μ n (posScaleOrOne ((n : ℝ) ^ (-(1 / α)))))
      (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < dissectionNormalizer μ n})
      (𝓝 ((looptreeLaw α).map (ghScale (posScaleOrOne
        ((c * |Real.Gamma (1 - α)| / (μ 0).toReal) ^ (1 / α)))))) := by
  apply tendsto_of_seq_tendsto
  intro x hx
  have hx1 : Tendsto x atTop atTop := hx.mono_right inf_le_left
  have hx2 : ∀ᶠ k in atTop, x k ∈ {n | 2 ≤ n ∧ 0 < dissectionNormalizer μ n} :=
    tendsto_principal.mp (hx.mono_right inf_le_right)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx2
  have hq : ∀ k, 2 ≤ x (k + N) ∧ 0 < dissectionNormalizer μ (x (k + N)) :=
    fun k => hN (k + N) (Nat.le_add_left N k)
  have h := tendsto_dissectionGHLaw_seq hα hc hμ1 hmean htail
    (hx1.comp (tendsto_add_atTop_nat N)) hq
  exact (tendsto_add_atTop_iff_nat N).mp h

end Looptrees.Proofs.Corollary1_3
