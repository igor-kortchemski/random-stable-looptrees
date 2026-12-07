module

public import Looptrees.Proofs.Theorem1_1AuxPath
public import BGW.Geometry.Dimension.CoveringBounds

/-!
# Proof of Theorem 1.1: coverings of the looptree

Geometric part of the upper bound `dimH 𝓛_α ≤ α` (proof of Theorem 1.1, upper bound).

* `ediam_image_le_of_osc`: by Lemma 2.1 (ii), a time interval on which the excursion oscillates
  by at most `δ` is mapped to a subset of the looptree of diameter at most `2δ`.
* `coveredBy_window`: if the cyclic shift of the excursion at `u` moves by at most `δ` between
  its jumps larger than `v` on `[0,a)`, the image of the window of length `a` after `u` is
  covered by `2 (N + 1)` sets of diameter at most `2δ`, `N` being the number of such jumps.
* `univ_subset_windows`: two windows of length `3/4`, with anchors in `(0,1/8)` and `(5/8,3/4)`,
  and the time `0` cover `[0,1]`.
* `dimH_le_of_eventually_coveredBy`: Hausdorff dimension from dyadic coverings.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval
open BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Theorem1_1

/-! ### Finite covers by sets of small diameter -/

/-- `s` is covered by at most `n` sets of diameter at most `r`. -/
def CoveredBy {X : Type*} [PseudoEMetricSpace X] (s : Set X) (n : ℕ) (r : ℝ≥0∞) : Prop :=
  ∃ T : Finset (Set X), T.card ≤ n ∧ s ⊆ ⋃₀ (T : Set (Set X)) ∧ ∀ A ∈ T, Metric.ediam A ≤ r

theorem CoveredBy.union {X : Type*} [PseudoEMetricSpace X] {s t : Set X} {n m : ℕ}
    {r : ℝ≥0∞} (hs : CoveredBy s n r) (ht : CoveredBy t m r) :
    CoveredBy (s ∪ t) (n + m) r := by
  classical
  obtain ⟨A, hA, hsA, hAr⟩ := hs
  obtain ⟨B, hB, htB, hBr⟩ := ht
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (add_le_add hA hB), ?_, ?_⟩
  · rw [Finset.coe_union, sUnion_union]
    exact union_subset_union hsA htB
  · intro C hC
    rcases Finset.mem_union.1 hC with h | h
    exacts [hAr C h, hBr C h]

theorem CoveredBy.mono {X : Type*} [PseudoEMetricSpace X] {s t : Set X} {n m : ℕ}
    {r r' : ℝ≥0∞} (h : CoveredBy s n r) (hts : t ⊆ s) (hnm : n ≤ m) (hr : r ≤ r') :
    CoveredBy t m r' := by
  obtain ⟨A, hA, hsA, hAr⟩ := h
  exact ⟨A, hA.trans hnm, hts.trans hsA, fun C hC => (hAr C hC).trans hr⟩

theorem coveredBy_singleton {X : Type*} [PseudoEMetricSpace X] (x : X) (r : ℝ≥0∞) :
    CoveredBy {x} 1 r :=
  ⟨{{x}}, by simp, by simp, by simp⟩

/-! ### Looptree diameter of a time interval of small oscillation (Lemma 2.1 (ii)) -/

theorem dist_looptreeProjection_le_of_osc (e : LoopExcursion) {J : Set I}
    (hJ : J.OrdConnected) {δ : ℝ} (hosc : ∀ x ∈ J, ∀ y ∈ J, |e.1 x - e.1 y| ≤ δ)
    {s t : I} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) :
    dist (looptreeProjection e s) (looptreeProjection e t) ≤ 2 * δ := by
  rw [dist_looptreeProjection]
  refine (excursionLoopDist_le_control e.1 e.2 s t hst).trans ?_
  have hsub : Icc s t ⊆ J := hJ.out hs ht
  have hleft : ∀ x ∈ Icc s t, Function.leftLim e.1 t ≤ e.1 x + δ := by
    intro x hx
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
    apply le_of_tendsto ((BGW.Skorokhod.isCadlag e.1).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT hst] with r hr
    have := hosc r (hsub ⟨hr.1.le, hr.2.le⟩) x (hsub hx)
    linarith [le_abs_self (e.1 r - e.1 x)]
  have hne : (e.1 '' Icc s t).Nonempty := ⟨_, s, ⟨le_rfl, hst.le⟩, rfl⟩
  have h1 : e.1 s - δ ≤ excursionInf e.1 s t := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hosc s hs x (hsub hx)
    linarith [le_abs_self (e.1 s - e.1 x)]
  have h2 : Function.leftLim e.1 t - δ ≤ excursionInf e.1 s t := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [hleft x hx]
  linarith

theorem ediam_image_le_of_osc (e : LoopExcursion) {J : Set I} (hJ : J.OrdConnected) {δ : ℝ}
    (hosc : ∀ x ∈ J, ∀ y ∈ J, |e.1 x - e.1 y| ≤ δ) :
    Metric.ediam (looptreeProjection e '' J) ≤ ENNReal.ofReal (2 * δ) := by
  apply Metric.ediam_le
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rcases lt_trichotomy s t with h | rfl | h
  · exact dist_looptreeProjection_le_of_osc e hJ hosc hs ht h
  · have := hosc s hs s hs
    rw [sub_self, abs_zero] at this
    rw [dist_self]
    linarith
  · rw [dist_comm]
    exact dist_looptreeProjection_le_of_osc e hJ hosc ht hs h

/-! ### Covering a window of the cyclic shift -/

/-- The times of `[c, a)` reached from `c` without a jump of `G` larger than `v`. -/
def block (G : DLoc) (v : ℝ) (a c : ℝ≥0) : Set ℝ≥0 :=
  {r | r < a ∧ c ≤ r ∧ ∀ s : ℝ≥0, c < s → s ≤ r → physicalJumpSize G s ≤ v}

theorem block_osc {G : DLoc} {v δ : ℝ} {a c : ℝ≥0} (ha : a ≤ 1) (hosc : OscBound G v δ)
    {x y : ℝ≥0} (hx : x ∈ block G v a c) (hy : y ∈ block G v a c) :
    |G.1 x - G.1 y| ≤ δ := by
  have key : ∀ x y : ℝ≥0, x ∈ block G v a c → y ∈ block G v a c → x ≤ y →
      |G.1 x - G.1 y| ≤ δ := fun x y hx hy hxy =>
    hosc x y hxy (hy.1.trans_le ha) fun s hxs hsy => hy.2.2 s (hx.2.1.trans_lt hxs) hsy
  rcases le_total x y with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm]
    exact key y x hy hx h

theorem mem_block_of_le {G : DLoc} {v : ℝ} {a c x y r : ℝ≥0} (hx : x ∈ block G v a c)
    (hy : y ∈ block G v a c) (hxr : x ≤ r) (hry : r ≤ y) : r ∈ block G v a c :=
  ⟨hry.trans_lt hy.1, hx.2.1.trans hxr, fun s hcs hsr => hy.2.2 s hcs (hsr.trans hry)⟩

/-- The part of the block `c` read before the wrap of the cyclic shift at `u`. -/
def piece₁ (G : DLoc) (v : ℝ) (a c : ℝ≥0) (u : I) : Set I :=
  {t | ∃ r ∈ block G v a c, (u : ℝ) + r ≤ 1 ∧ (t : ℝ) = u + r}

/-- The part of the block `c` read after the wrap of the cyclic shift at `u`. -/
def piece₂ (G : DLoc) (v : ℝ) (a c : ℝ≥0) (u : I) : Set I :=
  {t | ∃ r ∈ block G v a c, 1 < (u : ℝ) + r ∧ (t : ℝ) + 1 = u + r}

theorem ordConnected_piece₁ (G : DLoc) (v : ℝ) (a c : ℝ≥0) (u : I) :
    (piece₁ G v a c u).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
  obtain ⟨r₁, hr₁, -, he₁⟩ := ht₁
  obtain ⟨r₂, hr₂, hle₂, he₂⟩ := ht₂
  have h1 : (t₁ : ℝ) ≤ t := ht.1
  have h2 : (t : ℝ) ≤ t₂ := ht.2
  refine ⟨Real.toNNReal ((t : ℝ) - u), mem_block_of_le hr₁ hr₂ ?_ ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith [t.2.2]
  · rw [Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    ring

theorem ordConnected_piece₂ (G : DLoc) (v : ℝ) (a c : ℝ≥0) (u : I) :
    (piece₂ G v a c u).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
  obtain ⟨r₁, hr₁, hlt₁, he₁⟩ := ht₁
  obtain ⟨r₂, hr₂, -, he₂⟩ := ht₂
  have h1 : (t₁ : ℝ) ≤ t := ht.1
  have h2 : (t : ℝ) ≤ t₂ := ht.2
  refine ⟨Real.toNNReal ((t : ℝ) + 1 - u), mem_block_of_le hr₁ hr₂ ?_ ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg])]
    ring

/-- Every time of `[0,a)` lies in the block of the last large jump before it. -/
theorem exists_block {G : DLoc} {v : ℝ} (hv : 0 < v) {a : ℝ≥0} (ha : a ≤ 1) {r : ℝ≥0}
    (hr : r < a) : ∃ c ∈ insert 0 (largeJumpTimeSet G v 1), r ∈ block G v a c := by
  set C := insert 0 (largeJumpTimeSet G v 1) ∩ Iic r
  have hfin : C.Finite := ((largeJumpTimeSet_finite hv G 1).insert 0).inter_of_left _
  obtain ⟨c, hcC, hmax⟩ := Set.exists_max_image C id hfin
    ⟨0, mem_insert _ _, (bot_le : (0 : ℝ≥0) ≤ r)⟩
  refine ⟨c, hcC.1, hr, hcC.2, fun s hcs hsr => ?_⟩
  by_contra hjump
  rw [not_le] at hjump
  have hsC : s ∈ C := ⟨mem_insert_of_mem _
    ⟨⟨(bot_le : (0 : ℝ≥0) ≤ c).trans_lt hcs, hsr.trans (hr.le.trans ha)⟩, hjump⟩, hsr⟩
  exact absurd (hmax s hsC) (not_le.2 hcs)

/-- The window of length `a` after `u`, read cyclically (time `0` excluded). -/
def window (u : I) (a : ℝ) : Set I :=
  {t : I | ((u : ℝ) ≤ t ∧ (t : ℝ) < u + a) ∨ (0 < (t : ℝ) ∧ (t : ℝ) + 1 < u + a)}

/-- **Covering of a window.** If the path `G` coincides on `[0,a)` with the cyclic shift of the
excursion `e` at `u`, and moves by at most `δ` between its jumps larger than `v`, then the
looptree image of the window of length `a` after `u` is covered by `2 (N + 1)` sets of
diameter at most `2δ`, where `N` is the number of jumps of `G` larger than `v`. -/
theorem coveredBy_window (e : LoopExcursion) (u : I) {a : ℝ≥0} (ha : a ≤ 1) {G : DLoc}
    {v δ : ℝ} (hv : 0 < v) (hosc : OscBound G v δ)
    (hG₁ : ∀ r : ℝ≥0, r < a → ∀ t : I, (t : ℝ) = u + r → G.1 r = e.1 t - e.1 u)
    (hG₂ : ∀ r : ℝ≥0, r < a → ∀ t : I, 1 < (u : ℝ) + r → (t : ℝ) + 1 = u + r →
      G.1 r = e.1 t - e.1 u) :
    CoveredBy (looptreeProjection e '' window u a)
      (2 * (largeJumpCount G v 1 + 1)) (ENNReal.ofReal (2 * δ)) := by
  classical
  have hfin := largeJumpTimeSet_finite hv G 1
  set C : Finset ℝ≥0 := insert 0 hfin.toFinset with hCdef
  have hC : C.card ≤ largeJumpCount G v 1 + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [largeJumpCount, Set.ncard_eq_toFinset_card _ hfin]
  have hmemC : ∀ c ∈ insert 0 (largeJumpTimeSet G v 1), c ∈ C := by
    intro c hc
    simpa [C] using hc
  have hosc₁ : ∀ c, ∀ x ∈ piece₁ G v a c u, ∀ y ∈ piece₁ G v a c u,
      |e.1 x - e.1 y| ≤ δ := by
    rintro c x ⟨r, hr, -, hxr⟩ y ⟨s, hs, -, hys⟩
    have := block_osc ha hosc hr hs
    rw [hG₁ r hr.1 x hxr, hG₁ s hs.1 y hys] at this
    simpa using this
  have hosc₂ : ∀ c, ∀ x ∈ piece₂ G v a c u, ∀ y ∈ piece₂ G v a c u,
      |e.1 x - e.1 y| ≤ δ := by
    rintro c x ⟨r, hr, hr1, hxr⟩ y ⟨s, hs, hs1, hys⟩
    have := block_osc ha hosc hr hs
    rw [hG₂ r hr.1 x hr1 hxr, hG₂ s hs.1 y hs1 hys] at this
    simpa using this
  refine ⟨C.image (fun c => looptreeProjection e '' piece₁ G v a c u) ∪
    C.image (fun c => looptreeProjection e '' piece₂ G v a c u), ?_, ?_, ?_⟩
  · calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ C.card + C.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by omega
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · set r := Real.toNNReal ((t : ℝ) - u)
      have hr : (r : ℝ) = t - u := Real.coe_toNNReal _ (by linarith)
      have hra : r < a := by
        rw [← NNReal.coe_lt_coe, hr]
        linarith
      obtain ⟨c, hc, hrc⟩ := exists_block hv ha hra
      refine mem_sUnion.2 ⟨looptreeProjection e '' piece₁ G v a c u, ?_,
        t, ⟨r, hrc, by rw [hr]; linarith [t.2.2], by rw [hr]; ring⟩, rfl⟩
      rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
      exact Or.inl ⟨c, hmemC c hc, rfl⟩
    · set r := Real.toNNReal ((t : ℝ) + 1 - u)
      have hr : (r : ℝ) = t + 1 - u := Real.coe_toNNReal _ (by linarith [u.2.2])
      have hra : r < a := by
        rw [← NNReal.coe_lt_coe, hr]
        linarith
      obtain ⟨c, hc, hrc⟩ := exists_block hv ha hra
      refine mem_sUnion.2 ⟨looptreeProjection e '' piece₂ G v a c u, ?_,
        t, ⟨r, hrc, by rw [hr]; linarith, by rw [hr]; ring⟩, rfl⟩
      rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
      exact Or.inr ⟨c, hmemC c hc, rfl⟩
  · intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hA
      exact ediam_image_le_of_osc e (ordConnected_piece₁ G v a c u) (hosc₁ c)
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hA
      exact ediam_image_le_of_osc e (ordConnected_piece₂ G v a c u) (hosc₂ c)

/-! ### Values of the window path -/

theorem extend_shift_apply (f : D 1 ℝ) (u : I) {a : ℝ≥0} (ha1 : (a : ℝ) < 1) {r : ℝ≥0}
    (hr : r ≤ a) :
    (extendToDLoc a (BGW.Skorokhod.restrict (E := ℝ) ha1.le (excursionCyclicShift u f))).1 r =
      excursionCyclicShift u f ⟨r, r.2, (NNReal.coe_le_coe.2 hr).trans ha1.le⟩ := by
  change excursionCyclicShift u f ⟨min (r : ℝ) a, le_min r.coe_nonneg a.coe_nonneg,
    (min_le_right _ _).trans ha1.le⟩ = _
  congr 1
  exact Subtype.ext (min_eq_left (by exact_mod_cast hr))

theorem extend_shift_apply₁ (e : LoopExcursion) (u : I) {a : ℝ≥0} (ha1 : (a : ℝ) < 1)
    (r : ℝ≥0) (hr : r < a) (t : I) (ht : (t : ℝ) = u + r) :
    (extendToDLoc a (BGW.Skorokhod.restrict (E := ℝ) ha1.le
      (excursionCyclicShift u e.1))).1 r = e.1 t - e.1 u := by
  rw [extend_shift_apply e.1 u ha1 hr.le,
    excursionCyclicShift_apply_of_add_le e.1 (by simp only; linarith [t.2.2])]
  congr 2
  exact Subtype.ext ht.symm

theorem extend_shift_apply₂ (e : LoopExcursion) (u : I) {a : ℝ≥0} (ha1 : (a : ℝ) < 1)
    (r : ℝ≥0) (hr : r < a) (t : I) (h1 : 1 < (u : ℝ) + r) (ht : (t : ℝ) + 1 = u + r) :
    (extendToDLoc a (BGW.Skorokhod.restrict (E := ℝ) ha1.le
      (excursionCyclicShift u e.1))).1 r = e.1 t - e.1 u := by
  rw [extend_shift_apply e.1 u ha1 hr.le,
    excursionCyclicShift_apply_of_one_lt_add e.1 (by simpa using h1), e.2.1, e.2.2.1]
  simp only [add_zero, sub_zero]
  congr 2
  exact Subtype.ext (by change (u : ℝ) + r - 1 = t; linarith)

/-! ### Two windows cover the unit interval -/

theorem univ_subset_windows {u₁ u₂ : I} (h₁ : (u₁ : ℝ) < 1 / 8) (h₂ : 5 / 8 < (u₂ : ℝ))
    (h₃ : (u₂ : ℝ) < 3 / 4) :
    (univ : Set I) ⊆ window u₁ (3 / 4) ∪ window u₂ (3 / 4) ∪ {0} := by
  intro t _
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hu₁ := u₁.2.1
  rcases eq_or_lt_of_le ht0 with h | h
  · exact Or.inr (Subtype.ext h.symm)
  · by_cases hA : (t : ℝ) < u₁
    · exact Or.inl (Or.inr (Or.inr ⟨h, by linarith⟩))
    · by_cases hB : (t : ℝ) < u₁ + 3 / 4
      · exact Or.inl (Or.inl (Or.inl ⟨by linarith, hB⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith⟩))

/-! ### Anchors -/

/-- A property of almost every `u ∈ [0,1]` holds at some point of every interval `(b,c)`. -/
theorem exists_mem_Ioo_of_ae {P : I → Prop} (h : ∀ᵐ u ∂(volume : Measure I), P u) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ 1) : ∃ u : I, b < (u : ℝ) ∧ (u : ℝ) < c ∧ P u := by
  by_contra hne
  have hsub : {u : I | b < (u : ℝ) ∧ (u : ℝ) < c} ⊆ {u | ¬ P u} :=
    fun u hu hP => hne ⟨u, hu.1, hu.2, hP⟩
  have h0 : volume {u : I | b < (u : ℝ) ∧ (u : ℝ) < c} = 0 :=
    measure_mono_null hsub (ae_iff.1 h)
  rw [← volume_image_subtype_coe measurableSet_Icc] at h0
  have h1 : volume (Ioo b c) = 0 := by
    refine measure_mono_null (fun x hx => ?_) h0
    exact ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, ⟨hx.1, hx.2⟩, rfl⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-! ### Hausdorff dimension from dyadic covers -/

/-- If, for all large `k`, `s` is covered by at most `C 2^{pk}` sets of diameter at most
`C 2^{-qk}`, then `dimH s ≤ p / q`. -/
theorem dimH_le_of_eventually_coveredBy {X : Type*} [EMetricSpace X] {s : Set X} {p q C : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hC : 0 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (n : ℝ) ≤ C * (2 : ℝ) ^ (p * k) ∧
      CoveredBy s n (ENNReal.ofReal (C * (2 : ℝ) ^ (-(q * k))))) :
    dimH s ≤ ENNReal.ofReal (p / q) := by
  classical
  set r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (C * (2 : ℝ) ^ (-(q * k))) with hrdef
  let Good : ℕ → Prop := fun k => ∃ T : Finset (Set X),
    (T.card : ℝ) ≤ C * (2 : ℝ) ^ (p * k) ∧ s ⊆ ⋃₀ (T : Set (Set X)) ∧
      ∀ A ∈ T, Metric.ediam A ≤ r k
  have hgood : ∀ᶠ k in atTop, Good k := by
    filter_upwards [h] with k ⟨n, hn, T, hT, hsT, hTr⟩
    exact ⟨T, (Nat.cast_le.2 hT).trans hn, hsT, hTr⟩
  let T : ℕ → Finset (Set X) := fun k => if hk : Good k then hk.choose else ∅
  have hT : ∀ k, Good k → ((T k).card : ℝ) ≤ C * (2 : ℝ) ^ (p * k) ∧
      s ⊆ ⋃₀ ((T k : Finset (Set X)) : Set (Set X)) ∧ ∀ A ∈ T k, Metric.ediam A ≤ r k := by
    intro k hk
    simp only [T, hk, ↓reduceDIte]
    exact hk.choose_spec
  set d : ℝ≥0 := ⟨p / q, div_nonneg hp hq.le⟩ with hddef
  have hd : (d : ℝ) = p / q := rfl
  rw [show ENNReal.ofReal (p / q) = (d : ℝ≥0∞) by rw [← hd, ENNReal.ofReal_coe_nnreal]]
  apply BGW.Geometry.Dimension.dimH_le_of_finite_covering_liminf_ne_top
    (ι := fun k => ↥(T k)) (r := r) (t := fun k (A : ↥(T k)) => (A : Set X)) (l := atTop)
  · have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(q * k))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hq))
    have := ENNReal.tendsto_ofReal (h2.const_mul C)
    simpa [r] using this
  · filter_upwards [hgood] with k hk A
    exact (hT k hk).2.2 A A.2
  · filter_upwards [hgood] with k hk x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 ((hT k hk).2.1 hx)
    exact mem_iUnion.2 ⟨⟨A, hA⟩, hxA⟩
  · apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C * C ^ (d : ℝ)))
    apply Filter.liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hgood] with k hk
    obtain ⟨hcard, -, hdiam⟩ := hT k hk
    calc ∑ A : ↥(T k), Metric.ediam (A : Set X) ^ (d : ℝ)
        ≤ ∑ _A : ↥(T k), r k ^ (d : ℝ) :=
          Finset.sum_le_sum fun A _ => ENNReal.rpow_le_rpow (hdiam A A.2) d.2
      _ = ((T k).card : ℝ≥0∞) * r k ^ (d : ℝ) := by simp
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (p * k)) *
          ENNReal.ofReal ((C * (2 : ℝ) ^ (-(q * k))) ^ (d : ℝ)) := by
          gcongr
          · rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard
          · exact (ENNReal.ofReal_rpow_of_nonneg (by positivity) d.2).le
      _ = ENNReal.ofReal (C * C ^ (d : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by norm_num), hd]
          have : -(q * k) * (p / q) = -(p * k) := by field_simp
          rw [this, Real.rpow_neg (by norm_num)]
          have h2pos : (0 : ℝ) < 2 ^ (p * k) := by positivity
          field_simp

end Looptrees.Proofs.Theorem1_1
