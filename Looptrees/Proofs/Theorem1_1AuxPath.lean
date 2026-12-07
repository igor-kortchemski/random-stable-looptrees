module

public import Looptrees.Defs
public import BGW.StableTrees.LargeJumpAmplitude
public import BGW.StableTrees.ExcursionLocalTransfer

/-!
# Proof of Theorem 1.1: large jumps and oscillations of the stable process

Path-level and probabilistic part of the upper bound `dimH 𝓛_α ≤ α` (proof of Theorem 1.1,
upper bound). For a path `F`, a cutoff `v` and an amplitude `δ`, `OscBound F v δ` says that on
`[0,1)` the path moves by at most `δ` between two times separated by no jump larger than `v`.

* `partitionGood_of_osc`, `osc_of_partitionGood`: the library's good-partition event
  `largeJumpPartitionGood` (the event of eq. (vers1bis) of the paper, on `[0,1]`) is the count
  bound together with `OscBound`.
* `partitionGood_stopAt`: the event passes to the path stopped at a time `a < 1`.
* `ae_eventually_partitionGood`: Borel–Cantelli along the dyadic scales `ε = 2^{-k}`.
* `ae_ae_windowGood`: transfer to the excursion `X^exc`: for almost every excursion and almost
  every `u ∈ [0,1]`, the window of length `a` of the cyclic shift of the excursion at `u` is good
  at all small dyadic scales. This replaces the "standard arguments" of the paper.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval
open BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Theorem1_1

/-! ### Boundaries of the large-jump partition -/

/-- The `j`-th boundary of the large-jump partition of `[0,1]` at cutoff `v`, through the raw
large-jump times: `t_j` for `j ≤ N` and `1` after. -/
noncomputable def bd (F : DLoc) (v : ℝ) (j : ℕ) : ℝ≥0 :=
  if j ≤ largeJumpCount F v 1 then (largeJumpTime F v j).toNNReal else 1

theorem largeJumpPartition_eq_bd {v : ℝ} (hv : 0 < v) (F : DLoc)
    (i : Fin (largeJumpCount F v 1 + 2)) :
    largeJumpPartition F v 1 i = bd F v i.val := by
  induction i using Fin.cases with
  | zero => simp [bd]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [show (Fin.last (largeJumpCount F v 1)).succ =
        Fin.last (largeJumpCount F v 1 + 1) from rfl]
      rw [largeJumpPartition_last F v 1 (largeJumpTimeSet_finite hv F 1)]
      simp [bd]
    | cast i =>
      have he := congrArg ENNReal.toNNReal (largeJumpPartition_interior_eq hv F 1 i)
      simpa [bd, Nat.succ_le_of_lt i.isLt] using he

theorem largeJumpTime_le_one {v : ℝ} (hv : 0 < v) (F : DLoc) {j : ℕ}
    (hj : j ≤ largeJumpCount F v 1) : largeJumpTime F v j ≤ 1 := by
  cases j with
  | zero => simp
  | succ j => simpa using (largeJumpTime_succ_le_iff hv F 1 j).2 hj

theorem one_lt_largeJumpTime {v : ℝ} (hv : 0 < v) (F : DLoc) :
    (1 : ℝ≥0∞) < largeJumpTime F v (largeJumpCount F v 1 + 1) := by
  apply lt_of_not_ge
  intro h
  exact lt_irrefl _ ((largeJumpTime_succ_le_iff hv F 1 _).1 (by simpa using h))

theorem coe_bd_of_le {v : ℝ} (hv : 0 < v) (F : DLoc) {j : ℕ}
    (hj : j ≤ largeJumpCount F v 1) : (bd F v j : ℝ≥0∞) = largeJumpTime F v j := by
  rw [bd, ite_eq_left hj, ENNReal.coe_toNNReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (largeJumpTime_le_one hv F hj)

theorem bd_le_largeJumpTime {v : ℝ} (hv : 0 < v) (F : DLoc) {j : ℕ}
    (hj : j ≤ largeJumpCount F v 1 + 1) : (bd F v j : ℝ≥0∞) ≤ largeJumpTime F v j := by
  by_cases h : j ≤ largeJumpCount F v 1
  · rw [coe_bd_of_le hv F h]
  · obtain rfl : j = largeJumpCount F v 1 + 1 := by omega
    rw [bd, ite_eq_right h]
    simpa using (one_lt_largeJumpTime hv F).le

theorem bd_le_one {v : ℝ} (hv : 0 < v) (F : DLoc) (j : ℕ) : bd F v j ≤ 1 := by
  by_cases h : j ≤ largeJumpCount F v 1
  · rw [← ENNReal.coe_le_coe, coe_bd_of_le hv F h]
    simpa using largeJumpTime_le_one hv F h
  · rw [bd, ite_eq_right h]

/-! ### Oscillation between large jumps -/

/-- On `[0,1)`, the path `F` moves by at most `δ` between two times separated by no jump
larger than `v`. -/
def OscBound (F : DLoc) (v δ : ℝ) : Prop :=
  ∀ x y : ℝ≥0, x ≤ y → y < 1 →
    (∀ s : ℝ≥0, x < s → s ≤ y → physicalJumpSize F s ≤ v) → |F.1 x - F.1 y| ≤ δ

theorem noJump_of_mem_block {v : ℝ} (hv : 0 < v) (F : DLoc) {j : ℕ}
    (hj : j ≤ largeJumpCount F v 1) {x y : ℝ≥0} (hx : bd F v j ≤ x)
    (hy : y < bd F v (j + 1)) :
    ∀ s : ℝ≥0, x < s → s ≤ y → physicalJumpSize F s ≤ v := by
  intro s hxs hsy
  apply physicalJumpSize_le_of_between_largeJumpTime F j
  · rw [← coe_bd_of_le hv F hj]
    exact_mod_cast hx.trans_lt hxs
  · exact lt_of_lt_of_le (by exact_mod_cast hsy.trans_lt hy)
      (bd_le_largeJumpTime hv F (by omega))

/-- The count bound and the oscillation bound give the good-partition event. -/
theorem partitionGood_of_osc {θ ε η : ℝ} (hε : 0 < ε) {F : DLoc}
    (hN : (largeJumpCount F (ε ^ (1 / θ)) 1 : ℝ) ≤ ε ^ (-1 - η))
    (hosc : OscBound F (ε ^ (1 / θ)) (ε ^ (1 / θ - η))) :
    largeJumpPartitionGood F θ ε η := by
  have hv : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  refine ⟨hN, fun i => ?_⟩
  rw [largeJumpBlockAmplitude, largeJumpPartition_eq_bd hv, largeJumpPartition_eq_bd hv]
  simp only [Fin.val_castSucc, Fin.val_succ]
  apply Metric.diam_le_of_forall_dist_le (Real.rpow_nonneg hε.le _)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  have hi : (i : ℕ) ≤ largeJumpCount F (ε ^ (1 / θ)) 1 := Nat.le_of_lt_succ i.isLt
  have key : ∀ x y : ℝ≥0, x ∈ Ico (bd F (ε ^ (1 / θ)) i) (bd F (ε ^ (1 / θ)) (i + 1)) →
      y ∈ Ico (bd F (ε ^ (1 / θ)) i) (bd F (ε ^ (1 / θ)) (i + 1)) → x ≤ y →
      |F.1 x - F.1 y| ≤ ε ^ (1 / θ - η) := fun x y hx hy hxy =>
    hosc x y hxy (hy.2.trans_le (bd_le_one hv _ _))
      (noJump_of_mem_block hv F hi hx.1 hy.2)
  rcases le_total x y with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm]
    exact key y x hy hx h

/-- The good-partition event gives the oscillation bound. -/
theorem osc_of_partitionGood {θ ε η : ℝ} (hε : 0 < ε) {F : DLoc}
    (h : largeJumpPartitionGood F θ ε η) :
    OscBound F (ε ^ (1 / θ)) (ε ^ (1 / θ - η)) := by
  classical
  intro x y hxy hy1 hno
  set v := ε ^ (1 / θ) with hvdef
  have hv : 0 < v := Real.rpow_pos_of_pos hε _
  set N := largeJumpCount F v 1 with hNdef
  have hex : ∃ j, (x : ℝ≥0∞) < largeJumpTime F v (j + 1) :=
    ⟨N, lt_trans (by exact_mod_cast (hxy.trans_lt hy1)) (one_lt_largeJumpTime hv F)⟩
  set j := Nat.find hex with hjdef
  have hj1 : (x : ℝ≥0∞) < largeJumpTime F v (j + 1) := Nat.find_spec hex
  have hjN : j ≤ N := Nat.find_min' hex
    (lt_trans (by exact_mod_cast (hxy.trans_lt hy1)) (one_lt_largeJumpTime hv F))
  have hj0 : largeJumpTime F v j ≤ x := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hsucc
    · rw [h0]
      simp
    · have hlt : j - 1 < j := by omega
      have := Nat.find_min hex hlt
      rw [not_lt, show j - 1 + 1 = j by omega] at this
      exact this
  have hy : (y : ℝ≥0∞) < largeJumpTime F v (j + 1) := by
    by_contra hle
    rw [not_lt] at hle
    have hfin : largeJumpTime F v (j + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hjump := physicalJumpSize_largeJumpTime_succ hv F j hfin
    have hxs : x < (largeJumpTime F v (j + 1)).toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]
      exact hj1
    have hsy : (largeJumpTime F v (j + 1)).toNNReal ≤ y := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
      exact hle
    linarith [hno _ hxs hsy]
  have hmem : ∀ z : ℝ≥0, x ≤ z → z ≤ y → z ∈ Ico (bd F v j) (bd F v (j + 1)) := by
    intro z hxz hzy
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, coe_bd_of_le hv F hjN]
      exact hj0.trans (by exact_mod_cast hxz)
    · by_cases hj' : j + 1 ≤ N
      · rw [← ENNReal.coe_lt_coe, coe_bd_of_le hv F hj']
        exact lt_of_le_of_lt (by exact_mod_cast hzy) hy
      · rw [bd, ite_eq_right hj']
        exact hzy.trans_lt hy1
  have hamp := h.2 ⟨j, Nat.lt_succ_of_le hjN⟩
  rw [largeJumpBlockAmplitude, largeJumpPartition_eq_bd hv, largeJumpPartition_eq_bd hv] at hamp
  simp only [Fin.val_castSucc, Fin.val_succ] at hamp
  exact (abs_sub_le_intervalAmplitude F (hmem x le_rfl hxy) (hmem y hxy le_rfl)).trans hamp

/-! ### The path stopped at time `a` -/

/-- The path `F` stopped at time `a`. -/
noncomputable def stopAt (a : ℝ≥0) (F : DLoc) : DLoc := extendToDLoc a (DLoc.restrict a F)

theorem stopAt_apply (a : ℝ≥0) (F : DLoc) (r : ℝ≥0) : (stopAt a F).1 r = F.1 (min r a) := by
  change F.1 ⟨min (r : ℝ) a, _⟩ = _
  congr 1

theorem physicalJumpSize_stopAt_of_le {a s : ℝ≥0} (F : DLoc) (hs : s ≤ a) :
    physicalJumpSize (stopAt a F) s = physicalJumpSize F s := by
  unfold physicalJumpSize
  rw [leftLim_eq_of_prefix (stopAt a F).2 F.2 hs
      (fun u hu => by rw [stopAt_apply, min_eq_left hu]),
    stopAt_apply, min_eq_left hs]

theorem physicalJumpSize_stopAt_of_lt {a s : ℝ≥0} (F : DLoc) (hs : a < s) :
    physicalJumpSize (stopAt a F) s = 0 := by
  unfold physicalJumpSize
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hs⟩
  rw [leftLim_eq_of_tendsto (y := F.1 a) ?_, stopAt_apply, min_eq_right hs.le, sub_self]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hs] with u hu
  rw [stopAt_apply, min_eq_right hu.1.le]

theorem largeJumpCount_stopAt_le {a : ℝ≥0} {v : ℝ} (hv : 0 < v) (F : DLoc) :
    largeJumpCount (stopAt a F) v 1 ≤ largeJumpCount F v 1 := by
  apply Set.ncard_le_ncard _ (largeJumpTimeSet_finite hv F 1)
  rintro s ⟨hs, hjump⟩
  refine ⟨hs, ?_⟩
  rcases le_or_gt s a with h | h
  · rwa [physicalJumpSize_stopAt_of_le F h] at hjump
  · rw [physicalJumpSize_stopAt_of_lt F h] at hjump
    exact absurd hjump (not_lt.2 hv.le)

theorem oscBound_stopAt {a : ℝ≥0} (ha : a < 1) {v δ : ℝ} (hδ : 0 ≤ δ) {F : DLoc}
    (h : OscBound F v δ) : OscBound (stopAt a F) v δ := by
  intro x y hxy hy1 hno
  rw [stopAt_apply, stopAt_apply]
  rcases le_or_gt y a with hya | hay
  · rw [min_eq_left (hxy.trans hya), min_eq_left hya]
    exact h x y hxy hy1 fun s hxs hsy => by
      rw [← physicalJumpSize_stopAt_of_le F (hsy.trans hya)]
      exact hno s hxs hsy
  · rw [min_eq_right hay.le]
    rcases le_or_gt x a with hxa | hax
    · rw [min_eq_left hxa]
      exact h x a hxa ha fun s hxs hsa => by
        rw [← physicalJumpSize_stopAt_of_le F hsa]
        exact hno s hxs (hsa.trans hay.le)
    · rw [min_eq_right hax.le, sub_self, abs_zero]
      exact hδ

/-- The good-partition event passes to the path stopped at a time `a < 1`. -/
theorem partitionGood_stopAt {θ ε η : ℝ} (hε : 0 < ε) {a : ℝ≥0} (ha : a < 1) {F : DLoc}
    (h : largeJumpPartitionGood F θ ε η) : largeJumpPartitionGood (stopAt a F) θ ε η :=
  partitionGood_of_osc hε
    ((Nat.cast_le.2 (largeJumpCount_stopAt_le (Real.rpow_pos_of_pos hε _) F)).trans h.1)
    (oscBound_stopAt ha (Real.rpow_nonneg hε.le _) (osc_of_partitionGood hε h))

/-! ### Borel–Cantelli and transfer to the excursion -/

/-- Almost surely, the stable process satisfies the good-partition event at all small dyadic
scales (Borel–Cantelli on the library's summable estimate). -/
theorem ae_eventually_partitionGood {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hη : 0 < η ∧ η < 1 / θ) :
    ∀ᵐ F ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      largeJumpPartitionGood F θ ((2 : ℝ) ^ (-(k : ℝ))) η := by
  set μ : Measure DLoc := (stableLocalLaw θ : Measure DLoc)
  set S : ℕ → Set DLoc :=
    fun n => {f | ¬ largeJumpPartitionGood f θ ((2 : ℝ) ^ (-(n : ℝ))) η}
  have hs : Summable fun n => μ.real (S n) :=
    summable_largeJumpPartition_bad_stableLocalLaw hθ hη
  have hsum : ∑' n : ℕ, μ (S n) ≠ ∞ := by
    have he : (fun n => μ (S n)) = fun n => ENNReal.ofReal (μ.real (S n)) :=
      funext fun n => (ofReal_measureReal).symm
    rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with F hF
  filter_upwards [hF] with k hk
  simpa [S] using hk

/-- The good event of a window: at all small dyadic scales, the large-jump partition of the
path extended constantly after the window is good. -/
def WindowGood (θ η : ℝ) (a : ℝ≥0) (g : D (a : ℝ) ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, largeJumpPartitionGood (extendToDLoc a g) θ ((2 : ℝ) ^ (-(k : ℝ))) η

theorem measurableSet_windowGood (θ η : ℝ) (a : ℝ≥0) :
    MeasurableSet {g : D (a : ℝ) ℝ | WindowGood θ η a g} := by
  simp only [WindowGood, Filter.eventually_atTop, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun K => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => ?_
  exact measurable_extendToDLoc a (measurableSet_largeJumpPartitionGood θ _ η (by positivity))

theorem ae_windowGood {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) {a : ℝ≥0}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ᵐ g ∂(stableProcessLaw θ (a : ℝ) : Measure (D (a : ℝ) ℝ)), WindowGood θ η a g := by
  rw [← map_restrict_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ ha0,
    ae_map_iff (DLoc.measurable_restrict a).aemeasurable (measurableSet_windowGood θ η a)]
  filter_upwards [ae_eventually_partitionGood hθ hη] with F hF
  filter_upwards [hF] with k hk
  exact partitionGood_stopAt (by positivity) ha1 hk

/-- **Transfer to the excursion.** For almost every excursion `f` and almost every `u`, the
window of length `a` of the cyclic shift of `f` at `u` is good at all small dyadic scales. -/
theorem ae_ae_windowGood {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) {a : ℝ≥0}
    (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ᵐ u ∂(volume : Measure I),
      WindowGood θ η a (BGW.Skorokhod.restrict (E := ℝ) ha1.le (excursionCyclicShift u f)) :=
  Measure.ae_ae_of_ae_prod (p := fun p : D 1 ℝ × I =>
      WindowGood θ η a (BGW.Skorokhod.restrict (E := ℝ) ha1.le (excursionCyclicShift p.2 p.1)))
    (ae_excursionCyclicShift_right_prefix (A := {g | WindowGood θ η a g}) ⟨hθ.1, hθ.2.le⟩
      (by exact_mod_cast ha0) ha1 (ae_windowGood hθ hη ha0 (by exact_mod_cast ha1)))

end Looptrees.Proofs.Theorem1_1
