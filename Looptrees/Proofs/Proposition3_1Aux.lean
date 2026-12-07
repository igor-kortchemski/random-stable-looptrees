module

public import Looptrees.Defs

/-!
# Auxiliary pathwise duality lemmas for the two-sided stable process

Deterministic pathwise relations between descents of `0` in `twoSidedPath p` and strict supremum
records of `p.2`, shared by the proofs of Proposition 3.1 (i) and Corollary 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Proposition3_1

/-- Right-limit of `Function.leftLim` at a right-continuity point on `ℝ≥0`. -/
theorem tendsto_leftLim_nhdsGT_nnreal {g : ℝ≥0 → ℝ} {a : ℝ≥0}
    (h : Tendsto g (𝓝[>] a) (𝓝 (g a))) :
    Tendsto (Function.leftLim g) (𝓝[>] a) (𝓝 (g a)) := by
  apply (closed_nhds_basis (g a)).tendsto_right_iff.2
  rintro S ⟨hS, hclosed⟩
  obtain ⟨c, hac, hc⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one a)).mp (h.eventually hS)
  filter_upwards [Ioo_mem_nhdsGT hac] with x hx
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim g x)
  filter_upwards [Ioo_mem_nhdsLE_of_mem hx] with y hy using hc hy

/-- Value of `twoSidedPath` at `0`. -/
theorem twoSidedPath_zero (p : DLoc × DLoc) :
    twoSidedPath p 0 = p.1.1 0 := by
  simp [twoSidedPath]

/-- Value of `twoSidedPath` at a strictly negative time `-(u : ℝ)` (`0 < u`). -/
theorem twoSidedPath_neg_of_pos (p : DLoc × DLoc) {u : ℝ≥0} (hu : 0 < u) :
    twoSidedPath p (-(u : ℝ)) = -Function.leftLim p.2.1 u := by
  have hu' : (0 : ℝ) < (u : ℝ) := hu
  have hnot : ¬ (0 : ℝ) ≤ -(u : ℝ) := not_le.mpr (neg_lt_zero.mpr hu')
  simp [twoSidedPath, hnot]

/-- Left limit of `twoSidedPath` at `-(u : ℝ)` for every `u : ℝ≥0` (including `u = 0`). -/
theorem leftLim_twoSidedPath_neg (p : DLoc × DLoc) (u : ℝ≥0) :
    Function.leftLim (twoSidedPath p) (-(u : ℝ)) = -p.2.1 u := by
  have : (𝓝[<] (-(u : ℝ))).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨-(u : ℝ) - 1, by linarith⟩
  let φ : ℝ → ℝ≥0 := fun t => (-t).toNNReal
  have hφ : Tendsto φ (𝓝[<] (-(u : ℝ))) (𝓝[>] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous φ := continuous_real_toNNReal.comp continuous_neg
      have hval : φ (-(u : ℝ)) = u := by simp [φ]
      simpa only [hval] using (hc.tendsto (-(u : ℝ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (u : ℝ) < (φ t : ℝ)
      have htu : (u : ℝ) < -t := by linarith [show t < -(u : ℝ) from ht]
      rw [Real.coe_toNNReal (-t) (u.2.trans htu.le)]
      exact htu
  apply leftLim_eq_of_tendsto
  apply (((tendsto_leftLim_nhdsGT_nnreal (p.2.2.isRightContinuous u)).neg).comp hφ).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : ¬ (0 : ℝ) ≤ t := by
    have : t < -(u : ℝ) := ht
    linarith [u.coe_nonneg]
  simp [twoSidedPath, ht0, φ]

/-- Infimum of `twoSidedPath p` on `[-(u : ℝ), 0]` for `0 < u` when both halves start at `0`. -/
theorem sInf_twoSidedPath_Icc_neg (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) {u : ℝ≥0} (hu : 0 < u) :
    sInf (twoSidedPath p '' Icc (-(u : ℝ)) 0) = -Function.leftLim (supRunning p.2) u := by
  let f := p.2
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨twoSidedPath p 0, 0, ⟨neg_nonpos.mpr u.2, le_rfl⟩, rfl⟩
  · rintro _ ⟨t, ⟨htu, ht0⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | htneg
    · rw [twoSidedPath_zero, h1, ← neg_zero, ← h2]
      exact neg_le_neg ((eval_le_supRunning f (le_refl (0 : ℝ≥0))).trans
        ((monotone_supRunning f).le_leftLim hu))
    · let v : ℝ≥0 := (-t).toNNReal
      have hv0 : 0 < v := Real.toNNReal_pos.mpr (neg_pos.mpr htneg)
      have hvu : v ≤ u := Real.toNNReal_le_iff_le_coe.mpr (by linarith)
      have htv : t = -(v : ℝ) := by
        rw [Real.coe_toNNReal (-t) (by linarith), neg_neg]
      rw [htv, twoSidedPath_neg_of_pos p hv0]
      apply neg_le_neg
      refine (leftLim_eval_le_leftLim_supRunning f v hv0).trans ?_
      rcases eq_or_lt_of_le hvu with rfl | hvlt
      · exact le_rfl
      · exact ((monotone_supRunning f).leftLim_le le_rfl).trans
          ((monotone_supRunning f).le_leftLim hvlt)
  · intro w hw
    have hw' : -w < Function.leftLim (supRunning f) u := by linarith
    let _ : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
    have hev := ((isCadlag_supRunning f).tendsto_nhdsLT_leftLim u).eventually
      (isOpen_Ioi.mem_nhds hw')
    obtain ⟨q, hqw, hqu⟩ := (hev.and self_mem_nhdsWithin).exists
    change -w < supRunning f q at hqw
    change q < u at hqu
    have hr : ∃ r : ℝ≥0, r ≤ q ∧ -w < f.1 r := by
      by_contra! hle
      have hsup : supRunning f q ≤ -w := by
        apply supRunning_le
        intro v
        exact hle v.1 v.2
      exact (not_lt_of_ge hsup) hqw
    obtain ⟨r, hrq, hrw⟩ := hr
    have hru : r < u := hrq.trans_lt hqu
    let _ : (𝓝[>] r).NeBot := nhdsGT_neBot_of_exists_gt ⟨u, hru⟩
    have hlim := (tendsto_leftLim_nhdsGT_nnreal (f.2.isRightContinuous r)).eventually
      (isOpen_Ioi.mem_nhds hrw)
    obtain ⟨v, hvw, hv_mem⟩ := (hlim.and (Ioo_mem_nhdsGT hru)).exists
    change -w < Function.leftLim f.1 v at hvw
    have hv0 : 0 < v := (zero_le : (0 : ℝ≥0) ≤ r).trans_lt hv_mem.1
    have hvu : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hv_mem.2.le
    refine ⟨twoSidedPath p (-(v : ℝ)), ⟨-(v : ℝ), ⟨neg_le_neg hvu, neg_nonpos.mpr v.2⟩, rfl⟩, ?_⟩
    rw [twoSidedPath_neg_of_pos p hv0]
    linarith

/-- At `s = 0`, `descentCoord (twoSidedPath p) 0 0 = 0` when both halves start at `0`. -/
theorem descentCoord_twoSidedPath_zero (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) :
    descentCoord (twoSidedPath p) 0 0 = 0 := by
  have himg : twoSidedPath p '' Icc (0 : ℝ) 0 = {0} := by
    simp [twoSidedPath_zero, h1]
  have hl : Function.leftLim (twoSidedPath p) 0 = 0 := by
    simpa [h2] using leftLim_twoSidedPath_neg p 0
  rw [descentCoord, himg, csInf_singleton, hl, sub_self]

/-- Every descent time `s ≤ 0` of `0` with `0 < descentCoord (twoSidedPath p) s 0` is strictly
negative when both halves start at `0`. -/
theorem neg_of_descentCoord_pos (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) {s : ℝ}
    (hs0 : s ≤ 0) (hpos : 0 < descentCoord (twoSidedPath p) s 0) :
    s < 0 := by
  refine lt_of_le_of_ne hs0 ?_
  rintro rfl
  rw [descentCoord_twoSidedPath_zero p h1 h2] at hpos
  exact lt_irrefl 0 hpos

/-- Formulas for `descentCoord` and the jump of `twoSidedPath p` at `-(u : ℝ)` for `0 < u`. -/
theorem descentCoord_and_jump_neg_of_pos (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) {u : ℝ≥0} (hu : 0 < u) :
    descentCoord (twoSidedPath p) (-(u : ℝ)) 0 =
        p.2.1 u - Function.leftLim (supRunning p.2) u ∧
      twoSidedPath p (-(u : ℝ)) - Function.leftLim (twoSidedPath p) (-(u : ℝ)) =
        supremumJumpSize p.2 u := by
  constructor
  · rw [descentCoord, sInf_twoSidedPath_Icc_neg p h1 h2 hu, leftLim_twoSidedPath_neg]
    ring
  · rw [twoSidedPath_neg_of_pos p hu, leftLim_twoSidedPath_neg, supremumJumpSize]
    ring

/-- Time `0` is never in `recordJumpSet f`. -/
theorem pos_of_mem_recordJumpSet {f : DLoc} {u : ℝ≥0} (hu : u ∈ recordJumpSet f) :
    0 < u := by
  refine pos_iff_ne_zero.mpr ?_
  rintro rfl
  change 0 < supRunning f 0 - Function.leftLim (supRunning f) 0 at hu
  rw [leftLim_eq_of_isBot isBot_zero, sub_self] at hu
  exact lt_irrefl 0 hu

/-- At a strict record `u ∈ recordJumpSet f`, the running supremum equals the current value. -/
theorem supRunning_eq_eval_of_mem_recordJumpSet {f : DLoc} {u : ℝ≥0}
    (hu : u ∈ recordJumpSet f) :
    supRunning f u = f.1 u := by
  have hlt : Function.leftLim (supRunning f) u < supRunning f u := sub_pos.mp hu
  rw [supRunning_eq_max_leftLim] at hlt ⊢
  rcases max_cases (Function.leftLim (supRunning f) u) (f.1 u) with h | h
  · rw [h.1] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact h.1

/-- Duality equivalence between positive-coordinate descents of `0` at `-(u : ℝ)` in
`twoSidedPath p` and strict supremum records `u ∈ recordJumpSet p.2`. -/
theorem descent_neg_iff_mem_recordJumpSet (p : DLoc × DLoc)
    (h1 : p.1.1 0 = 0) (h2 : p.2.1 0 = 0) (u : ℝ≥0) :
    (DescentPrec (twoSidedPath p) (-(u : ℝ)) 0 ∧
        0 < descentCoord (twoSidedPath p) (-(u : ℝ)) 0) ↔
      u ∈ recordJumpSet p.2 := by
  constructor
  · rintro ⟨_, hpos⟩
    have hu : 0 < u := by
      refine pos_iff_ne_zero.mpr ?_
      rintro rfl
      simp only [NNReal.coe_zero, neg_zero, descentCoord_twoSidedPath_zero p h1 h2] at hpos
      exact lt_irrefl 0 hpos
    rw [(descentCoord_and_jump_neg_of_pos p h1 h2 hu).1] at hpos
    have hlt : Function.leftLim (supRunning p.2) u < p.2.1 u := sub_pos.mp hpos
    change 0 < supRunning p.2 u - Function.leftLim (supRunning p.2) u
    rw [supRunning_eq_max_leftLim, max_eq_right hlt.le]
    exact hpos
  · intro hrec
    have hu : 0 < u := pos_of_mem_recordJumpSet hrec
    have heval := supRunning_eq_eval_of_mem_recordJumpSet hrec
    have hcoord : descentCoord (twoSidedPath p) (-(u : ℝ)) 0 =
        supremumRecordIncrement p.2 u := by
      rw [(descentCoord_and_jump_neg_of_pos p h1 h2 hu).1, supremumRecordIncrement, heval]
    have hpos : 0 < descentCoord (twoSidedPath p) (-(u : ℝ)) 0 := by
      rw [hcoord]
      exact hrec
    refine ⟨⟨neg_nonpos.mpr u.2, sub_nonneg.mp hpos.le⟩, hpos⟩

/-- Almost surely under `twoSidedStableLaw α`, both halves of the pair start at `0`. -/
theorem ae_eval_zero_twoSidedStableLaw {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    ∀ᵐ p ∂twoSidedStableLaw α, p.1.1 0 = 0 ∧ p.2.1 0 = 0 := by
  let P : Measure DLoc := stableLocalLaw α
  have h0 : P {f : DLoc | f.1 0 ≠ 0} = 0 :=
    ae_iff.mp (ae_eval_zero_stableLocalLaw hα)
  rw [ae_iff]
  have hsub : {p : DLoc × DLoc | ¬(p.1.1 0 = 0 ∧ p.2.1 0 = 0)} ⊆
      ({f : DLoc | f.1 0 ≠ 0} ×ˢ univ) ∪ (univ ×ˢ {f : DLoc | f.1 0 ≠ 0}) := by
    intro p hp
    simp only [not_and_or, mem_ofPred_eq] at hp
    rcases hp with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · change (P.prod P) ({f : DLoc | f.1 0 ≠ 0} ×ˢ univ) = 0
    rw [Measure.prod_prod, h0, zero_mul]
  · change (P.prod P) (univ ×ˢ {f : DLoc | f.1 0 ≠ 0}) = 0
    rw [Measure.prod_prod, h0, mul_zero]

end Looptrees.Proofs.Proposition3_1
