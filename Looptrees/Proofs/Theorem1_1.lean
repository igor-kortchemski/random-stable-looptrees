module

public import Looptrees.Defs
public import Looptrees.Proofs.Theorem1_1AuxGeom

/-!
# Proof of Theorem 1.1

Helper declarations for the proof of Theorem 1.1 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

Compactness is the library's `CodedLooptree.instCompactSpace` and the lower bound
`dimH 𝓛_α ≥ α` is the library's `ae_stableLooptree_dimH_ge`. The upper bound follows the
covering argument of the paper (proof of Theorem 1.1, upper bound), with the following
deviation: the paper passes from the stable process to the excursion "by standard arguments"
with (vers1) in probability; here the dyadic event of (vers1bis) holds almost surely at all
small scales (Borel–Cantelli, `ae_eventually_partitionGood`), is transferred to the windows of
length `3/4` of the cyclic shift of the excursion at a uniform time
(`ae_ae_windowGood`), and two good anchors cover `[0,1]` (`univ_subset_windows`). Each window
is covered by Lemma 2.1 (ii) (`coveredBy_window`), which gives, for all large `k`, a covering of
`𝓛_α` by at most `9 · 2^{k(1+η)}` sets of diameter at most `2 · 2^{-k(1/α-η)}`, hence
`dimH 𝓛_α ≤ (1+η)/(1/α-η)` (`ae_dimH_le_of_slack`), and `η → 0` gives `dimH 𝓛_α ≤ α`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set GromovHausdorff
open scoped NNReal ENNReal unitInterval
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees

namespace Looptrees.Proofs.Theorem1_1

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- **Upper bound with slack `η`.** Almost surely, `dimH 𝓛_θ ≤ (1 + η) / (1/θ - η)`. -/
theorem ae_dimH_le_of_slack {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) ≤ ENNReal.ofReal ((1 + η) / (1 / θ - η)) := by
  set a : ℝ≥0 := 3 / 4 with hadef
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : (a : ℝ) < 1 := by norm_num [a]
  have ha : (a : ℝ) = 3 / 4 := by norm_num [a]
  have ha' : a ≤ 1 := by exact_mod_cast ha1.le
  filter_upwards [ae_ae_windowGood hθ hη ha0 ha1] with f hf hloop
  obtain ⟨u₁, -, hu₁, hgood₁⟩ :=
    exists_mem_Ioo_of_ae hf le_rfl (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  obtain ⟨u₂, hu₂, hu₂', hgood₂⟩ := exists_mem_Ioo_of_ae hf (by norm_num : (0 : ℝ) ≤ 5 / 8)
    (by norm_num : (5 / 8 : ℝ) < 3 / 4) (by norm_num)
  have hq : 0 < 1 / θ - η := by linarith [hη.2]
  apply dimH_le_of_eventually_coveredBy (C := 9) (by linarith [hη.1]) hq (by norm_num)
  filter_upwards [hgood₁, hgood₂] with k hk₁ hk₂
  set ε : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hεdef
  have hε : 0 < ε := by positivity
  have hwin : ∀ u : I, largeJumpPartitionGood (extendToDLoc a (BGW.Skorokhod.restrict (E := ℝ)
      ha1.le (excursionCyclicShift u f))) θ ε η →
      ∃ N : ℕ, (N : ℝ) ≤ ε ^ (-1 - η) ∧
        CoveredBy (looptreeProjection ⟨f, hloop⟩ '' window u (3 / 4)) (2 * (N + 1))
          (ENNReal.ofReal (2 * ε ^ (1 / θ - η))) := by
    intro u hgood
    refine ⟨_, hgood.1, ?_⟩
    rw [← ha]
    exact coveredBy_window ⟨f, hloop⟩ u ha' (Real.rpow_pos_of_pos hε _)
      (osc_of_partitionGood hε hgood) (extend_shift_apply₁ ⟨f, hloop⟩ u ha1)
      (extend_shift_apply₂ ⟨f, hloop⟩ u ha1)
  obtain ⟨N₁, hN₁, hc₁⟩ := hwin u₁ hk₁
  obtain ⟨N₂, hN₂, hc₂⟩ := hwin u₂ hk₂
  have hpow : ε ^ (-1 - η) = (2 : ℝ) ^ ((1 + η) * k) := by
    rw [hεdef, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hpow' : ε ^ (1 / θ - η) = (2 : ℝ) ^ (-((1 / θ - η) * k)) := by
    rw [hεdef, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h1 : (1 : ℝ) ≤ 2 ^ ((1 + η) * k) :=
    Real.one_le_rpow (by norm_num) (by have := hη.1; positivity)
  refine ⟨2 * (N₁ + 1) + 2 * (N₂ + 1) + 1, ?_,
    ((hc₁.union hc₂).union (coveredBy_singleton (looptreeProjection ⟨f, hloop⟩ 0) _)).mono
      ?_ le_rfl ?_⟩
  · rw [hpow] at hN₁ hN₂
    push_cast
    linarith
  · intro x _
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective ⟨f, hloop⟩ x
    rcases univ_subset_windows hu₁ hu₂ hu₂' (mem_univ t) with (h | h) | h
    · exact Or.inl (Or.inl ⟨t, h, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, h, rfl⟩)
    · rw [mem_singleton_iff.1 h]
      exact Or.inr rfl
  · rw [hpow']
    apply ENNReal.ofReal_le_ofReal
    have : (0 : ℝ) ≤ 2 ^ (-((1 / θ - η) * k)) := by positivity
    linarith

/-- **Upper bound.** Almost surely, `dimH 𝓛_θ ≤ θ`. -/
theorem ae_dimH_le {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) ≤ ENNReal.ofReal θ := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hparam (n : ℕ) : 0 < 1 / θ / (n + 2) ∧ 1 / θ / (n + 2) < 1 / θ := by
    constructor
    · positivity
    · exact div_lt_self (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hall := ae_all_iff.mpr fun n : ℕ => ae_dimH_le_of_slack hθ (hparam n)
  filter_upwards [hall] with f hf hvalid
  have hη : Tendsto (fun n : ℕ => 1 / θ / (n + 2)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := 1 / θ)).div_atTop hn
  have ht : Tendsto (fun n : ℕ => (1 + 1 / θ / (n + 2)) / (1 / θ - 1 / θ / (n + 2))) atTop
      (𝓝 θ) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hη).div
      ((tendsto_const_nhds (x := 1 / θ)).sub hη) (by simp; positivity)
    rwa [show (1 + 0) / (1 / θ - 0) = θ by rw [add_zero, sub_zero, one_div_one_div]] at this
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  exact ge_of_tendsto' he fun n => hf n hvalid

/-- **Theorem 1.1** (Dimension). For every `α ∈ (1,2)`, almost surely, `𝓛_α` is a compact
metric space of Hausdorff dimension `α`. -/
theorem main {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      CompactSpace (CodedLooptree ⟨f, hf⟩) ∧
        dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) = ENNReal.ofReal α := by
  have hg : ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
    (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions hα)
  filter_upwards [hg, ae_stableLooptree_dimH_ge hα, ae_dimH_le hα] with f hf hlo hup
  exact ⟨hf.1, inferInstance, le_antisymm (hup hf.1) (hlo hf.1)⟩

end Looptrees.Proofs.Theorem1_1
