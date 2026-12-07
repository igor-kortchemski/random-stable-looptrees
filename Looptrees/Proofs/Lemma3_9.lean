module

public import Looptrees.Defs

/-!
# Proof of Lemma 3.9

Helper declarations for the proof of Lemma 3.9 of *Random stable looptrees*. The statement
itself is frozen in `Looptrees.Statements` or `Looptrees.StatementsAux`, whose proof refers to
the declarations of this module.

The library theorem `tendsto_uniformSingleJumpLaw_of_exchangeableBlocks` is indexed by `ℕ`; the
`α ↓ 1` version follows from the sequential characterization of limits along the countably
generated filter `𝓝[>] 1`. Along a sequence `x → 1⁺` the index `x k` lies in `(1,2)` only
eventually, so the sequence is modified (to the value `3/2`) on the finitely many bad indices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees.Proofs.Lemma3_9

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

theorem main (B : ℝ → ProbabilityMeasure (D 1 ℝ))
    (hendpoints : ∀ α ∈ Ioo (1 : ℝ) 2, ∀ᵐ b ∂(B α : Measure (D 1 ℝ)), b ∈ bridgeEndpoints)
    (hexchangeable : ∀ α ∈ Ioo (1 : ℝ) 2, ∀ n : ℕ, 1 ≤ n → ∀ π : Equiv.Perm (Fin n),
      (((B α).map (fun b => recenteredBlocks b n)).map (permuteBlocks π)) =
        (B α).map (fun b => recenteredBlocks b n))
    (hwindow : ∀ ε > 0, Tendsto (fun α => (B α : Measure (D 1 ℝ)).real (bridgeWindowEvent ε))
      (𝓝[>] (1 : ℝ)) (𝓝 1)) :
    Tendsto B (𝓝[>] (1 : ℝ)) (𝓝 uniformSingleJumpLaw) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  -- eventually `x k ∈ (1,2)`
  have hev : ∀ᶠ k in atTop, x k ∈ Ioo (1 : ℝ) 2 := by
    have h1 : ∀ᶠ k in atTop, x k ∈ Ioi (1 : ℝ) := hx.eventually self_mem_nhdsWithin
    have h2 : ∀ᶠ k in atTop, x k < 2 :=
      (hx.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by norm_num))
    filter_upwards [h1, h2] with k hk1 hk2 using ⟨hk1, hk2⟩
  classical
  let y : ℕ → ℝ := fun k => if x k ∈ Ioo (1 : ℝ) 2 then x k else 3 / 2
  have hy : ∀ k, y k ∈ Ioo (1 : ℝ) 2 := by
    intro k
    by_cases h : x k ∈ Ioo (1 : ℝ) 2
    · simp only [y, h, ite_true]
    · simp only [y, h, ite_false]; constructor <;> norm_num
  have hxy : y =ᶠ[atTop] x := by
    filter_upwards [hev] with k hk
    simp only [y, hk, ite_true]
  have key : Tendsto (fun k => B (y k)) atTop (𝓝 uniformSingleJumpLaw) := by
    apply tendsto_uniformSingleJumpLaw_of_exchangeableBlocks (fun k => B (y k))
    · intro k
      exact hendpoints _ (hy k)
    · intro k n π
      by_cases hn : 1 ≤ n
      · exact hexchangeable _ (hy k) n hn π
      · have hn0 : n = 0 := by omega
        subst hn0
        -- `Fin 0 → _` is a subsingleton, so both maps agree
        have hsub : (permuteBlocks π : (Fin 0 → Set.Icc (0 : ℝ) (1 / (0 : ℕ)) → ℝ) →
            (Fin 0 → Set.Icc (0 : ℝ) (1 / (0 : ℕ)) → ℝ)) = id := by
          funext z
          funext i
          exact i.elim0
        rw [hsub]
        have : ∀ μ : ProbabilityMeasure (Fin 0 → Set.Icc (0 : ℝ) (1 / (0 : ℕ)) → ℝ),
            μ.map id = μ := by
          intro μ
          apply Subtype.ext
          exact Measure.map_id
        rw [this]
    · intro ε hε
      exact ((hwindow ε hε).comp hx).congr' (by
        filter_upwards [hxy] with k hk
        simp only [Function.comp, hk])
  exact key.congr' (by
    filter_upwards [hxy] with k hk
    simp only [Function.comp, hk])

end Looptrees.Proofs.Lemma3_9
