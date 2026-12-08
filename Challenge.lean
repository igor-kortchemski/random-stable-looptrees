/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib

/-!
# Random stable looptrees: statements of Theorems 1.1, 1.2 and 4.1

Lean 4 formalization of *Random stable looptrees* by Nicolas Curien and Igor Kortchemski.
This file restates, with Mathlib imports only, every definition reached by the four compared
statements, under the names and with the bodies used in the full formalization:

* the Skorokhod space `D 1 ℝ` with the J1 metric, and the law `levyExcLaw α` of the normalized
  excursion `X^exc` of the spectrally positive `α`-stable Lévy process (built from the local
  stable law, its Itô excursion point measure, and normalization of the excursions of lifetime
  greater than one);
* the coded looptree `CodedLooptree e = ([0,1]/∼, d)` of Definition 2.3 and the law
  `looptreeLaw α` of its Gromov–Hausdorff class;
* the tree `Space g` coded by a continuous function `g`;
* plane trees, their Łukasiewicz paths and heights, and the discrete looptree `Loop(τ)`.

Holes, all compared by type only and supplied by the Solution. Each `sorry` below is a placeholder
the Solution must fill with a proof of exactly this statement; Comparator checks statements only.

* the four statements (`-- statement`);
* construction holes: every theorem named `X._proof_N` and the named lemmas marked
  `-- construction hole`. These are well-definedness facts used inside definitions (the `X._proof_N`
  are extracted from the elaborated definition `X`); they are not part of the four claims;
* one definition hole, the J1 metric space structure `BGW.Skorokhod.instMetricSpace`, whose
  value is not compared; it is pinned down by the extra compared theorem `dist_eq_j1Dist`
  (a metric space structure is determined by its distance).

A few local notations spell instance paths of the full formalization; they change no value. The three
`edist_dist` holes mention Mathlib's private lemma `dist_nonneg'` (from the default `edist` of a pseudometric
space), named with `open private` (its private-in-public warning is switched off on these three statements).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology Complex GromovHausdorff
open scoped ENNReal NNReal Topology Classical

universe u

-- These spellings preserve the full formalization's instance paths, without changing values.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " <ᵣ " => @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "zeroRSemiring" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  (@MulZeroClass.toZero ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "invRField" => @Inv.inv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv
local notation "mulRSemiring" => @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@MulZeroClass.toMul ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "oneRField" => @OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ (@InvOneClass.toOne ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass))
local notation "divRField" => @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ (@DivInvMonoid.toDiv ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivInvMonoid))
local notation "coeNNSemiring" => @Subtype.val ℝ (fun x => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder)) zeroRSemiring x)

namespace BGW.Skorokhod
end BGW.Skorokhod
namespace BGW.StableTrees
end BGW.StableTrees
namespace BGW.Looptrees
end BGW.Looptrees
namespace BGW.ContinuumTrees.Coding
end BGW.ContinuumTrees.Coding
namespace BGW.MetricMeasure
end BGW.MetricMeasure
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees.Coding BGW.MetricMeasure
local notation "unitHorizons" => (fun n => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))

/-! ## Skorokhod space -/

namespace BGW.Skorokhod
/-- The Skorokhod space `D([0,T], E)` of càdlàg paths on `[0,T]`. On the subtype `Set.Icc 0 T`, `IsCadlag` is
Billingsley's condition: right-continuity at every `t < T` and a left limit at every `t > 0`. -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying path. -/
  toFun : Set.Icc (0 : ℝ) T → E
  /-- The path is càdlàg. -/
  isCadlag' : IsCadlag toFun

theorem instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E]
    (f g : D T E), f.toFun = g.toFun → f = g := by sorry

variable {T : ℝ} {E : Type*}

/-- Evaluation of a càdlàg path as its underlying function. -/
instance instFunLikeDElemRealIccOfNat [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h
end BGW.Skorokhod
local notation "paths[" T "]" => @BGW.Skorokhod.D T ℝ (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
/-- Increasing order isomorphisms of the interval `[0,T]`. -/
abbrev BGW.Skorokhod.TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
/-- Billingsley's Skorokhod J1 distance (the metric `d`, equivalent to but not the complete variant `d°`): `d(f,g) = inf_σ max (sup_t |σ t - t|) (sup_t dist (f t) (g (σ t)))`. -/
noncomputable def BGW.Skorokhod.j1Dist.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : PseudoMetricSpace E] (f : D T E) (g : D T E) : ℝ :=
  ⨅ (σ : TimeChange T),
    max
      (⨆ (t : (↑(Icc (0 : ℝ) T) : Type)),
        |(↑((σ : (↑(Icc (0 : ℝ) T) : Type) → (↑(Icc (0 : ℝ) T) : Type)) t) : ℝ) - (↑t : ℝ)|)
      (⨆ (t : (↑(Icc (0 : ℝ) T) : Type)),
        dist ((f : (↑(Icc (0 : ℝ) T) : Type) → E) t)
          ((g : (↑(Icc (0 : ℝ) T) : Type) → E) ((σ : (↑(Icc (0 : ℝ) T) : Type) → (↑(Icc (0 : ℝ) T) : Type)) t)))
/-- Definition hole: a metric space structure on `D T E` whose distance is `j1Dist`; its value is not compared, and
`dist_eq_j1Dist` pins it down. -/
noncomputable def BGW.Skorokhod.instMetricSpace.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] => { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry, eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] BGW.Skorokhod.instMetricSpace
/-- The J1 metric has distance exactly `j1Dist`. -/
theorem BGW.Skorokhod.dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) : dist f g = j1Dist f g := by sorry -- constraint on the definition hole
/-- The measurable structure on the Skorokhod space is the Borel structure of J1. -/
noncomputable def BGW.Skorokhod.instMeasurableSpace.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpace
theorem BGW.Skorokhod.instBorelSpace.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : MetricSpace E], BorelSpace (D T E) := by sorry -- construction hole
attribute [instance] BGW.Skorokhod.instBorelSpace

/-! ## Stable laws -/

theorem BGW.StableTrees.Scalar.stableDensity._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The characteristic function `θ ↦ exp((-iθ)^α)` of the limit law (principal power). -/
noncomputable def BGW.StableTrees.Scalar.stableCF (α : ℝ) (θ : ℝ) : ℂ := cexp ((-((↑θ : ℂ) * I)) ^ (↑α : ℂ))
/-- The density `d_α` of the stable law, defined by Fourier inversion of its characteristic function. -/
noncomputable def BGW.StableTrees.Scalar.stableDensity (α : ℝ) (x : ℝ) : ℝ :=
  (1 : ℝ) / (twoReal[BGW.StableTrees.Scalar.stableDensity._proof_1] * Real.pi) * (∫ (θ : ℝ), Scalar.stableCF α θ * cexp (-((↑θ : ℂ) * (↑x : ℂ) * I))).re
theorem BGW.StableTrees.stableLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLaw._proof_1 : ∀ (θ : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) θ) (@LE.le Real
  Real.instLE θ (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
  (nat_lit 0)))))))) → @IsProbabilityMeasure Real Real.measurableSpace (@Measure.withDensity Real (@MeasureSpace.toMeasurableSpace
  Real Real.measureSpace) (@volume Real Real.measureSpace) fun x => ENNReal.ofReal (Scalar.stableDensity θ x)) := by sorry
theorem BGW.StableTrees.stableLaw._proof_3 : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := by sorry
/-- The spectrally positive θ-stable law, normalized by `E[exp(-λ X)] = exp(λ^θ)`, for `1 < θ ≤ 2`; the Dirac mass at
`0` outside this range (a junk value). -/
noncomputable def BGW.StableTrees.stableLaw (θ : ℝ) : ProbabilityMeasure ℝ :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLaw._proof_2] then
    (⟨volume.withDensity fun (x : ℝ) => ENNReal.ofReal (Scalar.stableDensity θ x), stableLaw._proof_1 θ hθ⟩ :
      { μ : Measure ℝ // IsProbabilityMeasure μ })
  else (⟨Measure.dirac (0 : ℝ), stableLaw._proof_3⟩ : { μ : Measure ℝ // IsProbabilityMeasure μ })
/-- The stable law at time `t > 0`, image of `stableLaw θ` under `x ↦ t^{1/θ} x`. -/
noncomputable def BGW.StableTrees.stableLawAt (θ : ℝ) (t : ℝ) : ProbabilityMeasure ℝ := (stableLaw θ).map fun (x : ℝ) => t ^ ((1 : ℝ) / θ) * x
namespace BGW.StableTrees
/-- `P` is a law of a spectrally positive θ-stable Lévy process on `[0,T]`, expressed through its finite-dimensional
increments and its initial value. -/
structure IsStableLevyLaw (θ T : ℝ) (P : ProbabilityMeasure (D T ℝ)) : Prop where
  /-- The path starts at zero almost surely whenever the horizon is nonnegative. -/
  start : ∀ h : 0 ≤ T, ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), f ⟨0, le_rfl, h⟩ = 0
  /-- Increments along increasing times starting at zero have independent stable laws. -/
  increments : ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T),
    StrictMono t → (t 0 : ℝ) = 0 →
    Measure.map (fun f : D T ℝ => fun i : Fin k => f (t i.succ) - f (t i.castSucc))
      (P : Measure (D T ℝ)) =
      Measure.pi (fun i : Fin k =>
        (stableLawAt θ ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ))
end BGW.StableTrees
theorem BGW.StableTrees.stableProcessLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableProcessLaw._proof_2 : ∀ (θ T : ℝ), ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T → ∃ (P : ProbabilityMeasure (D T ℝ)), IsStableLevyLaw θ T P := by sorry
theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)),
  IsCadlag (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E) := by sorry
/-- A continuous path, seen as a càdlàg path. -/
noncomputable def BGW.Skorokhod.ofContinuous.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)) : D T E :=
  { toFun := (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E), isCadlag' := ofContinuous._proof_1 f : D T E }
theorem BGW.StableTrees.stableProcessLaw._proof_3 : ∀ (T : ℝ), IsProbabilityMeasure (Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ)))) := by sorry
/-- A law of the spectrally positive `θ`-stable Lévy process on `[0,T]`, chosen with `Classical.choose` among the laws
satisfying `IsStableLevyLaw θ T`; existence is one of the construction holes below. Junk value (Dirac at the zero path)
unless `1 < θ ≤ 2` and `0 < T`. -/
noncomputable def BGW.StableTrees.stableProcessLaw (θ : ℝ) (T : ℝ) : ProbabilityMeasure (D T ℝ) :=
  if h : ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T then Classical.choose (stableProcessLaw._proof_2 θ T h)
  else
    (⟨Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ))), stableProcessLaw._proof_3 T⟩ :
      { μ : Measure (D T ℝ) // IsProbabilityMeasure μ })

/-! ## Local paths and the local stable law -/

/-- The local càdlàg carrier: càdlàg real paths on `ℝ≥0` (Mathlib's `IsCadlag`; at `0` the left limit is vacuous). -/
noncomputable def BGW.Skorokhod.DLoc : Type := { f : ℝ≥0 → ℝ // IsCadlag f }
attribute [reducible] BGW.Skorokhod.DLoc
/-- Evaluation at time `t`. -/
noncomputable def BGW.Skorokhod.DLoc.eval (t : ℝ≥0) (f : DLoc) : ℝ := (↑f : ℝ≥0 → ℝ) t
/-- The evaluation σ-algebra: the supremum of the pullbacks of the Borel σ-algebra of `ℝ` under all evaluations. -/
noncomputable def BGW.Skorokhod.DLoc.instMeasurableSpace : MeasurableSpace DLoc :=
  @iSup (MeasurableSpace DLoc) NNReal (@ConditionallyCompletePartialOrderSup.toSupSet (MeasurableSpace DLoc)
    (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup (MeasurableSpace DLoc)
    (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder (MeasurableSpace DLoc)
    (@CompleteLattice.toConditionallyCompleteLattice (MeasurableSpace DLoc) (@MeasurableSpace.instCompleteLattice DLoc))))) fun t =>
    @MeasurableSpace.comap DLoc Real (DLoc.eval t) (@inferInstance (MeasurableSpace Real) Real.measurableSpace)
attribute [instance, instance_reducible] BGW.Skorokhod.DLoc.instMeasurableSpace
theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : (↑(Icc (0 : ℝ) a) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T := by sorry
theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
    (f : (↑(Icc (0 : ℝ) T) : Type) → E)
      (⟨(↑t : ℝ), (⟨t.property.left, LE.le.trans t.property.right haT⟩ : (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) T }) := by sorry
/-- Restriction of a path on `[0,T]` to `[0,a]`. -/
noncomputable def BGW.Skorokhod.restrict.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E) : D a E :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
      (f : (↑(Icc (0 : ℝ) T) : Type) → E) (⟨(↑t : ℝ), restrict._proof_2 haT t⟩ : { x : ℝ // x ∈ Icc (0 : ℝ) T }),
    isCadlag' := restrict._proof_1 haT f : D a E }
theorem BGW.Skorokhod.CompatiblePaths._proof_1 : ∀ (b : ℕ → ℝ), StrictMono b → ∀ (n : ℕ), b n ≤ᵣ b n.succ := by sorry
/-- Compatible horizon families with adjacent restrictions agreeing. -/
noncomputable def BGW.Skorokhod.CompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : Type :=
  { p : (n : ℕ) → D (b n) ℝ // ∀ (n : ℕ), Skorokhod.restrict (CompatiblePaths._proof_1 b hb n) (p (n + (1 : ℕ))) = p n }
attribute [reducible] BGW.Skorokhod.CompatiblePaths
theorem BGW.Skorokhod.strictMono_succHorizon : StrictMono fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ) := by
  sorry -- construction hole
/-- The compatible-family subtype carries its subspace measurable structure. -/
noncomputable def BGW.Skorokhod.instMeasurableSpaceCompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : MeasurableSpace (CompatiblePaths b hb) :=
  (inferInstance : MeasurableSpace (Subtype _))
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpaceCompatiblePaths
/-- The coordinate map of the compatible-family subtype. -/
noncomputable def BGW.Skorokhod.CompatiblePaths.coord {b : ℕ → ℝ} {hb : StrictMono b} (n : ℕ) (p : CompatiblePaths b hb) : D (b n) ℝ :=
  (↑p : (n : ℕ) → D (b n) ℝ) n
theorem BGW.StableTrees.stableLocalLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLocalLaw._proof_3 : ∀ (θ : ℝ),
  (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] →
    ∃ (x : ProbabilityMeasure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)),
      ∀ (n : ℕ),
        Measure.map (CompatiblePaths.coord n)
            (↑x : Measure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)) =
          (↑(stableProcessLaw θ ((↑n : ℝ) + (1 : ℝ))) : Measure (D ((↑n : ℝ) + (1 : ℝ)) ℝ)) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_3 : ∀ (n : ℕ), (↑n : ℝ) + (1 : ℝ) ≤ᵣ (↑n.succ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_2 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_1 : ∀ (T : ℝ≥0) (f : DLoc),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
    (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), t.property.left⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
/-- Restriction to `[0, T]`, as an element of the compact path space. -/
noncomputable def BGW.Skorokhod.DLoc.restrict (T : ℝ≥0) (f : DLoc) : D (↑T : ℝ) ℝ :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
      (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), DLoc.restrict._proof_2 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
    isCadlag' := DLoc.restrict._proof_1 T f : D (↑T : ℝ) ℝ }
theorem BGW.Skorokhod.DLoc.toCompatible._proof_1 : ∀ (n : ℕ), (0 : ℝ) ≤ (↑n : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_2 : ∀ (f : DLoc) (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real
  (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n)
  (CompatiblePaths._proof_1 unitHorizons strictMono_succHorizon n) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real
  Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
  Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
  (DLoc.toCompatible._proof_1 n)) f) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1)
  (instOfNatNat (nat_lit 1)))))) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real Real.instLE (@OfNat.ofNat Real
  (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real
  Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (DLoc.toCompatible._proof_1 n)) f) n) := by sorry
/-- The compatible integer-horizon family of a local path (horizons `n + 1`). -/
noncomputable def BGW.Skorokhod.DLoc.toCompatible : DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  fun f => @Subtype.mk ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀ (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict
    (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real
    Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) (fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le
    Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
    Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (DLoc.toCompatible._proof_1 n)) f) (DLoc.toCompatible._proof_2 f)
theorem BGW.Skorokhod.DLoc.glue._proof_3 : ∀ (t : ℝ≥0), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (↑⌈(↑t : ℝ)⌉₊ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_1 : ∀ (t : ℝ≥0), (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊ := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_2 : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon),
  IsCadlag fun (t : ℝ≥0) =>
    ((↑p : (n : ℕ) → D ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) n) ℝ) ⌈(↑t : ℝ)⌉₊ :
        (↑(Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)) : Type) → ℝ)
      (⟨(↑t : ℝ),
          (⟨t.property, DLoc.glue._proof_1 t⟩ :
            (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊) }) := by sorry
/-- Gluing: a compatible integer-horizon family determines a local càdlàg path. -/
noncomputable def BGW.Skorokhod.DLoc.glue : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc :=
  fun p => @Subtype.mk (NNReal → Real) (fun f => @IsCadlag NNReal Real NNReal.instTopologicalSpace (@PartialOrder.toPreorder NNReal
    NNReal.instPartialOrder) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
    f) (fun t => @DFunLike.coe (paths[(unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t)))]) (@Elem Real (@Icc Real Real.instPreorder (@OfNat.ofNat
    Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder
    (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))))) (fun x => Real)
    (@instFunLikeDElemRealIccOfNat (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))) Real (@UniformSpace.toTopologicalSpace Real
    (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))) (@Subtype.val ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀
    (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace
    Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) p
    (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder
    Real.instFloorRing) (NNReal.toReal t))) (@Subtype.mk Real (fun x => @Membership.mem Real (Set Real) (@Set.instMembership Real)
    (@Icc Real Real.instPreorder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real
    Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal
    t)))) x) (NNReal.toReal t) (DLoc.glue._proof_3 t))) (DLoc.glue._proof_2 p)
theorem BGW.Skorokhod.DLoc.glue_toCompatible : ∀ (f : DLoc), DLoc.glue f.toCompatible = f := by sorry -- construction hole
theorem BGW.Skorokhod.DLoc.toCompatible_glue : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon), (DLoc.glue p).toCompatible = p := by
  sorry -- construction hole
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_1 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
        right_inv := DLoc.toCompatible_glue :
        DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon } :
    DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon) := by sorry
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_2 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
          right_inv := DLoc.toCompatible_glue :
          DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }.symm :
    CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc) := by sorry
/-- `DLoc` is measurably equivalent to the compatible families of restrictions to `[0, n + 1]`. -/
noncomputable def BGW.Skorokhod.DLoc.measurableEquivCompatible : DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  let __Equiv : DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
    { toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
      right_inv := DLoc.toCompatible_glue :
      DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon };
  { toEquiv := __Equiv, measurable_toFun := DLoc.measurableEquivCompatible._proof_1,
    measurable_invFun := DLoc.measurableEquivCompatible._proof_2 :
    DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }
theorem BGW.Skorokhod.DLoc.zero._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
/-- The zero local path. -/
noncomputable def BGW.Skorokhod.DLoc.zero : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), DLoc.zero._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.stableLocalLaw._proof_4 : IsProbabilityMeasure (Measure.dirac DLoc.zero) := by sorry
/-- For `1 < θ ≤ 2`, a law on local càdlàg paths whose restriction to `[0, n+1]` is `stableProcessLaw θ (n+1)` for every
`n` (chosen with `Classical.choose`, transported from compatible families); outside this range, the Dirac mass at the
zero path. -/
noncomputable def BGW.StableTrees.stableLocalLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] then
    (Classical.choose (stableLocalLaw._proof_3 θ hθ)).map
      (⇑DLoc.measurableEquivCompatible.symm :
        CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc)
  else (⟨Measure.dirac DLoc.zero, stableLocalLaw._proof_4⟩ : { μ : Measure DLoc // IsProbabilityMeasure μ })

/-! ## Excursions, the Itô excursion measure and the normalized excursion -/

/-- The valid-excursion conditions on a (path, tag) pair: starts at `0`, nonnegative, identically zero at and after the
tag. -/
noncomputable def BGW.StableTrees.IsExcursionTag (p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)) : Prop :=
  (↑p.1 : ℝ≥0 → ℝ) (0 : ℝ≥0) = (0 : ℝ) ∧
    (∀ (t : ℝ≥0), (0 : ℝ) ≤ (↑p.1 : ℝ≥0 → ℝ) t) ∧ ∀ (t : ℝ≥0), (↑p.2 : ℝ≥0) ≤ t → (↑p.1 : ℝ≥0 → ℝ) t = (0 : ℝ)
/-- Excursions: a local path with a positive tag recording the lifetime. The tag is data and is not forced to be the
exact lifetime `sup{t | path t > 0}`; the measures below are intended to charge only pairs where it is. -/
noncomputable def BGW.StableTrees.Excursion : Type := { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p }
attribute [reducible] BGW.StableTrees.Excursion
/-- The subspace sigma-algebra on excursion tags, inherited from local paths and positive lifetimes. -/
noncomputable def BGW.StableTrees.instMeasurableSpaceExcursion : MeasurableSpace Excursion :=
  (inferInstance : MeasurableSpace {p : DLoc × Set.Ioi (0 : ℝ≥0) // IsExcursionTag p})
attribute [instance, instance_reducible] BGW.StableTrees.instMeasurableSpaceExcursion
theorem BGW.StableTrees.zeroLoc._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
/-- The constant zero local path. -/
noncomputable def BGW.StableTrees.zeroLoc : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), zeroLoc._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.junkExcursion._proof_2 : (1 : ℝ≥0) ∈ Ioi (0 : ℝ≥0) := by sorry
theorem BGW.StableTrees.junkExcursion._proof_1 : IsExcursionTag (zeroLoc, (⟨(1 : ℝ≥0), mem_Ioi.mpr (@one_pos NNReal NNReal.instZero NNReal.instOne NNReal.instPartialOrder
  (@FloorSemiring.instZeroLEOneClass NNReal NNReal.instSemiring NNReal.instPartialOrder NNReal.instFloorSemiring)
  (@NeZero.charZero_one NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne NNReal (@NonAssocSemiring.toAddCommMonoidWithOne NNReal
  (@Semiring.toNonAssocSemiring NNReal NNReal.instSemiring))) (@FloorSemiring.instCharZero NNReal NNReal.instSemiring
  NNReal.instPartialOrder NNReal.instFloorSemiring)))⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
/-- The junk excursion: zero path with tag one. -/
noncomputable def BGW.StableTrees.junkExcursion : Excursion :=
  (⟨(zeroLoc, (⟨(1 : ℝ≥0), junkExcursion._proof_2⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })), junkExcursion._proof_1⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.toProbOrJunk._proof_1 : IsProbabilityMeasure (Measure.dirac junkExcursion) := by sorry
/-- Probability-measure packaging with a junk `dirac junkExcursion` branch. -/
noncomputable def BGW.StableTrees.toProbOrJunk (μ : Measure Excursion) : ProbabilityMeasure Excursion :=
  if h : IsProbabilityMeasure μ then (⟨μ, h⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
  else (⟨Measure.dirac junkExcursion, toProbOrJunk._proof_1⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
theorem BGW.StableTrees.unitExcursionMeasure._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal
  ENNReal.instCommSemiring) (@Algebra.id ENNReal ENNReal.instCommSemiring)) (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
  (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
theorem BGW.StableTrees.isCadlag_scaleLoc : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc),
  IsCadlag fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal) := by sorry -- construction hole
/-- Scaling of the underlying path: `t ↦ c^(1/θ) * f (t / c)`. -/
noncomputable def BGW.StableTrees.scaleLoc (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal), isCadlag_scaleLoc θ c f⟩ :
    { f : ℝ≥0 → ℝ // IsCadlag f })
/-- The path coordinate. -/
noncomputable def BGW.StableTrees.Excursion.path (e : Excursion) : DLoc := (↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).1
/-- The tagged lifetime. -/
noncomputable def BGW.StableTrees.Excursion.lifetime (e : Excursion) : ℝ≥0 := (↑(↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).2 : ℝ≥0)
theorem BGW.StableTrees.excursionScale._proof_1 : ∀ (c : Set.Ioi (0 : ℝ)) (e : Excursion), zeroRSemiring <ᵣ mulRSemiring (coeNNSemiring (Real.toNNReal c.val)) (coeNNSemiring e.lifetime) := by sorry
theorem BGW.StableTrees.Excursion.lifetime_pos : ∀ (e : Excursion), (0 : ℝ≥0) < e.lifetime := by sorry -- construction hole
theorem BGW.StableTrees.isExcursionTag_scale : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion),
  IsExcursionTag
    (scaleLoc θ c e.path,
      (⟨(↑c : ℝ).toNNReal * e.lifetime, mul_pos (Real.toNNReal_pos.mpr c.property) (Excursion.lifetime_pos e)⟩ :
        { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry -- construction hole
/-- **Excursion scaling `S_c`**: path `c^(1/θ) e(t/c)`, tag `c * ζ`; the lifetime multiplies by `c`. -/
noncomputable def BGW.StableTrees.excursionScale (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion) : Excursion :=
  (⟨(scaleLoc θ c e.path,
        (⟨(↑c : ℝ).toNNReal * e.lifetime, excursionScale._proof_1 c e⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
      isExcursionTag_scale θ c e⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.normalizeExc._proof_1 : ∀ (e : Excursion), zeroRField <ᵣ invRField (↑e.lifetime : ℝ) := by sorry
/-- **Normalization**: rescale to lifetime one, `S_{1/ζ} e`. -/
noncomputable def BGW.StableTrees.normalizeExc (θ : ℝ) (e : Excursion) : Excursion :=
  excursionScale θ (⟨(↑e.lifetime : ℝ)⁻¹, normalizeExc._proof_1 e⟩ : { x : ℝ // x ∈ Ioi (0 : ℝ) }) e
/-- `inf {t | f t < x}`: the first time `f` is strictly below `x` (strict passage downward). -/
noncomputable def BGW.Skorokhod.DLoc.strictPassageBelow (x : ℝ) (f : DLoc) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0), ⨅ (_ : (↑f : ℝ≥0 → ℝ) t < x), (↑t : WithTop ℝ≥0)
/-- The first time strictly below `-x`, as a process indexed by the level `x ≥ 0`. -/
noncomputable def BGW.StableTrees.firstPassageBelow (x : ℝ≥0) (f : DLoc) : WithTop ℝ≥0 := DLoc.strictPassageBelow (-(↑x : ℝ)) f
/-- The `ℝ≥0`-valued left limit `T_{x-} = sup_{y<x} T_y` of the passage process, with `T_{0-} = 0`; junk `0` where some
`T_y = ⊤` (null set). -/
noncomputable def BGW.StableTrees.passageTimeMinus (x : ℝ≥0) (f : DLoc) : ℝ≥0 :=
  WithTop.untopD (0 : ℝ≥0) (⨆ (y : (↑(Iio x) : Type)), firstPassageBelow (↑y : ℝ≥0) f)
/-- The `ℝ≥0`-valued passage time (junk value `0` on `{T_x = ⊤}`, a null set). -/
noncomputable def BGW.StableTrees.passageTime (x : ℝ≥0) (f : DLoc) : ℝ≥0 := WithTop.untopD (0 : ℝ≥0) (firstPassageBelow x f)
/-- The set of positive **jump levels** of the passage process: `{x > 0 | T_{x-} < T_x}`. -/
noncomputable def BGW.StableTrees.passageJumpSet (f : DLoc) : Set ℝ≥0 := {x : ℝ≥0 | (0 : ℝ≥0) < x ∧ passageTimeMinus x f < passageTime x f}
/-- Cut-validity: `g < d`, `f d = f g`, and `f ≥ f g` on `[g,d]`; the base level is `f g`. -/
noncomputable def BGW.StableTrees.cutValid (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Prop :=
  g < d ∧ (↑f : ℝ≥0 → ℝ) d = (↑f : ℝ≥0 → ℝ) g ∧ ∀ (t : ℝ≥0), g ≤ t → t ≤ d → (↑f : ℝ≥0 → ℝ) g ≤ (↑f : ℝ≥0 → ℝ) t
theorem BGW.StableTrees.isCadlag_stopLoc : ∀ (a : ℝ≥0) (f : DLoc), IsCadlag fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a) := by
  sorry -- construction hole
/-- Stopping a local path at a deterministic time: `t ↦ f (min t a)`. -/
noncomputable def BGW.StableTrees.stopLoc (a : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a), isCadlag_stopLoc a f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.Skorokhod.DLoc.shift._proof_2 : ∀ (s : ℝ≥0) (f : DLoc), IsCadlag fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s := by sorry
/-- Centered shift: `u ↦ f (s + u) - f s`. -/
noncomputable def BGW.Skorokhod.DLoc.shift (s : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s, DLoc.shift._proof_2 s f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
/-- The path of the cut of `f` between times `g` and `d`: `t ↦ f (min (g+t) d) - f g` (for `g ≤ d`). -/
noncomputable def BGW.StableTrees.cutPath (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : DLoc := stopLoc (d - g) (DLoc.shift g f)
theorem BGW.StableTrees.excursionCut._proof_1 : ∀ (g d : NNReal) (f : DLoc), cutValid g d f → @LT.lt NNReal (@Preorder.toLT NNReal (@PartialOrder.toPreorder NNReal
  NNReal.instPartialOrder)) (@OfNat.ofNat NNReal (nat_lit 0) (@Zero.toOfNat0 NNReal (@AddZero.toZero NNReal (@AddZeroClass.toAddZero
  NNReal (@AddMonoid.toAddZeroClass NNReal (@AddCommMonoid.toAddMonoid NNReal (@Semiring.toAddCommMonoid NNReal
  NNReal.instSemiring))))))) (@HSub.hSub NNReal NNReal NNReal (@instHSub NNReal NNReal.instSub) d g) := by sorry
theorem BGW.StableTrees.isExcursionTag_cutPath : ∀ {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f),
  IsExcursionTag (cutPath g d f, (⟨d - g, tsub_pos_of_lt h.left⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by
  sorry -- construction hole
/-- Cut `f` on `[g,d]` to path `f(min(g+t,d))-f g` and lifetime `d-g` when valid; junk otherwise. -/
noncomputable def BGW.StableTrees.excursionCut (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Excursion :=
  if h : cutValid g d f then
    (⟨(cutPath g d f, (⟨d - g, excursionCut._proof_1 g d f h⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
        isExcursionTag_cutPath h⟩ :
      { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
  else junkExcursion
/-- The excursion attached to the jump level `x`: the excursion cut `excursionCut` of `f` on `(T_{x-}, T_x)`. -/
noncomputable def BGW.StableTrees.jumpExcursion (x : ℝ≥0) (f : DLoc) : Excursion := excursionCut (passageTimeMinus x f) (passageTime x f) f
/-- **The marked excursion point measure** on `ℝ≥0 × Excursion`: `∑_{x ∈ J f} δ_{(x, jumpExcursion x f)}` (zero measure
when `J f` is not countable). -/
noncomputable def BGW.StableTrees.excursionPointMeasure (f : DLoc) : Measure (ℝ≥0 × Excursion) :=
  if (passageJumpSet f).Countable then
    Measure.sum fun (x : (↑(passageJumpSet f) : Type)) => Measure.dirac ((↑x : ℝ≥0), jumpExcursion (↑x : ℝ≥0) f)
  else (0 : Measure (ℝ≥0 × Excursion))
/-- **The excursion measure** `N A = ∫ μ_f((0,1] × A) dP`, where `μ_f = excursionPointMeasure f` and
`P = stableLocalLaw θ`; the local time is `−inf`, as in Section 3. Defined as the `Measure.join` of the law of
`f ↦ ((μ_f) ↾ (0,1] × univ).map Prod.snd`. -/
noncomputable def BGW.StableTrees.excursionMeasure (θ : ℝ) : Measure Excursion :=
  (Measure.map
      (fun (f : DLoc) => Measure.map Prod.snd ((excursionPointMeasure f).restrict (Ioc (0 : ℝ≥0) (1 : ℝ≥0) ×ˢ univ)))
      (↑(stableLocalLaw θ) : Measure DLoc)).join
/-- The tail `N ↾ {ζ > a}` of the excursion measure. -/
noncomputable def BGW.StableTrees.excursionTail (θ : ℝ) (a : ℝ) : Measure Excursion :=
  (excursionMeasure θ).restrict {e : Excursion | a < (↑e.lifetime : ℝ)}
/-- Explicit normalized unit measure: `Γ(1-1/θ) • (normalizeExc θ)_* (N ↾ {ζ > 1})`. The coefficient is `N(ζ > 1)⁻¹`;
this is a normalized restriction, not a conditioning on `{ζ = 1}`. -/
noncomputable def BGW.StableTrees.unitExcursionMeasure : ℝ → Measure Excursion :=
  fun θ => @HSMul.hSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure Excursion instMeasurableSpaceExcursion)
    (@instHSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure.instSMul Excursion ENNReal
    instMeasurableSpaceExcursion (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
    (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) unitExcursionMeasure._proof_1)) (ENNReal.ofReal (Real.Gamma
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) θ)))) (@Measure.map Excursion Excursion instMeasurableSpaceExcursion
    instMeasurableSpaceExcursion (normalizeExc θ) (excursionTail θ (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
/-- **Unit excursion law**: equals `unitExcursionMeasure θ` when that is a probability measure, and the Dirac mass at
`junkExcursion` otherwise. -/
noncomputable def BGW.StableTrees.unitExcursionLaw (θ : ℝ) : ProbabilityMeasure Excursion := toProbOrJunk (unitExcursionMeasure θ)
/-- Restriction of an excursion to the horizon `[0, T]`, as a path in `D T ℝ`. -/
noncomputable def BGW.StableTrees.excursionRestrict (T : ℝ≥0) (e : Excursion) : D (↑T : ℝ) ℝ := DLoc.restrict T e.path
/-- Law on `D 1 ℝ` of the normalized excursion `X^exc` of the spectrally positive `θ`-stable process, built from the
Itô excursion-measure description of Section 3 (normalizing the excursion measure restricted to `{ζ > 1}`), not from the
straddling-time definition. Junk (the Dirac mass at the zero path, coming from `junkExcursion`) whenever
`unitExcursionMeasure θ` is not a probability measure, as intended outside `1 < θ ≤ 2`. -/
noncomputable def BGW.StableTrees.levyExcLaw (θ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (unitExcursionLaw θ).map (excursionRestrict 1)

/-! ## The coded looptree (Definition 2.3) and its law -/

namespace BGW.Looptrees
/-- Loop excursions: `f 0 = f 1 = 0`, `f ≥ 0`, no negative jumps. These are the paths on which `d` is defined;
`X^exc` satisfies them almost surely. -/
def IsLoopExcursion (f : D 1 ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, Function.leftLim f t ≤ f t)
/-- The loop excursions. -/
abbrev LoopExcursion := {f : D 1 ℝ // IsLoopExcursion f}
noncomputable section
/-- The jump `Δ_r = f r - f(r-)` (zero at `r = 0`). -/
def excursionJump (f : D 1 ℝ) (r : unitInterval) : ℝ := f r - Function.leftLim f r
/-- `I_s^t = inf_{[s,t]} f` (junk `0` if `s > t`). -/
def excursionInf (f : D 1 ℝ) (s t : unitInterval) : ℝ := sInf (f '' Icc s t)
/-- `x_r^t = I_r^t - f(r-)` (meaningful when `r ≤ t`). -/
def excursionAncestorCoord (f : D 1 ℝ) (r t : unitInterval) : ℝ :=
  excursionInf f r t - Function.leftLim f r
/-- The coordinate `x_r^t` truncated below at zero, and zero unless `r ≤ t`. -/
def excursionTotalCoord (f : D 1 ℝ) (r t : unitInterval) : ℝ :=
  if r ≤ t then max (excursionAncestorCoord f r t) 0 else 0
/-- The distance `min(|a - b|, L - |a - b|)` on the circle of length `L`, for `a, b ∈ [0, L]`. -/
def loopCircleDist (L a b : ℝ) : ℝ := min |a - b| (L - |a - b|)
/-- The distance on the loop at `r` between the positions of `s` and `t`: `δ_r(x_r^s, x_r^t)`. -/
def excursionLoopTerm (f : D 1 ℝ) (s t r : unitInterval) : ℝ :=
  loopCircleDist (excursionJump f r) (excursionTotalCoord f r s) (excursionTotalCoord f r t)
/-- `d(s,t) = ∑_r δ_r(x_r^s, x_r^t)`; only countably many terms are nonzero. This single sum agrees with the paper's
formula via `s ∧ t` (Section 2.3). -/
def excursionLoopDist (f : D 1 ℝ) (s t : unitInterval) : ℝ := ∑' r, excursionLoopTerm f s t r
theorem excursionLoopDist_self (f : D 1 ℝ) (hf : IsLoopExcursion f) (s : unitInterval) :
    excursionLoopDist f s s = 0 := by sorry -- construction hole
theorem excursionLoopDist_comm (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    excursionLoopDist f s t = excursionLoopDist f t s := by sorry -- construction hole
theorem excursionLoopDist_triangle (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t u : unitInterval) :
    excursionLoopDist f s u ≤ excursionLoopDist f s t + excursionLoopDist f t u := by
  sorry -- construction hole
/-- The times of `[0,1]`, carrying the pseudo-distance `d`. -/
structure LoopCodingPoint (e : LoopExcursion) where
  /-- The represented time. -/
  time : unitInterval
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem LoopCodingPoint.instPseudoMetricSpace._proof_1 : ∀ (e : LoopExcursion) (x y : LoopCodingPoint e),
    ((NNReal.mk ((fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time) x y)
        (dist_nonneg' (x := x) (y := y) (fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time)
          (fun s => excursionLoopDist_self e.1 e.2 s.time) (fun s t => excursionLoopDist_comm e.1 e.2 s.time t.time)
          (fun s t u => excursionLoopDist_triangle e.1 e.2 s.time t.time u.time)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (excursionLoopDist e.1 x.time y.time) := by sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_2 : ∀ (e : LoopExcursion),
    @uniformity (LoopCodingPoint e) (UniformSpace.ofDist
      (fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time)
      (fun s => excursionLoopDist_self e.1 e.2 s.time) (fun s t => excursionLoopDist_comm e.1 e.2 s.time t.time)
      (fun s t u => excursionLoopDist_triangle e.1 e.2 s.time t.time u.time)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0),
        𝓟 {p : LoopCodingPoint e × LoopCodingPoint e | excursionLoopDist e.1 p.1.time p.2.time < ε} := by sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_3 : ∀ (e : LoopExcursion),
    (@Bornology.cobounded (LoopCodingPoint e) (Bornology.ofDist
      (fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time)
      (fun s t => excursionLoopDist_comm e.1 e.2 s.time t.time)
      (fun s t u => excursionLoopDist_triangle e.1 e.2 s.time t.time u.time))).sets =
      {s : Set (LoopCodingPoint e) | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, excursionLoopDist e.1 x.time y.time ≤ C} := by sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_4 : ∀ (e : LoopExcursion) (s : LoopCodingPoint e),
    excursionLoopDist e.1 s.time s.time = 0 := by sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_5 : ∀ (e : LoopExcursion) (s t : LoopCodingPoint e),
    excursionLoopDist e.1 s.time t.time = excursionLoopDist e.1 t.time s.time := by sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_6 : ∀ (e : LoopExcursion) (s t u : LoopCodingPoint e),
    excursionLoopDist e.1 s.time u.time ≤ excursionLoopDist e.1 s.time t.time + excursionLoopDist e.1 t.time u.time := by
  sorry
theorem LoopCodingPoint.instPseudoMetricSpace._proof_7 : ∀ (e : LoopExcursion) (x y : LoopCodingPoint e),
    0 ≤ excursionLoopDist e.1 x.time y.time := by sorry
/-- The pseudometric `d` on `[0,1]`, with every field written out (the default `edist`, uniformity and bornology of a
pseudometric space). -/
instance LoopCodingPoint.instPseudoMetricSpace (e : LoopExcursion) :
    PseudoMetricSpace (LoopCodingPoint e) where
  dist s t := excursionLoopDist e.1 s.time t.time
  dist_self := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_4 e
  dist_comm := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_5 e
  dist_triangle := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_6 e
  edist x y := ((NNReal.mk ((fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time) x y)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_7 e x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_1 e
  toUniformSpace := UniformSpace.ofDist (fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_4 e)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_5 e)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_6 e)
  uniformity_dist := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_2 e
  toBornology := Bornology.ofDist (fun (s t : LoopCodingPoint e) => excursionLoopDist e.1 s.time t.time)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_5 e)
    (BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_6 e)
  cobounded_sets := BGW.Looptrees.LoopCodingPoint.instPseudoMetricSpace._proof_3 e
end
/-- **Definition 2.3**: the looptree `([0,1]/∼, d)` coded by `e`, the metric quotient of `d`. -/
abbrev CodedLooptree (e : LoopExcursion) := SeparationQuotient (LoopCodingPoint e)
theorem looptreeGH._proof_1 : ∀ (f : D 1 ℝ) (h : IsLoopExcursion f), CompactSpace (CodedLooptree ⟨f, h⟩) := by sorry
theorem looptreeGH._proof_2 : ∀ (f : D 1 ℝ) (h : IsLoopExcursion f), Nonempty (CodedLooptree ⟨f, h⟩) := by sorry
theorem looptreeGH._proof_3 : @CompactSpace PUnit.{1} (@UniformSpace.toTopologicalSpace PUnit.{1}
    (@PseudoMetricSpace.toUniformSpace PUnit.{1} (@MetricSpace.toPseudoMetricSpace PUnit.{1} instMetricSpacePUnit))) := by
  sorry
/-- The Gromov–Hausdorff class of the coded looptree; the one-point space off loop excursions. -/
noncomputable def looptreeGH (f : D 1 ℝ) : GromovHausdorff.GHSpace :=
  if h : IsLoopExcursion f then
    @GromovHausdorff.toGHSpace (CodedLooptree ⟨f, h⟩) _ (looptreeGH._proof_1 f h) (looptreeGH._proof_2 f h)
  else @GromovHausdorff.toGHSpace PUnit.{1} _ looptreeGH._proof_3 _
/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
noncomputable def ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace
attribute [local instance] ghMeasurableSpace
theorem ghBorelSpace : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩
attribute [local instance] ghBorelSpace
/-- The law of the stable looptree `𝓛_θ`, as a Gromov–Hausdorff class. -/
noncomputable def looptreeLaw (θ : ℝ) : ProbabilityMeasure GHSpace :=
  (levyExcLaw θ).map looptreeGH
end BGW.Looptrees

/-! ## Trees coded by continuous functions -/

namespace BGW.ContinuumTrees.Coding
/-- The minimum of `g` on the unordered closed interval between two times. -/
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)
theorem codingDist._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The tree pseudo-distance `g s + g t - 2 min_{[s ∧ t, s ∨ t]} g` coded by `g`. -/
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  g s + g t - twoReal[BGW.ContinuumTrees.Coding.codingDist._proof_1] * intervalMin g s t
theorem codingDist_self (g : C(unitInterval, ℝ)) (s : unitInterval) : codingDist g s s = 0 := by
  sorry -- construction hole
theorem codingDist_comm (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    codingDist g s t = codingDist g t s := by sorry -- construction hole
theorem codingDist_triangle (g : C(unitInterval, ℝ)) (s t u : unitInterval) :
    codingDist g s u ≤ codingDist g s t + codingDist g t u := by sorry -- construction hole
/-- The times of `[0,1]`, carrying the pseudo-distance coded by `g`. -/
structure Point (g : C(unitInterval, ℝ)) where
  /-- The represented time. -/
  time : unitInterval
instance instNonemptyPoint (g : C(unitInterval, ℝ)) : Nonempty (Point g) := ⟨⟨0⟩⟩
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem instPseudoMetricSpacePoint._proof_1 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g),
    ((NNReal.mk ((fun (s t : Point g) => codingDist g s.time t.time) x y)
        (dist_nonneg' (x := x) (y := y) (fun (s t : Point g) => codingDist g s.time t.time)
          (fun s => codingDist_self g s.time) (fun s t => codingDist_comm g s.time t.time)
          (fun s t u => codingDist_triangle g s.time t.time u.time)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (codingDist g x.time y.time) := by sorry
theorem instPseudoMetricSpacePoint._proof_2 : ∀ (g : C(unitInterval, ℝ)),
    @uniformity (Point g) (UniformSpace.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
      (fun s => codingDist_self g s.time) (fun s t => codingDist_comm g s.time t.time)
      (fun s t u => codingDist_triangle g s.time t.time u.time)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0), 𝓟 {p : Point g × Point g | codingDist g p.1.time p.2.time < ε} := by sorry
theorem instPseudoMetricSpacePoint._proof_3 : ∀ (g : C(unitInterval, ℝ)),
    (@Bornology.cobounded (Point g) (Bornology.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
      (fun s t => codingDist_comm g s.time t.time) (fun s t u => codingDist_triangle g s.time t.time u.time))).sets =
      {s : Set (Point g) | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, codingDist g x.time y.time ≤ C} := by sorry
theorem instPseudoMetricSpacePoint._proof_4 : ∀ (g : C(unitInterval, ℝ)) (s : Point g),
    codingDist g s.time s.time = 0 := by sorry
theorem instPseudoMetricSpacePoint._proof_5 : ∀ (g : C(unitInterval, ℝ)) (s t : Point g),
    codingDist g s.time t.time = codingDist g t.time s.time := by sorry
theorem instPseudoMetricSpacePoint._proof_6 : ∀ (g : C(unitInterval, ℝ)) (s t u : Point g),
    codingDist g s.time u.time ≤ codingDist g s.time t.time + codingDist g t.time u.time := by sorry
theorem instPseudoMetricSpacePoint._proof_7 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g),
    0 ≤ codingDist g x.time y.time := by sorry
/-- The coding pseudo-distance on the times, with every field written out (the default `edist`, uniformity and
bornology of a pseudometric space). -/
noncomputable instance instPseudoMetricSpacePoint (g : C(unitInterval, ℝ)) : PseudoMetricSpace (Point g) where
  dist s t := codingDist g s.time t.time
  dist_self := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_4 g
  dist_comm := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g
  dist_triangle := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g
  edist x y := ((NNReal.mk ((fun (s t : Point g) => codingDist g s.time t.time) x y)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_7 g x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_1 g
  toUniformSpace := UniformSpace.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_4 g)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g)
  uniformity_dist := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_2 g
  toBornology := Bornology.ofDist (fun (s t : Point g) => codingDist g s.time t.time)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g)
    (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g)
  cobounded_sets := BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_3 g
/-- The (compact) real tree coded by `g`: the metric quotient of the coding pseudo-distance. -/
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)
instance instCompactSpaceSpace (g : C(unitInterval, ℝ)) : CompactSpace (Space g) := by
  sorry -- construction hole
end BGW.ContinuumTrees.Coding

/-! ## Plane trees, Łukasiewicz paths and discrete looptrees -/

/-- Finite rooted ordered trees, with no vertex labels. -/
def BGW.PlaneTree : Type := WType (fun n : ℕ => Fin n)
namespace BGW.PlaneTree
/-- A tree is determined by the ordered list of subtrees attached to its root. -/
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm
/-- The ordered subtrees attached to the root. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t
/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the children of the root. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
/-- The number of children of the root. -/
def rootDegree (t : PlaneTree) : ℕ := t.children.length
/-- The number of vertices, including the root. -/
def size : PlaneTree → ℕ := fold fun ns =>
  1 + @List.sum ℕ instAddNat (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns
/-- Lookup of the fringe subtree at an address (`none` if the address is not a vertex). -/
def fringe? : PlaneTree → List ℕ → Option PlaneTree
  | t, [] => some t
  | t, i :: u => t.children[i]?.bind (fun s => s.fringe? u)
/-- The addresses of the vertices. -/
def IsVertex (t : PlaneTree) (u : List ℕ) : Prop := ∃ s, t.fringe? u = some s
/-- The vertices of `t`. -/
def Vertex (t : PlaneTree) := {u : List ℕ // t.IsVertex u}
/-- Outdegrees in root-first depth-first order. -/
def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten
/-- The Łukasiewicz increments `k_u - 1`, in depth-first order. -/
def increments (t : PlaneTree) : List ℤ :=
  t.degrees.map (fun (d : ℕ) => (d : ℤ) - 1)
/-- All vertex addresses, listed in root-first depth-first order. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten
theorem height._proof_1 : ∀ (t : PlaneTree) (i : Fin t.size), ↑i < t.vertices.length := by sorry
/-- The height of the `i`-th vertex in depth-first order. -/
def height (t : PlaneTree) (i : Fin t.size) : ℕ :=
  (t.vertices[i.val]'(BGW.PlaneTree.height._proof_1 t i)).length
/-- The height `H(τ)` of a plane tree, the root having height zero. -/
def treeHeight (τ : PlaneTree) : ℕ :=
  @Finset.sup ℕ (Fin τ.size) (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot Finset.univ τ.height
end BGW.PlaneTree
namespace BGW.Probability
/-- The discrete σ-algebra on finite plane trees. -/
def planeTreeMeasurableSpace : MeasurableSpace BGW.PlaneTree := ⊤
end BGW.Probability
theorem BGW.Skorokhod.stepPath._proof_1 : ∀ (x : List ℤ) (B : ℝ),
    IsCadlag fun (t : (↑(Icc (0 : ℝ) 1) : Type)) => (↑(List.take ⌊(↑x.length : ℝ) * ↑t⌋₊ x).sum : ℝ) / B := by sorry
/-- The step path `t ↦ w_{⌊k t⌋} / B` of a word `x` of length `k`, where `w_j` is the sum of the first `j` letters. -/
noncomputable def BGW.Skorokhod.stepPath (x : List ℤ) (B : ℝ) : D 1 ℝ where
  toFun t := ((x.take ⌊(x.length : ℝ) * t⌋₊).sum : ℝ) / B
  isCadlag' := BGW.Skorokhod.stepPath._proof_1 x B
namespace SimpleGraph
theorem Connected.metricSpace._proof_1.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (u : V),
    (G.dist u u : ℝ) = 0 := by sorry
theorem Connected.metricSpace._proof_2.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (u v : V),
    (G.dist u v : ℝ) = (G.dist v u : ℝ) := by sorry
theorem Connected.metricSpace._proof_3.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected →
    ∀ (u v w : V), (G.dist u w : ℝ) ≤ (G.dist u v : ℝ) + (G.dist v w : ℝ) := by sorry
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem Connected.metricSpace._proof_4.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected) (x y : V),
    ((NNReal.mk ((fun (u v : V) => (G.dist u v : ℝ)) x y)
        (dist_nonneg' (x := x) (y := y) (fun (u v : V) => (G.dist u v : ℝ))
          (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u)
          (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
          (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (G.dist x y : ℝ) := by sorry
theorem Connected.metricSpace._proof_5.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected),
    @uniformity V (UniformSpace.ofDist (fun (u v : V) => (G.dist u v : ℝ))
      (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u)
      (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
      (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0), 𝓟 {p : V × V | (G.dist p.1 p.2 : ℝ) < ε} := by sorry
theorem Connected.metricSpace._proof_6.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V} (hG : G.Connected),
    (@Bornology.cobounded V (Bornology.ofDist (fun (u v : V) => (G.dist u v : ℝ))
      (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
      (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w))).sets =
      {s : Set V | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, (G.dist x y : ℝ) ≤ C} := by sorry
theorem Connected.metricSpace._proof_8.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected →
    ∀ (x y : V), 0 ≤ (G.dist x y : ℝ) := by sorry
theorem Connected.metricSpace._proof_9.{u_1} : ∀ {V : Type u_1} {G : SimpleGraph V}, G.Connected →
    ∀ {u v : V}, (G.dist u v : ℝ) = 0 → u = v := by sorry
variable {V : Type*} {G : SimpleGraph V}
/-- The path metric of a connected simple graph: the real cast of `SimpleGraph.dist`, with every field written out
(the default `edist`, uniformity and bornology of a pseudometric space). -/
@[instance_reducible] noncomputable def Connected.metricSpace (hG : G.Connected) :
    MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := @SimpleGraph.Connected.metricSpace._proof_1 V G u
  dist_comm u v := @SimpleGraph.Connected.metricSpace._proof_2 V G u v
  dist_triangle u v w := @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w
  edist x y := ((NNReal.mk ((fun (u v : V) => (G.dist u v : ℝ)) x y)
    (@SimpleGraph.Connected.metricSpace._proof_8 V G hG x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := @SimpleGraph.Connected.metricSpace._proof_4 V G hG
  toUniformSpace := UniformSpace.ofDist (fun (u v : V) => (G.dist u v : ℝ))
    (fun u => @SimpleGraph.Connected.metricSpace._proof_1 V G u)
    (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
    (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)
  uniformity_dist := @SimpleGraph.Connected.metricSpace._proof_5 V G hG
  toBornology := Bornology.ofDist (fun (u v : V) => (G.dist u v : ℝ))
    (fun u v => @SimpleGraph.Connected.metricSpace._proof_2 V G u v)
    (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3 V G hG u v w)
  cobounded_sets := @SimpleGraph.Connected.metricSpace._proof_6 V G hG
  eq_of_dist_eq_zero := @SimpleGraph.Connected.metricSpace._proof_9 V G hG
end SimpleGraph
namespace BGW.Looptrees
/-- The number of children `k_u` of the vertex `u` (`0` if `u` is not a vertex). -/
def childCount (τ : PlaneTree) (u : List ℕ) : ℕ :=
  ((τ.fringe? u).map PlaneTree.rootDegree).getD 0
/-- The vertices of `Loop(τ)`: the edges of `τ`, each named by its lower endpoint. This encodes the paper's gluing of
cycles of length `deg(u)`. By convention, the one-vertex tree gives a single point (the root). -/
structure LoopPoint (τ : PlaneTree) where
  /-- The lower endpoint of the edge (the root only for the one-vertex tree). -/
  val : τ.Vertex
  /-- The vertex is not the root, unless the tree has one vertex. -/
  ok : val.1 ≠ [] ∨ τ.size = 1
/-- The graph `Loop(τ)`: consecutive siblings are adjacent; a non-root vertex is adjacent to its first and last children;
the first and last children of the root are adjacent. -/
def loopGraph (τ : PlaneTree) : SimpleGraph (LoopPoint τ) :=
  SimpleGraph.fromRel fun x y =>
    (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      (x.val.1 ≠ [] ∧ (y.val.1 = x.val.1 ++ [0] ∨
        (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]))) ∨
      (0 < childCount τ [] ∧ x.val.1 = [0] ∧ y.val.1 = [childCount τ [] - 1])
theorem loopGraph_connected (τ : PlaneTree) : (loopGraph τ).Connected := by sorry -- construction hole
/-- `Loop(τ)` with its graph metric. -/
noncomputable instance LoopPoint.instMetricSpace (τ : PlaneTree) : MetricSpace (LoopPoint τ) :=
  (loopGraph_connected τ).metricSpace
end BGW.Looptrees
namespace BGW.MetricMeasure
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- Recover the original point from the scaled carrier. -/
def ofScaled (x : ScaledMetric c X) : X := x
instance [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) :=
  inferInstanceAs (TopologicalSpace X)
end ScaledMetric
end BGW.MetricMeasure
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_1.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x : ScaledMetric c X) : (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c x) = 0 := by sorry
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_2.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) : (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) =
      (c : ℝ) * dist (ScaledMetric.ofScaled c y) (ScaledMetric.ofScaled c x) := by sorry
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_3.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y z : ScaledMetric c X) : (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c z) ≤
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) +
        (c : ℝ) * dist (ScaledMetric.ofScaled c y) (ScaledMetric.ofScaled c z) := by sorry
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_4.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (s : Set (ScaledMetric c X)) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ (y : ScaledMetric c X),
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) < ε → y ∈ s := by sorry
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_5.{u_1} (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) : (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) = 0 → x = y := by sorry
namespace BGW.MetricMeasure.ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- Distances multiplied by `c`, with the topology of `X`. -/
instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
    (instMetricSpace._proof_1 c) (instMetricSpace._proof_2 c) (instMetricSpace._proof_3 c)
    (instMetricSpace._proof_4 c) (instMetricSpace._proof_5 c)
end BGW.MetricMeasure.ScaledMetric
namespace BGW.Looptrees
theorem reciprocalScale._proof_1 : ∀ (B : ℝ), 0 < B → zeroRField <ᵣ divRField oneRField B := by sorry
/-- The positive scale `1 / B`. -/
noncomputable def reciprocalScale (B : ℝ) (hB : 0 < B) : Ioi (0 : ℝ) :=
  ⟨oneRField / B, reciprocalScale._proof_1 B hB⟩
theorem scaledLoopPrimeGH._proof_1 : ∀ (z : PlaneTree × (↑(Set.Ioi (0 : ℝ)) : Type)), (↑z.2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
  sorry
theorem scaledLoopGH._proof_1 : ∀ (z : PlaneTree × (↑(Set.Ioi (0 : ℝ)) : Type)),
    CompactSpace (ScaledMetric (reciprocalScale ↑z.2 (scaledLoopPrimeGH._proof_1 z)) (LoopPoint z.1)) := by sorry
theorem scaledLoopGH._proof_2 : ∀ (z : PlaneTree × (↑(Set.Ioi (0 : ℝ)) : Type)),
    Nonempty (ScaledMetric (reciprocalScale ↑z.2 (scaledLoopPrimeGH._proof_1 z)) (LoopPoint z.1)) := by sorry
/-- `B⁻¹ · Loop(τ)` for `z = (τ, B)`, as a Gromov–Hausdorff class. -/
noncomputable def scaledLoopGH (z : PlaneTree × Ioi (0 : ℝ)) : GHSpace :=
  @toGHSpace (ScaledMetric (reciprocalScale z.2 (scaledLoopPrimeGH._proof_1 z)) (LoopPoint z.1)) _
    (scaledLoopGH._proof_1 z) (scaledLoopGH._proof_2 z)
end BGW.Looptrees

/-! ## The statements -/

namespace Looptrees

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- A càdlàg path on `[0,1]` viewed as a continuous function, when it is continuous; the zero
function otherwise. Used to code the tree `𝒯₂` by the (continuous) excursion `X^{exc,(2)}`. -/
noncomputable def continuousPath (f : D 1 ℝ) : C(unitInterval, ℝ) :=
  open scoped Classical in
  if h : Continuous (fun t : unitInterval => f t) then ⟨fun t => f t, h⟩ else 0

/-- **Theorem 1.1** (Dimension). For `α ∈ (1,2)`, for almost every path `f` under `levyExcLaw α`, `f` is a loop
excursion and the coded looptree `CodedLooptree ⟨f, hf⟩` is compact with Hausdorff dimension `α`, as an `ENNReal`. -/
theorem hausdorffDimension {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(levyExcLaw α : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      CompactSpace (CodedLooptree ⟨f, hf⟩) ∧
        dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) = ENNReal.ofReal α := by
  sorry -- statement

/-- **Theorem 1.2** (i). As `α ↓ 1`, the laws `looptreeLaw α` of `𝓛_α` converge weakly, as laws on the
Gromov–Hausdorff space; the limit is the Dirac mass at the class of `AddCircle 1` (the circle `𝒞₁` of length `1`). -/
theorem tendsto_looptreeLaw_one :
    Tendsto looptreeLaw (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (toGHSpace (AddCircle (1 : ℝ))))) := by
  sorry -- statement

/-- **Theorem 1.2** (ii). As `α ↑ 2`, the laws `looptreeLaw α` of `𝓛_α` converge weakly, as laws on the
Gromov–Hausdorff space, to the law of `½ · 𝒯₂`. As a formalization choice, `𝒯₂` is coded directly by the
normalized excursion `X^{exc,(2)}` (through `continuousPath`); the paper defines `𝒯₂` via the height process, which is
this coding for `α = 2`, and its identification of `X^{exc,(2)}` with `√2 𝐞` is a remark. -/
theorem tendsto_looptreeLaw_two :
    Tendsto looptreeLaw (𝓝[<] (2 : ℝ))
      (𝓝 ((levyExcLaw 2).map (fun f =>
        toGHSpace (BGW.ContinuumTrees.Coding.Space ((1 / 2 : ℝ) • continuousPath f))))) := by
  sorry -- statement

/-- **Theorem 4.1** (Invariance principle). Let `α ∈ (1,2)`. Suppose the Łukasiewicz paths of random plane trees `τₙ`
(with laws `P n`), rescaled in time by `|τₙ|` and in space by `Bₙ`, converge in law in `D 1 ℝ` to `X^{exc,(α)}`
(via `stepPath`), and `H(τₙ)/Bₙ → 0` in probability. Then the laws of `Bₙ⁻¹ · Loop(τₙ)` converge weakly to
`looptreeLaw α` on the Gromov–Hausdorff space. -/
theorem invariancePrinciple {α : ℝ} (hα : 1 < α ∧ α < 2)
    (P : ℕ → ProbabilityMeasure PlaneTree) (B : ℕ → Ioi (0 : ℝ))
    (hpath : Tendsto (fun n => (P n).map (fun τ => stepPath τ.increments (B n))) atTop
      (𝓝 (levyExcLaw α)))
    (hheight : ∀ ε > 0, Tendsto (fun n => (P n : Measure PlaneTree).real
      {τ | ε < (τ.treeHeight : ℝ) / (B n : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (fun τ => scaledLoopGH (τ, B n))) atTop
      (𝓝 (looptreeLaw α)) := by
  sorry -- statement

end Looptrees
