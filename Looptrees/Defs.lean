module

public import BGW.Looptrees
public import BGW.Looptrees.ParameterOne
public import BGW.Looptrees.ParameterTwo
public import BGW.Looptrees.StableBallLowerBound
public import BGW.Looptrees.BrownianLooptreeAuxScaling
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.LadderJumpEstimate
public import BGW.StableTrees.ExhaustionFinal
public import BGW.StableTrees.StableLaw
public import BGW.Skorokhod.ExchangeableBlockBridge
public import BGW.Skorokhod.ReverseBridge
public import BGW.Skorokhod.Restrict
public import BGW.Skorokhod.Postcomp
public import BGW.Skorokhod.Jump
public import BGW.Probability.PoissonRandomMeasure
public import BGW.ContinuumTrees.RealTree
public import BGW.Combinatorics.Dissection.Law
public import BGW.Combinatorics.Dissection.GaussianLimit
public import BGW.LocallyFinite.MarkedConditioning.LeafOnly
public import BGW.LocallyFinite.SurvivalBridges
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Definitions of the statements of *Random stable looptrees*

The definitions introduced by the formalization of Curien and Kortchemski, *Random stable
looptrees*, beyond those of the random-trees library: the continuous version of a path (used for
the tree `𝒯₂` in Theorem 1.2), the two-sided stable process and its descents (Proposition 3.1,
Corollary 3.2), the reversed excursion (Proposition 3.6), and the Gromov–Hausdorff law of Boltzmann
dissections (Corollary 1.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set GromovHausdorff Asymptotics
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees BGW.Looptrees
open BGW.Combinatorics.Dissection BGW.LocallyFinite

namespace Looptrees

attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- A càdlàg path on `[0,1]` viewed as a continuous function, when it is continuous; the zero
function otherwise. Used to code the tree `𝒯₂` by the (continuous) excursion `X^{exc,(2)}`. -/
noncomputable def continuousPath (f : D 1 ℝ) : C(unitInterval, ℝ) :=
  open scoped Classical in
  if h : Continuous (fun t : unitInterval => f t) then ⟨fun t => f t, h⟩ else 0

/-- The two-sided path built from two paths `X¹, X²` on `ℝ₊`: `X_t = X¹_t` for `t ≥ 0` and
`X_t = -X²_{(-t)-}` for `t < 0` (Section 3.1.2). Under `twoSidedStableLaw α` it is the
two-sided spectrally positive `α`-stable process. -/
noncomputable def twoSidedPath (p : DLoc × DLoc) (t : ℝ) : ℝ :=
  if 0 ≤ t then p.1.1 t.toNNReal else -Function.leftLim p.2.1 (-t).toNNReal

/-- The law of a pair of independent `α`-stable processes, coding the two-sided process through
`twoSidedPath`. -/
noncomputable def twoSidedStableLaw (α : ℝ) : Measure (DLoc × DLoc) :=
  (stableLocalLaw α : Measure DLoc).prod (stableLocalLaw α : Measure DLoc)

/-- Descent relation `s ≼_Y t` of a real path `Y : ℝ → ℝ` (Section 3.1.2): `s ≤ t` and
`Y_{s-} ≤ inf_{[s,t]} Y`. -/
def DescentPrec (Y : ℝ → ℝ) (s t : ℝ) : Prop :=
  s ≤ t ∧ Function.leftLim Y s ≤ sInf (Y '' Icc s t)

/-- Descent coordinate `x_s^t(Y) = inf_{[s,t]} Y - Y_{s-}` (Section 3.1.2), meaningful when
`s ≼_Y t`. -/
noncomputable def descentCoord (Y : ℝ → ℝ) (s t : ℝ) : ℝ :=
  sInf (Y '' Icc s t) - Function.leftLim Y s

/-- The descent of `0` in the two-sided path, as the point measure
`∑ δ_{(-s, x_s^0, u_s^0)}` over the descent times `s ≼ 0` with `x_s^0 > 0`, where
`u_s^0 = x_s^0 / ΔX_s` (Proposition 3.1 (i), left-hand side). -/
noncomputable def descentPointMeasure (p : DLoc × DLoc) : Measure (ℝ × ℝ × ℝ) :=
  Measure.sum (fun s : {s : ℝ // DescentPrec (twoSidedPath p) s 0 ∧
      0 < descentCoord (twoSidedPath p) s 0} =>
    Measure.dirac ((-(s : ℝ)), descentCoord (twoSidedPath p) s 0,
      descentCoord (twoSidedPath p) s 0 /
        (twoSidedPath p s - Function.leftLim (twoSidedPath p) s)))

/-- The record jumps of the running supremum, as the point measure
`∑ δ_{(s, X̄_s - X̄_{s-}, (X̄_s - X̄_{s-}) / (X̄_s - X_{s-}))}` over the times `s ≥ 0` with
`X̄_s > X̄_{s-}` (Proposition 3.1 (i), right-hand side). -/
noncomputable def recordPointMeasure (f : DLoc) : Measure (ℝ × ℝ × ℝ) :=
  Measure.sum (fun s : recordJumpSet f =>
    Measure.dirac (((s : ℝ≥0) : ℝ), supremumRecordIncrement f s,
      supremumRecordIncrement f s / (supRunning f s - Function.leftLim f.1 s)))

/-- The reversed path `t ↦ X_{(1-t)-}` on `[0,1]` (with `X_{0-} = X_0`), used in
Proposition 3.6. It is the negative of the library's `reverseBridge`. -/
noncomputable def reversedPath (f : D 1 ℝ) : D 1 ℝ :=
  D.postcomp ⟨fun x : ℝ => -x, continuous_neg⟩ (reverseBridge f)

/-- The limit path `t ↦ t 1_{t ≠ 1}` of Proposition 3.6 (the negative of the unit-jump bridge
with its jump at time `1`). -/
noncomputable def tIndicatorPath : D 1 ℝ :=
  D.postcomp ⟨fun x : ℝ => -x, continuous_neg⟩ (singleJumpBridge 1)

/-- The graph of a dissection `D` of the `(n+1)`-gon: its vertices are the vertices of the
polygon, joined when they are joined by a side of the polygon or a diagonal of `D`. -/
def dissectionGraph {n : ℕ} (D : PolygonDissection n) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun u v => IsEdge D s(u, v)

open scoped Classical in
/-- The Gromov–Hausdorff class of `c · D`, the vertex set of the dissection `D` with the graph
distance multiplied by `c`. Junk value (a point) if the graph is not connected (it always is). -/
noncomputable def dissectionGH {n : ℕ} (D : PolygonDissection n) (c : Ioi (0 : ℝ)) : GHSpace :=
  if h : (dissectionGraph D).Connected then
    letI := h.metricSpace
    toGHSpace (BGW.MetricMeasure.ScaledMetric c (Fin (n + 1)))
  else toGHSpace PUnit.{1}

/-- The Gromov–Hausdorff law of `c · 𝒟ₙ^μ`, where `𝒟ₙ^μ` is the Boltzmann dissection of the
`(n+1)`-gon with law `ℙₙ^μ = dissectionPMF μ n`. Junk value (a point) when `n < 2` or the
Boltzmann normalizer vanishes. -/
noncomputable def dissectionGHLaw (μ : PMF ℕ) (n : ℕ) (c : Ioi (0 : ℝ)) :
    ProbabilityMeasure GHSpace :=
  if h : 2 ≤ n ∧ 0 < dissectionNormalizer μ n then
    ⟨((dissectionPMF μ n h.2).map (fun D => dissectionGH D c)).toMeasure, inferInstance⟩
  else diracProba (toGHSpace PUnit.{1})

/-- Multiplication of all distances by `c > 0`, on Gromov–Hausdorff classes. -/
noncomputable def ghScale (c : Ioi (0 : ℝ)) (X : GHSpace) : GHSpace :=
  toGHSpace (BGW.MetricMeasure.ScaledMetric c X.Rep)

end Looptrees
