module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
/-!
Positive Ricci curvature, collapse, and Euclidean distortion.

The selected goals include all 13 numbered results of the supplied paper,
plus 32 retained supporting results. Source assumptions and constants are
listed completely in audit/source_inventory.md. Definitions below use only
canonical Lean, Mathlib and Tau Ceti imports; their values are fixed.

Finite distances are ambient Riemannian distances, with ONE positive scale
for all pairs. L1 targets range over arbitrary measures. The two Heisenberg
dimensions and their different L1 endpoints are retained. The full open and
finite results bind the same metric and sets. The closed and volume results
also bind the same witnesses for both target bounds, with strict volume at
every center and actual compact GH distances to the unit interval.

Pointed limits use the explicit all-radius/all-error CommonAmbient relation
below; no equivalence with an external GHSpace implementation is asserted.
For readable uncompressed definition bodies, see the six SubmissionData,
PointedSubmissionData, BlowdownSubmissionData, MainSubmissionData,
ClosedMainSubmissionData and ObstructionSubmissionData source modules.
Solution supplies every proof independently of this challenge module.
-/
@[expose] public section
open scoped BigOperators ContDiff Manifold ENNReal Bundle
namespace RicciVerification.Cartesian
noncomputable section
abbrev Space (p m : ℕ) := (Fin (p + 1) → ℝ) × ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))
def du (p m : ℕ) (i : Fin (p + 1)) : Space p m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
def dx (p m : ℕ) (i : Fin m) : Space p m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def dy (p m : ℕ) (i : Fin m) : Space p m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
def dz (p m : ℕ) : Space p m →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def radiusSquared {p m : ℕ} (q : Space p m) : ℝ := ∑ i, (q.1 i) ^ 2
def baseU {p m : ℕ} (q : Space p m) : ℝ := 1 + radiusSquared q
def baseL {p m : ℕ} (q : Space p m) : ℝ := 100 + Real.log (baseU q)
def sphericalWeight {p m : ℕ} (q : Space p m) : ℝ := (baseU q) ^ (-(1 : ℝ) / 2)
def axisCorrection {p m : ℕ} (q : Space p m) : ℝ := 1 / (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)))
def horizontalWeight {p m : ℕ} (q : Space p m) : ℝ := (baseL q) ^ (-(1 : ℝ) / 8)
def centralWeight {p m : ℕ} (q : Space p m) : ℝ := (1 / 2 : ℝ) * ((baseU q) ^ (-(1 : ℝ) / 2) * (baseL q) ^ (-(3 : ℝ) / 4))
def radialCovector {p m : ℕ} (q : Space p m) : Space p m →L[ℝ] ℝ := ∑ i, q.1 i • du p m i
def centralCovector {p m : ℕ} (q : Space p m) : Space p m →L[ℝ] ℝ := dz p m - ∑ i, q.2.1 i • dy p m i
def squareCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := l.smulRight l
def metricTensor {p m : ℕ} (q : Space p m) : Space p m →L[ℝ] Space p m →L[ℝ] ℝ := sphericalWeight q • (∑ i, squareCovector (du p m i)) + axisCorrection q • squareCovector (radialCovector q) + (horizontalWeight q) ^ 2 • ((∑ i, squareCovector (dx p m i)) + ∑ i, squareCovector (dy p m i)) + (centralWeight q) ^ 2 • squareCovector (centralCovector q)
end
end RicciVerification.Cartesian
namespace RicciVerification.LatticeData
@[ext] structure Point (m : ℕ) where
  x : Fin m → ℤ
  y : Fin m → ℤ
  z : ℤ
  deriving DecidableEq
def multiply {m : ℕ} (h k : Point m) : Point m := ⟨h.x + k.x, h.y + k.y, h.z + k.z + ∑ j, h.x j * k.y j⟩
def identity (m : ℕ) : Point m := ⟨0, 0, 0⟩
def inverse {m : ℕ} (h : Point m) : Point m := ⟨-h.x, -h.y, -h.z + ∑ j, h.x j * h.y j⟩
inductive Letter (m : ℕ) where
  | xPos (j : Fin m)
  | xNeg (j : Fin m)
  | yPos (j : Fin m)
  | yNeg (j : Fin m)
  deriving DecidableEq, Fintype
def Letter.value {m : ℕ} : Letter m → Point m
  | .xPos j => ⟨Pi.single j 1, 0, 0⟩
  | .xNeg j => ⟨Pi.single j (-1), 0, 0⟩
  | .yPos j => ⟨0, Pi.single j 1, 0⟩
  | .yNeg j => ⟨0, Pi.single j (-1), 0⟩
def evaluate {m : ℕ} : List (Letter m) → Point m
  | [] => identity m
  | s :: w => multiply s.value (evaluate w)
def wordBall (m n : ℕ) : Set (Point m) := {h | ∃ w : List (Letter m), w.length ≤ n ∧ evaluate w = h}
noncomputable section
def sourceA (n : ℕ) : ℝ := (n : ℝ) / Real.log (n : ℝ) ^ ((1 : ℝ) / 8)
def sourceEpsilon (n : ℕ) : ℝ := Real.log (n : ℝ) ^ (-(1 : ℝ) / 4)
def horizontalSize {m : ℕ} (h : Point m) : ℝ := Real.sqrt (∑ j, (h.x j : ℝ)^2) + Real.sqrt (∑ j, (h.y j : ℝ)^2)
def profile {m : ℕ} (n : ℕ) (h : Point m) : ℝ := horizontalSize h + sourceEpsilon n * Real.sqrt |(h.z : ℝ)|
def dilatedPoint (p : ℕ) {m : ℕ} (n : ℕ) (h : Point m) : Cartesian.Space p m := (0, (fun j => (n : ℝ) * (h.x j : ℝ)), (fun j => (n : ℝ) * (h.y j : ℝ)), (n : ℝ)^2 * (h.z : ℝ))
end
end RicciVerification.LatticeData
namespace RicciVerification
def paperU (r : ℝ) : ℝ := 1 + r ^ 2
noncomputable def paperL (r : ℝ) : ℝ := 100 + Real.log (paperU r)
noncomputable def paperF (r : ℝ) : ℝ := r * paperU r ^ (-(1 : ℝ) / 4)
noncomputable def paperA (r : ℝ) : ℝ := paperL r ^ (-(1 : ℝ) / 8)
noncomputable def paperB (r : ℝ) : ℝ := (1 / 2 : ℝ) * (paperU r ^ (-(1 : ℝ) / 2) * paperL r ^ (-(3 : ℝ) / 4))
noncomputable def paperV (r : ℝ) : ℝ := r ^ 2 / paperU r
noncomputable def paperEta (r : ℝ) : ℝ := r / paperU r
noncomputable def qCoeff (L : ℝ) : ℝ := 1 / (4 * L)
noncomputable def hCoeff (L : ℝ) : ℝ := 1 + 3 / (2 * L)
noncomputable def aCoeff (m L : ℝ) : ℝ := 2 * m * qCoeff L + hCoeff L
noncomputable def dqCoeff (L : ℝ) : ℝ := 2 * qCoeff L / L
noncomputable def dhCoeff (L : ℝ) : ℝ := 2 * (hCoeff L - 1) / L
noncomputable def groupExpr (p A Q d v : ℝ) : ℝ := (p + 1) * Q - ((2 + p / 2 + A) * Q + d) * v
noncomputable def radialExpr (m p L v : ℝ) : ℝ := p * (3 / 2 - 5 * v / 4) + 2 * m * (qCoeff L - (2 * qCoeff L + (qCoeff L) ^ 2 + dqCoeff L) * v) + hCoeff L - (2 * hCoeff L + (hCoeff L) ^ 2 + dhCoeff L) * v
noncomputable def radialCost (m L : ℝ) : ℝ := 2 * m * (qCoeff L + (qCoeff L) ^ 2 + dqCoeff L) + (hCoeff L + (hCoeff L) ^ 2 + dhCoeff L)
                                                                              @[ext]
structure HeisenbergPoint (m : ℕ) where
  x : Fin m → ℝ
  y : Fin m → ℝ
  z : ℝ
def heisenbergMul {m : ℕ} (g h : HeisenbergPoint m) : HeisenbergPoint m where
  x := fun i => g.x i + h.x i
  y := fun i => g.y i + h.y i
  z := g.z + h.z + ∑ i, g.x i * h.y i
def heisenbergIdentity (m : ℕ) : HeisenbergPoint m where
  x := fun _ => 0
  y := fun _ => 0
  z := 0
def heisenbergInv {m : ℕ} (g : HeisenbergPoint m) : HeisenbergPoint m where
  x := fun i => -g.x i
  y := fun i => -g.y i
  z := -g.z + ∑ i, g.x i * g.y i
def heisenbergDilation {m : ℕ} (t : ℝ) (g : HeisenbergPoint m) : HeisenbergPoint m where
  x := fun i => t * g.x i
  y := fun i => t * g.y i
  z := t ^ 2 * g.z
noncomputable def heisenbergX {m : ℕ} (j : Fin m) (u : ℝ) : HeisenbergPoint m where
  x := fun i => if i = j then u else 0
  y := fun _ => 0
  z := 0
noncomputable def heisenbergY {m : ℕ} (j : Fin m) (v : ℝ) : HeisenbergPoint m where
  x := fun _ => 0
  y := fun i => if i = j then v else 0
  z := 0
def heisenbergZ (m : ℕ) (w : ℝ) : HeisenbergPoint m where
  x := fun _ => 0
  y := fun _ => 0
  z := w
def heisenbergCommutator {m : ℕ} (g h : HeisenbergPoint m) : HeisenbergPoint m := heisenbergMul (heisenbergMul (heisenbergMul g h) (heisenbergInv g)) (heisenbergInv h)
def HasDistortionAtMostOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) (D : ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ x ∈ E, ∀ y ∈ E, a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * a * dist x y
namespace Cartesian.Orbit
noncomputable section
def point {p m : ℕ} (h : HeisenbergPoint m) : Space p m := (0, (h.x, (h.y, h.z)))
def xPoint {p m : ℕ} (j : Fin m) (t : ℝ) : Space p m := point (heisenbergX j t)
def yPoint {p m : ℕ} (j : Fin m) (t : ℝ) : Space p m := point (heisenbergY j t)
def zPoint (p m : ℕ) (t : ℝ) : Space p m := point (heisenbergZ m t)
end
end Cartesian.Orbit
namespace Cartesian
noncomputable section
def IsPaperMetric (p m : ℕ)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q))
    (d : MetricSpace (Space p m)) : Prop :=
  (∀ (q : Space p m) (v w : TangentSpace 𝓘(ℝ, Space p m) q),
    g.inner q v w = metricTensor q
      (tangentSpaceCastModel 𝓘(ℝ, Space p m) q v)
      (tangentSpaceCastModel 𝓘(ℝ, Space p m) q w)) ∧
  (letI : Bundle.RiemannianBundle
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) := ⟨g.toRiemannianMetric⟩;
    (∀ x y : Space p m, @edist (Space p m) d.toEDist x y =
      Manifold.riemannianEDist 𝓘(ℝ, Space p m) x y) ∧
    d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Space p m)) ∧
    @CompleteSpace (Space p m) d.toUniformSpace)
def OrbitDistanceBounds (p m : ℕ) (d : MetricSpace (Space p m)) : Prop := ∀ t : ℝ, 2 ≤ t → (∀ j : Fin m, t / paperL t ^ ((1 : ℝ) / 8) ≤ @dist (Space p m) d.toDist 0 (Orbit.xPoint j t) ∧ @dist (Space p m) d.toDist 0 (Orbit.xPoint j t) ≤ 4 * (t / paperL t ^ ((1 : ℝ) / 8)) ∧ t / paperL t ^ ((1 : ℝ) / 8) ≤ @dist (Space p m) d.toDist 0 (Orbit.yPoint j t) ∧ @dist (Space p m) d.toDist 0 (Orbit.yPoint j t) ≤ 4 * (t / paperL t ^ ((1 : ℝ) / 8))) ∧ (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8)) / 100 ≤ @dist (Space p m) d.toDist 0 (Orbit.zPoint p m t) ∧ @dist (Space p m) d.toDist 0 (Orbit.zPoint p m t) ≤ 4 * (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8))
def HasPositiveRicci (p m : ℕ) (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m) (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q)) : Prop := ∀ (q : Space p m) (v : TangentSpace 𝓘(ℝ, Space p m) q), v ≠ 0 → 0 < g.ricciTensor q v v
def LatticeDistanceBounds (p m : ℕ) (d : MetricSpace (Space p m)) : Prop := ∀ n : ℕ, 2 ≤ n → ∀ h k : LatticeData.Point m, h ∈ LatticeData.wordBall m n → k ∈ LatticeData.wordBall m n → LatticeData.profile n (LatticeData.multiply (LatticeData.inverse h) k) / 30000 ≤ (@dist (Space p m) d.toDist (LatticeData.dilatedPoint p n h) (LatticeData.dilatedPoint p n k)) / LatticeData.sourceA n ∧ (@dist (Space p m) d.toDist (LatticeData.dilatedPoint p n h) (LatticeData.dilatedPoint p n k)) / LatticeData.sourceA n ≤ 8 * LatticeData.profile n (LatticeData.multiply (LatticeData.inverse h) k)
end
end Cartesian
end RicciVerification
@[expose] public section
open Bundle
open scoped BigOperators ContDiff Manifold
namespace RicciVerification.CompactSubmission
noncomputable section
abbrev PoleAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p+2))
abbrev HopfAmbient (m : ℕ) := EuclideanSpace ℂ (Fin (m+1))
abbrev Ambient (p m : ℕ) := PoleAmbient p × HopfAmbient m
abbrev Space (p m : ℕ) := Metric.sphere (0 : PoleAmbient p) 1 × Metric.sphere (0 : HopfAmbient m) 1
@[instance_reducible] def sourceTopology (p m : ℕ) : TopologicalSpace (Space p m) := inferInstance
abbrev model (p m : ℕ) := (𝓡 (p+1)).prod (𝓡 (2*m+1))
local instance poleDimension (p : ℕ) : Fact (Module.finrank ℝ (PoleAmbient p) = (p+1)+1) := ⟨by simp [PoleAmbient]⟩
local instance hopfDimension (m : ℕ) : Fact (Module.finrank ℝ (HopfAmbient m) = (2*m+1)+1) := TauCeti.factFinrankEuclideanSpaceComplex m
abbrev SmoothMetric (p m : ℕ) := ContMDiffRiemannianMetric (model p m) ∞ (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1))) (fun q : Space p m => TangentSpace (model p m) q)
def inclusion {p m : ℕ} (q : Space p m) : Ambient p m := (q.1,q.2)
def sourceU {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := 1+S^2*(∑ i : Fin (p+1), (q.1.val i.succ)^2)
def sourceL {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := 100+Real.log (sourceU S q)
def sourceKappa (S : ℝ) : ℝ := S^(-(1 : ℝ)/2)
def sourceHorizontal {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := ((sourceL S q)^(-(1 : ℝ)/8))^2 / sourceKappa S
def sourceVertical {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := ((1/2 : ℝ)*((sourceU S q)^(-(1 : ℝ)/2)*(sourceL S q)^(-(3 : ℝ)/4))+sourceKappa S)^2 / (4*(sourceKappa S)^2)
def sourceEta {p m : ℕ} (q : Space p m) (v : Ambient p m) : ℝ := inner ℝ (Complex.I • (q.2 : HopfAmbient m)) v.2
def sourceTensor {p m : ℕ} (S : ℝ) (q : Space p m) (v w : Ambient p m) : ℝ := (S^2*(sourceU S q)^(-(1 : ℝ)/2))*inner ℝ v.1 w.1 + (S^4*(1/(Real.sqrt (sourceU S q)*(1+Real.sqrt (sourceU S q)))))*(v.1 0*w.1 0) + sourceHorizontal S q*(inner ℝ v.2 w.2-sourceEta q v*sourceEta q w) + sourceVertical S q*(sourceEta q v*sourceEta q w)
def IsPathMetric {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  (∀ x y, @edist (Space p m) d.toEDist x y = _root_.Manifold.riemannianEDist (model p m) x y) ∧
  d.toUniformSpace.toTopologicalSpace = sourceTopology p m ∧
  @CompleteSpace (Space p m) d.toUniformSpace
def IsPaperMetric {p m : ℕ} (S : ℝ) (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop := (∀ (q : Space p m) (u v : TangentSpace (model p m) q), g.inner q u v = sourceTensor S q (mvfderiv (model p m) inclusion q u) (mvfderiv (model p m) inclusion q v)) ∧ IsPathMetric g d
def HasRicciLower {p m : ℕ} (g : SmoothMetric p m) (c : ℝ) : Prop := ∀ (q : Space p m) (u : TangentSpace (model p m) q), c*g.inner q u u ≤ g.ricciTensor q u u
def diameter {p m : ℕ} (d : MetricSpace (Space p m)) : ℝ := @Metric.diam (Space p m) d.toPseudoMetricSpace Set.univ
def IsDiameterNormalization {p m : ℕ} (g gHat : SmoothMetric p m) (d dHat : MetricSpace (Space p m)) : Prop := 0 < diameter d ∧ (∀ (q : Space p m) (u v : TangentSpace (model p m) q), gHat.inner q u v = ((diameter d)⁻¹)^2*g.inner q u v) ∧ (∀ x y, @dist (Space p m) dHat.toDist x y = @dist (Space p m) d.toDist x y/diameter d)
local instance spaceNonempty (p m : ℕ) : Nonempty (Space p m) :=
  ⟨(⟨PiLp.single 2 (0 : Fin (p+2)) (1 : ℝ), by
      exact Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (p+2) => ℝ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℝ)‖ = 1)))⟩,
    ⟨PiLp.single 2 (0 : Fin (m+1)) (1 : ℂ), by
      exact Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (m+1) => ℂ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℂ)‖ = 1)))⟩)⟩
local instance intervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
def intervalGHDistance {p m : ℕ} (d : MetricSpace (Space p m))
    (htop : d.toUniformSpace.toTopologicalSpace = sourceTopology p m) : ℝ :=
  let hc : @CompactSpace (Space p m) d.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  letI : MetricSpace (Space p m) := d
  letI : PseudoMetricSpace (Space p m) := d.toPseudoMetricSpace
  letI : PseudoEMetricSpace (Space p m) := d.toPseudoEMetricSpace
  letI : @CompactSpace (Space p m) d.toUniformSpace.toTopologicalSpace := hc
  GromovHausdorff.ghDist (Space p m) (Set.Icc (0 : ℝ) 1)
def totalVolume {p m : ℕ} (g : SmoothMetric p m) : ℝ := TauCeti.riemannianTotalVolume (model p m) (TauCeti.WithMetric g)
end
end RicciVerification.CompactSubmission
@[expose] public section
namespace RicciVerification.BanachSubmission
def HasSpherePowerModulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q κ : ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → t ≤ ‖u-v‖ → κ*t^q ≤ 1 - ‖(1/2 : ℝ) • (u+v)‖
end RicciVerification.BanachSubmission
@[expose] public section
open Bundle
open scoped BigOperators ContDiff Manifold
namespace RicciVerification.ComparisonSubmission
noncomputable section
abbrev PoleAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p+2))
abbrev HopfAmbient (m : ℕ) := EuclideanSpace ℂ (Fin (m+1))
abbrev Ambient (p m : ℕ) := PoleAmbient p × HopfAmbient m
abbrev Space (p m : ℕ) := Metric.sphere (0 : PoleAmbient p) 1 × Metric.sphere (0 : HopfAmbient m) 1
@[instance_reducible] def sourceTopology (p m : ℕ) : TopologicalSpace (Space p m) := inferInstance
abbrev model (p m : ℕ) := (𝓡 (p+1)).prod (𝓡 (2*m+1))
local instance poleDimension (p : ℕ) : Fact (Module.finrank ℝ (PoleAmbient p) = (p+1)+1) := ⟨by simp [PoleAmbient]⟩
local instance hopfDimension (m : ℕ) : Fact (Module.finrank ℝ (HopfAmbient m) = (2*m+1)+1) := TauCeti.factFinrankEuclideanSpaceComplex m
abbrev SmoothMetric (p m : ℕ) := ContMDiffRiemannianMetric (model p m) ∞ (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1))) (fun q : Space p m => TangentSpace (model p m) q)
def inclusion {p m : ℕ} (q : Space p m) : Ambient p m := (q.1,q.2)
def sourceU {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := 1+S^2*(∑ i : Fin (p+1), (q.1.val i.succ)^2)
def sourceTensor {p m : ℕ} (S : ℝ) (q : Space p m) (v w : Ambient p m) : ℝ := (S^2*(sourceU S q)^(-(1 : ℝ)/2))*inner ℝ v.1 w.1 + (S^4*(1/(Real.sqrt (sourceU S q)*(1+Real.sqrt (sourceU S q)))))*(v.1 0*w.1 0) + inner ℝ v.2 w.2
def IsPathMetric {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  (∀ x y, @edist (Space p m) d.toEDist x y = _root_.Manifold.riemannianEDist (model p m) x y) ∧
  d.toUniformSpace.toTopologicalSpace = sourceTopology p m ∧
  @CompleteSpace (Space p m) d.toUniformSpace
def IsPaperMetric {p m : ℕ} (S : ℝ) (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop := (∀ (q : Space p m) (u v : TangentSpace (model p m) q), g.inner q u v = sourceTensor S q (mvfderiv (model p m) inclusion q u) (mvfderiv (model p m) inclusion q v)) ∧ IsPathMetric g d
def HasRicciLower {p m : ℕ} (g : SmoothMetric p m) (c : ℝ) : Prop := ∀ (q : Space p m) (u : TangentSpace (model p m) q), c*g.inner q u u ≤ g.ricciTensor q u u
def diameter {p m : ℕ} (d : MetricSpace (Space p m)) : ℝ := @Metric.diam (Space p m) d.toPseudoMetricSpace Set.univ
def IsDiameterNormalization {p m : ℕ} (g gHat : SmoothMetric p m) (d dHat : MetricSpace (Space p m)) : Prop := 0 < diameter d ∧ (∀ (q : Space p m) (u v : TangentSpace (model p m) q), gHat.inner q u v = ((diameter d)⁻¹)^2*g.inner q u v) ∧ (∀ x y, @dist (Space p m) dHat.toDist x y = @dist (Space p m) d.toDist x y/diameter d)
local instance spaceNonempty (p m : ℕ) : Nonempty (Space p m) :=
  ⟨(⟨PiLp.single 2 (0 : Fin (p+2)) (1 : ℝ), by
      exact Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (p+2) => ℝ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℝ)‖ = 1)))⟩,
    ⟨PiLp.single 2 (0 : Fin (m+1)) (1 : ℂ), by
      exact Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (m+1) => ℂ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℂ)‖ = 1)))⟩)⟩
local instance intervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
def intervalGHDistance {p m : ℕ} (d : MetricSpace (Space p m))
    (htop : d.toUniformSpace.toTopologicalSpace = sourceTopology p m) : ℝ :=
  let hc : @CompactSpace (Space p m) d.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  letI : MetricSpace (Space p m) := d
  letI : PseudoMetricSpace (Space p m) := d.toPseudoMetricSpace
  letI : PseudoEMetricSpace (Space p m) := d.toPseudoEMetricSpace
  letI : @CompactSpace (Space p m) d.toUniformSpace.toTopologicalSpace := hc
  GromovHausdorff.ghDist (Space p m) (Set.Icc (0 : ℝ) 1)
def HasNonnegativeSectional {p m : ℕ} (g : SmoothMetric p m) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  ∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    0 ≤ (CovariantDerivative.leviCivitaConnection (model p m) (Space p m)).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (model p m)) q u v
def HasEuclideanEmbedding {p m : ℕ} (d : MetricSpace (Space p m)) : Prop := ∃ f : Space p m → EuclideanSpace ℝ (Fin (p+2*m+4)), Function.Injective f ∧ ∀ x y, @dist (Space p m) d.toDist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 3 * @dist (Space p m) d.toDist x y
def HasSharpIntervalGHRate {p m : ℕ} (S : ℝ) (d : MetricSpace (Space p m)) : Prop := ∃ htop : d.toUniformSpace.toTopologicalSpace = sourceTopology p m, 1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance d htop ∧ intervalGHDistance d htop ≤ 4/Real.sqrt S
end
end RicciVerification.ComparisonSubmission
@[expose] public section
open Bundle Filter
open scoped ContDiff Manifold Topology
namespace RicciVerification.PointedSubmission
noncomputable section
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
abbrev SourceMetric (p m : ℕ) := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p m) (∞ : ℕ∞ω) (Cartesian.Space p m) (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ,Cartesian.Space p m) q)
abbrev MetricFamily (p m : ℕ) := ∀ S : ℝ, 0 < S → CompactSubmission.SmoothMetric p m
abbrev DistanceFamily (p m : ℕ) := ∀ S : ℝ, 0 < S → MetricSpace (CompactSubmission.Space p m)
abbrev ChartFamily (p m : ℕ) := ∀ S : ℝ, 0 < S → Cartesian.Space p m → CompactSubmission.Space p m
abbrev TensorFamily (p m : ℕ) := ℝ → Cartesian.Space p m → Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ
def IsFixedPolePoint {p m : ℕ} (o : CompactSubmission.Space p m) : Prop := (o.1 : EuclideanSpace ℝ (Fin (p+2)))=PiLp.single 2 (0 : Fin (p+2)) (1:ℝ) ∧ (o.2 : EuclideanSpace ℂ (Fin (m+1)))=PiLp.single 2 (0 : Fin (m+1)) (1:ℂ)
def HasCompactFamily {p m : ℕ} (g : MetricFamily p m) (d : DistanceFamily p m) : Prop := (∀ S : ℝ, ∀ hS : 0 < S, CompactSubmission.IsPaperMetric S (g S hS) (d S hS)) ∧ ∀ S : ℝ, ∀ hS : 0 < S, 16 ≤ S → CompactSubmission.HasRicciLower (g S hS) (1/(2*S^2)) ∧ Real.pi*S ≤ CompactSubmission.diameter (d S hS) ∧ CompactSubmission.diameter (d S hS) ≤ Real.pi*Real.sqrt (2*((p+2*m+2:ℝ)-1))*S
def HasNormalizedCollapse {p m : ℕ} (g gHat : MetricFamily p m) (d dHat : DistanceFamily p m) (V Z : ℝ → ℝ) : Prop := (∀ S : ℝ, ∀ hS : 0 < S, CompactSubmission.IsPathMetric (gHat S hS) (dHat S hS) ∧ CompactSubmission.IsDiameterNormalization (g S hS) (gHat S hS) (d S hS) (dHat S hS) ∧ CompactSubmission.diameter (dHat S hS)=1 ∧ V S=CompactSubmission.totalVolume (gHat S hS) ∧ ∃ htop : (dHat S hS).toUniformSpace.toTopologicalSpace=CompactSubmission.sourceTopology p m, Z S=CompactSubmission.intervalGHDistance (dHat S hS) htop) ∧ Tendsto V atTop (𝓝 0) ∧ Tendsto Z atTop (𝓝 0)
def HasNativePullbacks {p m : ℕ} (g : MetricFamily p m) (Φ : ChartFamily p m) (H : TensorFamily p m) : Prop := (∀ S : ℝ, ∀ hS : 0 < S, ContMDiff 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) ∞ (Φ S hS) ∧ ContDiff ℝ ∞ (H S)) ∧ ∀ S : ℝ, ∀ hS : 0 < S, ∀ q v w : Cartesian.Space p m, H S q v w=(g S hS).inner (Φ S hS q) (mfderiv 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) (Φ S hS) q ((NormedSpace.fromTangentSpace q).symm v)) (mfderiv 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) (Φ S hS) q ((NormedSpace.fromTangentSpace q).symm w))
def HasPointedSmoothCharts {p m : ℕ} (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) (H : TensorFamily p m) : Prop := (∀ S : ℝ, ∀ hS : 0 < S, Φ S hS 0=o) ∧ (∀ i : ℕ, ∀ K : Set (Cartesian.Space p m), IsCompact K → TendstoUniformlyOn (fun S : ℝ => iteratedFDeriv ℝ i (H S)) (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) atTop K) ∧ ∀ U : Set (Cartesian.Space p m), IsOpen U → IsCompact (closure U) → ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∃ (W : Set (CompactSubmission.Space p m)) (Ψ : CompactSubmission.Space p m → Cartesian.Space p m), IsOpen W ∧ ContMDiffOn 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) ∞ (Φ S hS) U ∧ ContMDiffOn (CompactSubmission.model p m) 𝓘(ℝ,Cartesian.Space p m) ∞ Ψ W ∧ Set.MapsTo (Φ S hS) U W ∧ Set.MapsTo Ψ W U ∧ (∀ x ∈ U, Ψ (Φ S hS x)=x) ∧ (∀ y ∈ W, Φ S hS (Ψ y)=y)
def HasPointedAmbientLimit {p m : ℕ} (d0 : MetricSpace (Cartesian.Space p m)) (d : DistanceFamily p m) (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) : Prop := (∀ T ε : ℝ, 0 < T → 0 < ε → ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∀ x ∈ @Metric.closedBall (Cartesian.Space p m) d0.toPseudoMetricSpace 0 T, ∀ y ∈ @Metric.closedBall (Cartesian.Space p m) d0.toPseudoMetricSpace 0 T, @dist (CompactSubmission.Space p m) (d S hS).toDist (Φ S hS x) (Φ S hS y) ≤ (1+ε)*@dist (Cartesian.Space p m) d0.toDist x y ∧ @dist (Cartesian.Space p m) d0.toDist x y ≤ (1+ε)*@dist (CompactSubmission.Space p m) (d S hS).toDist (Φ S hS x) (Φ S hS y)) ∧ ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∀ y : CompactSubmission.Space p m, @dist (CompactSubmission.Space p m) (d S hS).toDist o y ≤ T → ∃ x : Cartesian.Space p m, @dist (Cartesian.Space p m) d0.toDist 0 x ≤ (1+ε)*T ∧ Φ S hS x=y
def HasGrowingFiniteDistortion {p m : ℕ} (d0 : MetricSpace (Cartesian.Space p m)) (d : DistanceFamily p m) (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) : Prop := ∀ D : ℝ, 1 < D → ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n, ∀ hS : 0 < (n : ℝ)^32, ∃ (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h} ↪ CompactSubmission.Space p m) (a : ℝ), 0 < a ∧ (∀ x, f x=Φ ((n : ℝ)^32) hS x.val) ∧ (∀ x, (f x).1=o.1) ∧ ∀ x y, a*@dist (Cartesian.Space p m) d0.toDist x.val y.val ≤ @dist (CompactSubmission.Space p m) (d ((n : ℝ)^32) hS).toDist (f x) (f y) ∧ @dist (CompactSubmission.Space p m) (d ((n : ℝ)^32) hS).toDist (f x) (f y) ≤ D*a*@dist (Cartesian.Space p m) d0.toDist x.val y.val
def FullCompactResult (p m : ℕ) : Prop := ∃ (g0 : SourceMetric p m) (d0 : MetricSpace (Cartesian.Space p m)) (g gHat : MetricFamily p m) (d dHat : DistanceFamily p m) (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) (H : TensorFamily p m) (V Z : ℝ → ℝ), Cartesian.IsPaperMetric p m g0 d0 ∧ IsFixedPolePoint o ∧ HasCompactFamily g d ∧ HasNormalizedCollapse g gHat d dHat V Z ∧ HasNativePullbacks g Φ H ∧ HasPointedSmoothCharts o Φ H ∧ HasPointedAmbientLimit d0 d o Φ ∧ HasGrowingFiniteDistortion d0 d o Φ
end
end RicciVerification.PointedSubmission
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.BlowdownSubmission
noncomputable section
theorem realContinuousAdd : ContinuousAdd ℝ := inferInstance
theorem realSmulComm : SMulCommClass ℝ ℝ ℝ := inferInstance
theorem realContinuousConstSMul : ContinuousConstSMul ℝ ℝ := inferInstance
theorem twoAtLeastTwo : (1+1 : ℕ).AtLeastTwo := inferInstance
theorem threeAtLeastTwo : (2+1 : ℕ).AtLeastTwo := inferInstance
theorem successorNeZero (m : ℕ) : NeZero (m+1) := inferInstance
attribute [local instance] realContinuousAdd realSmulComm realContinuousConstSMul
  twoAtLeastTwo threeAtLeastTwo successorNeZero
abbrev positiveRadii : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0,isOpen_Ioi⟩
abbrev PositiveSpace := positiveRadii × ℝ
abbrev positiveModel := 𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)
abbrev PositiveSmoothMetric := ContMDiffRiemannianMetric positiveModel ∞ (ℝ × ℝ) (fun q : PositiveSpace => TangentSpace positiveModel q)
def IsGrushinMetric (g : PositiveSmoothMetric) (d : MetricSpace PositiveSpace) : Prop :=
  letI : RiemannianBundle (fun q : PositiveSpace => TangentSpace positiveModel q) := ⟨g.toRiemannianMetric⟩
  (∀(q : PositiveSpace)(v w : TangentSpace positiveModel q),
    inner ℝ v w=v.1*w.1+(q.1 : ℝ)⁻¹^2*(v.2*w.2)) ∧
  (∀x y,@edist PositiveSpace d.toEDist x y=Manifold.riemannianEDist positiveModel x y) ∧
    d.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace PositiveSpace)
abbrev Completed (d : MetricSpace PositiveSpace) := @UniformSpace.Completion PositiveSpace d.toUniformSpace
def completedMetric (d : MetricSpace PositiveSpace) : MetricSpace (Completed d) :=
  letI : MetricSpace PositiveSpace := d
  letI : PseudoMetricSpace PositiveSpace := d.toPseudoMetricSpace
  letI : PseudoEMetricSpace PositiveSpace := d.toPseudoEMetricSpace
  letI : UniformSpace PositiveSpace := d.toUniformSpace
  inferInstance
def toCompleted (d : MetricSpace PositiveSpace) (q : PositiveSpace) : Completed d := @UniformSpace.Completion.coe' PositiveSpace d.toUniformSpace q
def IsBoundaryOrigin (d : MetricSpace PositiveSpace) (b : Completed d) : Prop := ∀u : positiveRadii,@dist (Completed d) (completedMetric d).toDist (toCompleted d (u,0)) b=(u : ℝ)
abbrev YSpace (d : MetricSpace PositiveSpace) (m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin (2*m)) × Completed d)
def yMetric (d : MetricSpace PositiveSpace) (m : ℕ) : MetricSpace (YSpace d m) :=
  letI : MetricSpace (Completed d) := completedMetric d
  letI : PseudoMetricSpace (Completed d) := (completedMetric d).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Completed d) := (completedMetric d).toPseudoEMetricSpace
  letI : UniformSpace (Completed d) := (completedMetric d).toUniformSpace
  inferInstance
def yDistance (d : MetricSpace PositiveSpace) (m : ℕ) : YSpace d m → YSpace d m → ℝ := @dist (YSpace d m) (yMetric d m).toDist
def atHeight (d : MetricSpace PositiveSpace) (b : Completed d) (m : ℕ) (u : ℝ) : YSpace d m := WithLp.toLp 2 (0,if hu : 0<u then toCompleted d (⟨u,hu⟩,0) else b)
abbrev FlatSpace (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+2))
abbrev InfiniteFlatSpace (p m : ℕ) := EuclideanSpace ℝ (Fin (p+2*m+2))
abbrev RoundSphere (p : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (p+1))) 1
abbrev SphereProductSpace (p m : ℕ) := FlatSpace m × RoundSphere p
def roundPole (p : ℕ) : RoundSphere p :=
  ⟨PiLp.single 2 (⟨0,Nat.zero_lt_succ p⟩ : Fin (p+1)) (1 : ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩
def sphereMark (p m : ℕ) : SphereProductSpace p m := (0,roundPole p)
def sphereDistance (p m : ℕ) (σ : ℝ) (x y : SphereProductSpace p m) : ℝ := Real.sqrt ((dist x.1 y.1)^2+ (σ*InnerProductGeometry.angle (x.2 : EuclideanSpace ℝ (Fin (p+1))) (y.2 : EuclideanSpace ℝ (Fin (p+1))))^2)
def CommonAmbient {X Y : Type*} (dx : X → X → ℝ) (dy : Y → Y → ℝ) (x0 : X) (y0 : Y) (T ε : ℝ) : Prop := ∃D : MetricSpace (X ⊕ Y), (∀x x',@dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inl x')=dx x x') ∧ (∀y y',@dist (X ⊕ Y) D.toDist (Sum.inr y) (Sum.inr y')=dy y y') ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x0) (Sum.inr y0)<ε ∧ (∀x,dx x0 x<T → ∃y,dy y0 y<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε) ∧ (∀y,dy y0 y<T → ∃x,dx x0 x<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε)
def AtScale {Y : Type*} {p m : ℕ} (d : MetricSpace (Cartesian.Space p m)) (dy : Y → Y → ℝ) (R : ℝ) (x0 : Cartesian.Space p m) (y0 : Y) (T ε : ℝ) : Prop := CommonAmbient (fun x y => @dist (Cartesian.Space p m) d.toDist x y/R) dy x0 y0 T ε
def SequenceConverges {Y : Type*} {p m : ℕ} (d : MetricSpace (Cartesian.Space p m)) (dy : Y → Y → ℝ) (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (y0 : Y) : Prop := ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ i : ℕ in atTop,AtScale d dy (R i) (q i) y0 T ε
def EuclideanEmbedding {X : Type*} (dx : X → X → ℝ) (n : ℕ) (C : ℝ) : Prop := ∃f : X → EuclideanSpace ℝ (Fin n),Function.Injective f ∧ ∀x y,dx x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dx x y
def radialRatio {p m : ℕ} (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (i : ℕ) : ℝ := Real.sqrt (Cartesian.radiusSquared (q i))/R i
def sphereRatio {p m : ℕ} (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (i : ℕ) : ℝ := paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i
def RatioConvergence (dG : MetricSpace PositiveSpace) (b : Completed dG) (p m : ℕ)
    (d : MetricSpace (Cartesian.Space p m)) : Prop :=
  ∀(R : ℕ → ℝ), (∀i,0<R i) → Tendsto R atTop atTop → ∀q : ℕ → Cartesian.Space p m,
    let ρ := radialRatio R q
    let θ := sphereRatio R q
    (∀u : ℝ,Tendsto ρ atTop (𝓝 u) →
      SequenceConverges d (yDistance dG m) R q (atHeight dG b m u)) ∧
    (Tendsto ρ atTop atTop → Tendsto θ atTop (𝓝 0) →
      SequenceConverges d dist R q (0 : FlatSpace m)) ∧
    (∀(σ : ℝ),0<σ → Tendsto ρ atTop atTop → Tendsto θ atTop (𝓝 σ) →
      SequenceConverges d (sphereDistance p m σ) R q (sphereMark p m)) ∧
    (Tendsto ρ atTop atTop → Tendsto θ atTop atTop →
      SequenceConverges d dist R q (0 : InfiniteFlatSpace p m))
def SubsequenceClassification (dG : MetricSpace PositiveSpace) (b : Completed dG) (p m : ℕ)
    (d : MetricSpace (Cartesian.Space p m)) : Prop :=
  ∀(R : ℕ → ℝ), (∀i,0<R i) → Tendsto R atTop atTop → ∀q : ℕ → Cartesian.Space p m,
    let ρ := radialRatio R q
    let θ := sphereRatio R q
    ∃φ : ℕ → ℕ,StrictMono φ ∧
      ((∃u : ℝ,0≤u ∧ Tendsto (ρ ∘ φ) atTop (𝓝 u) ∧
        SequenceConverges d (yDistance dG m) (R ∘ φ) (q ∘ φ) (atHeight dG b m u)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 0) ∧
        SequenceConverges d dist (R ∘ φ) (q ∘ φ) (0 : FlatSpace m)) ∨
      (∃σ : ℝ,0<σ ∧ Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 σ) ∧
        SequenceConverges d (sphereDistance p m σ) (R ∘ φ) (q ∘ φ) (sphereMark p m)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop atTop ∧
        SequenceConverges d dist (R ∘ φ) (q ∘ φ) (0 : InfiniteFlatSpace p m)))
def radialMark (p m : ℕ) (r : ℝ) : Cartesian.Space p m := (Pi.single (⟨0,Nat.zero_lt_succ p⟩ : Fin (p+1)) r,0)
def AllEscapingModelsOccur (p m : ℕ) (d : MetricSpace (Cartesian.Space p m)) : Prop := ∀σ : ℝ,0<σ → ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → (∀ᶠ R : ℝ in atTop,∀_hR : 0<R, AtScale d dist R (radialMark p m (R^((3 : ℝ)/2))) (0 : FlatSpace m) T ε) ∧ (∀ᶠ R : ℝ in atTop,∀_hR : 0<R, AtScale d (sphereDistance p m σ) R (radialMark p m (σ^2*R^2)) (sphereMark p m) T ε) ∧ (∀ᶠ R : ℝ in atTop,∀_hR : 0<R, AtScale d dist R (radialMark p m (R^3)) (0 : InfiniteFlatSpace p m) T ε)
def SourceConvergence (dG : MetricSpace PositiveSpace) (b : Completed dG) (p m : ℕ) (d : MetricSpace (Cartesian.Space p m)) : Prop := (∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ R : ℝ in atTop,∀_hR : 0<R, AtScale d (yDistance dG m) R 0 (atHeight dG b m 0) T ε) ∧ RatioConvergence dG b p m d ∧ SubsequenceClassification dG b p m d ∧ AllEscapingModelsOccur p m d
theorem sourceManifoldOne (p m : ℕ) : IsManifold 𝓘(ℝ,Cartesian.Space p m) 1 (Cartesian.Space p m) := inferInstance
abbrev SourceSmoothMetric (p m : ℕ) :=
  letI : IsManifold 𝓘(ℝ,Cartesian.Space p m) 1 (Cartesian.Space p m) :=
    sourceManifoldOne p m
  ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p m) ∞ (Cartesian.Space p m)
    (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ,Cartesian.Space p m) q)
def FullResult : Prop := ∃C : ℝ,1≤C ∧ ∃(gG : PositiveSmoothMetric)(dG : MetricSpace PositiveSpace), IsGrushinMetric gG dG ∧ ∃b : Completed dG,IsBoundaryOrigin dG b ∧ (∀m : ℕ,EuclideanEmbedding (yDistance dG m) (2*m+3) C) ∧ (∀(p m : ℕ),p≠0 → ∀σ : ℝ,0<σ → EuclideanEmbedding (sphereDistance p m σ) (p+2*m+3) C) ∧ (∀n : ℕ,EuclideanEmbedding (@dist (EuclideanSpace ℝ (Fin n)) inferInstance) n C) ∧ (∀(p m : ℕ),p≠0 → ∀(g : SourceSmoothMetric p m) (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d → SourceConvergence dG b p m d)
end
end RicciVerification.BlowdownSubmission
/- Restore the nonpersistent auxiliary-lemma cache at each copied Data boundary.
Existing declarations remain; later auxiliary proofs still pass kernel checking. -/
section InlineMainSubmissionData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Bundle Manifold Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
universe u v w
namespace RicciVerification.MainSubmission
noncomputable section

/-- Canonical proof witnesses, named before use so independent compilation and
inlining do not choose different anonymous proof owners. AI repair: lean_reuse_review. -/
theorem realIsTopologicalAddGroup : @IsTopologicalAddGroup ℝ (@UniformSpace.toTopologicalSpace ℝ (@PseudoMetricSpace.toUniformSpace ℝ (@SeminormedAddCommGroup.toPseudoMetricSpace ℝ (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup)))) (@AddCommGroup.toAddGroup ℝ (@SeminormedAddCommGroup.toAddCommGroup ℝ (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))) := inferInstance
theorem realAlgebraSmulComm : @SMulCommClass ℝ ℝ ℝ (@Algebra.toSMul ℝ ℝ Real.instCommSemiring (@CommSemiring.toSemiring ℝ Real.instCommSemiring) (@Algebra.id ℝ Real.instCommSemiring)) (@instSMulOfMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ (@CommSemiring.toSemiring ℝ Real.instCommSemiring)))) := @Algebra.to_smulCommClass ℝ ℝ Real.instCommSemiring (@CommSemiring.toSemiring ℝ Real.instCommSemiring) (@Algebra.id ℝ Real.instCommSemiring)
theorem fourAtLeastTwo : (4 : ℕ).AtLeastTwo := inferInstance
theorem sixHundredAtLeastTwo : (600 : ℕ).AtLeastTwo := inferInstance

attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  fourAtLeastTwo sixHundredAtLeastTwo
attribute [local instance 20000] realIsTopologicalAddGroup realAlgebraSmulComm

/-- Literal standard real Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Smooth Riemannian metric on that exact Euclidean manifold. -/
abbrev SmoothMetric (d : ℕ) := ContMDiffRiemannianMetric 𝓘(ℝ,Space d) ∞ (Space d) (fun q : Space d => TangentSpace 𝓘(ℝ,Space d) q)
/-- One positive common scale gives both ambient pair inequalities. -/
def PairBounds {X V : Type*} [Sub V] [Norm V] (dx : X → X → ℝ) (E : Set X) (f : E → V) (D a : ℝ) : Prop := ∀x y,a*dx x.val y.val≤‖f y-f x‖ ∧ ‖f y-f x‖≤D*a*dx x.val y.val
/-- Lower bound for every real or complex Hilbert target and map. -/
def HilbertLower {X : Type*} (dx : X → X → ℝ) (E : Set X) (b : ℝ) : Prop := ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H], ∀(f : E → H)(D a : ℝ),0<a → PairBounds dx E f D a → b≤D
/-- Lower bound for every underlying measure and real scalar Ls map. -/
def ScalarLower {X : Type*} (dx : X → X → ℝ) (E : Set X) (s : ℝ≥0∞) (b : ℝ) : Prop := ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω), ∀(f : E → Lp ℝ s μ)(D a : ℝ),0<a → PairBounds dx E f D a → b≤D
/-- An actual real scalar Ls target, map and common scale achieve this bound. -/
def ScalarUpper {X : Type*} (dx : X → X → ℝ) (E : Set X) (s : ℝ≥0∞) (b : ℝ) : Prop :=
  ∃(Ω : Type)(mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃(μ : Measure Ω)(f : E → Lp ℝ s μ)(a : ℝ),0<a ∧ PairBounds dx E f b a
/-- No Hilbert map satisfies fixed quasi-isometric constants on all pairs. -/
def NoQuasiIsometricHilbert {X : Type*} (dx : X → X → ℝ) : Prop := ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H], ¬∃(f : X → H)(A B : ℝ),1≤A ∧ 0≤B ∧ ∀x y,dx x y/A-B≤‖f y-f x‖ ∧ ‖f y-f x‖≤A*dx x y+B
/-- No arbitrary-measure L1 map satisfies fixed quasi-isometric constants. -/
def NoQuasiIsometricL1 {X : Type*} (dx : X → X → ℝ) : Prop := ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω), ¬∃(f : X → Lp ℝ 1 μ)(A B : ℝ),1≤A ∧ 0≤B ∧ ∀x y,dx x y/A-B≤‖f y-f x‖ ∧ ‖f y-f x‖≤A*dx x y+B
/-- Genuine intrinsic distance, Euclidean topology, completeness and positive actual Ricci. -/
def CompletePositiveMetric {d : ℕ} (g : SmoothMetric d) (dX : MetricSpace (Space d)) : Prop :=
  @CompleteSpace (Space d) dX.toUniformSpace ∧
    dX.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (Space d)) ∧
    (∀x y : Space d,@edist _ dX.toEDist x y=
      letI : RiemannianBundle (fun q : Space d => TangentSpace 𝓘(ℝ,Space d) q) :=
        ⟨g.toRiemannianMetric⟩
      riemannianEDist 𝓘(ℝ,Space d) x y) ∧
    ∀(x : Space d)(v : TangentSpace 𝓘(ℝ,Space d) x),v≠0 → 0<g.ricciTensor x v v
/-- All-radius, all-error pointed convergence by the displayed common-ambient relation. -/
def SequenceConverges {X Y : Type*} (dx : X → X → ℝ) (dy : Y → Y → ℝ) (R : ℕ → ℝ) (q : ℕ → X) (y0 : Y) : Prop := ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠi : ℕ in atTop, BlowdownSubmission.CommonAmbient (fun x y => dx x y/R i) dy (q i) y0 T ε
/-- Every proper moving-basepoint limit has a Euclidean embedding with the same constant. -/
def AllProperLimitsEmbed {X : Type*} (dx : X → X → ℝ) (C : ℝ) : Prop := ∀(R : ℕ → ℝ),(∀i,0<R i) → Tendsto R atTop atTop → ∀q : ℕ → X, ∀(Y : Type w)(dY : MetricSpace Y),@ProperSpace Y dY.toPseudoMetricSpace → ∀y0 : Y,SequenceConverges dx (@dist Y dY.toDist) R q y0 → ∃(n : ℕ)(f : Y → EuclideanSpace ℝ (Fin n)),Function.Injective f ∧ ∀x y,@dist Y dY.toDist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*@dist Y dY.toDist x y
/-- One actual proper target works for every fixed mark and whole divergent scale sequence. -/
def FixedBasepointLimitExists {X : Type*} (dx : X → X → ℝ) : Prop := ∃(Y : Type)(dY : MetricSpace Y)(y0 : Y),@ProperSpace Y dY.toPseudoMetricSpace ∧ ∀(o : X)(R : ℕ → ℝ),(∀i,0<R i) → Tendsto R atTop atTop → SequenceConverges dx (@dist Y dY.toDist) R (fun _ => o) y0
/-- Finite ambient subsets have divergent cardinality and minimum pair separation. -/
def FiniteGeometry {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) : Prop := (∀n,(E n).Finite) ∧ Tendsto (fun n => Nat.card (E n)) atTop atTop ∧ ∀L : ℝ,∀ᶠn : ℕ in atTop,∀x∈E n,∀y∈E n,x≠y → L≤dx x y
/-- Matching quarter-power logarithmic Hilbert lower and actual L2 upper bounds. -/
def SharpHilbertFamily {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) (c C : ℝ) : Prop := ∀n : ℕ,2≤n → HilbertLower.{u,v} dx (E n) (c*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4)) ∧ ScalarUpper dx (E n) 2 (C*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4))
/-- Matching quarter-power logarithmic arbitrary-measure L1 lower and actual upper bounds. -/
def SharpL1Family {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) (c C : ℝ) : Prop := ∀n : ℕ,2≤n → ScalarLower.{u} dx (E n) 1 (c*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4)) ∧ ScalarUpper dx (E n) 1 (C*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4))
/-- One complete positive-Ricci Euclidean metric carries all nonembedding and limit clauses. -/
def MainExample (d : ℕ) (C : ℝ) (withL1 : Bool) : Prop := ∃(g : SmoothMetric d)(dX : MetricSpace (Space d)), CompletePositiveMetric g dX ∧ NoQuasiIsometricHilbert.{u,v} (@dist _ dX.toDist) ∧ AllProperLimitsEmbed.{w} (@dist _ dX.toDist) C ∧ FixedBasepointLimitExists (@dist _ dX.toDist) ∧ (withL1=true → NoQuasiIsometricL1.{u} (@dist _ dX.toDist))
/-- The SAME metric and finite family carry every open and finite conclusion. -/
def OpenAndFiniteExample (d : ℕ) (C cH CH c1 C1 : ℝ) (withL1 : Bool) : Prop := ∃(g : SmoothMetric d)(dX : MetricSpace (Space d))(E : ℕ → Set (Space d)), CompletePositiveMetric g dX ∧ NoQuasiIsometricHilbert.{u,v} (@dist _ dX.toDist) ∧ AllProperLimitsEmbed.{w} (@dist _ dX.toDist) C ∧ FixedBasepointLimitExists (@dist _ dX.toDist) ∧ FiniteGeometry (@dist _ dX.toDist) E ∧ SharpHilbertFamily.{u,v} (@dist _ dX.toDist) E cH CH ∧ (withL1=true → NoQuasiIsometricL1.{u} (@dist _ dX.toDist) ∧ SharpL1Family.{u} (@dist _ dX.toDist) E c1 C1)
/-- Full Theorem 1.1 in every d>=13, with the simultaneous L1 branch in d>=15. -/
def FullMainResult : Prop := ∃C : ℝ,1≤C ∧ (∀d : ℕ,13≤d → MainExample.{u,v,w} d C false) ∧ (∀d : ℕ,15≤d → MainExample.{u,v,w} d C true)
/-- Full Theorem 1.3 together with every Theorem 1.1 clause on the same examples. -/
def FullOpenAndFiniteResult : Prop := ∃C cH CH c1 C1 : ℝ,1≤C ∧ 0<cH ∧ 0<CH ∧ 0<c1 ∧ 0<C1 ∧ (∀d : ℕ,13≤d → OpenAndFiniteExample.{u,v,w} d C cH CH c1 C1 false) ∧ (∀d : ℕ,15≤d → OpenAndFiniteExample.{u,v,w} d C cH CH c1 C1 true)
/-- Smooth metric on the original exact Cartesian source presentation. -/
abbrev SourceSmoothMetric (p m : ℕ) := BlowdownSubmission.SourceSmoothMetric p m
/-- Literal dilated signed-generator integer word ball in the source manifold. -/
def SourceConfiguration (p m n : ℕ) : Set (Cartesian.Space p m) := {q | ∃h∈LatticeData.wordBall m n,q=LatticeData.dilatedPoint p n h}
/-- Sharp exponent max(0,1/max(2,s)-1/4), with the original scalar Ls norm. -/
def ProfileExponent (s : ℝ≥0∞) : ℝ := max 0 (1/max 2 s.toReal-(1 : ℝ)/4)
/-- Full Proposition 7.1, including all 1<s<infinity and both distinct L1 endpoints. -/
def FullFiniteProfileResult : Prop := (∀s : ℝ≥0∞,1<s.toReal → s≠(∞ : ℝ≥0∞) → ∃c C : ℝ,0<c ∧ 0<C ∧ ∀(p m n : ℕ),9≤p → (m=1 ∨ m=2) → 2≤n → ∀(g : SourceSmoothMetric p m)(dX : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g dX → ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p m n) s (c*Real.log (n : ℝ)^(ProfileExponent s)) ∧ ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p m n) s (C*Real.log (n : ℝ)^(ProfileExponent s))) ∧ (∃C : ℝ,0<C ∧ ∀(p n : ℕ),9≤p → 2≤n → ∀(g : SourceSmoothMetric p 1)(dX : MetricSpace (Cartesian.Space p 1)), Cartesian.IsPaperMetric p 1 g dX → ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 1 ∧ ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 C) ∧ (∃c C : ℝ,0<c ∧ 0<C ∧ ∀(p n : ℕ),9≤p → 2≤n → ∀(g : SourceSmoothMetric p 2)(dX : MetricSpace (Cartesian.Space p 2)), Cartesian.IsPaperMetric p 2 g dX → ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 2 n) 1 (c*Real.log (n : ℝ)^((1 : ℝ)/4)) ∧ ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p 2 n) 1 (C*Real.log (n : ℝ)^((1 : ℝ)/4)))
end
end RicciVerification.MainSubmission
end
end InlineMainSubmissionData
section InlineClosedMainSubmissionData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Bundle Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
universe u v w
namespace RicciVerification.ClosedMainSubmission
noncomputable section
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  MainSubmission.fourAtLeastTwo MainSubmission.sixHundredAtLeastTwo
attribute [local instance 20000] MainSubmission.realIsTopologicalAddGroup MainSubmission.realAlgebraSmulComm
open MainSubmission
/-- The exact fixed product of the real pole sphere and complex Hopf sphere. -/
abbrev Space (p m : ℕ) := CompactSubmission.Space p m
/-- A smooth Riemannian metric on that sphere product. -/
abbrev SmoothMetric (p m : ℕ) := CompactSubmission.SmoothMetric p m
/-- An ordinary sequence of such smooth metrics. -/
abbrev SmoothFamily (p m : ℕ) := ℕ → SmoothMetric p m
/-- An ordinary sequence of actual metric-space structures on that same product. -/
abbrev DistanceFamily (p m : ℕ) := ℕ → MetricSpace (Space p m)
/-- Maps from the fixed sphere product to the unit interval. -/
abbrev ProjectionFamily (p m : ℕ) := ℕ → Space p m → Set.Icc (0 : ℝ) 1

/-- Canonical model witnesses prevent module-local proof-cache owners from
entering the otherwise unchanged Riemannian-volume definition. -/
theorem modelFinite (p m : ℕ) :
    Module.Finite ℝ (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1))) :=
  inferInstance

theorem modelManifoldOne (p m : ℕ) :
    IsManifold (CompactSubmission.model p m) 1 (Space p m) := inferInstance

theorem poleNeZero (p : ℕ) : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat 0)) (p+2) := inferInstance
attribute [local instance] modelFinite modelManifoldOne
attribute [local instance 20000] poleNeZero

/-- All Hilbert targets satisfy this common-scale ambient distortion lower bound. -/
def HilbertDistortionLower {p m : ℕ} (d : MetricSpace (Space p m)) (E : Set (Space p m)) (b : ℝ) : Prop := ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H], ∀(f : E → H)(D a : ℝ),1≤D → 0<a → PairBounds (@dist _ d.toDist) E f D a → b≤D
/-- All underlying measures satisfy this scalar Ls distortion lower bound. -/
def ScalarDistortionLower {p m : ℕ} (d : MetricSpace (Space p m)) (E : Set (Space p m)) (s : ℝ≥0∞) (b : ℝ) : Prop := ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω), ∀(f : E → Lp ℝ s μ)(D a : ℝ),1≤D → 0<a → PairBounds (@dist _ d.toDist) E f D a → b≤D
/-- A surjective interval map approximates every pair distance with this error. -/
def PairApproximation {p m : ℕ} (d : MetricSpace (Space p m)) (P : Space p m → Set.Icc (0 : ℝ) 1) (error : ℝ) : Prop := Function.Surjective P ∧ ∀x y,|@dist _ d.toDist x y-dist (P x) (P y)|≤error
/-- The actual normalized meridian is arccos(first pole coordinate)/pi. -/
def MeridianFamily {p m : ℕ} (P : ProjectionFamily p m) : Prop := ∀j x,(P j x : ℝ)=Real.arccos ((x.1 : CompactSubmission.PoleAmbient p) 0)/Real.pi
/-- Actual Riemannian measure of the open unit ball in the SAME supplied path metric. -/
def unitBallVolume {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m))
    (o : Space p m) : ℝ :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (CompactSubmission.model p m) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Space p m => TangentSpace (CompactSubmission.model p m) q) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  (TauCeti.riemannianVolume (CompactSubmission.model p m) (Space p m)).real
    (@Metric.ball _ d.toPseudoMetricSpace o 1)
/-- The SAME two metric families, meridian and finite zero-fibre sets satisfy every clause. -/
def ClosedFamiliesResult (p m : ℕ) (cH cL : ℝ) : Prop :=
  ∃(g h : SmoothFamily p m)(dG dH : DistanceFamily p m)
    (P : ProjectionFamily p m)(E : ℕ → Set (Space p m))(error : ℕ → ℝ),
    ∃gPath : ∀j,CompactSubmission.IsPathMetric (g j) (dG j),
    ∃hPath : ∀j,ComparisonSubmission.IsPathMetric (h j) (dH j),
    let deltaG := fun j => CompactSubmission.intervalGHDistance (dG j) (gPath j).2.1
    let deltaH := fun j => ComparisonSubmission.intervalGHDistance (dH j) (hPath j).2.1
    (∀j,CompactSubmission.HasRicciLower (g j) (Real.pi^2/2) ∧
      ComparisonSubmission.HasRicciLower (h j) (Real.pi^2/2) ∧
      CompactSubmission.diameter (dG j)=1 ∧ ComparisonSubmission.diameter (dH j)=1 ∧
      ComparisonSubmission.HasNonnegativeSectional (h j) ∧
      ComparisonSubmission.HasEuclideanEmbedding (dH j)) ∧
    MeridianFamily P ∧
    (∀j,0≤error j ∧ PairApproximation (dG j) (P j) (error j) ∧
      PairApproximation (dH j) (P j) (error j)) ∧
    Tendsto error atTop (𝓝 0) ∧
    (∀j,0<deltaG j ∧ 0<deltaH j ∧
      deltaH j≤(600*Real.pi)*deltaG j ∧ deltaG j≤(600*Real.pi)*deltaH j) ∧
    Tendsto deltaG atTop (𝓝 0) ∧ Tendsto deltaH atTop (𝓝 0) ∧
    (∀j,(E j).Finite ∧ ∀x∈E j,(P j x : ℝ)=0) ∧
    Tendsto (fun j => @Metric.diam _ (dG j).toPseudoMetricSpace (E j)/deltaG j) atTop (𝓝 0) ∧
    (∀ᶠj : ℕ in atTop,
      HilbertDistortionLower.{u,v} (dG j) (E j) (cH*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
      HilbertDistortionLower.{u,v} (dG j) Set.univ (cH*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
      (m=2 → ScalarDistortionLower.{w} (dG j) (E j) 1 (cL*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
        ScalarDistortionLower.{w} (dG j) Set.univ 1 (cL*Real.log (1/deltaG j)^((1 : ℝ)/4))))
/-- Full Theorem 1.2 with exact sphere dimensions, actual GH parameters and both targets. -/
def FullClosedResult : Prop := ∃cH cL : ℝ,0<cH ∧ 0<cL ∧ (∀d : ℕ,13≤d → ∃p : ℕ,9≤p ∧ p+4=d ∧ p+1=d-3 ∧ ClosedFamiliesResult.{u,v,w} p 1 cH cL) ∧ (∀d : ℕ,15≤d → ∃p : ℕ,9≤p ∧ p+6=d ∧ p+1=d-5 ∧ ClosedFamiliesResult.{u,v,w} p 2 cH cL)
/-- ONE selected diameter-one metric has strict every-center volume and both lower bounds. -/
def VolumeExample (p m : ℕ) (cH cL volume : ℝ) : Prop := ∃(g : SmoothMetric p m)(d : MetricSpace (Space p m)), CompactSubmission.IsPathMetric g d ∧ CompactSubmission.HasRicciLower g (Real.pi^2/2) ∧ CompactSubmission.diameter d=1 ∧ (∀o : Space p m,volume<unitBallVolume g d o) ∧ HilbertDistortionLower.{u,v} d Set.univ (cH*Real.log (1/volume)^((1 : ℝ)/4)) ∧ (m=2 → ScalarDistortionLower.{w} d Set.univ 1 (cL*Real.log (1/volume)^((1 : ℝ)/4)))
/-- Full Corollary 5.3: every sufficiently small positive volume and the same chosen metric. -/
def FullVolumeResult : Prop := (∀d : ℕ,13≤d → ∃p : ℕ,9≤p ∧ p+4=d ∧ ∃cH cL v0 : ℝ,0<cH ∧ 0<cL ∧ 0<v0 ∧ v0≤1 ∧ ∀volume : ℝ,0<volume → volume<v0 → VolumeExample.{u,v,w} p 1 cH cL volume) ∧ (∀d : ℕ,15≤d → ∃p : ℕ,9≤p ∧ p+6=d ∧ ∃cH cL v0 : ℝ,0<cH ∧ 0<cL ∧ 0<v0 ∧ v0≤1 ∧ ∀volume : ℝ,0<volume → volume<v0 → VolumeExample.{u,v,w} p 2 cH cL volume)
end
end RicciVerification.ClosedMainSubmission
end
end InlineClosedMainSubmissionData
section InlineObstructionSubmissionData
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open MeasureTheory
open scoped ContDiff Manifold ENNReal
universe u v w
namespace RicciVerification.ObstructionSubmission
noncomputable section
attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  MainSubmission.fourAtLeastTwo MainSubmission.sixHundredAtLeastTwo
attribute [local instance 20000] MainSubmission.realIsTopologicalAddGroup MainSubmission.realAlgebraSmulComm
open MainSubmission
/-- Full Proposition 4.1: the original Banach sphere modulus and arbitrary-measure m=2 L1. -/
def FullLowerDistortionResult : Prop := (∀q kappa : ℝ,2≤q → q<4 → 0<kappa → ∃c : ℝ,0<c ∧ ∀(p m n : ℕ),9≤p → (m=1 ∨ m=2) → 2≤n → ∀(g : SourceSmoothMetric p m)(d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d → ∀(E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], BanachSubmission.HasSpherePowerModulus E q kappa → ∀(f : SourceConfiguration p m n → E)(D a : ℝ),1≤D → 0<a → PairBounds (@dist _ d.toDist) (SourceConfiguration p m n) f D a → c*Real.log (n : ℝ)^(1/q-1/4)≤D) ∧ (∃c : ℝ,0<c ∧ ∀(p n : ℕ),9≤p → 2≤n → ∀(g : SourceSmoothMetric p 2)(d : MetricSpace (Cartesian.Space p 2)), Cartesian.IsPaperMetric p 2 g d → ∀(Ω : Type v) [MeasurableSpace Ω] (mu : Measure Ω) (f : SourceConfiguration p 2 n → Lp ℝ 1 mu)(D a : ℝ),1≤D → 0<a → PairBounds (@dist _ d.toDist) (SourceConfiguration p 2 n) f D a → c*Real.log (n : ℝ)^((1 : ℝ)/4)≤D)
/-- Full Corollary 7.2: actual whole-source snowflakes with alpha in [1/2,1). -/
def FullSnowflakeResult : Prop := ∃cH cL : ℝ,0<cH ∧ 0<cL ∧ (∀(p m : ℕ),9≤p → (m=1 ∨ m=2) → ∀(g : SourceSmoothMetric p m)(d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d → ∀alpha : ℝ,1/2≤alpha → alpha<1 → ∀(K : Type u)(H : Type v) [RCLike K] [NormedAddCommGroup H] [InnerProductSpace K H] (f : Cartesian.Space p m → H)(D a : ℝ),1≤D → 0<a → (∀x y,a*(@dist (Cartesian.Space p m) d.toDist x y)^alpha≤‖f y-f x‖ ∧ ‖f y-f x‖≤D*a*(@dist (Cartesian.Space p m) d.toDist x y)^alpha) → cH*(1-alpha)^(-(1 : ℝ)/4)≤D) ∧ (∀p : ℕ,9≤p → ∀(g : SourceSmoothMetric p 2)(d : MetricSpace (Cartesian.Space p 2)), Cartesian.IsPaperMetric p 2 g d → ∀alpha : ℝ,1/2≤alpha → alpha<1 → ∀(Ω : Type w) [MeasurableSpace Ω] (mu : Measure Ω) (f : Cartesian.Space p 2 → Lp ℝ 1 mu)(D a : ℝ),1≤D → 0<a → (∀x y,a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha≤‖f y-f x‖ ∧ ‖f y-f x‖≤D*a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha) → cL*(1-alpha)^(-(1 : ℝ)/4)≤D)
end
end RicciVerification.ObstructionSubmission
end
end InlineObstructionSubmissionData
namespace RicciVerification.Checked
/- The Cartesian smooth metric parameter type is inferred from the concrete IsPaperMetric predicate below. This fixes the same canonical IsManifold instance in both modules; it changes no mathematical metric or domain. Fully elaborated parameter types are checked by Lean and Comparator. -/
universe u v
/-- Domains and positivity of the original scalar functions, for every real radius. -/ theorem scalar_domains (r : ℝ) :
    1 ≤ paperU r ∧ 100 ≤ paperL r ∧ 0 ≤ paperV r ∧ paperV r < 1 ∧
      0 < paperA r ∧ 0 < paperB r := by
  sorry
/-- Exact first derivatives of all nonconstant warping functions. -/ theorem scalar_derivatives (r : ℝ) :
    HasDerivAt paperL (2 * r / paperU r) r ∧
    HasDerivAt paperF (paperU r ^ (-(1 : ℝ) / 4) * (1 - paperV r / 2)) r ∧
    HasDerivAt paperA (-(1 / (4 * paperL r)) * paperEta r * paperA r) r ∧
    HasDerivAt paperB (-(1 + 3 / (2 * paperL r)) * paperEta r * paperB r) r := by
  sorry
/-- The first logarithmic derivatives, with `r ≠ 0` for division by `f`. -/ theorem scalar_ratios {r : ℝ} (hr : r ≠ 0) :
    deriv paperF r / paperF r = 1 / r - paperEta r / 2 ∧
    deriv paperA r / paperA r = -(1 / (4 * paperL r)) * paperEta r ∧
    deriv paperB r / paperB r = -(1 + 3 / (2 * paperL r)) * paperEta r := by
  sorry
/-- Exact parameter bounds used in Lemma 2.1, with real `0 ≤ m ≤ 2`. -/ theorem parameters {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hL : 100 ≤ L) :
    (0 < qCoeff L ∧ qCoeff L ≤ 1 / 400) ∧
    (1 ≤ hCoeff L ∧ hCoeff L ≤ 203 / 200) ∧
    (0 ≤ aCoeff m L ∧ aCoeff m L ≤ 41 / 40) ∧
    (0 ≤ dqCoeff L ∧ dqCoeff L ≤ 1 / 20000) ∧
    (0 ≤ dhCoeff L ∧ dhCoeff L ≤ 3 / 10000) := by
  sorry
/-- Exact rational replacement of the paper's decimal radial estimate. -/ theorem radial_loss {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hL : 100 ≤ L) :
    radialCost m L ≤ 8223 / 4000 ∧ (8223 / 4000 : ℝ) < 206 / 100 := by
  sorry
/-- The 2.45 lower bound for equation (2.4) as a real polynomial. -/ theorem group_lower {p A Q d v : ℝ} (hp : 9 ≤ p)
    (hA0 : 0 ≤ A) (hA : A ≤ 41 / 40) (hQ : 0 ≤ Q)
    (hd0 : 0 ≤ d) (hd : d ≤ Q / 50) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (49 / 20) * Q ≤ groupExpr p A Q d v := by
  sorry
/-- Positivity of the horizontal real expression, not a geometric identification. -/ theorem horizontal_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (qCoeff L) (dqCoeff L) v - qCoeff L / 2 := by
  sorry
/-- Positivity of the central real expression, not a geometric identification. -/ theorem central_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (hCoeff L) (dhCoeff L) v + m * qCoeff L / 2 := by
  sorry
/-- A 0.19425 positive margin for the radial real expression. -/ theorem radial_margin {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    777 / 4000 ≤ radialExpr m p L v := by
  sorry
/-- The radial expression bound for the paper's actual `L(r)` and `v(r)`. Its identification with actual Ricci is proved separately. -/ theorem radial_at_radius (r : ℝ) {m p : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    777 / 4000 ≤ radialExpr m p (paperL r) (paperV r) := by
  sorry
/-- The concrete group law, identity and inverse in the paper's coordinates. -/ theorem heisenberg_laws {m : ℕ} (g h k : HeisenbergPoint m) :
    heisenbergMul (heisenbergMul g h) k = heisenbergMul g (heisenbergMul h k) ∧
    heisenbergMul (heisenbergIdentity m) g = g ∧
    heisenbergMul g (heisenbergIdentity m) = g ∧
    heisenbergMul (heisenbergInv g) g = heisenbergIdentity m ∧
    heisenbergMul g (heisenbergInv g) = heisenbergIdentity m := by
  sorry
/-- Dilations preserve the concrete Heisenberg multiplication. -/ theorem dilation {m : ℕ} (t : ℝ) (g h : HeisenbergPoint m) :
    heisenbergDilation t (heisenbergMul g h) =
      heisenbergMul (heisenbergDilation t g) (heisenbergDilation t h) := by
  sorry
/-- Rectangle commutators produce central area, with the source's sign convention. -/ theorem rectangle {m : ℕ} (j : Fin m) (u v : ℝ) :
    heisenbergCommutator (heisenbergX j u) (heisenbergY j v) =
      heisenbergZ m (u * v) := by
  sorry
/-- The exact multiplicative estimates after absorbing the additive QI error. -/ theorem qi_pair {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) {x y : X}
    (hsep : 2 * A * B ≤ dist x y)
    (hlower : dist x y / A - B ≤ dist (f x) (f y))
    (hupper : dist (f x) (f y) ≤ A * dist x y + B) :
    dist x y / (2 * A) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2 * A * dist x y := by
  sorry
/-- A single common scale gives distortion at most `4 A²` on separated sets. -/ theorem qi_distortion {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (E : Set X)
    (hqi : ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ A * dist x y + B)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2 * A * B ≤ dist x y) :
    HasDistortionAtMostOn f E (4 * A ^ 2) := by
  sorry
/-- An abstract separation criterion, instantiated for the actual Hilbert obstruction. -/ theorem qi_obstruction {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : ℕ → Set X) (lower : ℕ → ℝ)
    (hsep : ∀ R : ℝ, ∀ᶠ n in Filter.atTop,
      ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y → R ≤ dist x y)
    (hdiv : Filter.Tendsto lower Filter.atTop Filter.atTop)
    (hlower : ∀ n (f : X → Y) (D : ℝ),
      HasDistortionAtMostOn f (E n) D → lower n ≤ D) :
    ¬ ∃ (f : X → Y) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ A * dist x y + B := by
  sorry
/-- The exact paper metric exists smoothly and completely, and satisfies all of Proposition 3.1. Positive Ricci, the remaining part of Lemma 2.1, is a separate result and is not included in this assertion. -/ theorem source_proposition_3_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.OrbitDistanceBounds p m d := by
  sorry
/-- Full Lemma 2.1 for the particular source tensor and its actual complete Riemannian path metric, with positive actual Ricci at every point. -/ theorem source_lemma_2_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.HasPositiveRicci p m g := by
  sorry
/-- Full Lemma 3.2, uniformly over all source parameters, all n≥2 and every pair of points in the source word ball, including equal points. -/ theorem source_lemma_3_2 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.LatticeDistanceBounds p m d := by
  sorry
/-- The complete appendix Hilbert vertical inequality, with a checked absolute constant and convergence, in the source's concrete coordinates. -/ theorem appendix_hilbert_vertical {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ}
    (f : LatticeData.Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q (LatticeData.Letter.xPos j).value) - f q‖^2) +
        (∑' q : LatticeData.Point m,
          ‖f (LatticeData.multiply q (LatticeData.Letter.yPos j).value) - f q‖^2)) := by
  sorry
/-- The full Hilbert component of Proposition 4.1. A single positive constant works for all real or complex Hilbert targets, all source parameters, all n>=2, every map on the finite word-ball subtype, and every common scale. The metric-existence theorem above ensures the exact-metric predicate is nonempty. The source power-convex Banach clauses appear below; L1 endpoints remain separate. -/ theorem hilbert_finite_obstruction :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∀ (f : {h : LatticeData.Point m // h ∈ LatticeData.wordBall m n} → H)
        (D s : ℝ), 0 < s →
        (∀ h k : {h : LatticeData.Point m // h ∈ LatticeData.wordBall m n},
          s * @dist (Cartesian.Space p m) d.toDist
              (LatticeData.dilatedPoint p n h.val) (LatticeData.dilatedPoint p n k.val) ≤
            ‖f k - f h‖ ∧
          ‖f k - f h‖ ≤ D * s * @dist (Cartesian.Space p m) d.toDist
            (LatticeData.dilatedPoint p n h.val) (LatticeData.dilatedPoint p n k.val)) →
        c * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  sorry
/-- The actual Hilbert nonembedding component of Theorem 1.1, with no separation, Poincare, or finite-distortion conclusion among the assumptions. The remaining target-space and limit conclusions of Theorem 1.1 are separate. -/ theorem hilbert_no_quasi_isometry {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d →
      ¬ ∃ (f : Cartesian.Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
        ∀ x y, @dist (Cartesian.Space p m) d.toDist x y / A - B ≤ ‖f y - f x‖ ∧
          ‖f y - f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y + B := by
  sorry
/-- The actual finite source configurations, with their original coordinates, are finite and have the asserted uniform polynomial cardinality growth. -/ theorem finite_cardinality_growth {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ({q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q = LatticeData.dilatedPoint p n h}).Finite ∧
    n^(2*m+2) ≤ (2 * 32^6) * Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} ∧
    Nat.card {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q = LatticeData.dilatedPoint p n h} ≤ 3^5 * n^(2*m+2) := by
  sorry
/-- Cardinalities of the actual finite configurations tend to infinity. -/ theorem finite_cardinality_diverges (p : ℕ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    Filter.Tendsto (fun n : ℕ => Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h})
        Filter.atTop Filter.atTop := by
  sorry
/-- Exact uniform logarithm comparison used in the cardinality reformulation. -/ theorem finite_log_cardinality {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} : ℝ) ∧
    Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} : ℝ) ≤
        500 * Real.log (n : ℝ) := by
  sorry
/-- The source's sharp upper power for every finite 1<s<infinity and for m=2,s=1, with an absolute constant, actual scalar real Ls target and common positive scale on every pair. The bound also holds for m=1,s=1 with the stated exponent 1/4; its sharper bounded endpoint is a separate obligation. The already proved metric existence ensures nonvacuity of IsPaperMetric. -/ theorem finite_ls_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℝ≥0∞), 1 ≤ s → s ≠ (∞ : ℝ≥0∞) →
      ∀ (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∃ (N : ℕ) (μ : MeasureTheory.Measure (Fin N × ℝ))
        (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          q = LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ s μ)
        (a : ℝ), 0 < a ∧
        ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y - f x‖ ∧
          ‖f y - f x‖ ≤ (C * Real.log (n : ℝ)^(max 0 (1 / max 2 s.toReal - (1 : ℝ)/4))) * a *
            @dist (Cartesian.Space p m) d.toDist x.val y.val := by
  sorry
section NewComponents
open CompactSubmission
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
/-- Exact compact source geometry, diameter normalization, sharp GH rate, and actual total-volume decay. Pointed/growing-chart statements remain separate. -/ theorem compact_geometry_and_volume (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 16 ≤ S →
      ∃ (g : SmoothMetric p m) (d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ HasRicciLower g (1/(2*S^2)) ∧
        Real.pi*S ≤ diameter d ∧
        diameter d ≤ Real.pi*Real.sqrt (2*((p+2*m+2 : ℝ)-1))*S ∧
        IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat ∧
        HasRicciLower gHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
        (∃ htop : dHat.toUniformSpace.toTopologicalSpace = sourceTopology p m,
          1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance dHat htop ∧
          intervalGHDistance dHat htop ≤ 4/Real.sqrt S) ∧
        totalVolume gHat ≤ C/Real.sqrt S := by
  sorry
/-- Full original Banach finite lower exponent, uniform in every target and source parameter. -/ theorem banach_finite_obstruction {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      BanachSubmission.HasSpherePowerModulus E q κ →
      ∀ (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          z = LatticeData.dilatedPoint p n h} → E) (D a : ℝ), 0 < a →
      (∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) →
      c*Real.log (n : ℝ)^(1/q-1/4) ≤ D := by
  sorry
/-- Actual nonembedding for every original power-convex Banach target with q<4. -/ theorem banach_no_quasi_isometry {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) (h : BanachSubmission.HasSpherePowerModulus E q κ)
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : _)
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → E) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  sorry
/-- Hilbert lower half of the source snowflake corollary as alpha tends to one. -/ theorem hilbert_snowflake_obstruction :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (p m : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (α D a : ℝ), 1/2 ≤ α → α < 1 → 0 < a → 0 ≤ D →
      ∀ (f : Cartesian.Space p m → H),
      (∀ x y, a*(@dist (Cartesian.Space p m) d.toDist x y)^α ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D*a*(@dist (Cartesian.Space p m) d.toDist x y)^α) →
      c*(1-α)^(-(1 : ℝ)/4) ≤ D := by
  sorry
end NewComponents
section Submission33Components
open ComparisonSubmission
attribute [local instance] ComparisonSubmission.poleDimension ComparisonSubmission.hopfDimension
/-- Full Proposition 5.2: both actual sharp collapse rates, comparison curvature, and the global Euclidean embedding in precisely dimension d+2. -/ theorem source_proposition_5_2 (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ S : ℝ, 16 ≤ S →
      (∃ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d) ∧
      (∀ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d →
        HasNonnegativeSectional k ∧ HasEuclideanEmbedding d ∧
        ∃ (kHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          IsPathMetric kHat dHat ∧ IsDiameterNormalization k kHat d dHat ∧
          HasRicciLower kHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
          HasNonnegativeSectional kHat ∧ HasEuclideanEmbedding dHat ∧ HasSharpIntervalGHRate S dHat) ∧
      (∃ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d) ∧
      (∀ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d →
        ∃ (gHat : CompactSubmission.SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          CompactSubmission.IsPathMetric gHat dHat ∧
          CompactSubmission.IsDiameterNormalization g gHat d dHat ∧
          CompactSubmission.diameter dHat = 1 ∧ HasSharpIntervalGHRate S dHat) := by
  sorry
/-- Full sharp scalar Ls lower power, with c(s)>0 fixed before every measure and source choice. -/ theorem finite_ls_lower (s : ℝ≥0∞) (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          z = LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ s μ)
        (D a : ℝ), 0 < a →
      (∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) →
      c * Real.log (n : ℝ)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  sorry
/-- Actual nonembedding into every scalar Ls measure space for 1<s<4. -/ theorem ls_no_quasi_isometry {α : Type u} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hs4 : s.toReal < 4) (hsTop : s ≠ (∞ : ℝ≥0∞))
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : _)
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → MeasureTheory.Lp ℝ s μ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  sorry
end Submission33Components
/-- Full Proposition5.1: one actual compact family, all-order pointed smooth and ambient limits, exact growing finite pole images and normalized collapse. -/ theorem source_proposition_5_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    PointedSubmission.FullCompactResult p m := by
  sorry
/-- Proposition 7.1: exceptional actual scalar L1 upper endpoint for m=1. -/ theorem finite_l1_upper_m1 :
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (μ : MeasureTheory.Measure Ω) (C : ℝ), 0 < C ∧
      ∀ (p n : ℕ), 9 ≤ p → 2 ≤ n →
        ∀ g (d : MetricSpace (RicciVerification.Cartesian.Space p 1)),
          RicciVerification.Cartesian.IsPaperMetric p 1 g d →
          ∃ (f : {q : RicciVerification.Cartesian.Space p 1 |
              ∃ h ∈ RicciVerification.LatticeData.wordBall 1 n,
                q = RicciVerification.LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ 1 μ)
            (a : ℝ), 0 < a ∧
            ∀ x y, a * @dist (RicciVerification.Cartesian.Space p 1) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
              ‖f y-f x‖ ≤ C*a* @dist (RicciVerification.Cartesian.Space p 1) d.toDist x.val y.val := by
  sorry
/-- Actual whole-source Assouad existence for every0<alpha<1; the sharp lower bounds are separate. -/ theorem whole_source_snowflake_embedding (p m : ℕ) (hp : p≠0)
    {α : ℝ} (hα0 : 0<α) (hα1 : α<1) :
    ∃(n : ℕ) (D : ℝ),0<D ∧
      ∀g (d : MetricSpace (Cartesian.Space p m)),Cartesian.IsPaperMetric p m g d →
        ∃f : Cartesian.Space p m → EuclideanSpace ℝ (Fin n),Function.Injective f ∧
          ∀x y,(@dist (Cartesian.Space p m) d.toDist x y)^α≤dist (f x) (f y) ∧
            dist (f x) (f y)≤D*(@dist (Cartesian.Space p m) d.toDist x y)^α := by
  sorry
/-- Source Proposition6.1: exact completed Grushin product, four common-ambient convergence regimes, realizations and one absolute Euclidean distortion. -/ theorem source_proposition_6_1 : BlowdownSubmission.FullResult := by
  sorry
section Submission38Components
open CompactSubmission
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
/-- Sharp upper volume exponents for every actual source/diameter-normalized presentation; positive constants precede every scale. -/
theorem source_sharp_volume_bounds (p m : ℕ) :
    ∃ Cr Cn : ℝ,0<Cr ∧ 0<Cn ∧ ∀S : ℝ,1≤S →
      (∃(g : SmoothMetric p m)(d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m)(dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat) ∧
      (∀(g : SmoothMetric p m)(d : MetricSpace (Space p m)),IsPaperMetric S g d →
        totalVolume g≤Cr*S^(((p : ℝ)+m+3)/2)) ∧
      (∀(g gHat : SmoothMetric p m)(d dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d → IsDiameterNormalization g gHat d dHat →
        totalVolume gHat≤Cn*S^(-((p : ℝ)+3*m+1)/2)) := by
  sorry
end Submission38Components
section FullNumberedResults
universe w
theorem source_theorem_1_1 : MainSubmission.FullMainResult.{u,v,w} := by
  sorry
theorem source_theorem_1_2 : ClosedMainSubmission.FullClosedResult.{u,v,w} := by
  sorry
theorem source_theorem_1_3 : MainSubmission.FullOpenAndFiniteResult.{u,v,w} := by
  sorry
theorem source_proposition_4_1 : ObstructionSubmission.FullLowerDistortionResult.{u,v} := by
  sorry
theorem source_corollary_5_3 : ClosedMainSubmission.FullVolumeResult.{u,v,w} := by
  sorry
theorem source_proposition_7_1 : MainSubmission.FullFiniteProfileResult.{u} := by
  sorry
theorem source_corollary_7_2 : ObstructionSubmission.FullSnowflakeResult.{u,v,w} := by
  sorry
end FullNumberedResults
end RicciVerification.Checked
