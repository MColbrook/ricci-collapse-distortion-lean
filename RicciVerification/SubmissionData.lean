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

/-! Concrete source definitions. Declaration order matches Challenge so Lean's
abstracted numeral side proofs have the same names. No proof holes. -/

@[expose] public section

open scoped BigOperators ContDiff Manifold ENNReal Bundle

namespace RicciVerification.Cartesian
noncomputable section

/-- Cartesian coordinates `(u,x,y,z)`; no polar-coordinate singularity. -/
abbrev Space (p m : ℕ) :=
  (Fin (p + 1) → ℝ) × ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))

def du (p m : ℕ) (i : Fin (p + 1)) : Space p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def dx (p m : ℕ) (i : Fin m) : Space p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def dy (p m : ℕ) (i : Fin m) : Space p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def dz (p m : ℕ) : Space p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def radiusSquared {p m : ℕ} (q : Space p m) : ℝ := ∑ i, (q.1 i) ^ 2

def baseU {p m : ℕ} (q : Space p m) : ℝ := 1 + radiusSquared q

def baseL {p m : ℕ} (q : Space p m) : ℝ := 100 + Real.log (baseU q)

def sphericalWeight {p m : ℕ} (q : Space p m) : ℝ :=
  (baseU q) ^ (-(1 : ℝ) / 2)

/-- Smooth extension of `(1-(1+s)^(-1/2))/s`, with `s=|u|²`. -/
def axisCorrection {p m : ℕ} (q : Space p m) : ℝ :=
  1 / (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)))

def horizontalWeight {p m : ℕ} (q : Space p m) : ℝ :=
  (baseL q) ^ (-(1 : ℝ) / 8)

def centralWeight {p m : ℕ} (q : Space p m) : ℝ :=
  (1 / 2 : ℝ) * ((baseU q) ^ (-(1 : ℝ) / 2) * (baseL q) ^ (-(3 : ℝ) / 4))

/-- The Cartesian radial covector `∑u_i du_i`. -/
def radialCovector {p m : ℕ} (q : Space p m) : Space p m →L[ℝ] ℝ :=
  ∑ i, q.1 i • du p m i

/-- The exact source central one-form `dz - x · dy`. -/
def centralCovector {p m : ℕ} (q : Space p m) : Space p m →L[ℝ] ℝ :=
  dz p m - ∑ i, q.2.1 i • dy p m i

/-- A covector squared as a continuous symmetric bilinear form. -/
def squareCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := l.smulRight l

/-- The actual smooth Cartesian metric tensor, including the Heisenberg cross term. -/
def metricTensor {p m : ℕ} (q : Space p m) :
    Space p m →L[ℝ] Space p m →L[ℝ] ℝ :=
  sphericalWeight q • (∑ i, squareCovector (du p m i)) +
    axisCorrection q • squareCovector (radialCovector q) +
    (horizontalWeight q) ^ 2 •
      ((∑ i, squareCovector (dx p m i)) + ∑ i, squareCovector (dy p m i)) +
    (centralWeight q) ^ 2 • squareCovector (centralCovector q)

end
end RicciVerification.Cartesian

namespace RicciVerification.LatticeData

@[ext] structure Point (m : ℕ) where
  x : Fin m → ℤ
  y : Fin m → ℤ
  z : ℤ
  deriving DecidableEq

def multiply {m : ℕ} (h k : Point m) : Point m :=
  ⟨h.x + k.x, h.y + k.y, h.z + k.z + ∑ j, h.x j * k.y j⟩

def identity (m : ℕ) : Point m := ⟨0, 0, 0⟩

def inverse {m : ℕ} (h : Point m) : Point m :=
  ⟨-h.x, -h.y, -h.z + ∑ j, h.x j * h.y j⟩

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

def wordBall (m n : ℕ) : Set (Point m) :=
  {h | ∃ w : List (Letter m), w.length ≤ n ∧ evaluate w = h}

noncomputable section

def sourceA (n : ℕ) : ℝ := (n : ℝ) / Real.log (n : ℝ) ^ ((1 : ℝ) / 8)

def sourceEpsilon (n : ℕ) : ℝ := Real.log (n : ℝ) ^ (-(1 : ℝ) / 4)

def horizontalSize {m : ℕ} (h : Point m) : ℝ :=
  Real.sqrt (∑ j, (h.x j : ℝ)^2) + Real.sqrt (∑ j, (h.y j : ℝ)^2)

def profile {m : ℕ} (n : ℕ) (h : Point m) : ℝ :=
  horizontalSize h + sourceEpsilon n * Real.sqrt |(h.z : ℝ)|

def dilatedPoint (p : ℕ) {m : ℕ} (n : ℕ) (h : Point m) : Cartesian.Space p m :=
  (0, (fun j => (n : ℝ) * (h.x j : ℝ)),
    (fun j => (n : ℝ) * (h.y j : ℝ)), (n : ℝ)^2 * (h.z : ℝ))

end
end RicciVerification.LatticeData
namespace RicciVerification

/-- Original radial variable `U = 1+r²`. -/
def paperU (r : ℝ) : ℝ := 1 + r ^ 2
/-- Original logarithmic weight, with the exact additive constant 100. -/
noncomputable def paperL (r : ℝ) : ℝ := 100 + Real.log (paperU r)
/-- Original spherical warping function. -/
noncomputable def paperF (r : ℝ) : ℝ := r * paperU r ^ (-(1 : ℝ) / 4)
/-- Original horizontal warping function. -/
noncomputable def paperA (r : ℝ) : ℝ := paperL r ^ (-(1 : ℝ) / 8)
/-- Original central warping function, including its factor one half. -/
noncomputable def paperB (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (paperU r ^ (-(1 : ℝ) / 2) * paperL r ^ (-(3 : ℝ) / 4))
/-- Bounded auxiliary variable. -/
noncomputable def paperV (r : ℝ) : ℝ := r ^ 2 / paperU r
/-- Auxiliary variable `eta = r/U`. -/
noncomputable def paperEta (r : ℝ) : ℝ := r / paperU r

/-- Horizontal coefficient `q = 1/(4 L)`. -/
noncomputable def qCoeff (L : ℝ) : ℝ := 1 / (4 * L)
/-- Central coefficient `h = 1+3/(2 L)`. -/
noncomputable def hCoeff (L : ℝ) : ℝ := 1 + 3 / (2 * L)
/-- Sum `A = 2m q+h` of group logarithmic coefficients. -/
noncomputable def aCoeff (m L : ℝ) : ℝ := 2 * m * qCoeff L + hCoeff L
/-- Correction `d_q = 2q/L`. -/
noncomputable def dqCoeff (L : ℝ) : ℝ := 2 * qCoeff L / L
/-- Correction `d_h = 2(h-1)/L`. -/
noncomputable def dhCoeff (L : ℝ) : ℝ := 2 * (hCoeff L - 1) / L
/-- Expression in equation (2.4), before the intrinsic slice term. -/
noncomputable def groupExpr (p A Q d v : ℝ) : ℝ :=
  (p + 1) * Q - ((2 + p / 2 + A) * Q + d) * v
/-- Expression for `U Ric_rr` from (2.3), identified with actual Ricci in the geometric proof. -/
noncomputable def radialExpr (m p L v : ℝ) : ℝ :=
  p * (3 / 2 - 5 * v / 4) +
    2 * m * (qCoeff L - (2 * qCoeff L + (qCoeff L) ^ 2 + dqCoeff L) * v) +
    hCoeff L - (2 * hCoeff L + (hCoeff L) ^ 2 + dhCoeff L) * v
/-- Accumulated numerical loss in the lower radial bound. -/
noncomputable def radialCost (m L : ℝ) : ℝ :=
  2 * m * (qCoeff L + (qCoeff L) ^ 2 + dqCoeff L) +
    (hCoeff L + (hCoeff L) ^ 2 + dhCoeff L)

/-- Concrete nonsymmetric Heisenberg coordinates, exactly as in Section 2. -/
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

def heisenbergCommutator {m : ℕ} (g h : HeisenbergPoint m) : HeisenbergPoint m :=
  heisenbergMul (heisenbergMul (heisenbergMul g h) (heisenbergInv g)) (heisenbergInv h)

/-- One common positive scale; distances on the subset are ambient distances. -/
def HasDistortionAtMostOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (E : Set X) (D : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x ∈ E, ∀ y ∈ E,
    a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * a * dist x y


namespace Cartesian.Orbit
noncomputable section

/-- The source orbit inside the actual Cartesian manifold. -/
def point {p m : ℕ} (h : HeisenbergPoint m) : Space p m :=
  (0, (h.x, (h.y, h.z)))

def xPoint {p m : ℕ} (j : Fin m) (t : ℝ) : Space p m := point (heisenbergX j t)
def yPoint {p m : ℕ} (j : Fin m) (t : ℝ) : Space p m := point (heisenbergY j t)
def zPoint (p m : ℕ) (t : ℝ) : Space p m := point (heisenbergZ m t)

end
end Cartesian.Orbit

namespace Cartesian

noncomputable section

/-- Exact source tensor, its genuine path distance, original topology, and
metric completeness. This is a concrete predicate, not an assumed axiom. -/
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

/-- Full Proposition 3.1, with explicit absolute constants and ambient
distances. The finite index is the source's `1,...,m` reindexed from zero. -/
def OrbitDistanceBounds (p m : ℕ) (d : MetricSpace (Space p m)) : Prop :=
  ∀ t : ℝ, 2 ≤ t →
    (∀ j : Fin m,
      t / paperL t ^ ((1 : ℝ) / 8) ≤ @dist (Space p m) d.toDist 0 (Orbit.xPoint j t) ∧
      @dist (Space p m) d.toDist 0 (Orbit.xPoint j t) ≤ 4 * (t / paperL t ^ ((1 : ℝ) / 8)) ∧
      t / paperL t ^ ((1 : ℝ) / 8) ≤ @dist (Space p m) d.toDist 0 (Orbit.yPoint j t) ∧
      @dist (Space p m) d.toDist 0 (Orbit.yPoint j t) ≤ 4 * (t / paperL t ^ ((1 : ℝ) / 8))) ∧
    (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8)) / 100 ≤
      @dist (Space p m) d.toDist 0 (Orbit.zPoint p m t) ∧
    @dist (Space p m) d.toDist 0 (Orbit.zPoint p m t) ≤
      4 * (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8))

/-- The canonical actual Ricci tensor of the exact smooth metric is positive
on every nonzero genuine tangent vector, at every point. -/
def HasPositiveRicci (p m : ℕ)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q)) : Prop :=
  ∀ (q : Space p m) (v : TangentSpace 𝓘(ℝ, Space p m) q),
    v ≠ 0 → 0 < g.ricciTensor q v v

/-- Full Lemma 3.2 on the exact signed-generator word balls and their actual
ambient pair distances, with explicit uniform comparison constants. -/
def LatticeDistanceBounds (p m : ℕ) (d : MetricSpace (Space p m)) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ h k : LatticeData.Point m,
      h ∈ LatticeData.wordBall m n → k ∈ LatticeData.wordBall m n →
        LatticeData.profile n (LatticeData.multiply (LatticeData.inverse h) k) / 30000 ≤
          (@dist (Space p m) d.toDist
            (LatticeData.dilatedPoint p n h) (LatticeData.dilatedPoint p n k)) /
              LatticeData.sourceA n ∧
        (@dist (Space p m) d.toDist
          (LatticeData.dilatedPoint p n h) (LatticeData.dilatedPoint p n k)) /
            LatticeData.sourceA n ≤
          8 * LatticeData.profile n (LatticeData.multiply (LatticeData.inverse h) k)

end
end Cartesian

end RicciVerification

/-! Concrete, canonical-import-only compact source statement data. These
values are intended for independent inlining in Challenge, so no owned
geometry, curvature, distance or convergence implementation is imported.
The tensor is the exact smooth ambient extension of Equation (5.1),
including both poles, with the original Hopf normalization. -/
@[expose] public section
open Bundle
open scoped BigOperators ContDiff Manifold
namespace RicciVerification.CompactSubmission
noncomputable section
abbrev PoleAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p+2))
abbrev HopfAmbient (m : ℕ) := EuclideanSpace ℂ (Fin (m+1))
abbrev Ambient (p m : ℕ) := PoleAmbient p × HopfAmbient m
abbrev Space (p m : ℕ) := Metric.sphere (0 : PoleAmbient p) 1 × Metric.sphere (0 : HopfAmbient m) 1
/-- The canonical sphere-product topology, fixed before proof imports can add
alternative instance paths for the same complex normed structure. -/
@[instance_reducible] def sourceTopology (p m : ℕ) : TopologicalSpace (Space p m) := inferInstance
abbrev model (p m : ℕ) := (𝓡 (p+1)).prod (𝓡 (2*m+1))
local instance poleDimension (p : ℕ) : Fact (Module.finrank ℝ (PoleAmbient p) = (p+1)+1) := ⟨by simp [PoleAmbient]⟩
local instance hopfDimension (m : ℕ) : Fact (Module.finrank ℝ (HopfAmbient m) = (2*m+1)+1) := TauCeti.factFinrankEuclideanSpaceComplex m
abbrev SmoothMetric (p m : ℕ) :=
  ContMDiffRiemannianMetric (model p m) ∞
    (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
    (fun q : Space p m => TangentSpace (model p m) q)
def inclusion {p m : ℕ} (q : Space p m) : Ambient p m := (q.1,q.2)
def sourceU {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ :=
  1+S^2*(∑ i : Fin (p+1), (q.1.val i.succ)^2)
def sourceL {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ := 100+Real.log (sourceU S q)
def sourceKappa (S : ℝ) : ℝ := S^(-(1 : ℝ)/2)
def sourceHorizontal {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ :=
  ((sourceL S q)^(-(1 : ℝ)/8))^2 / sourceKappa S
def sourceVertical {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ :=
  ((1/2 : ℝ)*((sourceU S q)^(-(1 : ℝ)/2)*(sourceL S q)^(-(3 : ℝ)/4))+sourceKappa S)^2 /
    (4*(sourceKappa S)^2)
def sourceEta {p m : ℕ} (q : Space p m) (v : Ambient p m) : ℝ :=
  inner ℝ (Complex.I • (q.2 : HopfAmbient m)) v.2
def sourceTensor {p m : ℕ} (S : ℝ) (q : Space p m) (v w : Ambient p m) : ℝ :=
  (S^2*(sourceU S q)^(-(1 : ℝ)/2))*inner ℝ v.1 w.1 +
  (S^4*(1/(Real.sqrt (sourceU S q)*(1+Real.sqrt (sourceU S q)))))*(v.1 0*w.1 0) +
  sourceHorizontal S q*(inner ℝ v.2 w.2-sourceEta q v*sourceEta q w) +
  sourceVertical S q*(sourceEta q v*sourceEta q w)
def IsPathMetric {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  (∀ x y, @edist (Space p m) d.toEDist x y = _root_.Manifold.riemannianEDist (model p m) x y) ∧
  d.toUniformSpace.toTopologicalSpace = sourceTopology p m ∧
  @CompleteSpace (Space p m) d.toUniformSpace
def IsPaperMetric {p m : ℕ} (S : ℝ) (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  (∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    g.inner q u v = sourceTensor S q (mvfderiv (model p m) inclusion q u) (mvfderiv (model p m) inclusion q v)) ∧
  IsPathMetric g d
def HasRicciLower {p m : ℕ} (g : SmoothMetric p m) (c : ℝ) : Prop :=
  ∀ (q : Space p m) (u : TangentSpace (model p m) q), c*g.inner q u u ≤ g.ricciTensor q u u
def diameter {p m : ℕ} (d : MetricSpace (Space p m)) : ℝ :=
  @Metric.diam (Space p m) d.toPseudoMetricSpace Set.univ
def IsDiameterNormalization {p m : ℕ} (g gHat : SmoothMetric p m)
    (d dHat : MetricSpace (Space p m)) : Prop :=
  0 < diameter d ∧
  (∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    gHat.inner q u v = ((diameter d)⁻¹)^2*g.inner q u v) ∧
  (∀ x y, @dist (Space p m) dHat.toDist x y = @dist (Space p m) d.toDist x y/diameter d)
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
/-- Actual finite total Riemannian volume of the supplied smooth compact metric. -/
def totalVolume {p m : ℕ} (g : SmoothMetric p m) : ℝ :=
  TauCeti.riemannianTotalVolume (model p m) (TauCeti.WithMetric g)
end
end RicciVerification.CompactSubmission

/-! Canonical-import-only source Banach statement data. The quantified
unit-sphere formulation is exactly the lower-bound property of the source
infimum and also covers trivial targets without an empty-infimum convention.
No owned proof, Poincare estimate, alternate norm or cotype is imported. -/
@[expose] public section
namespace RicciVerification.BanachSubmission

def HasSpherePowerModulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
    t ≤ ‖u-v‖ → κ*t^q ≤ 1 - ‖(1/2 : ℝ) • (u+v)‖

end RicciVerification.BanachSubmission

/-! Concrete, canonical-import-only comparison source statement data. These
values are intended for independent inlining in Challenge, so no owned
geometry, curvature, distance or convergence implementation is imported.
The tensor is the exact smooth ambient extension of the comparison k_S,
including both poles, with a unit unweighted round second factor. -/
@[expose] public section
open Bundle
open scoped BigOperators ContDiff Manifold
namespace RicciVerification.ComparisonSubmission
noncomputable section
abbrev PoleAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p+2))
abbrev HopfAmbient (m : ℕ) := EuclideanSpace ℂ (Fin (m+1))
abbrev Ambient (p m : ℕ) := PoleAmbient p × HopfAmbient m
abbrev Space (p m : ℕ) := Metric.sphere (0 : PoleAmbient p) 1 × Metric.sphere (0 : HopfAmbient m) 1
/-- The canonical sphere-product topology, fixed before proof imports can add
alternative instance paths for the same complex normed structure. -/
@[instance_reducible] def sourceTopology (p m : ℕ) : TopologicalSpace (Space p m) := inferInstance
abbrev model (p m : ℕ) := (𝓡 (p+1)).prod (𝓡 (2*m+1))
local instance poleDimension (p : ℕ) : Fact (Module.finrank ℝ (PoleAmbient p) = (p+1)+1) := ⟨by simp [PoleAmbient]⟩
local instance hopfDimension (m : ℕ) : Fact (Module.finrank ℝ (HopfAmbient m) = (2*m+1)+1) := TauCeti.factFinrankEuclideanSpaceComplex m
abbrev SmoothMetric (p m : ℕ) :=
  ContMDiffRiemannianMetric (model p m) ∞
    (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
    (fun q : Space p m => TangentSpace (model p m) q)
def inclusion {p m : ℕ} (q : Space p m) : Ambient p m := (q.1,q.2)
def sourceU {p m : ℕ} (S : ℝ) (q : Space p m) : ℝ :=
  1+S^2*(∑ i : Fin (p+1), (q.1.val i.succ)^2)
def sourceTensor {p m : ℕ} (S : ℝ) (q : Space p m) (v w : Ambient p m) : ℝ :=
  (S^2*(sourceU S q)^(-(1 : ℝ)/2))*inner ℝ v.1 w.1 +
  (S^4*(1/(Real.sqrt (sourceU S q)*(1+Real.sqrt (sourceU S q)))))*(v.1 0*w.1 0) +
  inner ℝ v.2 w.2
def IsPathMetric {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  (∀ x y, @edist (Space p m) d.toEDist x y = _root_.Manifold.riemannianEDist (model p m) x y) ∧
  d.toUniformSpace.toTopologicalSpace = sourceTopology p m ∧
  @CompleteSpace (Space p m) d.toUniformSpace
def IsPaperMetric {p m : ℕ} (S : ℝ) (g : SmoothMetric p m) (d : MetricSpace (Space p m)) : Prop :=
  (∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    g.inner q u v = sourceTensor S q (mvfderiv (model p m) inclusion q u) (mvfderiv (model p m) inclusion q v)) ∧
  IsPathMetric g d
def HasRicciLower {p m : ℕ} (g : SmoothMetric p m) (c : ℝ) : Prop :=
  ∀ (q : Space p m) (u : TangentSpace (model p m) q), c*g.inner q u u ≤ g.ricciTensor q u u
def diameter {p m : ℕ} (d : MetricSpace (Space p m)) : ℝ :=
  @Metric.diam (Space p m) d.toPseudoMetricSpace Set.univ
def IsDiameterNormalization {p m : ℕ} (g gHat : SmoothMetric p m)
    (d dHat : MetricSpace (Space p m)) : Prop :=
  0 < diameter d ∧
  (∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    gHat.inner q u v = ((diameter d)⁻¹)^2*g.inner q u v) ∧
  (∀ x y, @dist (Space p m) dHat.toDist x y = @dist (Space p m) d.toDist x y/diameter d)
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
/-- Actual nonnegative sectional curvature of the supplied smooth metric. -/
def HasNonnegativeSectional {p m : ℕ} (g : SmoothMetric p m) : Prop :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) := ⟨g.toRiemannianMetric⟩
  ∀ (q : Space p m) (u v : TangentSpace (model p m) q),
    0 ≤ (CovariantDerivative.leviCivitaConnection (model p m) (Space p m)).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (model p m)) q u v

/-- A literal map into R^(d+2), d=p+2m+2, with a common scale and distortion≤3. -/
def HasEuclideanEmbedding {p m : ℕ} (d : MetricSpace (Space p m)) : Prop :=
  ∃ f : Space p m → EuclideanSpace ℝ (Fin (p+2*m+4)),
    Function.Injective f ∧ ∀ x y, @dist (Space p m) d.toDist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 3 * @dist (Space p m) d.toDist x y

/-- Explicit uniform sharp S^(-1/2) distance to the canonical unit interval. -/
def HasSharpIntervalGHRate {p m : ℕ} (S : ℝ) (d : MetricSpace (Space p m)) : Prop :=
  ∃ htop : d.toUniformSpace.toTopologicalSpace = sourceTopology p m,
    1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance d htop ∧
      intervalGHDistance d htop ≤ 4/Real.sqrt S
end
end RicciVerification.ComparisonSubmission

/-! Pure statement data for the full compact source proposition.
Only the already reviewed pure source data and its canonical imports are
used. No owned chart, convergence, curvature or distance proof is imported.
All geometric clauses are conclusions in an existential proposition.
The inverse-chart clause is stated by open sets and two smooth inverse
maps, so no additional canonical import changes the frozen data context. -/
@[expose] public section
open Bundle Filter
open scoped ContDiff Manifold Topology

namespace RicciVerification.PointedSubmission
noncomputable section
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension

abbrev SourceMetric (p m : ℕ) :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p m) (∞ : ℕ∞ω)
    (Cartesian.Space p m) (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ,Cartesian.Space p m) q)
abbrev MetricFamily (p m : ℕ) := ∀ S : ℝ, 0 < S → CompactSubmission.SmoothMetric p m
abbrev DistanceFamily (p m : ℕ) := ∀ S : ℝ, 0 < S → MetricSpace (CompactSubmission.Space p m)
abbrev ChartFamily (p m : ℕ) :=
  ∀ S : ℝ, 0 < S → Cartesian.Space p m → CompactSubmission.Space p m
abbrev TensorFamily (p m : ℕ) :=
  ℝ → Cartesian.Space p m → Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ

def IsFixedPolePoint {p m : ℕ} (o : CompactSubmission.Space p m) : Prop :=
  (o.1 : EuclideanSpace ℝ (Fin (p+2)))=PiLp.single 2 (0 : Fin (p+2)) (1:ℝ) ∧
  (o.2 : EuclideanSpace ℂ (Fin (m+1)))=PiLp.single 2 (0 : Fin (m+1)) (1:ℂ)

def HasCompactFamily {p m : ℕ} (g : MetricFamily p m) (d : DistanceFamily p m) : Prop :=
  (∀ S : ℝ, ∀ hS : 0 < S, CompactSubmission.IsPaperMetric S (g S hS) (d S hS)) ∧
  ∀ S : ℝ, ∀ hS : 0 < S, 16 ≤ S →
    CompactSubmission.HasRicciLower (g S hS) (1/(2*S^2)) ∧
      Real.pi*S ≤ CompactSubmission.diameter (d S hS) ∧
      CompactSubmission.diameter (d S hS) ≤ Real.pi*Real.sqrt (2*((p+2*m+2:ℝ)-1))*S

def HasNormalizedCollapse {p m : ℕ} (g gHat : MetricFamily p m)
    (d dHat : DistanceFamily p m) (V Z : ℝ → ℝ) : Prop :=
  (∀ S : ℝ, ∀ hS : 0 < S,
    CompactSubmission.IsPathMetric (gHat S hS) (dHat S hS) ∧
    CompactSubmission.IsDiameterNormalization (g S hS) (gHat S hS) (d S hS) (dHat S hS) ∧
    CompactSubmission.diameter (dHat S hS)=1 ∧
    V S=CompactSubmission.totalVolume (gHat S hS) ∧
    ∃ htop : (dHat S hS).toUniformSpace.toTopologicalSpace=CompactSubmission.sourceTopology p m,
      Z S=CompactSubmission.intervalGHDistance (dHat S hS) htop) ∧
    Tendsto V atTop (𝓝 0) ∧ Tendsto Z atTop (𝓝 0)

def HasNativePullbacks {p m : ℕ} (g : MetricFamily p m)
    (Φ : ChartFamily p m) (H : TensorFamily p m) : Prop :=
  (∀ S : ℝ, ∀ hS : 0 < S,
    ContMDiff 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) ∞ (Φ S hS) ∧
      ContDiff ℝ ∞ (H S)) ∧
  ∀ S : ℝ, ∀ hS : 0 < S, ∀ q v w : Cartesian.Space p m,
    H S q v w=(g S hS).inner (Φ S hS q)
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) (Φ S hS) q
        ((NormedSpace.fromTangentSpace q).symm v))
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) (Φ S hS) q
        ((NormedSpace.fromTangentSpace q).symm w))

def HasPointedSmoothCharts {p m : ℕ} (o : CompactSubmission.Space p m)
    (Φ : ChartFamily p m) (H : TensorFamily p m) : Prop :=
  (∀ S : ℝ, ∀ hS : 0 < S, Φ S hS 0=o) ∧
  (∀ i : ℕ, ∀ K : Set (Cartesian.Space p m), IsCompact K →
    TendstoUniformlyOn (fun S : ℝ => iteratedFDeriv ℝ i (H S))
      (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) atTop K) ∧
  ∀ U : Set (Cartesian.Space p m), IsOpen U → IsCompact (closure U) →
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S,
      ∃ (W : Set (CompactSubmission.Space p m)) (Ψ : CompactSubmission.Space p m → Cartesian.Space p m),
        IsOpen W ∧
        ContMDiffOn 𝓘(ℝ,Cartesian.Space p m) (CompactSubmission.model p m) ∞ (Φ S hS) U ∧
        ContMDiffOn (CompactSubmission.model p m) 𝓘(ℝ,Cartesian.Space p m) ∞ Ψ W ∧
        Set.MapsTo (Φ S hS) U W ∧ Set.MapsTo Ψ W U ∧
        (∀ x ∈ U, Ψ (Φ S hS x)=x) ∧ (∀ y ∈ W, Φ S hS (Ψ y)=y)

def HasPointedAmbientLimit {p m : ℕ} (d0 : MetricSpace (Cartesian.Space p m))
    (d : DistanceFamily p m) (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) : Prop :=
  (∀ T ε : ℝ, 0 < T → 0 < ε →
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S,
      ∀ x ∈ @Metric.closedBall (Cartesian.Space p m) d0.toPseudoMetricSpace 0 T,
      ∀ y ∈ @Metric.closedBall (Cartesian.Space p m) d0.toPseudoMetricSpace 0 T,
      @dist (CompactSubmission.Space p m) (d S hS).toDist (Φ S hS x) (Φ S hS y) ≤
        (1+ε)*@dist (Cartesian.Space p m) d0.toDist x y ∧
      @dist (Cartesian.Space p m) d0.toDist x y ≤
        (1+ε)*@dist (CompactSubmission.Space p m) (d S hS).toDist (Φ S hS x) (Φ S hS y)) ∧
  ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∀ y : CompactSubmission.Space p m,
      @dist (CompactSubmission.Space p m) (d S hS).toDist o y ≤ T →
      ∃ x : Cartesian.Space p m, @dist (Cartesian.Space p m) d0.toDist 0 x ≤ (1+ε)*T ∧ Φ S hS x=y

def HasGrowingFiniteDistortion {p m : ℕ} (d0 : MetricSpace (Cartesian.Space p m))
    (d : DistanceFamily p m) (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) : Prop :=
  ∀ D : ℝ, 1 < D →
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n, ∀ hS : 0 < (n : ℝ)^32,
      ∃ (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          q=LatticeData.dilatedPoint p n h} ↪ CompactSubmission.Space p m) (a : ℝ),
        0 < a ∧ (∀ x, f x=Φ ((n : ℝ)^32) hS x.val) ∧ (∀ x, (f x).1=o.1) ∧
        ∀ x y, a*@dist (Cartesian.Space p m) d0.toDist x.val y.val ≤
            @dist (CompactSubmission.Space p m) (d ((n : ℝ)^32) hS).toDist (f x) (f y) ∧
          @dist (CompactSubmission.Space p m) (d ((n : ℝ)^32) hS).toDist (f x) (f y) ≤
            D*a*@dist (Cartesian.Space p m) d0.toDist x.val y.val

def FullCompactResult (p m : ℕ) : Prop :=
  ∃ (g0 : SourceMetric p m) (d0 : MetricSpace (Cartesian.Space p m))
    (g gHat : MetricFamily p m) (d dHat : DistanceFamily p m)
    (o : CompactSubmission.Space p m) (Φ : ChartFamily p m) (H : TensorFamily p m) (V Z : ℝ → ℝ),
    Cartesian.IsPaperMetric p m g0 d0 ∧ IsFixedPolePoint o ∧
    HasCompactFamily g d ∧ HasNormalizedCollapse g gHat d dHat V Z ∧
    HasNativePullbacks g Φ H ∧ HasPointedSmoothCharts o Φ H ∧
    HasPointedAmbientLimit d0 d o Φ ∧ HasGrowingFiniteDistortion d0 d o Φ

end
end RicciVerification.PointedSubmission
