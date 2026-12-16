module

public import RicciVerification.SubmissionData
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Concrete Proposition 6.1 data for independent statement review.
The positive metric is required to be the exact intrinsic Grushin metric;
its actual canonical completion and genuine L2 products are used. All
limits are stated through explicit radius-loss common-ambient metrics.
Only this data section, with canonical imports, is copied into Challenge. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.BlowdownSubmission
noncomputable section

/-- Named canonical proof witnesses prevent owner-dependent proof extraction
when this same Data is compiled alone or inlined after the older Data. -/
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
abbrev PositiveSmoothMetric := ContMDiffRiemannianMetric positiveModel ∞ (ℝ × ℝ)
  (fun q : PositiveSpace => TangentSpace positiveModel q)

/-- Exact tensor and intrinsic distance, without an embedding premise. -/
def IsGrushinMetric (g : PositiveSmoothMetric) (d : MetricSpace PositiveSpace) : Prop :=
  letI : RiemannianBundle (fun q : PositiveSpace => TangentSpace positiveModel q) := ⟨g.toRiemannianMetric⟩
  (∀(q : PositiveSpace)(v w : TangentSpace positiveModel q),
    inner ℝ v w=v.1*w.1+(q.1 : ℝ)⁻¹^2*(v.2*w.2)) ∧
  (∀x y,@edist PositiveSpace d.toEDist x y=Manifold.riemannianEDist positiveModel x y) ∧
    d.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace PositiveSpace)

abbrev Completed (d : MetricSpace PositiveSpace) :=
  @UniformSpace.Completion PositiveSpace d.toUniformSpace

def completedMetric (d : MetricSpace PositiveSpace) : MetricSpace (Completed d) :=
  letI : MetricSpace PositiveSpace := d
  letI : PseudoMetricSpace PositiveSpace := d.toPseudoMetricSpace
  letI : PseudoEMetricSpace PositiveSpace := d.toPseudoEMetricSpace
  letI : UniformSpace PositiveSpace := d.toUniformSpace
  inferInstance

def toCompleted (d : MetricSpace PositiveSpace) (q : PositiveSpace) : Completed d :=
  @UniformSpace.Completion.coe' PositiveSpace d.toUniformSpace q

/-- The completed origin: its distance from the radial ray is exactly u. -/
def IsBoundaryOrigin (d : MetricSpace PositiveSpace) (b : Completed d) : Prop :=
  ∀u : positiveRadii,@dist (Completed d) (completedMetric d).toDist (toCompleted d (u,0)) b=(u : ℝ)

abbrev YSpace (d : MetricSpace PositiveSpace) (m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin (2*m)) × Completed d)

def yMetric (d : MetricSpace PositiveSpace) (m : ℕ) : MetricSpace (YSpace d m) :=
  letI : MetricSpace (Completed d) := completedMetric d
  letI : PseudoMetricSpace (Completed d) := (completedMetric d).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Completed d) := (completedMetric d).toPseudoEMetricSpace
  letI : UniformSpace (Completed d) := (completedMetric d).toUniformSpace
  inferInstance

def yDistance (d : MetricSpace PositiveSpace) (m : ℕ) : YSpace d m → YSpace d m → ℝ :=
  @dist (YSpace d m) (yMetric d m).toDist

def atHeight (d : MetricSpace PositiveSpace) (b : Completed d) (m : ℕ) (u : ℝ) : YSpace d m :=
  WithLp.toLp 2 (0,if hu : 0<u then toCompleted d (⟨u,hu⟩,0) else b)

abbrev FlatSpace (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+2))
abbrev InfiniteFlatSpace (p m : ℕ) := EuclideanSpace ℝ (Fin (p+2*m+2))
abbrev RoundSphere (p : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (p+1))) 1
abbrev SphereProductSpace (p m : ℕ) := FlatSpace m × RoundSphere p

def roundPole (p : ℕ) : RoundSphere p :=
  ⟨PiLp.single 2 (⟨0,Nat.zero_lt_succ p⟩ : Fin (p+1)) (1 : ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩

def sphereMark (p m : ℕ) : SphereProductSpace p m := (0,roundPole p)

/-- The intrinsic L2 distance for R^(2m+2) times the round radius-sigma sphere. -/
def sphereDistance (p m : ℕ) (σ : ℝ) (x y : SphereProductSpace p m) : ℝ :=
  Real.sqrt ((dist x.1 y.1)^2+
    (σ*InnerProductGeometry.angle (x.2 : EuclideanSpace ℝ (Fin (p+1)))
      (y.2 : EuclideanSpace ℝ (Fin (p+1))))^2)

/-- Both entire spaces embed isometrically in this ordinary sum metric.
The witness may depend on T and epsilon. -/
def CommonAmbient {X Y : Type*} (dx : X → X → ℝ) (dy : Y → Y → ℝ)
    (x0 : X) (y0 : Y) (T ε : ℝ) : Prop :=
  ∃D : MetricSpace (X ⊕ Y),
    (∀x x',@dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inl x')=dx x x') ∧
    (∀y y',@dist (X ⊕ Y) D.toDist (Sum.inr y) (Sum.inr y')=dy y y') ∧
    @dist (X ⊕ Y) D.toDist (Sum.inl x0) (Sum.inr y0)<ε ∧
    (∀x,dx x0 x<T → ∃y,dy y0 y<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε) ∧
    (∀y,dy y0 y<T → ∃x,dx x0 x<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε)

def AtScale {Y : Type*} {p m : ℕ} (d : MetricSpace (Cartesian.Space p m))
    (dy : Y → Y → ℝ) (R : ℝ) (x0 : Cartesian.Space p m) (y0 : Y) (T ε : ℝ) : Prop :=
  CommonAmbient (fun x y => @dist (Cartesian.Space p m) d.toDist x y/R) dy x0 y0 T ε

def SequenceConverges {Y : Type*} {p m : ℕ} (d : MetricSpace (Cartesian.Space p m))
    (dy : Y → Y → ℝ) (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (y0 : Y) : Prop :=
  ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ i : ℕ in atTop,AtScale d dy (R i) (q i) y0 T ε

def EuclideanEmbedding {X : Type*} (dx : X → X → ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∃f : X → EuclideanSpace ℝ (Fin n),Function.Injective f ∧
    ∀x y,dx x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dx x y

def radialRatio {p m : ℕ} (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (i : ℕ) : ℝ :=
  Real.sqrt (Cartesian.radiusSquared (q i))/R i

def sphereRatio {p m : ℕ} (R : ℕ → ℝ) (q : ℕ → Cartesian.Space p m) (i : ℕ) : ℝ :=
  paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i

/-- Converging ratios determine the whole original sequence. -/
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

/-- ONE strict subsequence is selected before all radii and errors. -/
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

/-- The exact three radial scales in the paper's realization argument. -/
def AllEscapingModelsOccur (p m : ℕ) (d : MetricSpace (Cartesian.Space p m)) : Prop :=
  ∀σ : ℝ,0<σ → ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
    (∀ᶠ R : ℝ in atTop,∀_hR : 0<R,
      AtScale d dist R (radialMark p m (R^((3 : ℝ)/2))) (0 : FlatSpace m) T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀_hR : 0<R,
      AtScale d (sphereDistance p m σ) R (radialMark p m (σ^2*R^2)) (sphereMark p m) T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀_hR : 0<R,
      AtScale d dist R (radialMark p m (R^3)) (0 : InfiniteFlatSpace p m) T ε)

def SourceConvergence (dG : MetricSpace PositiveSpace) (b : Completed dG) (p m : ℕ)
    (d : MetricSpace (Cartesian.Space p m)) : Prop :=
  (∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ R : ℝ in atTop,∀_hR : 0<R,
    AtScale d (yDistance dG m) R 0 (atHeight dG b m 0) T ε) ∧
  RatioConvergence dG b p m d ∧ SubsequenceClassification dG b p m d ∧ AllEscapingModelsOccur p m d

/-- Fix the canonical smooth model witness by name so independent compilation
and inlining use the same proof-valued parameter. This adds no assumption. -/
theorem sourceManifoldOne (p m : ℕ) :
    IsManifold 𝓘(ℝ,Cartesian.Space p m) 1 (Cartesian.Space p m) := inferInstance

/-- The full source smooth-metric type, with its canonical model witness fixed. -/
abbrev SourceSmoothMetric (p m : ℕ) :=
  letI : IsManifold 𝓘(ℝ,Cartesian.Space p m) 1 (Cartesian.Space p m) :=
    sourceManifoldOne p m
  ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p m) ∞ (Cartesian.Space p m)
    (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ,Cartesian.Space p m) q)

/-- Full source Proposition 6.1 in the explicit common-ambient sense.
The one absolute distortion precedes all dimensions and sphere radii.
No embedding or convergence conclusion is supplied as an assumption. -/
def FullResult : Prop :=
  ∃C : ℝ,1≤C ∧ ∃(gG : PositiveSmoothMetric)(dG : MetricSpace PositiveSpace),
    IsGrushinMetric gG dG ∧ ∃b : Completed dG,IsBoundaryOrigin dG b ∧
    (∀m : ℕ,EuclideanEmbedding (yDistance dG m) (2*m+3) C) ∧
    (∀(p m : ℕ),p≠0 → ∀σ : ℝ,0<σ → EuclideanEmbedding (sphereDistance p m σ) (p+2*m+3) C) ∧
    (∀n : ℕ,EuclideanEmbedding (@dist (EuclideanSpace ℝ (Fin n)) inferInstance) n C) ∧
    (∀(p m : ℕ),p≠0 → ∀(g : SourceSmoothMetric p m) (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → SourceConvergence dG b p m d)

end
end RicciVerification.BlowdownSubmission

#print axioms RicciVerification.BlowdownSubmission.positiveRadii
#print axioms RicciVerification.BlowdownSubmission.PositiveSpace
#print axioms RicciVerification.BlowdownSubmission.positiveModel
#print axioms RicciVerification.BlowdownSubmission.PositiveSmoothMetric
#print axioms RicciVerification.BlowdownSubmission.IsGrushinMetric
#print axioms RicciVerification.BlowdownSubmission.Completed
#print axioms RicciVerification.BlowdownSubmission.completedMetric
#print axioms RicciVerification.BlowdownSubmission.toCompleted
#print axioms RicciVerification.BlowdownSubmission.IsBoundaryOrigin
#print axioms RicciVerification.BlowdownSubmission.YSpace
#print axioms RicciVerification.BlowdownSubmission.yMetric
#print axioms RicciVerification.BlowdownSubmission.yDistance
#print axioms RicciVerification.BlowdownSubmission.atHeight
#print axioms RicciVerification.BlowdownSubmission.FlatSpace
#print axioms RicciVerification.BlowdownSubmission.InfiniteFlatSpace
#print axioms RicciVerification.BlowdownSubmission.RoundSphere
#print axioms RicciVerification.BlowdownSubmission.SphereProductSpace
#print axioms RicciVerification.BlowdownSubmission.roundPole
#print axioms RicciVerification.BlowdownSubmission.sphereMark
#print axioms RicciVerification.BlowdownSubmission.sphereDistance
#print axioms RicciVerification.BlowdownSubmission.CommonAmbient
#print axioms RicciVerification.BlowdownSubmission.AtScale
#print axioms RicciVerification.BlowdownSubmission.SequenceConverges
#print axioms RicciVerification.BlowdownSubmission.EuclideanEmbedding
#print axioms RicciVerification.BlowdownSubmission.radialRatio
#print axioms RicciVerification.BlowdownSubmission.sphereRatio
#print axioms RicciVerification.BlowdownSubmission.RatioConvergence
#print axioms RicciVerification.BlowdownSubmission.SubsequenceClassification
#print axioms RicciVerification.BlowdownSubmission.radialMark
#print axioms RicciVerification.BlowdownSubmission.AllEscapingModelsOccur
#print axioms RicciVerification.BlowdownSubmission.SourceConvergence
#print axioms RicciVerification.BlowdownSubmission.FullResult

#print axioms RicciVerification.BlowdownSubmission.sourceManifoldOne
#print axioms RicciVerification.BlowdownSubmission.SourceSmoothMetric

#print axioms RicciVerification.BlowdownSubmission.realContinuousAdd
#print axioms RicciVerification.BlowdownSubmission.realSmulComm
#print axioms RicciVerification.BlowdownSubmission.realContinuousConstSMul
#print axioms RicciVerification.BlowdownSubmission.twoAtLeastTwo
#print axioms RicciVerification.BlowdownSubmission.threeAtLeastTwo
#print axioms RicciVerification.BlowdownSubmission.successorNeZero
