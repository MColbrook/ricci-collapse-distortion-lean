module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Explicit pointed metric approximations, using supplied actual ordinary
metrics. The distortion is tested on B_T of the source; target coverage is
required on B_(T-epsilon), with preimages inside the same source B_T.
These are the standard radius-loss epsilon approximations for a pointed
limit. This definition does not assume properness or any convergence
criterion; a concrete application must establish its full quantifiers. -/
@[expose] public section

namespace RicciVerification.Geometry

/-- A pointed epsilon approximation at radius T in the supplied metrics. -/
def IsPointedMetricApproximation {X Y : Type*} (dX : MetricSpace X) (dY : MetricSpace Y)
    (oX : X) (oY : Y) (f : X → Y) (T ε : ℝ) : Prop :=
  f oX=oY ∧
  (∀x y : X,
    @dist X dX.toDist oX x<T → @dist X dX.toDist oX y<T →
      |@dist Y dY.toDist (f x) (f y)-@dist X dX.toDist x y|<ε) ∧
  (∀y : Y,@dist Y dY.toDist oY y<T-ε →
    ∃x : X,@dist X dX.toDist oX x<T ∧ @dist Y dY.toDist (f x) y<ε)

/-- All positive scales tend to the pointed metric target by actual
radius-loss epsilon approximations. The scale threshold precedes every
point and map; the real atTop filter is nontrivial. -/
def HasPositiveScalePointedMetricLimit {X Y : Type*}
    (dX : ∀R : ℝ,0<R → MetricSpace X) (dY : MetricSpace Y) (oX : X) (oY : Y) : Prop :=
  ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
    ∀ᶠ R : ℝ in Filter.atTop,∀hR : 0<R,
      ∃f : X → Y,IsPointedMetricApproximation (dX R hR) dY oX oY f T ε

end RicciVerification.Geometry
