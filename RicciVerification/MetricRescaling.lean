module

public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicitly supplied smooth metrics under positive constant rescaling.
The LC/Ricci and intrinsic-distance results are reused from the exact pinned
Tau Ceti dependency (The Tau Ceti contributors, Apache-2.0). These adapters
keep the metric object visible and convert the tensor lower bound as needed
for diameter normalization in the source compact propositions. -/
@[expose] public section
open Bundle Manifold TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace RicciVerification.MetricScaling
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

def rescale (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  g.rescale (fun _ => c) contMDiff_const (fun _ => hc)

def intrinsicEDist (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  riemannianEDist I x y

@[simp] theorem rescale_inner {c : ℝ} (hc : 0 < c) (x : M)
    (u v : TangentSpace I x) :
    (rescale g c hc).inner x u v = c * g.inner x u v := by
  exact g.rescale_inner _ _ _ x u v

/-- The actual bundled `(0,2)` Ricci tensor is unchanged. -/
theorem rescale_ricciTensor {c : ℝ} (hc : 0 < c) (x : M) :
    (rescale g c hc).ricciTensor x = g.ricciTensor x := by
  rw [ContMDiffRiemannianMetric.ricciTensor_def, ContMDiffRiemannianMetric.ricciTensor_def]
  exact g.ricciTensor_leviCivitaConnection_rescale_const hc x

/-- Quantitative lower bounds for the actual Ricci tensor transform by `1/c`. -/
theorem rescale_ricci_lower {c lower : ℝ} (hc : 0 < c)
    (hRic : ∀ x (u : TangentSpace I x), lower * g.inner x u u ≤ g.ricciTensor x u u) :
    ∀ x (u : TangentSpace I x),
      (lower / c) * (rescale g c hc).inner x u u ≤ (rescale g c hc).ricciTensor x u u := by
  intro x u
  rw [rescale_inner, rescale_ricciTensor]
  have he : (lower / c) * (c * g.inner x u u) = lower * g.inner x u u := by
    field_simp [hc.ne']
  rw [he]
  exact hRic x u

/-- Squaring a positive length scale multiplies every actual intrinsic
extended distance by that length scale; infinite distances are included. -/
theorem intrinsicEDist_rescale_sq {c : ℝ} (hc : 0 < c) (x y : M) :
    intrinsicEDist (rescale g (c^2) (sq_pos_of_pos hc)) x y =
      ENNReal.ofReal c * intrinsicEDist g x y := by
  have h := g.riemannianEDist_rescale_const_sq hc x y
  rw [ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq,
    ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq] at h
  exact h

/-- Rescaling by `c>0` scales actual intrinsic distance by `sqrt c`. -/
theorem intrinsicEDist_rescale {c : ℝ} (hc : 0 < c) (x y : M) :
    intrinsicEDist (rescale g c hc) x y =
      ENNReal.ofReal (Real.sqrt c) * intrinsicEDist g x y := by
  have h := intrinsicEDist_rescale_sq g (Real.sqrt_pos.mpr hc) x y
  simpa only [Real.sq_sqrt hc.le] using h

end
end RicciVerification.MetricScaling
