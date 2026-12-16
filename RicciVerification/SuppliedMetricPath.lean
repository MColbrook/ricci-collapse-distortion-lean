module

public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-! Path length with an explicitly supplied smooth metric. Canonical manifold
velocity and nonnegative integration are reused from the pinned Mathlib and
Tau Ceti libraries, Apache-2.0. Competing metrics are never selected by a
shared ambient norm instance. No completeness or convergence is assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual canonical path length for the given metric, including infinite lengths. -/
def suppliedPathELength
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

/-- Exact length integral in the supplied tensor. This identity does not
require regularity of γ; the canonical derivative convention is retained. -/
theorem suppliedPathELength_eq_lintegral_sqrt_inner
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (a b : ℝ) :
    suppliedPathELength g γ a b =
      ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  unfold suppliedPathELength
  rw [TauCeti.Manifold.pathELength_eq_setLIntegral_enorm_curveVelocity_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  change ‖curveVelocity I γ t‖ₑ = ENNReal.ofReal (Real.sqrt
    (g.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
  rw [←ofReal_norm,←g.norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- A tensor comparison only along the actual curve gives its true length
comparison, for any nonnegative factor and including infinite lengths. -/
theorem suppliedPathELength_le_of_inner_le
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (a b C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a b, ∀ v : TangentSpace I (γ t),
      g1.inner (γ t) v v ≤ C ^ 2 * g0.inner (γ t) v v) :
    suppliedPathELength g1 γ a b ≤ ENNReal.ofReal C * suppliedPathELength g0 γ a b := by
  rw [suppliedPathELength_eq_lintegral_sqrt_inner,
    suppliedPathELength_eq_lintegral_sqrt_inner,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  rw [←ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    Real.sqrt (g1.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) ≤
        Real.sqrt (C ^ 2 * g0.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) :=
      Real.sqrt_le_sqrt (h t ht _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]

/-- The canonical actual intrinsic distance is bounded by the supplied
length of any C1 path with the given endpoints. -/
theorem intrinsicEDist_le_suppliedPathELength
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {γ : ℝ → M} {a b : ℝ} {x y : M}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hx : γ a = x) (hy : γ b = y) (hab : a ≤ b) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
      Manifold.riemannianEDist I x y) ≤ suppliedPathELength g γ a b := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength hγ hx hy hab

#print axioms suppliedPathELength_eq_lintegral_sqrt_inner
#print axioms suppliedPathELength_le_of_inner_le
#print axioms intrinsicEDist_le_suppliedPathELength
end
end RicciVerification.Geometry