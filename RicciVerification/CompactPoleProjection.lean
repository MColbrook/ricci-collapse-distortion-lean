module

public import RicciVerification.CompactHeightBound
public import RicciVerification.CompactMeridianLipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A global ambient pole-projection estimate for the actual compact
metric. It supplies positive separation of equatorial configurations for
the lower collapse rate, without an assumed band distance comparison.
-/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

theorem compactU_le_four_square {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (q : Manifold p m) :
    compactU S (inclusion q) ≤ 4*S^2 := by
  have htail := pole_height_sq_add_tail_norm_sq q.1
  have htn : ‖poleTail p (q.1 : PoleAmbient p)‖^2 ≤ 1 := by
    nlinarith [sq_nonneg ((q.1 : PoleAmbient p) 0)]
  have hmul := mul_le_mul_of_nonneg_left htn (sq_nonneg S)
  change 1 + latitudeSquared S (inclusion q) ≤ _
  rw [latitudeSquared_eq_tail_norm]
  change 1+S^2*‖poleTail p (q.1 : PoleAmbient p)‖^2 ≤ _
  nlinarith

theorem pole_weight_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (q : Manifold p m) :
    S/2 ≤ S^2*D S (inclusion q) := by
  have hs : 0 < S := by linarith
  have hU := compactU_pos S (inclusion q)
  have hu := compactU_le_four_square hS q
  have hsqrt : Real.sqrt (compactU S (inclusion q)) ≤ 2*S := by
    nlinarith [Real.sq_sqrt hU.le, Real.sqrt_nonneg (compactU S (inclusion q))]
  have hb := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ S/2)
  rw [D_eq_inv_sqrt]
  have he : S^2*(1/Real.sqrt (compactU S (inclusion q))) =
      S^2/Real.sqrt (compactU S (inclusion q)) := by ring
  rw [he]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hU)).mpr
  nlinarith

theorem pole_ambient_tensor_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (v : Ambient p m) :
    (S/2)*inner ℝ v.1 v.1 ≤ tensor S (inclusion q) v v := by
  have hs : 0 < S := by linarith
  have hb := mul_le_mul_of_nonneg_right (pole_weight_lower hS q) (real_inner_self_nonneg : 0 ≤ inner ℝ v.1 v.1)
  have hk : 0 ≤ (S^4*K S (inclusion q))*(v.1 0*v.1 0) :=
    mul_nonneg (mul_nonneg (by positivity) (K_pos S _).le) (mul_self_nonneg _)
  have hh : 0 ≤ αSquared S (inclusion q)*
      inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) v) :=
    mul_nonneg (αSquared_pos hs _).le real_inner_self_nonneg
  have hz : 0 ≤ βSquared S (inclusion q)*(η (inclusion q) v*η (inclusion q) v) :=
    mul_nonneg (βSquared_pos hs _).le (mul_self_nonneg _)
  rw [tensor_decomposition]
  linarith

theorem pole_metric_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (u : TangentSpace (model p m) q) :
    (S/2)*inner ℝ (mvfderiv (model p m) inclusion q u).1
        (mvfderiv (model p m) inclusion q u).1 ≤
      (riemannianMetric p m S (by linarith)).inner q u u := by
  rw [riemannianMetric_inner]
  exact pole_ambient_tensor_lower hS q _

def scaledPoleProjection {p m : ℕ} (S : ℝ) (q : Manifold p m) : PoleAmbient p :=
  Real.sqrt (S/2) • (inclusion q).1

theorem scaledPoleProjection_contMDiff (p m : ℕ) (S : ℝ) :
    ContMDiff (model p m) 𝓘(ℝ, PoleAmbient p) ∞ (@scaledPoleProjection p m S) := by
  change ContMDiff (model p m) 𝓘(ℝ, PoleAmbient p) ∞
    (((Real.sqrt (S/2)) • (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))) ∘ inclusion)
  exact (ContinuousLinearMap.contDiff _).contMDiff.comp (inclusion_contMDiff p m)

theorem scaledPoleProjection_mvfderiv {p m : ℕ} (S : ℝ) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    mvfderiv (model p m) (scaledPoleProjection S) q u =
      Real.sqrt (S/2) • (mvfderiv (model p m) inclusion q u).1 := by
  change mvfderiv (model p m)
    ((((Real.sqrt (S/2)) • (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))) :
      Ambient p m →L[ℝ] PoleAmbient p) ∘ inclusion) q u = _
  rw [ContinuousLinearMap.mvfderiv_comp_apply _
    ((inclusion_contMDiff p m).mdifferentiableAt (by simp)) u]
  rfl

/-- The actual smooth ambient pole projection has the required Lipschitz
bound for the constructed Riemannian path metric at all points. -/
theorem scaledPoleProjection_lipschitz {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    LipschitzWith 1 (@scaledPoleProjection p m S) := by
  have hs : 0 < S := by linarith
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hs
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) := pathMetricSpace_isRiemannian p m S hs
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((scaledPoleProjection_contMDiff p m S).of_le (by simp)) one_ne_zero
  intro q u
  simp only [NNReal.coe_one, one_mul]
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv (model p m) (scaledPoleProjection S) q u‖ ≤ ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scaledPoleProjection_mvfderiv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ S/2)]
  simpa only [real_inner_self_eq_norm_sq, (riemannianMetric p m S hs).norm_sq] using pole_metric_lower hS q u

/-- Actual source ambient separation from a global smooth projection. -/
theorem pole_chord_distance_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (x y : Manifold p m) :
    Real.sqrt (S/2)*‖(x.1 : PoleAmbient p)-(y.1 : PoleAmbient p)‖ ≤
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y := by
  have hs : 0 < S := by linarith
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  have h := (scaledPoleProjection_lipschitz (p := p) (m := m) hS).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
  change ‖Real.sqrt (S/2) • (x.1 : PoleAmbient p) -
      Real.sqrt (S/2) • (y.1 : PoleAmbient p)‖ ≤ _ at h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

#print axioms compactU_le_four_square
#print axioms pole_metric_lower
#print axioms scaledPoleProjection_lipschitz
#print axioms pole_chord_distance_lower

end
end RicciVerification.Compact
