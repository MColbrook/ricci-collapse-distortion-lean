module

public import RicciVerification.MovingPolarCoordinates
public import RicciVerification.FullRescaledSmoothMetric
public import RicciVerification.SphereProductNative

/-! Native metric bridge for actual moving polar maps. The energy below
is identified with the genuine pulled-back scaled source metric through
its actual mfderiv. Subsequent inequalities therefore concern actual
Riemannian tangent norms, rather than a replacement tensor definition. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance polarNativeSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def movingPolarEnergy {p m : ℕ} (r R : ℝ) (q : SphereProductSpace p m)
    (v w : TangentSpace (sphereProductModel p m) q) : ℝ :=
    movingTensor m r R ((flatCoordinates m).symm q.1)
      ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
      ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))+
    (paperF (Reduced.radial (movingSphereBase m r R q.1))/R)^2*Cartesian.roundBilinearForm q.2 v.2 w.2

 theorem movingPolarMap_rescaled_inner {p m : ℕ} {r R : ℝ} (hR : 0<R)
    (q : SphereProductSpace p m) (hr : 0<Reduced.radial (movingSphereBase m r R q.1))
    (v w : TangentSpace (sphereProductModel p m) q) :
    (fullRescaledRiemannianMetric p m hR).inner (movingPolarMap p m r R q)
      (mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q v)
      (mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q w)=
      movingPolarEnergy r R q v w := by
  rw [fullRescaledRiemannianMetric_inner]
  change R⁻¹^2*Cartesian.metricTensor (movingPolarMap p m r R q)
    (mvfderiv (sphereProductModel p m) (movingPolarMap p m r R) q v)
    (mvfderiv (sphereProductModel p m) (movingPolarMap p m r R) q w)=_
  exact movingPolarMap_metric_pairing hR.ne' q hr v w

 theorem movingPolarEnergy_factor_of_base_sphere {p m : ℕ} {r R σ C : ℝ}
    (hσ : 0<σ) (q : SphereProductSpace p m)
    (hbase : ∀u : Reduced.Space m,
      movingTensor m r R ((flatCoordinates m).symm q.1) u u≤C ^ 2*flatTensor m u u ∧
      flatTensor m u u≤C ^ 2*movingTensor m r R ((flatCoordinates m).symm q.1) u u)
    (hsphere : (paperF (Reduced.radial (movingSphereBase m r R q.1))/R)^2≤C ^ 2*σ^2 ∧
      σ^2≤C ^ 2*(paperF (Reduced.radial (movingSphereBase m r R q.1))/R)^2)
    (v : TangentSpace (sphereProductModel p m) q) :
    movingPolarEnergy r R q v v≤C ^ 2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤C ^ 2*movingPolarEnergy r R q v v := by
  have hb := hbase ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
  have hs : 0≤Cartesian.roundBilinearForm q.2 v.2 v.2 := by
    by_cases h2 : v.2=0
    · rw [h2,map_zero]
    · exact (Cartesian.roundBilinearForm_positive q.2 v.2 h2).le
  have hu := mul_le_mul_of_nonneg_right hsphere.1 hs
  have hl := mul_le_mul_of_nonneg_right hsphere.2 hs
  rw [sphereProductMetric_flat_inner hσ]
  unfold movingPolarEnergy
  constructor <;> nlinarith only [hb.1,hb.2,hu,hl]

 theorem movingPolarMap_native_norm_bounds {p m : ℕ} {r R σ C : ℝ}
    (hR : 0<R) (hσ : 0<σ) (hC : 0≤C) (q : SphereProductSpace p m)
    (hr : 0<Reduced.radial (movingSphereBase m r R q.1))
    (hbound : ∀v : TangentSpace (sphereProductModel p m) q,
      movingPolarEnergy r R q v v≤C ^ 2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤C ^ 2*movingPolarEnergy r R q v v) :
    letI := sphereProductRiemannianBundle p m σ hσ
    letI := fullRescaledRiemannianBundle p m hR
    ∀v : TangentSpace (sphereProductModel p m) q,
      ‖mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q v‖≤C*‖v‖ ∧
      ‖v‖≤C*‖mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q v‖ := by
  letI := sphereProductRiemannianBundle p m σ hσ
  letI := fullRescaledRiemannianBundle p m hR
  intro v
  have hs : (sphereProductMetric p m σ hσ).inner q v v=‖v‖^2 := real_inner_self_eq_norm_sq v
  have ht : movingPolarEnergy r R q v v=
      ‖mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q v‖^2 := by
    rw [←movingPolarMap_rescaled_inner (r := r) hR q hr]
    exact real_inner_self_eq_norm_sq
      (mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R) q v)
  have hb := hbound v
  rw [hs,ht] at hb
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.2

#print axioms movingPolarMap_rescaled_inner
#print axioms movingPolarEnergy_factor_of_base_sphere
#print axioms movingPolarMap_native_norm_bounds
end
end RicciVerification.Blowdown