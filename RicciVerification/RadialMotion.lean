module

public import RicciVerification.RadialTransform
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual radial movement costs and the uniform two-delta error of the
singular-region truncation. Radial rays have genuine source speed one;
their ambient distance bound follows from the canonical Riemannian curve
comparison, not from an assigned coordinate distance. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def radialRay {m : ℕ} (h : HeisenbergCoordinates m) (r : ℝ) : Reduced.Space m := ((fun _ => r),h)

 theorem radialRay_contDiff {m : ℕ} (h : HeisenbergCoordinates m) : ContDiff ℝ 1 (radialRay h) :=
    (contDiff_pi.mpr (fun _ : Fin (0+1) => contDiff_id)).prodMk contDiff_const

 theorem radialRay_hasDerivAt {m : ℕ} (h : HeisenbergCoordinates m) (r : ℝ) :
    HasDerivAt (radialRay h) ((fun _ => (1 : ℝ)),0) r :=
    (hasDerivAt_pi.mpr (fun _ : Fin (0+1) => hasDerivAt_id r)).prodMk (hasDerivAt_const r h)

 theorem radialRay_dist_le {m : ℕ} (h : HeisenbergCoordinates m) (r s : ℝ) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist (radialRay h r) (radialRay h s)≤|r-s| := by
  letI := Cartesian.cartesianRiemannianBundle 0 m
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  letI : EDist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) := Cartesian.cartesianMetricSpace_isRiemannian 0 m
  have hL : LipschitzOnWith 1 (radialRay h) Set.univ := by
    apply TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      (I := 𝓘(ℝ,Reduced.Space m)) Set.ordConnected_univ
    · intro t _
      exact (radialRay_contDiff h).contMDiff t
    · intro t _
      change ‖curveVelocity 𝓘(ℝ,Reduced.Space m) (radialRay h) t‖≤(1 : ℝ)
      rw [Cartesian.tangent_norm_eq_sqrt_tensor,curveVelocity_eq_deriv]
      change Real.sqrt (Cartesian.metricTensor (radialRay h t) (deriv (radialRay h) t) (deriv (radialRay h) t))≤1
      rw [(radialRay_hasDerivAt h t).deriv,Reduced.metricTensor_apply]
      simp [Reduced.radial,heisTheta]
  have hG : LipschitzWith 1 (radialRay h) := fun x y => hL (Set.mem_univ x) (Set.mem_univ y)
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using hG.dist_le_mul r s

 theorem radialRay_radial {m : ℕ} (q : Reduced.Space m) : radialRay q.2 (Reduced.radial q)=q := by
  apply Prod.ext
  · funext i
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
    simp only [radialRay,Reduced.radial,hi]
  · rfl

/-- Pushing a nonnegative point to radius max(delta,r) costs at most delta. -/
 theorem radialClamp_moves_le {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (q : Reduced.Space m)
    (hq : 0≤Reduced.radial q) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist q (radialClamp δ q)≤δ := by
  have h := radialRay_dist_le q.2 (Reduced.radial q) (max δ |Reduced.radial q|)
  rw [radialRay_radial] at h
  change @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist q (radialClamp δ q)≤_ at h
  apply h.trans
  rw [abs_of_nonneg hq]
  by_cases hr : Reduced.radial q≤δ
  · rw [max_eq_left hr,abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith
  · rw [max_eq_right (not_le.mp hr).le,sub_self,abs_zero]
    exact hδ.le

/-- Actual two-point truncation error, uniformly including the singular boundary. -/
 theorem radialClamp_pair_error {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (x y : Reduced.Space m)
    (hx : 0≤Reduced.radial x) (hy : 0≤Reduced.radial y) :
    |@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist (radialClamp δ x) (radialClamp δ y)-
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y|≤2*δ := by
  have hupper := radialClamp_dist_le hδ x y
  have hmx := radialClamp_moves_le hδ x hx
  have hmy := radialClamp_moves_le hδ y hy
  have h1 := @dist_triangle (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
    x (radialClamp δ x) y
  have h2 := @dist_triangle (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
    (radialClamp δ x) (radialClamp δ y) y
  rw [@dist_comm (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
    (radialClamp δ y) y] at h2
  rw [abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith only [hmx,hmy,h1,h2]

#print axioms radialRay_dist_le
#print axioms radialRay_radial
#print axioms radialClamp_moves_le
#print axioms radialClamp_pair_error

end
end RicciVerification.Blowdown