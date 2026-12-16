module

public import RicciVerification.PolarSpatialDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! True ambient spatial small-cell control away from the pole. The
normalization uses the actual paper angular weight. The radial and angular
paths are actual source paths; both polar radii are explicitly positive.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace RicciVerification.Cartesian
noncomputable section

 theorem polarSpatialWeight_le_one (r : ℝ) : polarSpatialWeight r≤1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · dsimp [paperU]
    nlinarith only [sq_nonneg r]
  · norm_num

 def farSpatialConstant (p : ℕ) : ℝ := 1+2*Real.pi*(p+2 : ℝ)

 theorem far_spatial_cell_distance_le {p m : ℕ} (hp : p≠0) {r0 E : ℝ}
    (hr0 : 0≤r0) (hE : 0≤E) (u v : Fin (p+1) → ℝ) (h : GroupCoordinates m)
    (hu : 0<Real.sqrt (radiusSquared (u,h))) (hv : 0<Real.sqrt (radiusSquared (v,h)))
    (hfar : r0≤2*Real.sqrt (radiusSquared (v,h)))
    (hrad : |Real.sqrt (radiusSquared (u,h))-Real.sqrt (radiusSquared (v,h))|≤E)
    (hcoords : ∀i,polarSpatialWeight r0*|u i-v i|≤E) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (v,h)≤farSpatialConstant p*E := by
  let r := Real.sqrt (radiusSquared (u,h))
  let s := Real.sqrt (radiusSquared (v,h))
  let D := ‖(spatialCoordinates p).symm u-(spatialCoordinates p).symm v‖
  let d := |r-s|
  have hD : 0≤D := norm_nonneg _
  have hd : 0≤d := abs_nonneg _
  have hweight : polarSpatialWeight s≤4*polarSpatialWeight r0 := by
    simpa only [show (2 : ℝ)^2=4 by norm_num] using
      polarSpatialWeight_le_scaled hv.le hr0 (by norm_num : (1:ℝ)≤2) hfar
  have hnorm : polarSpatialWeight r0*D≤(p+1 : ℝ)*E := by
    have he := Blowdown.spatialEuclidean_norm_le_sum_abs (u-v)
    rw [map_sub] at he
    calc
      _ ≤ polarSpatialWeight r0*(∑i,|u i-v i|) :=
        mul_le_mul_of_nonneg_left he (polarSpatialWeight_pos r0).le
      _ = ∑i,polarSpatialWeight r0*|u i-v i| := by rw [Finset.mul_sum]
      _ ≤ ∑_i : Fin (p+1),E := Finset.sum_le_sum fun i _ => hcoords i
      _ = _ := by simp
  have hradw : polarSpatialWeight r0*d≤E :=
    (mul_le_mul_of_nonneg_right (polarSpatialWeight_le_one r0) hd).trans (by simpa only [one_mul] using hrad)
  have hsum : polarSpatialWeight r0*(D+d)≤(p+2 : ℝ)*E := by
    nlinarith only [hnorm,hradw]
  have hangular : polarSpatialWeight s*(D+d)≤4*(p+2 : ℝ)*E := by
    have h1 := mul_le_mul_of_nonneg_right hweight (add_nonneg hD hd)
    have h2 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤4)
    nlinarith only [h1,h2]
  have hactual := Blowdown.spatial_distance_le_polar hp u v h hu hv
  change _≤d+(Real.pi/2)*polarSpatialWeight s*(D+d) at hactual
  calc
    _ ≤ d+(Real.pi/2)*(polarSpatialWeight s*(D+d)) := by simpa only [mul_assoc] using hactual
    _ ≤ E+(Real.pi/2)*(4*(p+2 : ℝ)*E) := add_le_add hrad
      (mul_le_mul_of_nonneg_left hangular (by positivity : 0≤Real.pi/2))
    _ = farSpatialConstant p*E := by dsimp [farSpatialConstant];ring

#print axioms polarSpatialWeight_le_one
#print axioms far_spatial_cell_distance_le
end
end RicciVerification.Cartesian
