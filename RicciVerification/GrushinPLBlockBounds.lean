module

public import RicciVerification.GrushinPLBlockMap
public import RicciVerification.GrushinLBlockBilipschitz

/-! Absolute distance bounds for the new piecewise affine block reference.
The displayed ambient formulas are globally Lipschitz, including across all
interfaces. Thus the inverse estimate on the nonconvex L needs no unstated
convexity argument. Coordinate-to-L2 estimates reuse the explicitly proved
helpers in GrushinLBlockBilipschitz (this project). -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

theorem plBend_coordinate_difference {u v t s D : ℝ} (hD : 0≤D)
    (hu : |u-v|≤D) (ht : |t-s|≤D) :
    |plBendY u t-plBendY v s|≤5*D ∧ |plBendZ u t-plBendZ v s|≤2*D := by
  have hminus : |(7-t)-(7-s)|≤D := by
    simpa only [show (7-t)-(7-s)=-(t-s) by ring,abs_neg] using ht
  have hmin0 : |min (7-t) (7/2)-min (7-s) (7/2)|≤D :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le hminus (by simpa using hD))
  have hmin1 : |min t (7/2)-min s (7/2)|≤D :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le ht (by simpa using hD))
  have hhalf := plWarp_difference hD hu (show |(7/2 : ℝ)-7/2|≤D by simpa using hD)
  have hcut := plWarp_difference hD hu hmin0
  refine ⟨?_,plWarp_difference hD hu hmin1⟩
  have hid : plBendY u t-plBendY v s=(u-v)+(plWarp u (7/2)-plWarp v (7/2))-
      (plWarp u (min (7-t) (7/2))-plWarp v (min (7-s) (7/2))) := by
    unfold plBendY
    ring
  rw [hid]
  have h1 := abs_sub ((u-v)+(plWarp u (7/2)-plWarp v (7/2)))
    (plWarp u (min (7-t) (7/2))-plWarp v (min (7-s) (7/2)))
  have h2 := abs_add_le (u-v) (plWarp u (7/2)-plWarp v (7/2))
  linarith

theorem plUnbend_coordinate_difference {y z y' z' D : ℝ} (hD : 0≤D)
    (hy : |y-y'|≤D) (hz : |z-z'|≤D) :
    |unbendA y z-unbendA y' z'|≤D ∧ |plUnbendS y z-plUnbendS y' z'|≤14*D := by
  have hZ : |(7/2-z)-(7/2-z')|≤D := by
    simpa only [show (7/2-z)-(7/2-z')=-(z-z') by ring,abs_neg] using hz
  have hY : |(7/2-y)-(7/2-y')|≤D := by
    simpa only [show (7/2-y)-(7/2-y')=-(y-y') by ring,abs_neg] using hy
  have hA : |unbendA y z-unbendA y' z'|≤D :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le hy hZ)
  have h1 := plUnwarp_difference hD hA hz
  have h2 := plUnwarp_difference hD hA hY
  refine ⟨hA,?_⟩
  have hid : plUnbendS y z-plUnbendS y' z'=
      (plUnwarp (unbendA y z) z-plUnwarp (unbendA y' z') z')-
      (plUnwarp (unbendA y z) (7/2-y)-plUnwarp (unbendA y' z') (7/2-y')) := by
    unfold plUnbendS
    ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

/-- The actual ambient forward formula is globally 8-Lipschitz in L2. -/
theorem plLBend_dist_le (x y : ThreeSpace) :
    dist (plLBend x) (plLBend y)≤8*dist x y := by
  have h := plBend_coordinate_difference (dist_nonneg : 0≤dist x y)
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (plLBend x) (plLBend y)
  change dist (plLBend x) (plLBend y)≤|x 0-y 0|+
    |plBendY (x 1) (x 2)-plBendY (y 1) (y 2)|+
    |plBendZ (x 1) (x 2)-plBendZ (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0]

/-- The actual ambient inverse formula is globally 16-Lipschitz in L2. -/
theorem plLUnbend_dist_le (x y : ThreeSpace) :
    dist (plLUnbend x) (plLUnbend y)≤16*dist x y := by
  have h := plUnbend_coordinate_difference (dist_nonneg : 0≤dist x y)
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (plLUnbend x) (plLUnbend y)
  change dist (plLUnbend x) (plLUnbend y)≤|x 0-y 0|+
    |unbendA (x 1) (x 2)-unbendA (y 1) (y 2)|+
    |plUnbendS (x 1) (x 2)-plUnbendS (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0]

/-- Both bounds on the genuine source-block homeomorphism, with all faces. -/
theorem plLBlockHomeomorph_dist_bounds (x y : iBlock) :
    dist (plLBlockHomeomorph x) (plLBlockHomeomorph y)≤8*dist x y ∧
      dist x y≤16*dist (plLBlockHomeomorph x) (plLBlockHomeomorph y) := by
  change dist (plLBend x) (plLBend y)≤8*dist (x : ThreeSpace) (y : ThreeSpace) ∧
    dist (x : ThreeSpace) (y : ThreeSpace)≤16*dist (plLBend x) (plLBend y)
  refine ⟨plLBend_dist_le _ _,?_⟩
  simpa only [plLUnbend_plLBend x.property,plLUnbend_plLBend y.property]
    using plLUnbend_dist_le (plLBend x) (plLBend y)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plBend_coordinate_difference
#print axioms RicciVerification.Grushin.Wu.plUnbend_coordinate_difference
#print axioms RicciVerification.Grushin.Wu.plLBend_dist_le
#print axioms RicciVerification.Grushin.Wu.plLUnbend_dist_le
#print axioms RicciVerification.Grushin.Wu.plLBlockHomeomorph_dist_bounds