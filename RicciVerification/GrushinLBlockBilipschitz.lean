module

public import RicciVerification.GrushinBendBounds

/-! Genuine L2 metric estimates for the actual explicit I/L block homeomorphism.
Forward constant 8 and inverse constant 212 are absolute and refer to literal
Euclidean R^3, including every boundary point of the exact source blocks.
No unknown finite extension is assumed in these estimates. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual L2 distance dominates each coordinate displacement. -/
theorem coordinate_abs_sub_le_dist (x y : ThreeSpace) (j : Fin 3) :
    |x j-y j|≤dist x y := by
  simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) j

/-- The actual L2 distance is bounded by the coordinate L1 sum. -/
theorem dist_le_coordinate_abs_sum (x y : ThreeSpace) :
    dist x y≤|x 0-y 0|+|x 1-y 1|+|x 2-y 2| := by
  rw [dist_eq_norm]
  have he := EuclideanSpace.real_norm_sq_eq (x-y)
  rw [Fin.sum_univ_three] at he
  simp only [PiLp.sub_apply] at he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_abs (x 0-y 0),sq_abs (x 1-y 1),sq_abs (x 2-y 2),
    mul_nonneg (abs_nonneg (x 0-y 0)) (abs_nonneg (x 1-y 1)),
    mul_nonneg (abs_nonneg (x 0-y 0)) (abs_nonneg (x 2-y 2)),
    mul_nonneg (abs_nonneg (x 1-y 1)) (abs_nonneg (x 2-y 2))]

/-- The actual bend is uniformly Lipschitz on the whole exact I block. -/
theorem lBend_dist_le {x y : ThreeSpace} (hx : x∈iBlock) (hy : y∈iBlock) :
    dist (lBend x) (lBend y)≤8*dist x y := by
  have h := bend_coordinate_difference (dist_nonneg : 0≤dist x y)
    hx.2.1.1 hx.2.1.2 hy.2.1.1 hy.2.1.2 hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (lBend x) (lBend y)
  change dist (lBend x) (lBend y)≤|x 0-y 0|+
    |bendY (x 1) (x 2)-bendY (y 1) (y 2)|+
    |bendZ (x 1) (x 2)-bendZ (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0]

/-- The actual inverse is uniformly Lipschitz on the exact nonconvex L block. -/
theorem lUnbend_dist_le {x y : ThreeSpace} (hx : x∈lBlock) (hy : y∈lBlock) :
    dist (lUnbend x) (lUnbend y)≤212*dist x y := by
  have h := unbend_coordinate_difference (dist_nonneg : 0≤dist x y)
    (lBlock_mem_rectangle hx) (lBlock_mem_rectangle hy)
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (lUnbend x) (lUnbend y)
  change dist (lUnbend x) (lUnbend y)≤|x 0-y 0|+
    |unbendA (x 1) (x 2)-unbendA (y 1) (y 2)|+
    |unbendS (x 1) (x 2)-unbendS (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0]

/-- The genuine source-block homeomorphism is absolutely bilipschitz. -/
theorem lBlockHomeomorph_bilipschitz (x y : iBlock) :
    dist (lBlockHomeomorph x) (lBlockHomeomorph y)≤212*dist x y ∧
      dist x y≤212*dist (lBlockHomeomorph x) (lBlockHomeomorph y) := by
  change dist (lBend x) (lBend y)≤212*dist (x : ThreeSpace) (y : ThreeSpace) ∧
    dist (x : ThreeSpace) (y : ThreeSpace)≤212*dist (lBend x) (lBend y)
  constructor
  · have h := lBend_dist_le x.property y.property
    nlinarith [dist_nonneg (x:= (x : ThreeSpace)) (y:= (y : ThreeSpace))]
  · have h := lUnbend_dist_le (lBend_mem_lBlock x.property) (lBend_mem_lBlock y.property)
    simpa only [lUnbend_lBend x.property,lUnbend_lBend y.property] using h

end RicciVerification.Grushin.Wu
end
