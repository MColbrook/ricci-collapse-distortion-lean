module

public import RicciVerification.BlowdownBoundaryCoordinates
public import RicciVerification.BlowdownLimitBallConfinement

/-! Actual dense positive coordinates and uniform coordinate control in
the completed target. These suppliers retain the genuine L2/Grushin
metric and the fixed boundary basepoint; no target coverage or convergence
is assumed. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem positiveBaseToLimit_dist_eq {m : ℕ} (a b : Cartesian.WarpedBase m) :
    dist (baseToLimit (Cartesian.warpedBaseToReduced a)) (baseToLimit (Cartesian.warpedBaseToReduced b))=
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist a b := by
  rw [baseToLimit_positive,baseToLimit_positive,limit_dist,positiveLimitPathMetric_dist_eq]
  simp only [positiveToLimit,positiveLimitToProduct,WithLp.ofLp_toLp,Grushin.toHalfPlane_dist]

 theorem positiveLimitToProduct_surjective (m : ℕ) : Function.Surjective (positiveLimitToProduct m) := by
  intro q
  refine ⟨(positiveCoordinatesDiffeomorph m).symm (WithLp.ofLp q),?_⟩
  change WithLp.toLp 2 ((positiveCoordinatesDiffeomorph m)
    ((positiveCoordinatesDiffeomorph m).symm (WithLp.ofLp q)))=q
  rw [(positiveCoordinatesDiffeomorph m).apply_symm_apply,WithLp.toLp_ofLp]

 theorem positiveBaseToLimit_denseRange (m : ℕ) :
    DenseRange (fun q : Cartesian.WarpedBase m => baseToLimit (Cartesian.warpedBaseToReduced q)) := by
  apply Metric.denseRange_iff.mpr
  intro y ε hε
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (positiveToLimit_denseRange m) y ε hε
  obtain ⟨a,ha⟩ := positiveLimitToProduct_surjective m q
  refine ⟨a,?_⟩
  rw [baseToLimit_positive,ha]
  exact hq

 theorem limitReference_to_boundary_dist (m : ℕ) :
    dist (baseToLimit (Cartesian.warpedBaseToReduced (limitReference m))) (limitBasepoint m)=1 := by
  have h := baseToLimit_radial_motion (0 : Reduced.Space m)
    (u := 1) (v := 0) (by norm_num) (by norm_num)
  change dist (baseToLimit ((fun _ => (1 : ℝ)),(0 : Cartesian.GroupCoordinates m)))
    (baseToLimit (0 : Reduced.Space m))=|1-0| at h
  rw [baseToLimit_zero] at h
  norm_num only [sub_zero,abs_one] at h
  exact h

 theorem positive_limit_ball_norm_bound {m : ℕ} {T : ℝ} (q : Cartesian.WarpedBase m)
    (hq : dist (limitBasepoint m) (baseToLimit (Cartesian.warpedBaseToReduced q))<T) :
    ‖Cartesian.warpedBaseToReduced q‖≤limitBallBoxBound (T+1) := by
  have ht := dist_triangle (baseToLimit (Cartesian.warpedBaseToReduced (limitReference m)))
    (limitBasepoint m) (baseToLimit (Cartesian.warpedBaseToReduced q))
  rw [limitReference_to_boundary_dist,positiveBaseToLimit_dist_eq] at ht
  exact limit_ball_norm_bound (by linarith only [ht,hq])

 theorem radialClamp_norm_le {m : ℕ} {δ B : ℝ} (hδ : 0≤δ) (q : Reduced.Space m)
    (hq : ‖q‖≤B) : ‖radialClamp δ q‖≤max δ B := by
  have hB : 0≤B := (norm_nonneg q).trans hq
  have hM : 0≤max δ B := hB.trans (le_max_right _ _)
  have hf : ‖q.1‖≤B := (le_max_left ‖q.1‖ ‖q.2‖).trans hq
  have hg : ‖q.2‖≤B := (le_max_right ‖q.1‖ ‖q.2‖).trans hq
  have hr : |Reduced.radial q|≤B := by
    simpa only [Real.norm_eq_abs,Reduced.radial] using (pi_norm_le_iff_of_nonneg hB).mp hf (0 : Fin (0+1))
  change max ‖(fun _ : Fin (0+1) => max δ |Reduced.radial q|)‖ ‖q.2‖≤max δ B
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    change |max δ (|Reduced.radial q|)|≤max δ B
    rw [abs_of_nonneg (hδ.trans (le_max_left _ _))]
    exact max_le (le_max_left _ _) (hr.trans (le_max_right _ _))
  · exact hg.trans (le_max_right _ _)

#print axioms positiveBaseToLimit_dist_eq
#print axioms positiveLimitToProduct_surjective
#print axioms positiveBaseToLimit_denseRange
#print axioms limitReference_to_boundary_dist
#print axioms positive_limit_ball_norm_bound
#print axioms radialClamp_norm_le
end
end RicciVerification.Blowdown
