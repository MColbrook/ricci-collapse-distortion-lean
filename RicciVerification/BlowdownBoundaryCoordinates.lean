module

public import RicciVerification.BlowdownLimitDistance
public import RicciVerification.BlowdownTruncatedCoordinates
public import RicciVerification.BlowdownRescaledTruncation

/-! Literal completed coordinates for the limiting product, including the
source axis. Radial motion at fixed horizontal and central coordinates
has its exact true product distance, so radial clamping has genuine cost
at most delta; no boundary distance convergence is assumed. -/
@[expose] public section
open Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def completedCentral (u z : ℝ) : Grushin.HalfPlane :=
    if hu : 0<u then Grushin.toHalfPlane (⟨u,hu⟩,z) else Grushin.boundary z

 theorem completedCentral_dist {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (z : ℝ) :
    dist (completedCentral u z) (completedCentral v z)=|u-v| := by
  by_cases hu0 : 0<u
  · by_cases hv0 : 0<v
    · rw [completedCentral,dif_pos hu0,completedCentral,dif_pos hv0,Grushin.toHalfPlane_dist]
      exact Grushin.radialRay_dist z ⟨u,hu0⟩ ⟨v,hv0⟩
    · have hveq : v=0 := by linarith
      subst v
      rw [completedCentral,dif_pos hu0,completedCentral,dif_neg (by simp),
        Grushin.dist_to_boundary_same_central]
      simp only [sub_zero,abs_of_pos hu0]
  · have hueq : u=0 := by linarith
    subst u
    by_cases hv0 : 0<v
    · rw [completedCentral,dif_neg (by simp),completedCentral,dif_pos hv0,dist_comm,
        Grushin.dist_to_boundary_same_central]
      simp only [zero_sub,abs_neg,abs_of_pos hv0]
    · have hveq : v=0 := by linarith
      subst v
      simp

 /-- Literal (horizontal,u,Z) coordinate map into the actual completed L2 product. -/
 def baseToLimit {m : ℕ} (q : Reduced.Space m) : LimitSpace m :=
    WithLp.toLp 2 (horizontalProjection m q.2,completedCentral (Reduced.radial q) q.2.2.2)

 theorem baseToLimit_zero (m : ℕ) : baseToLimit (0 : Reduced.Space m)=limitBasepoint m := by
  rw [limitBasepoint_eq]
  simp [baseToLimit,completedCentral,Reduced.radial]

 theorem baseToLimit_positive {m : ℕ} (q : Cartesian.WarpedBase m) :
    baseToLimit (Cartesian.warpedBaseToReduced q)=
      positiveToLimit m (positiveLimitToProduct m q) := by
  change WithLp.toLp 2 (horizontalProjection m q.2,completedCentral (q.1 : ℝ) q.2.2.2)=_
  have hr : 0<(q.1 : ℝ) := q.1.property
  rw [completedCentral,dif_pos hr]
  rfl

 theorem truncatedToLimit_dist_eq {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a b : TruncatedBase δ m) :
    dist (baseToLimit a.val) (baseToLimit b.val)=
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
        (truncatedToPositive hδ a) (truncatedToPositive hδ b) := by
  have hca := congrFun (truncatedToPositive_comp hδ m) a
  have hcb := congrFun (truncatedToPositive_comp hδ m) b
  change Cartesian.warpedBaseToReduced (truncatedToPositive hδ a)=a.val at hca
  change Cartesian.warpedBaseToReduced (truncatedToPositive hδ b)=b.val at hcb
  rw [←hca,←hcb,baseToLimit_positive,baseToLimit_positive,limit_dist,
    positiveLimitPathMetric_dist_eq]
  simp only [positiveToLimit,positiveLimitToProduct,WithLp.ofLp_toLp,Grushin.toHalfPlane_dist]

 theorem baseToLimit_radial_motion {m : ℕ} (q : Reduced.Space m) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) :
    dist (baseToLimit ((fun _ => u),q.2)) (baseToLimit ((fun _ => v),q.2))=|u-v| := by
  rw [limit_dist]
  simp only [baseToLimit,WithLp.ofLp_toLp,dist_self,zero_pow (by decide : (2 : ℕ)≠0),zero_add,Reduced.radial]
  rw [completedCentral_dist hu hv,Real.sqrt_sq (abs_nonneg _)]

 theorem baseToLimit_radialClamp_moves_le {m : ℕ} {δ : ℝ} (hδ : 0<δ)
    (q : Reduced.Space m) (hq : 0≤Reduced.radial q) :
    dist (baseToLimit q) (baseToLimit (radialClamp δ q))≤δ := by
  have hqe : q=((fun _ => Reduced.radial q),q.2) := by
    apply Prod.ext
    · funext i
      have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
      simp only [Reduced.radial,hi]
    · rfl
  have hm : 0≤max δ |Reduced.radial q| := hδ.le.trans (le_max_left _ _)
  have he : dist (baseToLimit q) (baseToLimit (radialClamp δ q))=
      |Reduced.radial q-max δ (|Reduced.radial q|)| := by
    conv_lhs => arg 1;rw [hqe]
    change dist (baseToLimit ((fun _ => Reduced.radial q),q.2))
      (baseToLimit ((fun _ => max δ |Reduced.radial q|),q.2))=_
    exact baseToLimit_radial_motion q hq hm
  rw [he,abs_of_nonneg hq]
  by_cases h : δ≤Reduced.radial q
  · rw [max_eq_right h,sub_self,abs_zero]
    exact hδ.le
  · rw [max_eq_left (le_of_not_ge h),abs_of_nonpos (by linarith)]
    linarith

 theorem baseToLimit_radialClamp_pair_error {m : ℕ} {δ : ℝ} (hδ : 0<δ)
    (a b : Reduced.Space m) (ha : 0≤Reduced.radial a) (hb : 0≤Reduced.radial b) :
    |dist (baseToLimit (radialClamp δ a)) (baseToLimit (radialClamp δ b))-
      dist (baseToLimit a) (baseToLimit b)|≤2*δ := by
  have h := dist_dist_dist_le (baseToLimit (radialClamp δ a)) (baseToLimit (radialClamp δ b))
    (baseToLimit a) (baseToLimit b)
  simp only [Real.dist_eq] at h
  have ha' := baseToLimit_radialClamp_moves_le hδ a ha
  have hb' := baseToLimit_radialClamp_moves_le hδ b hb
  rw [dist_comm (baseToLimit (radialClamp δ a)) (baseToLimit a),
    dist_comm (baseToLimit (radialClamp δ b)) (baseToLimit b)] at h
  linarith

#print axioms completedCentral_dist
#print axioms baseToLimit_zero
#print axioms baseToLimit_positive
#print axioms truncatedToLimit_dist_eq
#print axioms baseToLimit_radial_motion
#print axioms baseToLimit_radialClamp_moves_le
#print axioms baseToLimit_radialClamp_pair_error
end
end RicciVerification.Blowdown
