module

public import RicciVerification.GrushinBoundary
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The exact product target Y_m of source Proposition 6.1. The factor
is the genuine completion of du²+u⁻²dZ². The product uses the canonical
L2 metric, not Lean's default max metric. Its positive part is isometric
and dense, and fixed/moving radial basepoints are actual completion points.
Canonical product/completion constructions are reused from Mathlib/Tau Ceti
(Apache-2.0) without assuming any convergence or embedding theorem. -/
@[expose] public section
open Filter
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 abbrev Horizontal (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))
 abbrev LimitSpace (m : ℕ) := WithLp 2 (Horizontal m × Grushin.HalfPlane)
 abbrev PositiveLimitSpace (m : ℕ) := WithLp 2 (Horizontal m × Grushin.PositiveSpace)

 @[instance_reducible] def limitMetric (m : ℕ) : MetricSpace (LimitSpace m) := inferInstance
 instance limitComplete (m : ℕ) : CompleteSpace (LimitSpace m) := inferInstance

 /-- Genuine radius u and central coordinate zero, with the completed boundary at u=0. -/
 def zeroCentral (u : ℝ) : Grushin.HalfPlane :=
    if hu : 0 < u then Grushin.toHalfPlane (⟨u,hu⟩,0) else Grushin.boundary 0
 def pointAtHeight (m : ℕ) (u : ℝ) : LimitSpace m := WithLp.toLp 2 (0,zeroCentral u)
 def limitBasepoint (m : ℕ) : LimitSpace m := pointAtHeight m 0

 theorem limit_dist (m : ℕ) (x y : LimitSpace m) :
    dist x y=Real.sqrt (dist (WithLp.ofLp x).1 (WithLp.ofLp y).1^2+
      dist (WithLp.ofLp x).2 (WithLp.ofLp y).2^2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat,Real.sqrt_eq_rpow,WithLp.fst,WithLp.snd] <;> rfl

 theorem zeroCentral_dist {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dist (zeroCentral u) (zeroCentral v)=|u-v| := by
  by_cases hu0 : 0 < u
  · by_cases hv0 : 0 < v
    · rw [zeroCentral,dif_pos hu0,zeroCentral,dif_pos hv0,Grushin.toHalfPlane_dist]
      exact Grushin.radialRay_dist 0 ⟨u,hu0⟩ ⟨v,hv0⟩
    · have hveq : v=0 := by linarith
      subst v
      rw [zeroCentral,dif_pos hu0,zeroCentral,dif_neg (by simp),
        Grushin.dist_to_boundary_same_central]
      simp only [sub_zero,abs_of_pos hu0]
  · have hueq : u=0 := by linarith
    subst u
    by_cases hv0 : 0 < v
    · rw [zeroCentral,dif_neg (by simp),zeroCentral,dif_pos hv0,dist_comm,
        Grushin.dist_to_boundary_same_central]
      simp only [zero_sub,abs_neg,abs_of_pos hv0]
    · have hveq : v=0 := by linarith
      subst v
      simp

 theorem pointAtHeight_dist (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dist (pointAtHeight m u) (pointAtHeight m v)=|u-v| := by
  rw [limit_dist]
  simp only [pointAtHeight,WithLp.ofLp_toLp,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  rw [zeroCentral_dist hu hv,Real.sqrt_sq (abs_nonneg _)]

 @[simp] theorem limitBasepoint_eq (m : ℕ) :
    limitBasepoint m=WithLp.toLp 2 ((0 : Horizontal m),Grushin.boundary 0) := by
  simp [limitBasepoint,pointAtHeight,zeroCentral]

 section PositivePart
 local instance : MetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace
 local instance : PseudoMetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toPseudoMetricSpace
 local instance : PseudoEMetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toPseudoEMetricSpace
 local instance : UniformSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toUniformSpace

 @[instance_reducible] def positiveLimitMetric (m : ℕ) : MetricSpace (PositiveLimitSpace m) := inferInstance

 def positiveToLimit (m : ℕ) (q : PositiveLimitSpace m) : LimitSpace m :=
    WithLp.toLp 2 ((WithLp.ofLp q).1,Grushin.toHalfPlane (WithLp.ofLp q).2)

 theorem positiveToLimit_isometry (m : ℕ) : Isometry (positiveToLimit m) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [limit_dist,WithLp.prod_dist_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [positiveToLimit,WithLp.ofLp_toLp,Grushin.toHalfPlane_dist,
    ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat,Real.sqrt_eq_rpow,WithLp.fst,WithLp.snd] <;> rfl

 theorem positiveToLimit_denseRange (m : ℕ) : DenseRange (positiveToLimit m) := by
  apply Metric.denseRange_iff.mpr
  intro y ε hε
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp Grushin.denseRange_toHalfPlane (WithLp.ofLp y).2 ε hε
  refine ⟨WithLp.toLp 2 ((WithLp.ofLp y).1,q),?_⟩
  rw [limit_dist]
  simpa only [positiveToLimit,WithLp.ofLp_toLp,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_add,Real.sqrt_sq (dist_nonneg : 0 ≤ dist (WithLp.ofLp y).2 (Grushin.toHalfPlane q))] using hq

 end PositivePart

#print axioms limitComplete
#print axioms limit_dist
#print axioms pointAtHeight_dist
#print axioms positiveToLimit_isometry
#print axioms positiveToLimit_denseRange

end
end RicciVerification.Blowdown
