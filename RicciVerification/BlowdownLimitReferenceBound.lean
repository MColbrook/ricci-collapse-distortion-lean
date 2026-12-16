module

public import RicciVerification.BlowdownLimitBallConfinement

/-! A genuine uniform limit-reference distance bound from Cartesian size.
The Grushin joining path is taken at height one, so no inverse lower-radius
constant is assumed. The actual L2 product formula supplies the distance. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem limit_distance_le_sum {m : ℕ} (p q : Cartesian.WarpedBase m) :
    @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q≤
      dist (positiveCoordinates m p).1 (positiveCoordinates m q).1+
        @dist Grushin.PositiveSpace Grushin.positiveMetricSpace.toDist
          (positiveCoordinates m p).2 (positiveCoordinates m q).2 := by
  rw [positiveLimitPathMetric_dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg dist_nonneg
    (@dist_nonneg Grushin.PositiveSpace Grushin.positiveMetricSpace.toPseudoMetricSpace _ _),?_⟩
  nlinarith [mul_nonneg (show 0≤dist (positiveCoordinates m p).1 (positiveCoordinates m q).1 from dist_nonneg)
    (@dist_nonneg Grushin.PositiveSpace Grushin.positiveMetricSpace.toPseudoMetricSpace
      (positiveCoordinates m p).2 (positiveCoordinates m q).2)]

 theorem horizontalProjection_norm_bound {m : ℕ} {B : ℝ} (hB : 0≤B)
    (q : Cartesian.GroupCoordinates m) (hx : ∀i,|q.1 i|≤B) (hy : ∀i,|q.2.1 i|≤B) :
    ‖horizontalProjection m q‖≤(2*(m : ℝ)+1)*B := by
  have hs : ‖horizontalProjection m q‖^2=(∑i,(q.1 i)^2)+∑i,(q.2.1 i)^2 := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (horizontalLinear m (q.1,q.2.1)) (horizontalLinear m (q.1,q.2.1))=_
    simpa only [←pow_two] using horizontalLinear_inner (q.1,q.2.1) (q.1,q.2.1)
  have hxs : (∑i,(q.1 i)^2)≤(m : ℝ)*B^2 := by
    calc
      _≤∑_i : Fin m,B^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hx i)
      _=_ := by simp
  have hys : (∑i,(q.2.1 i)^2)≤(m : ℝ)*B^2 := by
    calc
      _≤∑_i : Fin m,B^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hy i)
      _=_ := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hB)).mp
  rw [hs,mul_pow]
  have hm : 0≤(m : ℝ) := Nat.cast_nonneg m
  have hc : 2*(m : ℝ)≤(2*(m : ℝ)+1)^2 := by nlinarith [sq_nonneg (m : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg B)]

 theorem limitReference_distance_bound {m : ℕ} {B : ℝ} (q : Cartesian.WarpedBase m)
    (hbox : ‖Cartesian.warpedBaseToReduced q‖≤B) :
    @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q≤
      (2*(m : ℝ)+3)*B+1 := by
  have hB : 0≤B := (norm_nonneg _).trans hbox
  have hgroup : (Cartesian.warpedBaseToReduced q).2=q.2 := rfl
  have hfields : ‖(Cartesian.warpedBaseToReduced q).1‖≤B ∧ ‖q.2.1‖≤B ∧
      ‖q.2.2.1‖≤B ∧ ‖q.2.2.2‖≤B := by
    simpa only [Prod.norm_def,max_le_iff,hgroup] using hbox
  have hu : |(q.1 : ℝ)|≤B := by
    have h := (pi_norm_le_iff_of_nonneg hB).mp hfields.1 (0 : Fin (0+1))
    change ‖(q.1 : ℝ)‖≤B at h
    simpa only [Real.norm_eq_abs] using h
  have hx (i : Fin m) : |q.2.1 i|≤B := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hB).mp hfields.2.1 i
  have hy (i : Fin m) : |q.2.2.1 i|≤B := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hB).mp hfields.2.2.1 i
  have hz : |q.2.2.2|≤B := by simpa only [Real.norm_eq_abs] using hfields.2.2.2
  have hH := horizontalProjection_norm_bound hB q.2 hx hy
  have hHD : dist (positiveCoordinates m (limitReference m)).1 (positiveCoordinates m q).1=
      ‖horizontalProjection m q.2‖ := by
    change dist (horizontalProjection m 0) (horizontalProjection m q.2)=_
    rw [map_zero,dist_zero_left]
  have hG := Grushin.three_segment_distance_le (positiveCoordinates m (limitReference m)).2
    (positiveCoordinates m q).2 (⟨1,by change (0 : ℝ)<1;norm_num⟩ : Grushin.positiveRadii)
  change @dist Grushin.PositiveSpace Grushin.positiveMetricSpace.toDist
    (positiveCoordinates m (limitReference m)).2 (positiveCoordinates m q).2≤
      |(1 : ℝ)-1|+|(q.1 : ℝ)-1|+|(0 : ℝ)-q.2.2.2|/1 at hG
  simp only [sub_self,abs_zero,zero_add,div_one,zero_sub,abs_neg] at hG
  have hrad : |(q.1 : ℝ)-1|≤B+1 := by
    have h := abs_sub (q.1 : ℝ) (1 : ℝ)
    norm_num only [abs_one] at h
    linarith
  have hsum := limit_distance_le_sum (limitReference m) q
  rw [hHD] at hsum
  nlinarith only [hsum,hG,hH,hrad,hz]

#print axioms limit_distance_le_sum
#print axioms horizontalProjection_norm_bound
#print axioms limitReference_distance_bound

end
end RicciVerification.Blowdown
