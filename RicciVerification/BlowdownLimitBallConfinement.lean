module

public import RicciVerification.BlowdownLimitDistance
public import RicciVerification.GrushinCentralBound

/-! Cartesian confinement for balls of the genuine positive limiting path
metric. The horizontal and Grushin distances are the actual L2 factors,
not maximum-product surrogates. The central bound is the already proved
actual Grushin path bound. -/
@[expose] public section
open Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem limit_horizontal_distance_le {m : ℕ} (p q : Cartesian.WarpedBase m) :
    dist (positiveCoordinates m p).1 (positiveCoordinates m q).1≤
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q := by
  rw [positiveLimitPathMetric_dist_eq]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

 theorem limit_grushin_distance_le {m : ℕ} (p q : Cartesian.WarpedBase m) :
    @dist Grushin.PositiveSpace Grushin.positiveMetricSpace.toDist
      (positiveCoordinates m p).2 (positiveCoordinates m q).2≤
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q := by
  rw [positiveLimitPathMetric_dist_eq]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

 theorem limit_radial_distance_le {m : ℕ} (p q : Cartesian.WarpedBase m) :
    |(p.1 : ℝ)-(q.1 : ℝ)|≤@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q :=
    (Grushin.radial_dist_le (positiveCoordinates m p).2 (positiveCoordinates m q).2).trans
      (limit_grushin_distance_le p q)

 theorem limit_horizontal_distance_square {m : ℕ} (p q : Cartesian.WarpedBase m) :
    dist (positiveCoordinates m p).1 (positiveCoordinates m q).1^2=
      (∑i,(p.2.1 i-q.2.1 i)^2)+∑i,(p.2.2.1 i-q.2.2.1 i)^2 := by
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq]
  change inner ℝ (horizontalLinear m (p.2.1,p.2.2.1)-horizontalLinear m (q.2.1,q.2.2.1))
    (horizontalLinear m (p.2.1,p.2.2.1)-horizontalLinear m (q.2.1,q.2.2.1))=_
  rw [←map_sub,horizontalLinear_inner]
  change (∑i,(p.2.1 i-q.2.1 i)*(p.2.1 i-q.2.1 i))+
    (∑i,(p.2.2.1 i-q.2.2.1 i)*(p.2.2.1 i-q.2.2.1 i))=_
  simp only [←pow_two]

 theorem limit_x_coordinate_distance_le {m : ℕ} (p q : Cartesian.WarpedBase m) (i : Fin m) :
    |p.2.1 i-q.2.1 i|≤@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q := by
  apply le_trans ?_ (limit_horizontal_distance_le p q)
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,limit_horizontal_distance_square]
  exact (Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg (p.2.1 j-q.2.1 j))
    (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

 theorem limit_y_coordinate_distance_le {m : ℕ} (p q : Cartesian.WarpedBase m) (i : Fin m) :
    |p.2.2.1 i-q.2.2.1 i|≤@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q := by
  apply le_trans ?_ (limit_horizontal_distance_le p q)
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,limit_horizontal_distance_square]
  exact (Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg (p.2.2.1 j-q.2.2.1 j))
    (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

 theorem limit_central_distance_bound {m : ℕ} (p q : Cartesian.WarpedBase m) :
    |q.2.2.2-p.2.2.2|≤((p.1 : ℝ)+@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q)*
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist p q := by
  have h := Grushin.central_distance_bound (positiveCoordinates m p).2 (positiveCoordinates m q).2
  have hd := limit_grushin_distance_le p q
  apply h.trans
  exact mul_le_mul (add_le_add le_rfl hd) hd
    (@dist_nonneg Grushin.PositiveSpace Grushin.positiveMetricSpace.toPseudoMetricSpace _ _)
    (add_nonneg p.1.property.le
      (@dist_nonneg (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace p q))

 def limitReference (m : ℕ) : Cartesian.WarpedBase m := (⟨1,by change (0 : ℝ)<1;norm_num⟩,0)

 theorem limit_ball_coordinate_bounds {m : ℕ} {T : ℝ} {q : Cartesian.WarpedBase m}
    (hd : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q<T) :
    |(q.1 : ℝ)|≤1+T ∧ (∀i : Fin m,|q.2.1 i|≤T) ∧
      (∀i : Fin m,|q.2.2.1 i|≤T) ∧ |q.2.2.2|≤(1+T)*T := by
  have hdn := @dist_nonneg (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace
    (limitReference m) q
  have hT : 0<T := hdn.trans_lt hd
  have hr := limit_radial_distance_le (limitReference m) q
  have hc := limit_central_distance_bound (limitReference m) q
  change |q.2.2.2-(0 : ℝ)|≤
    (1+@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q)*
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q at hc
  rw [sub_zero] at hc
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_of_pos q.1.property]
    change |1-(q.1 : ℝ)|≤_ at hr
    linarith [(le_abs_self (-(1-(q.1 : ℝ)))).trans_eq (abs_neg _)]
  · intro i
    have h := limit_x_coordinate_distance_le (limitReference m) q i
    change |(0 : ℝ)-q.2.1 i|≤@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q at h
    simpa only [zero_sub,abs_neg] using h.trans hd.le
  · intro i
    have h := limit_y_coordinate_distance_le (limitReference m) q i
    change |(0 : ℝ)-q.2.2.1 i|≤@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q at h
    simpa only [zero_sub,abs_neg] using h.trans hd.le
  · apply hc.trans
    exact mul_le_mul (add_le_add le_rfl hd.le) hd.le hdn (by linarith)

 def limitBallBoxBound (T : ℝ) : ℝ := max (1+T) (max T ((1+T)*T))

 theorem limit_ball_norm_bound {m : ℕ} {T : ℝ} {q : Cartesian.WarpedBase m}
    (hd : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist (limitReference m) q<T) :
    ‖Cartesian.warpedBaseToReduced q‖≤limitBallBoxBound T := by
  obtain ⟨hr,hx,hy,hz⟩ := limit_ball_coordinate_bounds hd
  have hT : 0<T := (@dist_nonneg (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace _ _).trans_lt hd
  have hBR : 1+T≤limitBallBoxBound T := le_max_left _ _
  have hBH : T≤limitBallBoxBound T := (le_max_left _ _).trans (le_max_right _ _)
  have hBZ : (1+T)*T≤limitBallBoxBound T := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0≤limitBallBoxBound T := (by linarith : 0≤1+T).trans hBR
  have hu : ‖(Cartesian.warpedBaseToReduced q).1‖≤limitBallBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change ‖(q.1 : ℝ)‖≤_
    simpa only [Real.norm_eq_abs] using hr.trans hBR
  have hqx : ‖q.2.1‖≤limitBallBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [Real.norm_eq_abs] using (hx i).trans hBH
  have hqy : ‖q.2.2.1‖≤limitBallBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [Real.norm_eq_abs] using (hy i).trans hBH
  have hqz : ‖q.2.2.2‖≤limitBallBoxBound T := by
    simpa only [Real.norm_eq_abs] using hz.trans hBZ
  change max ‖(Cartesian.warpedBaseToReduced q).1‖ (max ‖q.2.1‖ (max ‖q.2.2.1‖ ‖q.2.2.2‖))≤_
  exact max_le hu (max_le hqx (max_le hqy hqz))

#print axioms limit_radial_distance_le
#print axioms limit_horizontal_distance_square
#print axioms limit_x_coordinate_distance_le
#print axioms limit_y_coordinate_distance_le
#print axioms limit_central_distance_bound
#print axioms limit_ball_coordinate_bounds
#print axioms limit_ball_norm_bound

end
end RicciVerification.Blowdown
