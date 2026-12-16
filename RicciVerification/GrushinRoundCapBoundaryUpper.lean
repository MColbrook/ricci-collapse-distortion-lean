module

public import RicciVerification.GrushinRoundCapBoundaryUpperAlgebra
public import RicciVerification.GrushinRoundCapBoundaryInverse

/-! Both genuine source/target comparisons against every filled cap.
The upper estimate uses actual vertical/profile upper bounds and exact
radial case analysis. One actual common constant precedes both caps,
prototypes and all inputs; no Grushin length-metric identity is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_cap_boundary_upper :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      ((‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
          dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))^2≤
        K*(dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))^2) ∧
      ((‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
          dist (q : UnitSpace) (roundSolidTop p : UnitSpace))*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))^2≤
        K*(dist (q : UnitSpace) (roundSolidTop p : UnitSpace))^2) := by
  obtain ⟨V,hV,hVert⟩ := roundSolidLimit_vertical_caps_upper_coarse
  let K : ℝ := 6000*(V+(10 : ℝ)^16+1)
  have hK : (1 : ℝ)≤K := by dsimp [K];nlinarith only [hV]
  refine ⟨K,hK,?_⟩
  intro k q p
  have hcap := (roundSolidCapProfile_bilateral_sq (crossCoordinates (q : UnitSpace))
    (crossCoordinates (p : UnitSpace)) q.property.1 p.property.1).2
  have hsum : dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))≤
      ‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖ := by
    have h := dist_triangle (crossCoordinates (q : UnitSpace)) 0 (crossCoordinates (p : UnitSpace))
    simpa only [dist_zero_right,dist_zero_left] using h
  have hdiff : ‖crossCoordinates (p : UnitSpace)‖-‖crossCoordinates (q : UnitSpace)‖≤
      dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace)) := by
    have h := norm_sub_norm_le (crossCoordinates (p : UnitSpace)) (crossCoordinates (q : UnitSpace))
    rwa [←dist_eq_norm,dist_comm] at h
  constructor
  · have hz : (roundSolidBottom p : UnitSpace) 2=0 := rfl
    have hheight := coordinate_abs_sub_le_dist (q : UnitSpace) (roundSolidBottom p : UnitSpace) 2
    rw [hz,sub_zero,abs_of_nonneg q.property.2.1] at hheight
    have hcross := crossCoordinates_dist_le (q : UnitSpace) (roundSolidBottom p : UnitSpace)
    rw [roundSolidBottom_cross] at hcross
    have hsource := dist_le_cross_add_height (q : UnitSpace) (roundSolidBottom p : UnitSpace)
    rw [roundSolidBottom_cross,hz,sub_zero,abs_of_nonneg q.property.2.1] at hsource
    have hc := hcap
    rw [←roundSolidLimit_bottom_cap_distance k q p] at hc
    have htri := dist_triangle (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q))
      (roundSolidLimit k (roundSolidBottom p))
    exact cap_boundary_upper_sq_algebra V ‖crossCoordinates (q : UnitSpace)‖ ‖crossCoordinates (p : UnitSpace)‖
      (dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))
      (dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))) ((q : UnitSpace) 2)
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))
      (dist (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k (roundSolidBottom p)))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))
      hV (norm_nonneg _) (norm_nonneg _) q.property.2.1 dist_nonneg dist_nonneg dist_nonneg
      hheight hcross hsource hsum hdiff (hVert k q).1.1 (hVert k q).1.2 hc
      (roundSolidLimit_cap_distance_sq_coarse k q p).1 htri
  · have hz : (roundSolidTop p : UnitSpace) 2=1 := rfl
    have hh := coordinate_abs_sub_le_dist (q : UnitSpace) (roundSolidTop p : UnitSpace) 2
    rw [hz,abs_of_nonpos (sub_nonpos.mpr q.property.2.2)] at hh
    have hheight : 1-(q : UnitSpace) 2≤dist (q : UnitSpace) (roundSolidTop p : UnitSpace) := by linarith only [hh]
    have hcross := crossCoordinates_dist_le (q : UnitSpace) (roundSolidTop p : UnitSpace)
    rw [roundSolidTop_cross] at hcross
    have hs := dist_le_cross_add_height (q : UnitSpace) (roundSolidTop p : UnitSpace)
    rw [roundSolidTop_cross,hz,abs_of_nonpos (sub_nonpos.mpr q.property.2.2)] at hs
    have hsource : dist (q : UnitSpace) (roundSolidTop p : UnitSpace)≤
        dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))+(1-(q : UnitSpace) 2) := by
      linarith only [hs]
    have hc := hcap
    rw [←roundSolidLimit_top_cap_distance k q p] at hc
    have htri := dist_triangle (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))
      (roundSolidLimit k (roundSolidTop p))
    exact cap_boundary_upper_sq_algebra V ‖crossCoordinates (q : UnitSpace)‖ ‖crossCoordinates (p : UnitSpace)‖
      (dist (q : UnitSpace) (roundSolidTop p : UnitSpace))
      (dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))) (1-(q : UnitSpace) 2)
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))
      (dist (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k (roundSolidTop p)))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))
      hV (norm_nonneg _) (norm_nonneg _) (sub_nonneg.mpr q.property.2.2) dist_nonneg dist_nonneg dist_nonneg
      hheight hcross hsource hsum hdiff (hVert k q).2.1 (hVert k q).2.2 hc
      (roundSolidLimit_cap_distance_sq_coarse k q p).2 htri

 theorem roundSolidLimit_cap_boundary_bilateral :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (((dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))^2≤
          K*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
            dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))*
            (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))^2) ∧
        ((‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
            dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))*
            (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))^2≤
          K*(dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))^2)) ∧
      (((dist (q : UnitSpace) (roundSolidTop p : UnitSpace))^2≤
          K*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
            dist (q : UnitSpace) (roundSolidTop p : UnitSpace))*
            (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))^2) ∧
        ((‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
            dist (q : UnitSpace) (roundSolidTop p : UnitSpace))*
            (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))^2≤
          K*(dist (q : UnitSpace) (roundSolidTop p : UnitSpace))^2)) := by
  obtain ⟨A,hA,hl⟩ := roundSolidLimit_cap_boundary_inverse
  obtain ⟨B,_hB,hu⟩ := roundSolidLimit_cap_boundary_upper
  let K := max A B
  have hAK : A≤K := le_max_left _ _
  have hBK : B≤K := le_max_right _ _
  refine ⟨K,hA.trans hAK,?_⟩
  intro k q p
  have hRB := add_nonneg (add_nonneg (norm_nonneg (crossCoordinates (q : UnitSpace)))
    (norm_nonneg (crossCoordinates (p : UnitSpace)))) (dist_nonneg (x:=(q : UnitSpace)) (y:=(roundSolidBottom p : UnitSpace)))
  have hRT := add_nonneg (add_nonneg (norm_nonneg (crossCoordinates (q : UnitSpace)))
    (norm_nonneg (crossCoordinates (p : UnitSpace)))) (dist_nonneg (x:=(q : UnitSpace)) (y:=(roundSolidTop p : UnitSpace)))
  constructor
  · constructor
    · have hm := mul_le_mul_of_nonneg_right hAK
        (mul_nonneg hRB (sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))))
      nlinarith only [(hl k q p).1,hm]
    · exact (hu k q p).1.trans (mul_le_mul_of_nonneg_right hBK (sq_nonneg (dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))))
  · constructor
    · have hm := mul_le_mul_of_nonneg_right hAK
        (mul_nonneg hRT (sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))))
      nlinarith only [(hl k q p).2,hm]
    · exact (hu k q p).2.trans (mul_le_mul_of_nonneg_right hBK (sq_nonneg (dist (q : UnitSpace) (roundSolidTop p : UnitSpace))))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_boundary_upper
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_boundary_bilateral
