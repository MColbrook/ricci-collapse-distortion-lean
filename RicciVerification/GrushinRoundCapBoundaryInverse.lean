module

public import RicciVerification.GrushinRoundCapNormalComparison
public import RicciVerification.GrushinRoundCapTargetDistances

/-! Genuine three-dimensional source-distance control against ANY point
on either FILLED cap. Exact squared algebra combines actual cap inverse,
vertical-normal comparison and endpoint escape; all axis/zero cases are
included, with ONE constant before prototypes, points and both caps. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem cap_boundary_inverse_sq_algebra (B L r s e h t N E v c : ℝ)
    (hB : 1≤B) (hL : 1≤L) (hr : 0≤r) (hs : 0≤s) (ht0 : 0≤t) (he0 : 0≤e)
    (hN0 : 0≤N) (hE0 : 0≤E) (hv0 : 0≤v) (hc0 : 0≤c)
    (ht : t≤e) (hsource : e^2=h^2+t^2) (hn : N≤E) (hv : v^2≤B*N^2)
    (htri : c≤v+E) (hcap : h^2≤(10 : ℝ)^16*max r s*c^2)
    (hend : t^2≤L*(r+t)*N^2) :
    e^2≤(2*(10 : ℝ)^16*(B+1)+L)*(r+s+e)*E^2 := by
  have hB0 : 0≤B := (by norm_num : (0 : ℝ)≤1).trans hB
  have hL0 : 0≤L := (by norm_num : (0 : ℝ)≤1).trans hL
  have hN2 := pow_le_pow_left₀ hN0 hn 2
  have hvE := hv.trans (mul_le_mul_of_nonneg_left hN2 hB0)
  have htri2 := pow_le_pow_left₀ hc0 htri 2
  have hc : c^2≤2*(B+1)*E^2 := by nlinarith only [htri2,hvE,sq_nonneg (v-E)]
  have hM0 : 0≤max r s := hr.trans (le_max_left _ _)
  have hMR : max r s≤r+s+e := by
    apply max_le <;> linarith only [hr,hs,he0]
  have hAM0 : 0≤(10 : ℝ)^16*max r s := mul_nonneg (by norm_num) hM0
  have hcross := hcap.trans (mul_le_mul_of_nonneg_left hc hAM0)
  have hcoef : 0≤2*(10 : ℝ)^16*(B+1)*E^2 := by positivity
  have hcrossR := mul_le_mul_of_nonneg_right hMR hcoef
  have hheight := hend.trans
    (mul_le_mul_of_nonneg_left hN2 (mul_nonneg hL0 (add_nonneg hr ht0)))
  have hRW : r+t≤r+s+e := by linarith only [hs,ht]
  have hheightR := mul_le_mul_of_nonneg_right hRW (mul_nonneg hL0 (sq_nonneg E))
  nlinarith only [hsource,hcross,hcrossR,hheight,hheightR]

 theorem roundSolidLimit_cap_boundary_inverse :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      ((dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))^2≤
        K*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
          dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))^2) ∧
      ((dist (q : UnitSpace) (roundSolidTop p : UnitSpace))^2≤
        K*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
          dist (q : UnitSpace) (roundSolidTop p : UnitSpace))*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))^2) := by
  obtain ⟨B,hB,hNormal⟩ := roundSolidLimit_cap_normal_comparison
  obtain ⟨D,hD,hEscape⟩ := roundSolidLimit_endpoint_escape
  let L : ℝ := 196*(D : ℝ)^2
  have hD2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) (by exact_mod_cast hD : (2 : ℝ)≤(D : ℝ)) 2
  have hL : (1 : ℝ)≤L := by dsimp [L];nlinarith only [hD2]
  let K : ℝ := 2*(10 : ℝ)^16*(B+1)+L
  have hK : (1 : ℝ)≤K := by dsimp [K];nlinarith only [hB,hL]
  refine ⟨K,hK,?_⟩
  intro k q p
  have hcap := (roundSolidCapProfile_bilateral_sq (crossCoordinates (q : UnitSpace))
    (crossCoordinates (p : UnitSpace)) q.property.1 p.property.1).1
  constructor
  · have hz : (roundSolidBottom p : UnitSpace) 2=0 := rfl
    have hsource := dist_sq_cross_height (q : UnitSpace) (roundSolidBottom p : UnitSpace)
    rw [roundSolidBottom_cross,hz,sub_zero] at hsource
    have hheight := coordinate_abs_sub_le_dist (q : UnitSpace) (roundSolidBottom p : UnitSpace) 2
    rw [hz,sub_zero,abs_of_nonneg q.property.2.1] at hheight
    have hc := hcap
    rw [←roundSolidLimit_bottom_cap_distance k q p] at hc
    have htri := dist_triangle (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k q)
      (roundSolidLimit k (roundSolidBottom p))
    rw [dist_comm (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k q)] at htri
    exact cap_boundary_inverse_sq_algebra B L ‖crossCoordinates (q : UnitSpace)‖ ‖crossCoordinates (p : UnitSpace)‖
      (dist (q : UnitSpace) (roundSolidBottom p : UnitSpace))
      (dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))) ((q : UnitSpace) 2)
      (roundSolidLimit k q 2) (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))
      (dist (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k (roundSolidBottom p)))
      hB hL (norm_nonneg _) (norm_nonneg _) q.property.2.1 dist_nonneg
      (roundSolidLimit_face_normals_nonneg k q).1 dist_nonneg dist_nonneg dist_nonneg
      hheight hsource (roundSolidLimit_entry_le_cap_dist k q p) (hNormal k q).1 htri hc (hEscape k q).1
  · have hz : (roundSolidTop p : UnitSpace) 2=1 := rfl
    have hs := dist_sq_cross_height (q : UnitSpace) (roundSolidTop p : UnitSpace)
    rw [roundSolidTop_cross,hz] at hs
    have hsource : (dist (q : UnitSpace) (roundSolidTop p : UnitSpace))^2=
        (dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace)))^2+(1-(q : UnitSpace) 2)^2 := by
      nlinarith only [hs]
    have hheight := coordinate_abs_sub_le_dist (q : UnitSpace) (roundSolidTop p : UnitSpace) 2
    rw [hz,abs_of_nonpos (sub_nonpos.mpr q.property.2.2)] at hheight
    have hheight' : 1-(q : UnitSpace) 2≤dist (q : UnitSpace) (roundSolidTop p : UnitSpace) := by linarith only [hheight]
    have hc := hcap
    rw [←roundSolidLimit_top_cap_distance k q p] at hc
    have htri := dist_triangle (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k q)
      (roundSolidLimit k (roundSolidTop p))
    rw [dist_comm (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k q)] at htri
    exact cap_boundary_inverse_sq_algebra B L ‖crossCoordinates (q : UnitSpace)‖ ‖crossCoordinates (p : UnitSpace)‖
      (dist (q : UnitSpace) (roundSolidTop p : UnitSpace))
      (dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))) (1-(q : UnitSpace) 2)
      (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))
      (dist (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k (roundSolidTop p)))
      hB hL (norm_nonneg _) (norm_nonneg _) (sub_nonneg.mpr q.property.2.2) dist_nonneg
      (roundSolidLimit_face_normals_nonneg k q).2 dist_nonneg dist_nonneg dist_nonneg
      hheight' hsource (roundSolidLimit_exit_le_cap_dist k q p) (hNormal k q).2 htri hc (hEscape k q).2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.cap_boundary_inverse_sq_algebra
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_boundary_inverse
