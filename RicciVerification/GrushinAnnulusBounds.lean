module

public import RicciVerification.GrushinAnnulusRadial
import Mathlib.Tactic.Abel

/-! Absolute Euclidean bilipschitz bounds for the actual source radial
round-to-square annulus homeomorphism. All denominators have proved
positive lower bounds; no differentiability of the square gauge is used. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

private theorem reciprocal_bound {K d : ℝ} (hd : 0<d) (hKd : 1 ≤ K*d) : |d⁻¹| ≤ K := by
  rw [abs_of_pos (inv_pos.mpr hd),inv_eq_one_div]
  exact (div_le_iff₀ hd).mpr hKd

private theorem reciprocal_difference {K d e D : ℝ} (hK : 0 ≤ K)
    (hd : 0<d) (he : 0<e) (hKd : 1 ≤ K*d) (hKe : 1 ≤ K*e)
    (hde : |d-e| ≤ D) : |d⁻¹-e⁻¹| ≤ K^2*D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hde
  have hp : 1 ≤ K^2*(d*e) := by
    have h := mul_le_mul hKd hKe (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg hK hd.le)
    nlinarith [h]
  have hid : d⁻¹-e⁻¹=(e-d)/(d*e) := by field_simp [hd.ne',he.ne']
  rw [hid,abs_div,abs_of_pos (mul_pos hd he),abs_sub_comm e d]
  apply (div_le_iff₀ (mul_pos hd he)).mpr
  have hs := mul_le_mul_of_nonneg_right hp hD
  nlinarith

private theorem quotient_bound {a d A K : ℝ} (hd : 0<d)
    (hKd : 1 ≤ K*d) (ha : |a| ≤ A) : |a/d| ≤ A*K := by
  have hA := (abs_nonneg a).trans ha
  have hi := reciprocal_bound hd hKd
  rw [div_eq_mul_inv,abs_mul]
  exact mul_le_mul ha hi (abs_nonneg _) hA

private theorem quotient_difference {a b d e A K Da Dd : ℝ} (hK : 0 ≤ K)
    (hd : 0<d) (he : 0<e) (hKd : 1 ≤ K*d) (hKe : 1 ≤ K*e)
    (ha : |a| ≤ A) (hab : |a-b| ≤ Da) (hde : |d-e| ≤ Dd) :
    |a/d-b/e| ≤ A*(K^2*Dd)+K*Da := by
  have hA := (abs_nonneg a).trans ha
  have hi := reciprocal_bound he hKe
  have hid := reciprocal_difference hK hd he hKd hKe hde
  rw [show a/d-b/e=a*(d⁻¹-e⁻¹)+e⁻¹*(a-b) by simp only [div_eq_mul_inv]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hid (abs_nonneg _) hA)
    (mul_le_mul hi hab (abs_nonneg _) hK)

theorem crossGauge_difference_le_dist (x y : CrossSpace) : |crossGauge x-crossGauge y| ≤ dist x y := by
  have h := abs_max_sub_max_le_max |x 0| |x 1| |y 0| |y 1|
  apply h.trans
  apply max_le
  all_goals
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) _

private theorem squareRadius_difference (x y : CrossSpace) :
    |squareRadius ‖x‖-squareRadius ‖y‖| ≤ 3*dist x y := by
  rw [show squareRadius ‖x‖-squareRadius ‖y‖=(21/8)*(‖x‖-‖y‖) by unfold squareRadius; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<21/8)]
  have h := abs_norm_sub_norm_le x y
  rw [←dist_eq_norm] at h
  nlinarith [dist_nonneg (x:=x) (y:=y)]

private theorem inverseRadius_difference (x y : CrossSpace) :
    |inverseSquareRadius (crossGauge x)-inverseSquareRadius (crossGauge y)| ≤ dist x y := by
  rw [show inverseSquareRadius (crossGauge x)-inverseSquareRadius (crossGauge y)=
      (8/21)*(crossGauge x-crossGauge y) by unfold inverseSquareRadius; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8/21)]
  nlinarith [crossGauge_difference_le_dist x y,dist_nonneg (x:=x) (y:=y)]

private theorem norm_smul_sub_smul_bound (a b : ℝ) (x y : CrossSpace) :
    ‖a • x-b • y‖ ≤ |a| * ‖x-y‖+|a-b| * ‖y‖ := by
  rw [show a • x-b • y=a • (x-y)+(a-b) • y by rw [smul_sub,sub_smul]; abel]
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (a • (x-y)) ((a-b) • y)

private theorem round_coefficient_bounds {x y : CrossSpace}
    (hx : x∈roundCrossAnnulus) (hy : y∈roundCrossAnnulus) :
    |squareRadius ‖x‖/crossGauge x| ≤ 294 ∧
      |squareRadius ‖x‖/crossGauge x-squareRadius ‖y‖/crossGauge y| ≤ 29106*dist x y := by
  have hxpos : 0<‖x‖ := by linarith [hx.1]
  have hypos : 0<‖y‖ := by linarith [hy.1]
  have hKx : 1 ≤ 98*crossGauge x := by linarith [norm_le_two_crossGauge x,hx.1]
  have hKy : 1 ≤ 98*crossGauge y := by linarith [norm_le_two_crossGauge y,hy.1]
  have ha : |squareRadius ‖x‖| ≤ 3 := by
    rw [abs_of_pos (squareRadius_pos (norm_nonneg x))]
    unfold squareRadius
    linarith [hx.2]
  constructor
  · have h := quotient_bound (crossGauge_pos_of_norm_pos hxpos) hKx ha
    norm_num at h
    exact h
  · have h := quotient_difference (by norm_num : (0:ℝ) ≤ 98)
      (crossGauge_pos_of_norm_pos hxpos) (crossGauge_pos_of_norm_pos hypos) hKx hKy ha
      (squareRadius_difference x y) (crossGauge_difference_le_dist x y)
    nlinarith [h]

/-- Actual absolute forward bound on the entire closed round annulus. -/
theorem roundToSquare_dist_le {x y : CrossSpace} (hx : x∈roundCrossAnnulus) (hy : y∈roundCrossAnnulus) :
    dist (roundToSquare x) (roundToSquare y) ≤ 29400*dist x y := by
  have h := norm_smul_sub_smul_bound (squareRadius ‖x‖/crossGauge x) (squareRadius ‖y‖/crossGauge y) x y
  have hb := round_coefficient_bounds hx hy
  have h0 := mul_le_mul_of_nonneg_right hb.1 (norm_nonneg (x-y))
  have h1 := mul_le_mul hb.2 hy.2 (norm_nonneg y) (by positivity : 0 ≤ 29106*dist x y)
  change ‖roundToSquare x-roundToSquare y‖ ≤ _ at h
  simp only [←dist_eq_norm] at h h0
  change dist (roundToSquare x) (roundToSquare y) ≤ _ at h
  linarith

private theorem square_coefficient_bounds {x y : CrossSpace}
    (hx : x∈squareCrossAnnulus) (hy : y∈squareCrossAnnulus) :
    |inverseSquareRadius (crossGauge x)/‖x‖| ≤ 3 ∧
      |inverseSquareRadius (crossGauge x)/‖x‖-inverseSquareRadius (crossGauge y)/‖y‖| ≤ 12*dist x y := by
  have hKx : 1 ≤ 3*‖x‖ := by linarith [crossGauge_le_norm x,hx.1]
  have hKy : 1 ≤ 3*‖y‖ := by linarith [crossGauge_le_norm y,hy.1]
  have ha : |inverseSquareRadius (crossGauge x)| ≤ 1 := by
    rw [abs_of_pos (inverseSquareRadius_pos hx)]
    unfold inverseSquareRadius
    linarith [hx.2]
  have hnorm : |‖x‖-‖y‖| ≤ dist x y := by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y
  constructor
  · have h := quotient_bound (squareAnnulus_norm_pos hx) hKx ha
    norm_num at h
    exact h
  · have h := quotient_difference (by norm_num : (0:ℝ) ≤ 3)
      (squareAnnulus_norm_pos hx) (squareAnnulus_norm_pos hy) hKx hKy ha
      (inverseRadius_difference x y) hnorm
    nlinarith [h]

/-- Actual absolute inverse bound on the entire closed square annulus. -/
theorem squareToRound_dist_le {x y : CrossSpace} (hx : x∈squareCrossAnnulus) (hy : y∈squareCrossAnnulus) :
    dist (squareToRound x) (squareToRound y) ≤ 75*dist x y := by
  have h := norm_smul_sub_smul_bound (inverseSquareRadius (crossGauge x)/‖x‖)
    (inverseSquareRadius (crossGauge y)/‖y‖) x y
  have hb := square_coefficient_bounds hx hy
  have hy6 : ‖y‖ ≤ 6 := by linarith [norm_le_two_crossGauge y,hy.2]
  have h0 := mul_le_mul_of_nonneg_right hb.1 (norm_nonneg (x-y))
  have h1 := mul_le_mul hb.2 hy6 (norm_nonneg y) (by positivity : 0 ≤ 12*dist x y)
  change ‖squareToRound x-squareToRound y‖ ≤ _ at h
  simp only [←dist_eq_norm] at h h0
  change dist (squareToRound x) (squareToRound y) ≤ _ at h
  linarith

/-- Absolute bilateral bounds for the actual source radial homeomorphism. -/
theorem radialAnnulusHomeomorph_bilipschitz (x y : roundCrossAnnulus) :
    dist (radialAnnulusHomeomorph x) (radialAnnulusHomeomorph y) ≤ 29400*dist x y ∧
      dist x y ≤ 29400*dist (radialAnnulusHomeomorph x) (radialAnnulusHomeomorph y) := by
  constructor
  · exact roundToSquare_dist_le x.property y.property
  · have h := squareToRound_dist_le (roundToSquare_mem x.property) (roundToSquare_mem y.property)
    rw [squareToRound_roundToSquare x.property,squareToRound_roundToSquare y.property] at h
    change dist (x : CrossSpace) (y : CrossSpace) ≤ 29400*dist (roundToSquare x) (roundToSquare y)
    nlinarith [dist_nonneg (x:=roundToSquare x) (y:=roundToSquare y)]

end RicciVerification.Grushin.Wu
end
