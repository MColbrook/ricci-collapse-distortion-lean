module

public import RicciVerification.GrushinCollarTube
public import RicciVerification.GrushinLBlockBilipschitz

/-! Absolute genuine Euclidean bounds for the enlarged physical bend.
The width25/8 leaves a positive denominator gap3/8. Conservative forward10
and inverse1024 bounds include all closed source and target boundaries. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

private theorem collar_abs_product_sub_product (a b c d : ℝ) :
    |a*b-c*d|≤|a| *|b-d|+|d| *|a-c| := by
  rw [show a*b-c*d=a*(b-d)+d*(a-c) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

private theorem collar_product_difference_bound {a b c d A B Da Db : ℝ}
    (ha : |a|≤A) (hd : |d|≤B) (hac : |a-c|≤Da) (hbd : |b-d|≤Db) :
    |a*b-c*d|≤A*Db+B*Da := by
  apply (collar_abs_product_sub_product a b c d).trans
  exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hac (abs_nonneg _) ((abs_nonneg _).trans hd))

private theorem collar_inv_quarter_bound {d : ℝ} (hd : 1/4≤d) : |d⁻¹|≤4 := by
  have hd0 : 0<d := by linarith
  rw [abs_of_pos (inv_pos.mpr hd0),inv_eq_one_div]
  exact (div_le_iff₀ hd0).2 (by linarith)

private theorem collar_inv_quarter_difference {d e D : ℝ} (hd : 1/4≤d) (he : 1/4≤e)
    (hde : |d-e|≤D) : |d⁻¹-e⁻¹|≤16*D := by
  have hd0 : 0<d := by linarith
  have he0 : 0<e := by linarith
  have hprod : 1/16≤d*e := by
    nlinarith [mul_nonneg (by linarith : 0≤d-1/4) (by linarith : 0≤e-1/4)]
  have hid : d⁻¹-e⁻¹=(e-d)/(d*e) := by field_simp [hd0.ne',he0.ne']
  rw [hid,abs_div,abs_of_pos (mul_pos hd0 he0),abs_sub_comm e d]
  apply (div_le_iff₀ (mul_pos hd0 he0)).2
  have hD : 0≤D := (abs_nonneg _).trans hde
  nlinarith [mul_le_mul_of_nonneg_left hprod hD]

theorem collar_bend_coordinate_difference {a b s t D : ℝ} (hD : 0≤D)
    (ha0 : -(25/8)≤a) (ha1 : a≤25/8) (hb0 : -(25/8)≤b) (hb1 : b≤25/8)
    (hs0 : 0≤s) (hs1 : s≤7) (ht0 : 0≤t) (ht1 : t≤7)
    (hab : |a-b|≤D) (hst : |s-t|≤D) :
    |bendY a s-bendY b t|≤5*D ∧ |bendZ a s-bendZ b t|≤4*D := by
  have hmax : |max (s-7/2) 0-max (t-7/2) 0|≤D := by
    have h := abs_max_sub_max_le_abs (s-7/2) (t-7/2) 0
    have he : (s-7/2)-(t-7/2)=s-t := by ring
    rw [he] at h
    exact h.trans hst
  have hmin : |min s (7/2)-min t (7/2)|≤D := by
    have h := abs_min_sub_min_le_max s (7/2) t (7/2)
    exact h.trans (max_le hst (by simpa using hD))
  have he : |(7/2-a)-(7/2-b)|≤D := by
    have h : (7/2-a)-(7/2-b)=-(a-b) := by ring
    simpa only [h,abs_neg] using hab
  have heB : |7/2-b|≤53/8 := abs_le.2 ⟨by linarith,by linarith⟩
  have hmaxB : |max (s-7/2) 0|≤7/2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by norm_num)
  have hminB : |min s (7/2)|≤7/2 := by
    rw [abs_of_nonneg (le_min hs0 (by norm_num))]
    exact min_le_right _ _
  have hprodY : |max (s-7/2) 0*(7/2-a)-max (t-7/2) 0*(7/2-b)|≤11*D := by
    have h := collar_product_difference_bound hmaxB heB hmax he
    nlinarith
  have hprodZ : |min s (7/2)*(7/2-a)-min t (7/2)*(7/2-b)|≤11*D := by
    have h := collar_product_difference_bound hminB heB hmin he
    nlinarith
  constructor
  · have hident : bendY a s-bendY b t=(a-b)+(2/7)*
        (max (s-7/2) 0*(7/2-a)-max (t-7/2) 0*(7/2-b)) := by unfold bendY; ring
    rw [hident]
    have h := abs_add_le (a-b) ((2/7)*
      (max (s-7/2) 0*(7/2-a)-max (t-7/2) 0*(7/2-b)))
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2/7)] at h
    nlinarith
  · have hident : bendZ a s-bendZ b t=(2/7)*
        (min s (7/2)*(7/2-a)-min t (7/2)*(7/2-b)) := by unfold bendZ; ring
    rw [hident,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2/7)]
    nlinarith

private theorem collar_L_rectangle_bounds {y z : ℝ} (h : WideLRectangle collarWidth y z) :
    -(25/8)≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤53/8 := by
  dsimp [WideLRectangle,collarWidth] at h
  rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
  · exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Both inverse coordinates have absolute constants on the actual L union. -/
theorem collar_unbend_coordinate_difference {y z y' z' D : ℝ} (hD : 0≤D)
    (h : WideLRectangle collarWidth y z) (h' : WideLRectangle collarWidth y' z')
    (hy : |y-y'|≤D) (hz : |z-z'|≤D) :
    |unbendA y z-unbendA y' z'|≤D ∧
      |unbendS y z-unbendS y' z'|≤1000*D := by
  have hA : |unbendA y z-unbendA y' z'|≤D := by
    unfold unbendA
    have ht := abs_min_sub_min_le_max y (7/2-z) y' (7/2-z')
    apply ht.trans
    apply max_le hy
    have he : (7/2-z)-(7/2-z')=-(z-z') := by ring
    simpa only [he,abs_neg] using hz
  refine ⟨hA,?_⟩
  have hden : |(7/2-unbendA y z)-(7/2-unbendA y' z')|≤D := by
    have he : (7/2-unbendA y z)-(7/2-unbendA y' z')=
        -(unbendA y z-unbendA y' z') := by ring
    simpa only [he,abs_neg] using hA
  have hd : (1/4 : ℝ) ≤ 7/2-unbendA y z := by
    have hb := (wide_unbendA_bounds h).2.2
    norm_num [collarWidth] at hb
    linarith
  have hd' : (1/4 : ℝ) ≤ 7/2-unbendA y' z' := by
    have hb := (wide_unbendA_bounds h').2.2
    norm_num [collarWidth] at hb
    linarith
  have hinv := collar_inv_quarter_difference hd hd' hden
  have hinvB := collar_inv_quarter_bound hd'
  have htau : |(y+z-7/2)-(y'+z'-7/2)|≤2*D := by
    have he : (y+z-7/2)-(y'+z'-7/2)=(y-y')+(z-z') := by ring
    rw [he]
    have hh := abs_add_le (y-y') (z-z')
    linarith
  have hmax : |max (y+z-7/2) 0-max (y'+z'-7/2) 0|≤2*D :=
    (abs_max_sub_max_le_abs _ _ _).trans htau
  have hnum : |(z+max (y+z-7/2) 0)-(z'+max (y'+z'-7/2) 0)|≤3*D := by
    have he : (z+max (y+z-7/2) 0)-(z'+max (y'+z'-7/2) 0)=
        (z-z')+(max (y+z-7/2) 0-max (y'+z'-7/2) 0) := by ring
    rw [he]
    have hh := abs_add_le (z-z') (max (y+z-7/2) 0-max (y'+z'-7/2) 0)
    linarith
  have hnumB : |z+max (y+z-7/2) 0|≤14 := by
    obtain ⟨hy0,hy1,hz0,hz1⟩ := collar_L_rectangle_bounds h
    have hm : max (y+z-7/2) 0≤53/8 := max_le (by linarith) (by norm_num)
    rw [abs_of_nonneg (add_nonneg hz0 (le_max_right _ _))]
    linarith
  have hp := collar_product_difference_bound hnumB hinvB hnum hinv
  have he : unbendS y z-unbendS y' z'=(7/2)*
      ((z+max (y+z-7/2) 0)*(7/2-unbendA y z)⁻¹-
      (z'+max (y'+z'-7/2) 0)*(7/2-unbendA y' z')⁻¹) := by
    unfold unbendS
    simp only [div_eq_mul_inv]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7/2)]
  nlinarith

theorem lBend_dist_le_collar {x y : UnitSpace}
    (hx : x∈wideIBlock collarWidth) (hy : y∈wideIBlock collarWidth) :
    dist (lBend x) (lBend y)≤10*dist x y := by
  have h := collar_bend_coordinate_difference (dist_nonneg : 0≤dist x y)
    hx.2.1.1 hx.2.1.2 hy.2.1.1 hy.2.1.2 hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (lBend x) (lBend y)
  change dist (lBend x) (lBend y)≤|x 0-y 0|+
    |bendY (x 1) (x 2)-bendY (y 1) (y 2)|+
    |bendZ (x 1) (x 2)-bendZ (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0,dist_nonneg (x:=x) (y:=y)]

theorem lUnbend_dist_le_collar {x y : UnitSpace}
    (hx : x∈wideLBlock collarWidth) (hy : y∈wideLBlock collarWidth) :
    dist (lUnbend x) (lUnbend y)≤1024*dist x y := by
  have h := collar_unbend_coordinate_difference (dist_nonneg : 0≤dist x y) hx.2 hy.2
    (coordinate_abs_sub_le_dist x y 1) (coordinate_abs_sub_le_dist x y 2)
  have hd := dist_le_coordinate_abs_sum (lUnbend x) (lUnbend y)
  change dist (lUnbend x) (lUnbend y)≤|x 0-y 0|+
    |unbendA (x 1) (x 2)-unbendA (y 1) (y 2)|+
    |unbendS (x 1) (x 2)-unbendS (y 1) (y 2)| at hd
  linarith [coordinate_abs_sub_le_dist x y 0,dist_nonneg (x:=x) (y:=y)]

end RicciVerification.Grushin.Wu
end
