module

public import RicciVerification.FarCellDistance
public import RicciVerification.OriginNormalizedCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One bounded ordinary coordinate box for every far-pole source ball,
and a proved actual-distance modulus for its cells. The extra radial
coordinate prevents radial and angular errors from being conflated.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace RicciVerification.Cartesian
noncomputable section

 def farCoordinates {p m : ℕ} (o : Space p m) (T : ℝ) (q : Space p m) : ℝ × Space p m :=
    let r0 := Real.sqrt (radiusSquared o)
    let S := r0+T
    ((Real.sqrt (radiusSquared q)-r0)/T,
      ((polarSpatialWeight r0/T) • (q.1-o.1),
        ((paperA S/T) • q.2.1,((paperA S/T) • q.2.2.1,(paperB S/T)*q.2.2.2))))

 theorem farCoordinates_norm_bound {p m : ℕ} {T : ℝ} (hT : 0<T)
    (o q : Space p m) (ho : o.2=0) (hfar : 2*T≤Real.sqrt (radiusSquared o))
    (hq : @dist (Space p m) (cartesianMetricSpace p m).toDist o q<T) :
    ‖farCoordinates o T q‖≤4+(m : ℝ)/20 := by
  let r0 := Real.sqrt (radiusSquared o)
  let S := r0+T
  let B : ℝ := 4+(m : ℝ)/20
  have hr0 : 0≤r0 := Real.sqrt_nonneg _
  have hS : 0≤S := add_nonneg hr0 hT.le
  have hB : 0≤B := by dsimp [B];positivity
  have h1B : 1≤B := by
    have hm : 0≤(m : ℝ)/20 := by positivity
    dsimp only [B]
    linarith only [hm]
  have h4B : 4≤B := by
    have hm : 0≤(m : ℝ)/20 := by positivity
    dsimp only [B]
    linarith only [hm]
  have hTB : T≤B*T := by nlinarith only [h1B,hT]
  have h4TB : 4*T≤B*T := mul_le_mul_of_nonneg_right h4B hT.le
  obtain ⟨hrad,hspat⟩ := radial_spatial_bounds_of_dist_lt o q hq
  obtain ⟨hx,hy,hz⟩ := zero_group_ball_bounds o q ho hq
  have hc : polarSpatialWeight r0≤4*polarSpatialWeight S := by
    simpa only [show (2 : ℝ)^2=4 by norm_num] using
      polarSpatialWeight_le_scaled hr0 hS (by norm_num : (1:ℝ)≤2)
        (show S≤2*r0 by dsimp only [S,r0];linarith only [hfar,hT])
  have hspatial (i : Fin (p+1)) : polarSpatialWeight r0*|q.1 i-o.1 i|≤4*T := by
    have hm := mul_le_mul_of_nonneg_right hc (abs_nonneg (q.1 i-o.1 i))
    nlinarith only [hm,hspat i]
  change max |(Real.sqrt (radiusSquared q)-r0)/T|
    (max ‖(polarSpatialWeight r0/T) • (q.1-o.1)‖
      (max ‖(paperA S/T) • q.2.1‖ (max ‖(paperA S/T) • q.2.2.1‖ |(paperB S/T)*q.2.2.2|)))≤B
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · rw [abs_div,abs_of_pos hT]
    exact ((div_le_iff₀ hT).mpr (by simpa only [one_mul] using hrad)).trans h1B
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(polarSpatialWeight r0/T)*(q.1 i-o.1 i)|≤B
    exact abs_scaled_le (polarSpatialWeight_pos r0).le hT ((hspatial i).trans h4TB)
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(paperA S/T)*q.2.1 i|≤B
    exact abs_scaled_le (paperA_pos S).le hT ((hx i).trans hTB)
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(paperA S/T)*q.2.2.1 i|≤B
    exact abs_scaled_le (paperA_pos S).le hT ((hy i).trans hTB)
  · have hsmall : (1+(m : ℝ)/20)*T≤B*T := by dsimp only [B];nlinarith only [hT]
    exact abs_scaled_le (paperB_pos S).le hT (hz.trans hsmall)

 theorem farCoordinates_small_norm_sub {p m : ℕ} {T η : ℝ} (hT : 0<T)
    (o x y : Space p m) (hnorm : ‖farCoordinates o T y-farCoordinates o T x‖≤η) :
    (|Real.sqrt (radiusSquared x)-Real.sqrt (radiusSquared y)|≤T*η) ∧
      (∀i,polarSpatialWeight (Real.sqrt (radiusSquared o))*|y.1 i-x.1 i|≤T*η) ∧
      (∀i,paperA (Real.sqrt (radiusSquared o)+T)*|y.2.1 i-x.2.1 i|≤T*η) ∧
      (∀i,paperA (Real.sqrt (radiusSquared o)+T)*|y.2.2.1 i-x.2.2.1 i|≤T*η) ∧
      paperB (Real.sqrt (radiusSquared o)+T)*|y.2.2.2-x.2.2.2|≤T*η := by
  let r0 := Real.sqrt (radiusSquared o)
  let S := r0+T
  have hη : 0≤η := (norm_nonneg _).trans hnorm
  change max ‖(farCoordinates o T y-farCoordinates o T x).1‖
    ‖(farCoordinates o T y-farCoordinates o T x).2‖≤η at hnorm
  obtain ⟨hr,hspace⟩ := max_le_iff.mp hnorm
  change max ‖(farCoordinates o T y-farCoordinates o T x).2.1‖
    ‖(farCoordinates o T y-farCoordinates o T x).2.2‖≤η at hspace
  obtain ⟨hu,hg⟩ := max_le_iff.mp hspace
  change max ‖(farCoordinates o T y-farCoordinates o T x).2.2.1‖
    ‖(farCoordinates o T y-farCoordinates o T x).2.2.2‖≤η at hg
  obtain ⟨hx,hg⟩ := max_le_iff.mp hg
  change max ‖(farCoordinates o T y-farCoordinates o T x).2.2.2.1‖
    ‖(farCoordinates o T y-farCoordinates o T x).2.2.2.2‖≤η at hg
  obtain ⟨hy,hz⟩ := max_le_iff.mp hg
  have hcancel (a b c : ℝ) : (b-c)-(a-c)=b-a := by ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · change |(Real.sqrt (radiusSquared y)-r0)/T-(Real.sqrt (radiusSquared x)-r0)/T|≤η at hr
    have he : |(1/T)*(Real.sqrt (radiusSquared y)-r0)-(1/T)*(Real.sqrt (radiusSquared x)-r0)|≤η := by
      simpa only [div_eq_mul_inv,mul_comm,one_mul,mul_one] using hr
    have hb := scaled_coordinate_sub_bound (by norm_num : (0:ℝ)≤1) hT he
    rw [hcancel,one_mul] at hb
    simpa only [abs_sub_comm] using hb
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hu i
    change |(polarSpatialWeight r0/T)*(y.1 i-o.1 i)-(polarSpatialWeight r0/T)*(x.1 i-o.1 i)|≤η at hi
    have hb := scaled_coordinate_sub_bound (polarSpatialWeight_pos r0).le hT hi
    rw [hcancel] at hb
    exact hb
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hx i
    change |(paperA S/T)*y.2.1 i-(paperA S/T)*x.2.1 i|≤η at hi
    exact scaled_coordinate_sub_bound (paperA_pos S).le hT hi
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hy i
    change |(paperA S/T)*y.2.2.1 i-(paperA S/T)*x.2.2.1 i|≤η at hi
    exact scaled_coordinate_sub_bound (paperA_pos S).le hT hi
  · change |(paperB S/T)*y.2.2.2-(paperB S/T)*x.2.2.2|≤η at hz
    exact scaled_coordinate_sub_bound (paperB_pos S).le hT hz

 theorem farCoordinates_distance_control {p m : ℕ} (hp : p≠0) {T η : ℝ} (hT : 0<T)
    (o x y : Space p m) (ho : o.2=0) (hfar : 2*T≤Real.sqrt (radiusSquared o))
    (hx : @dist (Space p m) (cartesianMetricSpace p m).toDist o x<T)
    (hy : @dist (Space p m) (cartesianMetricSpace p m).toDist o y<T)
    (hnorm : ‖farCoordinates o T y-farCoordinates o T x‖≤η) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist x y≤T*(farCellConstant p m*η) := by
  have hη : 0≤η := (norm_nonneg _).trans hnorm
  obtain ⟨hr,hu,hX,hY,hZ⟩ := farCoordinates_small_norm_sub hT o x y hnorm
  have hd := far_cell_distance_le hp hT (mul_nonneg hT.le hη) o x y ho hfar hx hy hr hu hX hY hZ
  calc
    _ ≤ farCellConstant p m*(T*η) := hd
    _ = _ := by ring

#print axioms farCoordinates_norm_bound
#print axioms farCoordinates_small_norm_sub
#print axioms farCoordinates_distance_control
end
end RicciVerification.Cartesian
