module

public import RicciVerification.FarSpatialDistance
public import RicciVerification.GroupCenterBallBounds
public import RicciVerification.GroupBoxDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! True ambient diameter control of normalized cells in every far-pole
ball centered at group identity. Both radii are bounded below by the
proved radial metric estimate. The full group contact term is retained.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace RicciVerification.Cartesian
noncomputable section

 def farCellConstant (p m : ℕ) : ℝ := farSpatialConstant p+32*(m : ℝ)+256*(1+(m : ℝ)/20)

 theorem far_cell_distance_le {p m : ℕ} (hp : p≠0) {T E : ℝ} (hT : 0<T) (hE : 0≤E)
    (o x y : Space p m) (ho : o.2=0) (hfar : 2*T≤Real.sqrt (radiusSquared o))
    (hx : @dist (Space p m) (cartesianMetricSpace p m).toDist o x<T)
    (hy : @dist (Space p m) (cartesianMetricSpace p m).toDist o y<T)
    (hrad : |Real.sqrt (radiusSquared x)-Real.sqrt (radiusSquared y)|≤E)
    (hu : ∀i,polarSpatialWeight (Real.sqrt (radiusSquared o))*|y.1 i-x.1 i|≤E)
    (hX : ∀i,paperA (Real.sqrt (radiusSquared o)+T)*|y.2.1 i-x.2.1 i|≤E)
    (hY : ∀i,paperA (Real.sqrt (radiusSquared o)+T)*|y.2.2.1 i-x.2.2.1 i|≤E)
    (hZ : paperB (Real.sqrt (radiusSquared o)+T)*|y.2.2.2-x.2.2.2|≤E) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist x y≤farCellConstant p m*E := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  let r0 := Real.sqrt (radiusSquared o)
  let S := r0+T
  let r := Real.sqrt (radiusSquared y)
  let qx : Space p m := (y.1,x.2)
  let X : ℝ := ∑i,|y.2.1 i-x.2.1 i|
  let Y : ℝ := ∑i,|y.2.2.1 i-x.2.2.1 i|
  let Z : ℝ := |y.2.2.2-x.2.2.2|
  let B : ℝ := T/paperA S
  have hr0 : 0≤r0 := Real.sqrt_nonneg _
  have hS : 0≤S := add_nonneg hr0 hT.le
  have hr : 0≤r := Real.sqrt_nonneg _
  have hbx := (radial_spatial_bounds_of_dist_lt o x hx).1
  have hby := (radial_spatial_bounds_of_dist_lt o y hy).1
  have hxpos : 0<Real.sqrt (radiusSquared x) := by
    have hb := (abs_le.mp hbx).1
    linarith only [hb,hfar,hT]
  have hypos : 0<Real.sqrt (radiusSquared y) := by
    have hb := (abs_le.mp hby).1
    linarith only [hb,hfar,hT]
  have hr0r : r0≤2*r := by
    have hb := (abs_le.mp hby).1
    linarith only [hb,hfar]
  have hSr : S≤4*r := by
    have hb := (abs_le.mp hby).1
    dsimp only [S,r,r0]
    linarith only [hb,hfar,hT]
  have hreq : radiusSquared qx=r ^ 2 := (Real.sq_sqrt (radiusSquared_nonneg y)).symm
  have hWa : horizontalWeight qx≤16*paperA S := by
    rw [Orbit.horizontalWeight_of_radiusSquared qx r hreq]
    simpa only [show (4 : ℝ)^2=16 by norm_num] using
      WarpComparison.paperA_le_scaled hr hS (by norm_num : (1:ℝ)≤4) hSr
  have hWb : centralWeight qx≤256*paperB S := by
    rw [Orbit.centralWeight_of_radiusSquared qx r hreq]
    simpa only [show (4 : ℝ)^4=256 by norm_num] using
      WarpComparison.paperB_le_scaled hr hS (by norm_num : (1:ℝ)≤4) hSr
  have hX0 : 0≤X := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hY0 : 0≤Y := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hZ0 : 0≤Z := abs_nonneg _
  have hB0 : 0≤B := div_nonneg hT.le (paperA_pos S).le
  have hAX : paperA S*X≤(m : ℝ)*E := by
    calc
      _ = ∑i,paperA S*|y.2.1 i-x.2.1 i| := by rw [Finset.mul_sum]
      _ ≤ ∑_i : Fin m,E := Finset.sum_le_sum fun i _ => hX i
      _ = _ := by simp
  have hAY : paperA S*Y≤(m : ℝ)*E := by
    calc
      _ = ∑i,paperA S*|y.2.2.1 i-x.2.2.1 i| := by rw [Finset.mul_sum]
      _ ≤ ∑_i : Fin m,E := Finset.sum_le_sum fun i _ => hY i
      _ = _ := by simp
  have hcoupling : T*(paperB S/paperA S ^ 2)≤1/20 := by
    have hb := WarpComparison.coupling_radial_bound hS
    have hTS : T≤S := by dsimp [S];linarith only [hr0]
    have hm := mul_le_mul_of_nonneg_right hTS
      (div_nonneg (paperB_pos S).le (sq_nonneg (paperA S)))
    nlinarith only [hb,hm]
  have hcross := mul_le_mul hcoupling hAY
    (mul_nonneg (paperA_pos S).le hY0) (by norm_num : (0:ℝ)≤1/20)
  have hcross' : paperB S*B*Y≤(m : ℝ)*E/20 := by
    dsimp [B]
    convert hcross using 1 <;> field_simp [(paperA_pos S).ne'] <;> ring
  have hqx (i : Fin m) : |x.2.1 i|≤B := by
    apply (le_div_iff₀ (paperA_pos S)).mpr
    simpa only [mul_comm] using (zero_group_ball_bounds o x ho hx).1 i
  have hqy (i : Fin m) : |y.2.1 i|≤B := by
    apply (le_div_iff₀ (paperA_pos S)).mpr
    simpa only [mul_comm] using (zero_group_ball_bounds o y ho hy).1 i
  have hg := group_box_distance_le y.1 x.2 y.2 hB0 hqx hqy
  change dist qx y≤horizontalWeight qx*(X+Y)+centralWeight qx*(Z+B*Y) at hg
  have hweights : horizontalWeight qx*(X+Y)+centralWeight qx*(Z+B*Y)≤
      (16*paperA S)*(X+Y)+(256*paperB S)*(Z+B*Y) :=
    add_le_add (mul_le_mul_of_nonneg_right hWa (add_nonneg hX0 hY0))
      (mul_le_mul_of_nonneg_right hWb (add_nonneg hZ0 (mul_nonneg hB0 hY0)))
  have hgroup : dist qx y≤(32*(m : ℝ)+256*(1+(m : ℝ)/20))*E := by
    have hz : paperB S*Z≤E := hZ
    have hexpand : (16*paperA S)*(X+Y)+(256*paperB S)*(Z+B*Y)=
        16*(paperA S*X+paperA S*Y)+256*(paperB S*Z+paperB S*B*Y) := by ring
    have hb := hg.trans hweights
    rw [hexpand] at hb
    have hh := mul_le_mul_of_nonneg_left (add_le_add hAX hAY) (by norm_num : (0:ℝ)≤16)
    have hvv := mul_le_mul_of_nonneg_left (add_le_add hz hcross') (by norm_num : (0:ℝ)≤256)
    nlinarith only [hb,hh,hvv]
  have hspatial : dist x qx≤farSpatialConstant p*E := by
    apply far_spatial_cell_distance_le hp hr0 hE x.1 y.1 x.2 hxpos hypos hr0r hrad
    intro i
    simpa only [abs_sub_comm] using hu i
  have ht := dist_triangle x qx y
  dsimp only [farCellConstant]
  linarith only [ht,hspatial,hgroup]

#print axioms far_cell_distance_le
end
end RicciVerification.Cartesian
