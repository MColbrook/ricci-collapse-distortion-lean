module

public import RicciVerification.OriginBoxBounds
public import RicciVerification.SpatialRaise
public import RicciVerification.GroupBoxDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! True ambient diameter control of normalized coordinate cells in
actual origin balls, uniformly over the radius T. A genuine displacement
of size T/K avoids the axis; exact finite-radius weight comparisons and
the actual affine group-path estimate retain the Heisenberg cross term.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace RicciVerification.Cartesian
noncomputable section

 def originCellConstant (p m : ℕ) : ℝ :=
    (p+1 : ℝ)+512*(m : ℝ)+65536*(1+(m : ℝ)/20)

 def normalizedCellConstant (p m : ℕ) (K : ℝ) : ℝ :=
    (p+1 : ℝ)+2*(m : ℝ)*K ^ 2+K ^ 4*(1+(m : ℝ)/20)

 theorem origin_cell_distance_le_factor {p m : ℕ} {T E K : ℝ} (hT : 0<T) (hE : 0≤E) (hK : 1≤K)
    (x y : Space p m)
    (hx : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 x<T)
    (hy : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 y<T)
    (hu : ∀i,|y.1 i-x.1 i|≤E)
    (hX : ∀i,paperA T*|y.2.1 i-x.2.1 i|≤E)
    (hY : ∀i,paperA T*|y.2.2.1 i-x.2.2.1 i|≤E)
    (hZ : paperB T*|y.2.2.2-x.2.2.2|≤E) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist x y≤2*T/K+normalizedCellConstant p m K*E := by
  have hK0 : 0<K := by linarith
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  let qx : Space p m := (raiseSpatial (T/K) y.1,x.2)
  let qy : Space p m := (raiseSpatial (T/K) y.1,y.2)
  let r : ℝ := Real.sqrt (radiusSquared qx)
  let X : ℝ := ∑i,|y.2.1 i-x.2.1 i|
  let Y : ℝ := ∑i,|y.2.2.1 i-x.2.2.1 i|
  let Z : ℝ := |y.2.2.2-x.2.2.2|
  let B : ℝ := T/paperA T
  have hδ : 0≤T/K := by positivity
  have hr : 0≤r := Real.sqrt_nonneg _
  have hraise : T/K≤r := raiseSpatial_radius_ge hδ y.1 x.2
  have hTr : T≤K*r := by
    have hh := (div_le_iff₀ hK0).mp hraise
    simpa only [mul_comm] using hh
  have hreq : radiusSquared qx=r ^ 2 := (Real.sq_sqrt (radiusSquared_nonneg qx)).symm
  have hWa : horizontalWeight qx≤K ^ 2*paperA T := by
    rw [Orbit.horizontalWeight_of_radiusSquared qx r hreq]
    exact WarpComparison.paperA_le_scaled hr hT.le hK hTr
  have hWb : centralWeight qx≤K ^ 4*paperB T := by
    rw [Orbit.centralWeight_of_radiusSquared qx r hreq]
    exact WarpComparison.paperB_le_scaled hr hT.le hK hTr
  have hX0 : 0≤X := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hY0 : 0≤Y := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hZ0 : 0≤Z := abs_nonneg _
  have hB0 : 0≤B := div_nonneg hT.le (paperA_pos T).le
  have hAX : paperA T*X≤(m : ℝ)*E := by
    calc
      _ = ∑i,paperA T*|y.2.1 i-x.2.1 i| := by rw [Finset.mul_sum]
      _ ≤ ∑_i : Fin m,E := Finset.sum_le_sum fun i _ => hX i
      _ = _ := by simp
  have hAY : paperA T*Y≤(m : ℝ)*E := by
    calc
      _ = ∑i,paperA T*|y.2.2.1 i-x.2.2.1 i| := by rw [Finset.mul_sum]
      _ ≤ ∑_i : Fin m,E := Finset.sum_le_sum fun i _ => hY i
      _ = _ := by simp
  have hcoupling : T*(paperB T/paperA T ^ 2)≤1/20 := by
    have hb := WarpComparison.coupling_radial_bound hT.le
    nlinarith only [hb]
  have hcross := mul_le_mul hcoupling hAY
    (mul_nonneg (paperA_pos T).le hY0) (by norm_num : (0:ℝ)≤1/20)
  have hcross' : paperB T*B*Y≤(m : ℝ)*E/20 := by
    dsimp [B]
    convert hcross using 1 <;> field_simp [(paperA_pos T).ne'] <;> ring
  have hqx := Orbit.coordinate_bounds_of_dist_lt hx
  have hqy := Orbit.coordinate_bounds_of_dist_lt hy
  have hg := group_box_distance_le (raiseSpatial (T/K) y.1) x.2 y.2 hB0 hqx.1 hqy.1
  change dist qx qy≤horizontalWeight qx*(X+Y)+centralWeight qx*(Z+B*Y) at hg
  have hweights : horizontalWeight qx*(X+Y)+centralWeight qx*(Z+B*Y)≤
      (K ^ 2*paperA T)*(X+Y)+(K ^ 4*paperB T)*(Z+B*Y) :=
    add_le_add (mul_le_mul_of_nonneg_right hWa (add_nonneg hX0 hY0))
      (mul_le_mul_of_nonneg_right hWb (add_nonneg hZ0 (mul_nonneg hB0 hY0)))
  have hgroup : dist qx qy≤(2*(m : ℝ)*K ^ 2+K ^ 4*(1+(m : ℝ)/20))*E := by
    have hz : paperB T*Z≤E := hZ
    have hexpand : (K ^ 2*paperA T)*(X+Y)+(K ^ 4*paperB T)*(Z+B*Y)=
        K ^ 2*(paperA T*X+paperA T*Y)+K ^ 4*(paperB T*Z+paperB T*B*Y) := by ring
    have hb := hg.trans hweights
    rw [hexpand] at hb
    have hh := mul_le_mul_of_nonneg_left (add_le_add hAX hAY) (sq_nonneg K)
    have hv := mul_le_mul_of_nonneg_left (add_le_add hz hcross') (pow_nonneg hK0.le 4)
    nlinarith only [hb,hh,hv]
  have hfirst : dist x qx≤(p+1 : ℝ)*E+T/K := raiseSpatial_mixed_distance_le hδ x.1 y.1 x.2 hu
  have hlast : dist qy y≤T/K := by
    rw [dist_comm]
    exact raiseSpatial_distance_le hδ y.1 y.2
  have ht1 := dist_triangle x qx y
  have ht2 := dist_triangle qx qy y
  dsimp only [normalizedCellConstant]
  rw [show 2*T/K=T/K+T/K by ring]
  nlinarith only [ht1,ht2,hfirst,hlast,hgroup]

 theorem origin_cell_distance_le {p m : ℕ} {T E : ℝ} (hT : 0<T) (hE : 0≤E)
    (x y : Space p m)
    (hx : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 x<T)
    (hy : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 y<T)
    (hu : ∀i,|y.1 i-x.1 i|≤E)
    (hX : ∀i,paperA T*|y.2.1 i-x.2.1 i|≤E)
    (hY : ∀i,paperA T*|y.2.2.1 i-x.2.2.1 i|≤E)
    (hZ : paperB T*|y.2.2.2-x.2.2.2|≤E) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist x y≤T/8+originCellConstant p m*E := by
  have h := origin_cell_distance_le_factor hT hE (by norm_num : (1:ℝ)≤16) x y hx hy hu hX hY hZ
  convert h using 1 <;> dsimp only [normalizedCellConstant,originCellConstant] <;> ring

#print axioms origin_cell_distance_le_factor
#print axioms origin_cell_distance_le
end
end RicciVerification.Cartesian