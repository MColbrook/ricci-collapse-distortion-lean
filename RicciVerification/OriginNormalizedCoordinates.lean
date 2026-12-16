module

public import RicciVerification.OriginCellDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concrete bounded coordinate data and a uniform metric modulus for
actual source origin balls. The coordinate target has its original
ordinary product norm. Its norm is never substituted for source distance.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace RicciVerification.Cartesian
noncomputable section

 def originCoordinates {p m : ℕ} (T : ℝ) (q : Space p m) : Space p m :=
    ((1/T) • q.1,((paperA T/T) • q.2.1,((paperA T/T) • q.2.2.1,(paperB T/T)*q.2.2.2)))

 theorem abs_scaled_le {c T u B : ℝ} (hc : 0≤c) (hT : 0<T)
    (hu : c*|u|≤B*T) : |(c/T)*u|≤B := by
  have he : |(c/T)*u|=(c*|u|)/T := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hc hT.le)]
    ring
  rw [he]
  exact (div_le_iff₀ hT).mpr hu

 theorem scaled_coordinate_sub_bound {c T a b η : ℝ} (hc : 0≤c) (hT : 0<T)
    (h : |(c/T)*b-(c/T)*a|≤η) : c*|b-a|≤T*η := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (div_nonneg hc hT.le)] at h
  have hm := mul_le_mul_of_nonneg_left h hT.le
  convert hm using 1 <;> field_simp [hT.ne'] <;> ring

 theorem originCoordinates_norm_bound {p m : ℕ} {T : ℝ} (hT : 0<T) (q : Space p m)
    (hq : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q<T) :
    ‖originCoordinates T q‖≤1+(m : ℝ)/20 := by
  obtain ⟨hu,hx,hy,hz⟩ := normalized_origin_coordinate_bounds hq
  have hB : 0≤1+(m : ℝ)/20 := by positivity
  have hTB : T≤(1+(m : ℝ)/20)*T := by nlinarith only [mul_nonneg (Nat.cast_nonneg m) hT.le]
  change max ‖(1/T) • q.1‖
    (max ‖(paperA T/T) • q.2.1‖ (max ‖(paperA T/T) • q.2.2.1‖ ‖(paperB T/T)*q.2.2.2‖))≤_
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(1/T)*q.1 i|≤_
    exact abs_scaled_le (by norm_num : (0:ℝ)≤1) hT (by simpa only [one_mul] using (hu i).trans hTB)
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(paperA T/T)*q.2.1 i|≤_
    exact abs_scaled_le (paperA_pos T).le hT ((hx i).trans hTB)
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(paperA T/T)*q.2.2.1 i|≤_
    exact abs_scaled_le (paperA_pos T).le hT ((hy i).trans hTB)
  · change |(paperB T/T)*q.2.2.2|≤_
    exact abs_scaled_le (paperB_pos T).le hT hz

 theorem originCoordinates_small_norm_sub {p m : ℕ} {T η : ℝ} (hT : 0<T) (x y : Space p m)
    (hnorm : ‖originCoordinates T y-originCoordinates T x‖≤η) :
    (∀i,|y.1 i-x.1 i|≤T*η) ∧
      (∀i,paperA T*|y.2.1 i-x.2.1 i|≤T*η) ∧
      (∀i,paperA T*|y.2.2.1 i-x.2.2.1 i|≤T*η) ∧
      paperB T*|y.2.2.2-x.2.2.2|≤T*η := by
  have hη : 0≤η := (norm_nonneg _).trans hnorm
  change max ‖(originCoordinates T y-originCoordinates T x).1‖
    ‖(originCoordinates T y-originCoordinates T x).2‖≤η at hnorm
  obtain ⟨hu,hg⟩ := max_le_iff.mp hnorm
  change max ‖(originCoordinates T y-originCoordinates T x).2.1‖
    ‖(originCoordinates T y-originCoordinates T x).2.2‖≤η at hg
  obtain ⟨hx,hg⟩ := max_le_iff.mp hg
  change max ‖(originCoordinates T y-originCoordinates T x).2.2.1‖
    ‖(originCoordinates T y-originCoordinates T x).2.2.2‖≤η at hg
  obtain ⟨hy,hz⟩ := max_le_iff.mp hg
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hu i
    change |(1/T)*y.1 i-(1/T)*x.1 i|≤η at hi
    simpa only [one_mul] using scaled_coordinate_sub_bound (by norm_num : (0:ℝ)≤1) hT hi
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hx i
    change |(paperA T/T)*y.2.1 i-(paperA T/T)*x.2.1 i|≤η at hi
    exact scaled_coordinate_sub_bound (paperA_pos T).le hT hi
  · intro i
    have hi := (pi_norm_le_iff_of_nonneg hη).mp hy i
    change |(paperA T/T)*y.2.2.1 i-(paperA T/T)*x.2.2.1 i|≤η at hi
    exact scaled_coordinate_sub_bound (paperA_pos T).le hT hi
  · change |(paperB T/T)*y.2.2.2-(paperB T/T)*x.2.2.2|≤η at hz
    exact scaled_coordinate_sub_bound (paperB_pos T).le hT hz

 theorem originCoordinates_distance_control {p m : ℕ} {T η K : ℝ} (hT : 0<T) (hK : 1≤K)
    (x y : Space p m)
    (hx : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 x<T)
    (hy : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 y<T)
    (hnorm : ‖originCoordinates T y-originCoordinates T x‖≤η) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist x y≤
      T*(2/K+normalizedCellConstant p m K*η) := by
  have hη : 0≤η := (norm_nonneg _).trans hnorm
  obtain ⟨hu,hX,hY,hZ⟩ := originCoordinates_small_norm_sub hT x y hnorm
  have hd := origin_cell_distance_le_factor hT (mul_nonneg hT.le hη) hK x y hx hy hu hX hY hZ
  calc
    _ ≤ 2*T/K+normalizedCellConstant p m K*(T*η) := hd
    _ = _ := by ring

#print axioms abs_scaled_le
#print axioms scaled_coordinate_sub_bound
#print axioms originCoordinates_norm_bound
#print axioms originCoordinates_small_norm_sub
#print axioms originCoordinates_distance_control
end
end RicciVerification.Cartesian