module

public import RicciVerification.OrbitDistance
public import RicciVerification.WarpRadiusComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale-normalized actual origin balls lie in one fixed coordinate box.
The radial argument reuses the actual near-minimizer estimate from
Completeness, as in BlowdownBallConfinement; group bounds reuse the
actual path estimates from OrbitDistance. The central cross-term cost
is controlled by the exact source coupling, with no ball-box assumption.
-/
@[expose] public section
open Bundle Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Cartesian
noncomputable section
local instance originBoxRiemannian (p m : ℕ) : RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ,Space p m) q) :=
  cartesianRiemannianBundle p m

 theorem radius_le_of_origin_dist_lt {p m : ℕ} {q : Space p m} {T : ℝ}
    (hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q<T) :
    Real.sqrt (radiusSquared q)≤T := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  have hT : 0<T := lt_of_le_of_lt dist_nonneg hd
  have hed : riemannianEDist 𝓘(ℝ,Space p m) (0 : Space p m) q<ENNReal.ofReal T := by
    rw [←cartesianMetricSpace_edist_eq,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0:ℝ)<1)
  have he : (∫⁻ s in Set.Icc (0:ℝ) 1,ENNReal.ofReal
      (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s))))≤ENNReal.ofReal T := by
    rw [←pathELength_eq_tensor_integral]
    exact hlen.le
  have hb := curve_from_zero_radial_bound γ (contMDiff_iff_contDiff.mp hγ) h0
    (show (1:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) hT.le he
  rw [h1] at hb
  have hs := Real.sq_sqrt (radiusSquared_nonneg q)
  nlinarith only [hb,hs,Real.sqrt_nonneg (radiusSquared q),hT]

 theorem normalized_origin_coordinate_bounds {p m : ℕ} {q : Space p m} {T : ℝ}
    (hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q<T) :
    (∀i : Fin (p+1),|q.1 i|≤T) ∧
      (∀i : Fin m,paperA T*|q.2.1 i|≤T) ∧
      (∀i : Fin m,paperA T*|q.2.2.1 i|≤T) ∧
      paperB T*|q.2.2.2|≤(1+(m:ℝ)/20)*T := by
  have hT : 0<T := lt_of_le_of_lt
    (@dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 q) hd
  have hr := radius_le_of_origin_dist_lt hd
  have hs := Real.sq_sqrt (radiusSquared_nonneg q)
  have hq := Orbit.coordinate_bounds_of_dist_lt hd
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi : q.1 i ^ 2≤radiusSquared q := Finset.single_le_sum
      (fun j (_ : j∈Finset.univ) => sq_nonneg (q.1 j)) (Finset.mem_univ i)
    have ha := sq_abs (q.1 i)
    nlinarith only [hr,hs,hi,ha,abs_nonneg (q.1 i),hT,Real.sqrt_nonneg (radiusSquared q)]
  · intro i
    have h := (le_div_iff₀ (paperA_pos T)).mp (hq.1 i)
    simpa only [mul_comm] using h
  · intro i
    have h := (le_div_iff₀ (paperA_pos T)).mp (hq.2.1 i)
    simpa only [mul_comm] using h
  · have hZ := mul_le_mul_of_nonneg_left hq.2.2 (paperB_pos T).le
    have hcoupling : T*(paperB T/paperA T ^ 2)≤1/20 := by
      have hc := WarpComparison.coupling_radial_bound hT.le
      nlinarith only [hc]
    have hm := mul_le_mul_of_nonneg_left hcoupling
      (mul_nonneg (Nat.cast_nonneg m) hT.le)
    have heq : paperB T*((1/paperB T+(m:ℝ)*(T/paperA T)/paperA T)*T)=
        T+((m:ℝ)*T)*(T*(paperB T/paperA T ^ 2)) := by
      field_simp [(paperA_pos T).ne',(paperB_pos T).ne']
    rw [heq] at hZ
    nlinarith only [hZ,hm]

#print axioms radius_le_of_origin_dist_lt
#print axioms normalized_origin_coordinate_bounds
end
end RicciVerification.Cartesian