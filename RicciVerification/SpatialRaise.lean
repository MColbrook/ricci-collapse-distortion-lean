module

public import RicciVerification.SpatialDistanceUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A concrete small spatial displacement reaching a positive radius.
Only the first Cartesian coordinate is changed, outwards by delta.
The true ambient movement cost is at most delta at every group point.
No continuity or contraction assertion for this selection map is needed.
-/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Cartesian
noncomputable section

 def raiseSpatial {p : ℕ} (δ : ℝ) (u : Fin (p+1) → ℝ) (i : Fin (p+1)) : ℝ :=
    if i=0 then u i+(if 0≤u i then δ else -δ) else u i

 theorem raiseSpatial_first_abs {p : ℕ} {δ : ℝ} (hδ : 0≤δ) (u : Fin (p+1) → ℝ) :
    δ≤|raiseSpatial δ u 0| := by
  by_cases hu : 0≤u 0
  · simp only [raiseSpatial,ite_true,hu]
    rw [abs_of_nonneg (add_nonneg hu hδ)]
    linarith
  · have hn : u 0+ -δ≤0 := by linarith
    simp only [raiseSpatial,ite_true,if_neg hu]
    rw [abs_of_nonpos hn]
    linarith

 theorem raiseSpatial_sum_abs {p : ℕ} {δ : ℝ} (hδ : 0≤δ) (u : Fin (p+1) → ℝ) :
    (∑i,|raiseSpatial δ u i-u i|)=δ := by
  classical
  rw [Finset.sum_eq_single (0 : Fin (p+1))]
  · by_cases hu : 0≤u 0 <;> simp [raiseSpatial,hu,abs_of_nonneg hδ]
  · intro i _ hi
    simp only [raiseSpatial,if_neg hi,sub_self,abs_zero]
  · simp

 theorem raiseSpatial_radius_ge {p m : ℕ} {δ : ℝ} (hδ : 0≤δ)
    (u : Fin (p+1) → ℝ) (h : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) :
    δ≤Real.sqrt (radiusSquared (raiseSpatial δ u,h)) := by
  have ha := raiseSpatial_first_abs hδ u
  have hs : (raiseSpatial δ u 0) ^ 2≤radiusSquared (raiseSpatial δ u,h) :=
    Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg (raiseSpatial δ u j)) (Finset.mem_univ _)
  have hδsq : δ ^ 2≤radiusSquared (raiseSpatial δ u,h) := by
    have hh := (sq_le_sq₀ hδ (abs_nonneg _)).mpr ha
    rw [sq_abs] at hh
    exact hh.trans hs
  have hh := Real.sqrt_le_sqrt hδsq
  simpa only [Real.sqrt_sq hδ] using hh

 theorem raiseSpatial_distance_le {p m : ℕ} {δ : ℝ} (hδ : 0≤δ)
    (u : Fin (p+1) → ℝ) (h : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (raiseSpatial δ u,h)≤δ := by
  have hd := spatial_distance_le_sum_abs u (raiseSpatial δ u) h
  rw [raiseSpatial_sum_abs hδ] at hd
  exact hd

 theorem raiseSpatial_mixed_distance_le {p m : ℕ} {δ E : ℝ} (hδ : 0≤δ)
    (u v : Fin (p+1) → ℝ) (h : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ))
    (huv : ∀i,|v i-u i|≤E) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (raiseSpatial δ v,h)≤(p+1 : ℝ)*E+δ := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  have ht := dist_triangle (u,h) (v,h) (raiseSpatial δ v,h)
  exact ht.trans (add_le_add (spatial_distance_le_of_coordinates u v h huv) (raiseSpatial_distance_le hδ v h))

#print axioms raiseSpatial_first_abs
#print axioms raiseSpatial_sum_abs
#print axioms raiseSpatial_radius_ge
#print axioms raiseSpatial_distance_le
#print axioms raiseSpatial_mixed_distance_le
end
end RicciVerification.Cartesian