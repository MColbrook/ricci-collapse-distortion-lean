module

public import RicciVerification.Completeness
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! True ambient distance upper bounds for spatial motion with the group
coordinate fixed. The polar tensor is bounded above by the ordinary
Euclidean quadratic form, including at the axis. Actual smooth straight
curves and the pinned TauCeti Riemannian curve-velocity theorem give the
metric estimates. No coordinate-distance or covering bound is assumed.
-/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Cartesian
noncomputable section

 theorem metricTensor_spatial_upper {p m : ℕ} (q : Space p m) (w : Fin (p+1) → ℝ) :
    metricTensor q (w,0) (w,0)≤∑i,w i ^ 2 := by
  have hcs : (∑i,q.1 i*w i) ^ 2≤radiusSquared q*(∑i,w i ^ 2) := by
    simpa only [radiusSquared] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q.1 w
  have hm := mul_le_mul_of_nonneg_left hcs (axisCorrection_pos q).le
  rw [metricTensor_self_squares]
  simp only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),
    Finset.sum_const_zero,zero_add,mul_zero,sub_zero,add_zero]
  calc
    _ ≤ sphericalWeight q*(∑i,w i ^ 2)+axisCorrection q*(radiusSquared q*(∑i,w i ^ 2)) :=
      add_le_add le_rfl hm
    _ = (sphericalWeight q+radiusSquared q*axisCorrection q)*(∑i,w i ^ 2) := by ring
    _ = _ := by rw [polar_weights_identity];ring

 def spatialLine {p m : ℕ} (u v : Fin (p+1) → ℝ) (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) (t : ℝ) : Space p m :=
    (u+t • (v-u),h)

 theorem spatialLine_contDiff {p m : ℕ} (u v : Fin (p+1) → ℝ) (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) :
    ContDiff ℝ 1 (spatialLine u v h) := by
  unfold spatialLine
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const

 theorem spatialLine_hasDerivAt {p m : ℕ} (u v : Fin (p+1) → ℝ) (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) (t : ℝ) :
    HasDerivAt (spatialLine u v h) (v-u,0) t := by
  convert ((hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const (v-u))).prodMk
    (hasDerivAt_const t h) using 1
  · rfl
  · simp

 /-- The actual Riemannian ambient distance is at most the ordinary spatial
Euclidean distance when the entire group coordinate is fixed. -/
 theorem spatial_distance_le_sqrt {p m : ℕ} (u v : Fin (p+1) → ℝ) (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (v,h)≤
      Real.sqrt (∑i,(v i-u i) ^ 2) := by
  letI := cartesianRiemannianBundle p m
  letI : MetricSpace (Space p m) := cartesianMetricSpace p m
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Space p m) (Space p m) := cartesianMetricSpace_isRiemannian p m
  let C : ℝ≥0 := ⟨Real.sqrt (∑i,(v i-u i) ^ 2),Real.sqrt_nonneg _⟩
  have hCcoe : (C : ℝ)=Real.sqrt (∑i,(v i-u i) ^ 2) := rfl
  have hL : LipschitzOnWith C (spatialLine u v h) Set.univ := by
    apply TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      (I := 𝓘(ℝ,Space p m)) Set.ordConnected_univ
    · intro t _
      exact (spatialLine_contDiff u v h).contMDiff t
    · intro t _
      change ‖curveVelocity 𝓘(ℝ,Space p m) (spatialLine u v h) t‖≤(C : ℝ)
      rw [tangent_norm_eq_sqrt_tensor,curveVelocity_eq_deriv,(spatialLine_hasDerivAt u v h t).deriv]
      exact Real.sqrt_le_sqrt (metricTensor_spatial_upper (spatialLine u v h t) (v-u))
  have hG : LipschitzWith C (spatialLine u v h) := fun x y => hL (Set.mem_univ x) (Set.mem_univ y)
  have hh := hG.dist_le_mul (0 : ℝ) 1
  simpa only [hCcoe,spatialLine,zero_smul,add_zero,one_smul,add_sub_cancel,Real.dist_eq,
    zero_sub,abs_neg,abs_one,mul_one] using hh

 theorem spatial_distance_le_sum_abs {p m : ℕ} (u v : Fin (p+1) → ℝ) (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (v,h)≤∑i,|v i-u i| := by
  have hd := spatial_distance_le_sqrt u v h
  have hsq : (∑i,(v i-u i) ^ 2)≤(∑i,|v i-u i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin (p+1) => |v i-u i|) (fun i _ => abs_nonneg _)
  have hsum : 0≤∑i : Fin (p+1),|v i-u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnn : 0≤∑i : Fin (p+1),(v i-u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hroot := Real.sq_sqrt hnn
  have hroot0 := Real.sqrt_nonneg (∑i : Fin (p+1),(v i-u i) ^ 2)
  exact hd.trans (by nlinarith only [hsq,hsum,hroot,hroot0])

 theorem spatial_distance_le_of_coordinates {p m : ℕ} (u v : Fin (p+1) → ℝ)
    (h : ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))) {δ : ℝ} (hcoords : ∀i,|v i-u i|≤δ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (v,h)≤(p+1 : ℝ)*δ := by
  apply (spatial_distance_le_sum_abs u v h).trans
  calc
    _ ≤ ∑_i : Fin (p+1),δ := Finset.sum_le_sum fun i _ => hcoords i
    _ = _ := by simp

#print axioms metricTensor_spatial_upper
#print axioms spatialLine_hasDerivAt
#print axioms spatial_distance_le_sqrt
#print axioms spatial_distance_le_sum_abs
#print axioms spatial_distance_le_of_coordinates
end
end RicciVerification.Cartesian