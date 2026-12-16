module

public import RicciVerification.OrbitDistance
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! True ambient group-coordinate box estimates at a fixed spatial point.
The source's dz-x.dy term is retained. Ordinary smooth affine paths and
canonical kernel-checked path-length inequalities prove the bounds.
-/
@[expose] public section
open Bundle Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace RicciVerification.Cartesian
noncomputable section
local instance (p m : ℕ) : RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ,Space p m) q) :=
  cartesianRiemannianBundle p m

 theorem distance_le_of_curve_tensor_bound {p m : ℕ} (γ : ℝ → Space p m)
    (hγ : ContDiff ℝ 1 γ) {C : ℝ} (hC : 0≤C)
    (hb : ∀t ∈ Set.Icc (0:ℝ) 1,metricTensor (γ t) (deriv γ t) (deriv γ t)≤C ^ 2) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (γ 0) (γ 1)≤C := by
  apply Orbit.distance_le_curve γ hγ (by norm_num : (0:ℝ)≤1) hC
  rw [pathELength_eq_tensor_integral]
  calc
    _ ≤ ∫⁻ _t in Set.Icc (0:ℝ) 1,ENNReal.ofReal C := by
      apply MeasureTheory.setLIntegral_mono' measurableSet_Icc
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      have hs := Real.sq_sqrt (metricTensor_nonneg (γ t) (deriv γ t))
      have hn := Real.sqrt_nonneg (metricTensor (γ t) (deriv γ t) (deriv γ t))
      nlinarith only [hb t ht,hs,hn,hC]
    _ = _ := by simp [MeasureTheory.setLIntegral_const,Real.volume_Icc]

 theorem metricTensor_group_upper {p m : ℕ} (q : Space p m)
    (w : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) {B : ℝ}
    (hB : 0≤B) (hx : ∀i,|q.2.1 i|≤B) :
    metricTensor q (0,w) (0,w)≤
      (horizontalWeight q*((∑i,|w.1 i|)+(∑i,|w.2.1 i|))+
        centralWeight q*(|w.2.2|+B*(∑i,|w.2.1 i|))) ^ 2 := by
  let X : ℝ := ∑i,|w.1 i|
  let Y : ℝ := ∑i,|w.2.1 i|
  let Z : ℝ := |w.2.2|+B*Y
  have hX : 0≤X := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hY : 0≤Y := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hZ : 0≤Z := add_nonneg (abs_nonneg _) (mul_nonneg hB hY)
  have hxx : (∑i,w.1 i ^ 2)≤X ^ 2 := by
    simpa only [X,sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin m => |w.1 i|) (fun i _ => abs_nonneg _)
  have hyy : (∑i,w.2.1 i ^ 2)≤Y ^ 2 := by
    simpa only [Y,sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin m => |w.2.1 i|) (fun i _ => abs_nonneg _)
  have hhor : (∑i,w.1 i ^ 2)+(∑i,w.2.1 i ^ 2)≤(X+Y) ^ 2 := by
    nlinarith only [hxx,hyy,mul_nonneg hX hY]
  have htheta : |w.2.2-∑i,q.2.1 i*w.2.1 i|≤Z := by
    calc
      _ ≤ |w.2.2|+|∑i,q.2.1 i*w.2.1 i| := abs_sub _ _
      _ ≤ |w.2.2|+∑i,|q.2.1 i*w.2.1 i| := add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ |w.2.2|+∑i,B*|w.2.1 i| := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
      _ = Z := by dsimp [Z,Y];rw [Finset.mul_sum]
  have hthetaSq := (sq_le_sq₀ (abs_nonneg _) hZ).mpr htheta
  rw [sq_abs] at hthetaSq
  have hH := mul_le_mul_of_nonneg_left hhor (sq_nonneg (horizontalWeight q))
  have hV := mul_le_mul_of_nonneg_left hthetaSq (sq_nonneg (centralWeight q))
  have hcross := mul_nonneg (mul_nonneg (horizontalWeight_pos q).le (add_nonneg hX hY))
    (mul_nonneg (centralWeight_pos q).le hZ)
  rw [metricTensor_self_squares]
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,mul_zero,zero_add]
  change _ ≤ (horizontalWeight q*(X+Y)+centralWeight q*Z) ^ 2
  nlinarith only [hH,hV,hcross]

 def groupBoxLine {p m : ℕ} (u : Fin (p+1) → ℝ)
    (h k : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) (t : ℝ) : Space p m := (u,h+t • (k-h))

 theorem groupBoxLine_contDiff {p m : ℕ} (u : Fin (p+1) → ℝ)
    (h k : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) : ContDiff ℝ 1 (groupBoxLine u h k) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))

 theorem groupBoxLine_hasDerivAt {p m : ℕ} (u : Fin (p+1) → ℝ)
    (h k : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) (t : ℝ) :
    HasDerivAt (groupBoxLine u h k) (0,k-h) t := by
  convert (hasDerivAt_const t u).prodMk
    ((hasDerivAt_const t h).add ((hasDerivAt_id t).smul_const (k-h))) using 1
  · rfl
  · simp

 /-- Fixed-spatial-point affine interpolation gives an explicit actual
ambient bound, retaining the group cross term throughout the path. -/
 theorem group_box_distance_le {p m : ℕ} (u : Fin (p+1) → ℝ)
    (h k : (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)) {B : ℝ}
    (hB : 0≤B) (hh : ∀i,|h.1 i|≤B) (hk : ∀i,|k.1 i|≤B) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (u,h) (u,k)≤
      horizontalWeight (u,h)*((∑i,|k.1 i-h.1 i|)+(∑i,|k.2.1 i-h.2.1 i|))+
        centralWeight (u,h)*(|k.2.2-h.2.2|+B*(∑i,|k.2.1 i-h.2.1 i|)) := by
  let C : ℝ := horizontalWeight (u,h)*((∑i,|k.1 i-h.1 i|)+(∑i,|k.2.1 i-h.2.1 i|))+
    centralWeight (u,h)*(|k.2.2-h.2.2|+B*(∑i,|k.2.1 i-h.2.1 i|))
  have hC : 0≤C := by
    exact add_nonneg (mul_nonneg (horizontalWeight_pos (u,h)).le
      (add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)))
      (mul_nonneg (centralWeight_pos (u,h)).le (add_nonneg (abs_nonneg _)
        (mul_nonneg hB (Finset.sum_nonneg fun i _ => abs_nonneg _))))
  have hdist := distance_le_of_curve_tensor_bound (groupBoxLine u h k) (groupBoxLine_contDiff u h k) hC (by
    intro t ht
    rw [(groupBoxLine_hasDerivAt u h k t).deriv]
    have hx (i : Fin m) : |(groupBoxLine u h k t).2.1 i|≤B := by
      change |h.1 i+t*(k.1 i-h.1 i)|≤B
      rw [show h.1 i+t*(k.1 i-h.1 i)=(1-t)*h.1 i+t*k.1 i by ring]
      calc
        _ ≤ |(1-t)*h.1 i|+|t*k.1 i| := abs_add_le _ _
        _ = (1-t)*|h.1 i|+t*|k.1 i| := by
          rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [ht.2]),abs_of_nonneg ht.1]
        _ ≤ (1-t)*B+t*B := add_le_add
          (mul_le_mul_of_nonneg_left (hh i) (by linarith [ht.2])) (mul_le_mul_of_nonneg_left (hk i) ht.1)
        _ = B := by ring
    have hb := metricTensor_group_upper (groupBoxLine u h k t) (k-h) hB hx
    exact hb)
  simpa only [groupBoxLine,zero_smul,add_zero,one_smul,add_sub_cancel] using hdist

#print axioms distance_le_of_curve_tensor_bound
#print axioms metricTensor_group_upper
#print axioms groupBoxLine_hasDerivAt
#print axioms group_box_distance_le
end
end RicciVerification.Cartesian