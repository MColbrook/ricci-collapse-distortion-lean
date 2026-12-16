module

public import RicciVerification.OrbitDistance
public import RicciVerification.WarpRadiusComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! True radial and spatial coordinate confinement for every actual source
ball, at arbitrary centers. Covector variation and smooth near-minimizers
are reused from Completeness and canonical Riemannian path geometry.
The linear spatial coordinates are controlled without differentiating
angular normalization, including along paths through the polar axis.
-/
@[expose] public section
open Bundle Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace RicciVerification.Cartesian
noncomputable section
local instance radialSpatialRiemannian (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ,Space p m) q) := cartesianRiemannianBundle p m

 def polarSpatialWeight (r : ℝ) : ℝ := paperU r ^ (-(1:ℝ)/4)

 theorem polarSpatialWeight_pos (r : ℝ) : 0<polarSpatialWeight r := Real.rpow_pos_of_pos (paperU_pos r) _

 theorem polarSpatialWeight_sq (r : ℝ) : polarSpatialWeight r ^ 2=paperU r ^ (-(1:ℝ)/2) := by
  unfold polarSpatialWeight
  rw [←Real.rpow_mul_natCast (paperU_pos r).le]
  congr 1
  norm_num

 theorem polarSpatialWeight_le_scaled {r s K : ℝ} (hr : 0≤r) (hs : 0≤s) (hK : 1≤K)
    (hsr : s≤K*r) : polarSpatialWeight r≤K ^ 2*polarSpatialWeight s := by
  have hKsq : 1≤K ^ 2 := by nlinarith
  simpa only [polarSpatialWeight,neg_div] using
    WarpComparison.negative_power_compare (paperU_pos r) (paperU_pos s) hKsq
      (WarpComparison.paperU_le_scaled hr hs hK hsr) (by norm_num : (0:ℝ)≤1/4)
      (by norm_num : (1:ℝ)/4≤1)

 theorem spatial_coordinate_speed_on_region {p m : ℕ} (q v : Space p m) (S : ℝ)
    (hq : radiusSquared q≤S ^ 2) (i : Fin (p+1)) :
    polarSpatialWeight S*|v.1 i|≤Real.sqrt (metricTensor q v v) := by
  have hU : baseU q≤paperU S := by dsimp [baseU,paperU];linarith only [hq]
  have hcoeff : polarSpatialWeight S ^ 2≤sphericalWeight q := by
    rw [polarSpatialWeight_sq]
    exact Real.rpow_le_rpow_of_nonpos (baseU_pos q) hU (by norm_num)
  have hi : v.1 i ^ 2≤∑j,v.1 j ^ 2 := Finset.single_le_sum
    (fun j (_ : j∈Finset.univ) => sq_nonneg (v.1 j)) (Finset.mem_univ _)
  have h0 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (v.1 i))
  have h1 := mul_le_mul_of_nonneg_left hi (sphericalWeight_pos q).le
  have hp := metricTensor_controls_polar q v
  have hac := mul_nonneg (axisCorrection_pos q).le (sq_nonneg (∑j,q.1 j*v.1 j))
  have hmetric : polarSpatialWeight S ^ 2*v.1 i ^ 2≤metricTensor q v v := by linarith only [h0,h1,hp,hac]
  apply (sq_le_sq₀ (mul_nonneg (polarSpatialWeight_pos S).le (abs_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,sq_abs,Real.sq_sqrt (metricTensor_nonneg q v)]
  exact hmetric

 theorem spatial_curve_variation_on_region {p m : ℕ} {a b S : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a≤b)
    (hregion : ∀t∈Set.Icc a b,radiusSquared (γ t)≤S ^ 2) (i : Fin (p+1)) :
    ‖(γ b).1 i-(γ a).1 i‖ₑ≤ENNReal.ofReal (1/polarSpatialWeight S)*
      ∫⁻ t in Set.Icc a b,ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  apply covector_curve_variation γ hγ hab (du p m i) (one_div_nonneg.mpr (polarSpatialWeight_pos S).le)
  intro t ht
  have hs := spatial_coordinate_speed_on_region (γ t) (deriv γ t) S (hregion t ht) i
  have hd : |(deriv γ t).1 i|≤Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))/polarSpatialWeight S :=
    (le_div_iff₀ (polarSpatialWeight_pos S)).mpr (by simpa only [mul_comm] using hs)
  simpa only [du_apply,div_eq_mul_inv,one_mul,mul_comm] using hd

 /-- Actual ball confinement at every center, with one spatial scale
chosen before every coordinate. No existence of a minimizing geodesic is used. -/
 theorem radial_spatial_bounds_of_dist_lt {p m : ℕ} (o q : Space p m) {T : ℝ}
    (hd : @dist (Space p m) (cartesianMetricSpace p m).toDist o q<T) :
    |Real.sqrt (radiusSquared q)-Real.sqrt (radiusSquared o)|≤T ∧
      ∀i : Fin (p+1),polarSpatialWeight (Real.sqrt (radiusSquared o)+T)*|q.1 i-o.1 i|≤T := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  have hT : 0<T := lt_of_le_of_lt dist_nonneg hd
  have hed : riemannianEDist 𝓘(ℝ,Space p m) o q<ENNReal.ofReal T := by
    rw [←cartesianMetricSpace_edist_eq,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0:ℝ)<1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have he : (∫⁻ t in Set.Icc (0:ℝ) 1,ENNReal.ofReal
      (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))))≤ENNReal.ofReal T := by
    rw [←pathELength_eq_tensor_integral]
    exact hlen.le
  have hregion (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      radiusSquared (γ t)≤(Real.sqrt (radiusSquared o)+T) ^ 2 := by
    have hb := curve_radial_region γ hγ' ht hT.le he
    simpa only [h0] using hb
  constructor
  · have hv := radius_curve_variation γ hγ' (by norm_num : (0:ℝ)≤1)
    rw [h1,h0,Real.enorm_eq_ofReal_abs] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hT.le).mp (hv.trans he)
  · intro i
    let S : ℝ := Real.sqrt (radiusSquared o)+T
    have hv := spatial_curve_variation_on_region γ hγ' (by norm_num : (0:ℝ)≤1) hregion i
    rw [h1,h0,Real.enorm_eq_ofReal_abs] at hv
    have hc : 0≤1/polarSpatialWeight S := one_div_nonneg.mpr (polarSpatialWeight_pos S).le
    have hm := mul_le_mul_of_nonneg_left he (bot_le : (0:ℝ≥0∞)≤ENNReal.ofReal (1/polarSpatialWeight S))
    rw [←ENNReal.ofReal_mul hc] at hm
    have hreal : |q.1 i-o.1 i|≤(1/polarSpatialWeight S)*T :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hT.le)).mp (hv.trans hm)
    calc
      _ ≤ polarSpatialWeight S*((1/polarSpatialWeight S)*T) :=
        mul_le_mul_of_nonneg_left hreal (polarSpatialWeight_pos S).le
      _ = T := by field_simp [(polarSpatialWeight_pos S).ne']

#print axioms polarSpatialWeight_le_scaled
#print axioms spatial_coordinate_speed_on_region
#print axioms spatial_curve_variation_on_region
#print axioms radial_spatial_bounds_of_dist_lt
end
end RicciVerification.Cartesian