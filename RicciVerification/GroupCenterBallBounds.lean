module

public import RicciVerification.RadialSpatialBallBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! True group-coordinate bounds for actual source balls at arbitrary
spatial centers with identity group coordinate. The real path estimates
from Completeness are reused on the actual controlled radial region.
No ball-box principle or central-coordinate comparison is assumed.
-/
@[expose] public section
open Bundle Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace RicciVerification.Cartesian
noncomputable section
local instance groupCenterRiemannian (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ,Space p m) q) := cartesianRiemannianBundle p m

 theorem curve_zero_group_x_on_region {p m : ℕ} {a b t T S : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : (γ a).2=0)
    (ht : t∈Set.Icc a b) (hT : 0≤T)
    (hlen : (∫⁻ s in Set.Icc a b,ENNReal.ofReal (Real.sqrt
      (metricTensor (γ s) (deriv γ s) (deriv γ s))))≤ENNReal.ofReal T)
    (hregion : ∀s∈Set.Icc a b,radiusSquared (γ s)≤S ^ 2) (i : Fin m) :
    |(γ t).2.1 i|≤T/paperA S := by
  have hpart := (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)).trans hlen
  have hb := covector_bound_of_tensor_length (C := 1/paperA S) γ hγ ht.1 (dx p m i)
    (by simp only [dx_apply,hstart,Prod.fst_zero,Pi.zero_apply])
    (one_div_nonneg.mpr (paperA_pos S).le) hT hpart (by
      intro s hs
      have hsfull : s∈Set.Icc a b := ⟨hs.1,hs.2.trans ht.2⟩
      simpa only [dx_apply,one_div,div_eq_mul_inv,one_mul,mul_comm] using
        horizontal_x_speed_bound_on_region (γ s) (deriv γ s) S (hregion s hsfull) i)
  simpa only [dx_apply,one_div,div_eq_mul_inv,one_mul,mul_comm] using hb

 theorem curve_zero_group_y_on_region {p m : ℕ} {a b t T S : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : (γ a).2=0)
    (ht : t∈Set.Icc a b) (hT : 0≤T)
    (hlen : (∫⁻ s in Set.Icc a b,ENNReal.ofReal (Real.sqrt
      (metricTensor (γ s) (deriv γ s) (deriv γ s))))≤ENNReal.ofReal T)
    (hregion : ∀s∈Set.Icc a b,radiusSquared (γ s)≤S ^ 2) (i : Fin m) :
    |(γ t).2.2.1 i|≤T/paperA S := by
  have hpart := (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)).trans hlen
  have hb := covector_bound_of_tensor_length (C := 1/paperA S) γ hγ ht.1 (dy p m i)
    (by simp only [dy_apply,hstart,Prod.snd_zero,Prod.fst_zero,Pi.zero_apply])
    (one_div_nonneg.mpr (paperA_pos S).le) hT hpart (by
      intro s hs
      have hsfull : s∈Set.Icc a b := ⟨hs.1,hs.2.trans ht.2⟩
      simpa only [dy_apply,one_div,div_eq_mul_inv,one_mul,mul_comm] using
        horizontal_y_speed_bound_on_region (γ s) (deriv γ s) S (hregion s hsfull) i)
  simpa only [dy_apply,one_div,div_eq_mul_inv,one_mul,mul_comm] using hb

 theorem curve_zero_group_z_on_region {p m : ℕ} {a b t T S : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : (γ a).2=0)
    (ht : t∈Set.Icc a b) (hT : 0≤T)
    (hlen : (∫⁻ s in Set.Icc a b,ENNReal.ofReal (Real.sqrt
      (metricTensor (γ s) (deriv γ s) (deriv γ s))))≤ENNReal.ofReal T)
    (hregion : ∀s∈Set.Icc a b,radiusSquared (γ s)≤S ^ 2) :
    |(γ t).2.2.2|≤(1/paperB S+(m : ℝ)*(T/paperA S)/paperA S)*T := by
  have hpart := (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)).trans hlen
  apply covector_bound_of_tensor_length γ hγ ht.1 (dz p m)
    (by simp only [dz_apply,hstart,Prod.snd_zero])
    (show 0≤1/paperB S+(m : ℝ)*(T/paperA S)/paperA S by positivity [paperA_pos S,paperB_pos S]) hT hpart
  intro s hs
  have hsfull : s∈Set.Icc a b := ⟨hs.1,hs.2.trans ht.2⟩
  have hsum : (∑i : Fin m,|(γ s).2.1 i|)≤(m : ℝ)*(T/paperA S) := by
    calc
      _ ≤ ∑_i : Fin m,T/paperA S := Finset.sum_le_sum fun i _ =>
        curve_zero_group_x_on_region γ hγ hstart hsfull hT hlen hregion i
      _ = _ := by simp
  have hcoef : 1/paperB S+(∑i : Fin m,|(γ s).2.1 i|)/paperA S≤
      1/paperB S+(m : ℝ)*(T/paperA S)/paperA S := by
    linarith only [div_le_div_of_nonneg_right hsum (paperA_pos S).le]
  exact (central_coordinate_speed_bound_on_region (γ s) (deriv γ s) S (hregion s hsfull)).trans
    (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))

 /-- Every actual ball centered at group identity has one uniform normalized
horizontal/central box, with weights taken at its true outer radius. -/
 theorem zero_group_ball_bounds {p m : ℕ} (o q : Space p m) (ho : o.2=0) {T : ℝ}
    (hd : @dist (Space p m) (cartesianMetricSpace p m).toDist o q<T) :
    let S := Real.sqrt (radiusSquared o)+T
    (∀i : Fin m,paperA S*|q.2.1 i|≤T) ∧
      (∀i : Fin m,paperA S*|q.2.2.1 i|≤T) ∧
      paperB S*|q.2.2.2|≤(1+(m : ℝ)/20)*T := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  have hT : 0<T := lt_of_le_of_lt dist_nonneg hd
  let S := Real.sqrt (radiusSquared o)+T
  have hS : 0≤S := add_nonneg (Real.sqrt_nonneg _) hT.le
  have hTS : T≤S := by dsimp [S];linarith only [Real.sqrt_nonneg (radiusSquared o)]
  have hed : riemannianEDist 𝓘(ℝ,Space p m) o q<ENNReal.ofReal T := by
    rw [←cartesianMetricSpace_edist_eq,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0:ℝ)<1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have he : (∫⁻ s in Set.Icc (0:ℝ) 1,ENNReal.ofReal
      (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s))))≤ENNReal.ofReal T := by
    rw [←pathELength_eq_tensor_integral]
    exact hlen.le
  have hregion (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : radiusSquared (γ t)≤S ^ 2 := by
    simpa only [h0] using curve_radial_region γ hγ' ht hT.le he
  have hstart : (γ 0).2=0 := by rw [h0,ho]
  have ht : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hx (i : Fin m) := curve_zero_group_x_on_region γ hγ' hstart ht hT.le he hregion i
  have hy (i : Fin m) := curve_zero_group_y_on_region γ hγ' hstart ht hT.le he hregion i
  have hz := curve_zero_group_z_on_region γ hγ' hstart ht hT.le he hregion
  rw [h1] at hx hy hz
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [mul_comm] using (le_div_iff₀ (paperA_pos S)).mp (hx i)
  · intro i
    simpa only [mul_comm] using (le_div_iff₀ (paperA_pos S)).mp (hy i)
  · have hQ : 0≤paperB S/paperA S ^ 2 := div_nonneg (paperB_pos S).le (sq_nonneg _)
    have hcoupling : T*(paperB S/paperA S ^ 2)≤1/20 := by
      have hc := WarpComparison.coupling_radial_bound hS
      have hm := mul_le_mul_of_nonneg_right hTS hQ
      nlinarith only [hc,hm]
    have hZ := mul_le_mul_of_nonneg_left hz (paperB_pos S).le
    have hm := mul_le_mul_of_nonneg_left hcoupling (mul_nonneg (Nat.cast_nonneg m) hT.le)
    have heq : paperB S*((1/paperB S+(m : ℝ)*(T/paperA S)/paperA S)*T)=
        T+((m : ℝ)*T)*(T*(paperB S/paperA S ^ 2)) := by field_simp [(paperA_pos S).ne',(paperB_pos S).ne']
    rw [heq] at hZ
    nlinarith only [hZ,hm]

#print axioms curve_zero_group_x_on_region
#print axioms curve_zero_group_y_on_region
#print axioms curve_zero_group_z_on_region
#print axioms zero_group_ball_bounds
end
end RicciVerification.Cartesian