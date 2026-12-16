module

public import RicciVerification.MetricTensor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates toward completeness of the actual Cartesian metric

The inequalities concern `Cartesian.metricTensor`, including its exact
Heisenberg central covector. Smooth radial exhaustion functions avoid
differentiating the radial norm at its zero. Completeness is not assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ContDiff ENNReal Topology
open Set MeasureTheory Filter

namespace RicciVerification.Cartesian

noncomputable section

theorem metricTensor_self_squares {p m : ℕ} (q v : Space p m) :
    metricTensor q v v =
      sphericalWeight q * (∑ i, (v.1 i) ^ 2) +
      axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2 +
      (horizontalWeight q) ^ 2 *
        ((∑ i, (v.2.1 i) ^ 2) + ∑ i, (v.2.2.1 i) ^ 2) +
      (centralWeight q) ^ 2 * (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) ^ 2 := by
  simpa only [pow_two] using metricTensor_apply q v v

/-- The rationalized Cartesian polar coefficients give radial coefficient one. -/
theorem polar_weights_identity {p m : ℕ} (q : Space p m) :
    sphericalWeight q + radiusSquared q * axisCorrection q = 1 := by
  simpa only [mul_comm] using sphericalWeight_add_correction q

theorem metricTensor_controls_polar {p m : ℕ} (q v : Space p m) :
    sphericalWeight q * (∑ i, (v.1 i) ^ 2) +
      axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2 ≤ metricTensor q v v := by
  rw [metricTensor_self_squares]
  have hhor : 0 ≤ (horizontalWeight q) ^ 2 *
      ((∑ i, (v.2.1 i) ^ 2) + ∑ i, (v.2.2.1 i) ^ 2) := by positivity
  have hcen : 0 ≤ (centralWeight q) ^ 2 *
      (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) ^ 2 := by positivity
  linarith

/-- The key actual radial quadratic estimate, valid on the polar axis too. -/
theorem radialCovector_square_le_metric {p m : ℕ} (q v : Space p m) :
    (∑ i, q.1 i * v.1 i) ^ 2 ≤ radiusSquared q * metricTensor q v v := by
  have hcs : (∑ i, q.1 i * v.1 i) ^ 2 ≤
      radiusSquared q * (∑ i, (v.1 i) ^ 2) := by
    simpa only [radiusSquared] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q.1 v.1
  have hmul := mul_le_mul_of_nonneg_left hcs (sphericalWeight_pos q).le
  calc
    _ = (sphericalWeight q + radiusSquared q * axisCorrection q) *
        (∑ i, q.1 i * v.1 i) ^ 2 := by rw [polar_weights_identity]; ring
    _ ≤ sphericalWeight q * (radiusSquared q * (∑ i, (v.1 i) ^ 2)) +
        radiusSquared q * axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2 := by
      nlinarith
    _ = radiusSquared q *
        (sphericalWeight q * (∑ i, (v.1 i) ^ 2) +
          axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2) := by ring
    _ ≤ radiusSquared q * metricTensor q v v :=
      mul_le_mul_of_nonneg_left (metricTensor_controls_polar q v)
        (radiusSquared_nonneg q)

theorem metricTensor_controls_horizontal {p m : ℕ} (q v : Space p m) :
    (horizontalWeight q) ^ 2 *
      ((∑ i, (v.2.1 i) ^ 2) + ∑ i, (v.2.2.1 i) ^ 2) ≤ metricTensor q v v := by
  rw [metricTensor_self_squares]
  have hD : 0 ≤ sphericalWeight q * (∑ i, (v.1 i) ^ 2) := by
    exact mul_nonneg (sphericalWeight_pos q).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK : 0 ≤ axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2 :=
    mul_nonneg (axisCorrection_pos q).le (sq_nonneg _)
  have hC : 0 ≤ (centralWeight q) ^ 2 *
      (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) ^ 2 := by positivity
  linarith

theorem metricTensor_controls_central {p m : ℕ} (q v : Space p m) :
    (centralWeight q) ^ 2 * (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) ^ 2 ≤
      metricTensor q v v := by
  rw [metricTensor_self_squares]
  have hD : 0 ≤ sphericalWeight q * (∑ i, (v.1 i) ^ 2) :=
    mul_nonneg (sphericalWeight_pos q).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK : 0 ≤ axisCorrection q * (∑ i, q.1 i * v.1 i) ^ 2 :=
    mul_nonneg (axisCorrection_pos q).le (sq_nonneg _)
  have hH : 0 ≤ (horizontalWeight q) ^ 2 *
      ((∑ i, (v.2.1 i) ^ 2) + ∑ i, (v.2.2.1 i) ^ 2) := by positivity
  linarith

theorem horizontal_x_speed_bound {p m : ℕ} (q v : Space p m) (i : Fin m) :
    |v.2.1 i| ≤ Real.sqrt (metricTensor q v v) / horizontalWeight q := by
  have hs : (v.2.1 i) ^ 2 ≤ ∑ j : Fin m, (v.2.1 j) ^ 2 :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v.2.1 j))
      (Finset.mem_univ i)
  have hh := metricTensor_controls_horizontal q v
  have hY : 0 ≤ ∑ j : Fin m, (v.2.2.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (horizontalWeight q * |v.2.1 i|) ^ 2 ≤ metricTensor q v v := by
    have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (horizontalWeight q))
    have hmulY := mul_nonneg (sq_nonneg (horizontalWeight q)) hY
    rw [mul_pow, sq_abs]
    nlinarith
  have hb := Real.le_sqrt_of_sq_le hsq
  exact (le_div_iff₀ (horizontalWeight_pos q)).mpr (by nlinarith [hb])

theorem horizontal_y_speed_bound {p m : ℕ} (q v : Space p m) (i : Fin m) :
    |v.2.2.1 i| ≤ Real.sqrt (metricTensor q v v) / horizontalWeight q := by
  have hs : (v.2.2.1 i) ^ 2 ≤ ∑ j : Fin m, (v.2.2.1 j) ^ 2 :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v.2.2.1 j))
      (Finset.mem_univ i)
  have hh := metricTensor_controls_horizontal q v
  have hX : 0 ≤ ∑ j : Fin m, (v.2.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (horizontalWeight q * |v.2.2.1 i|) ^ 2 ≤ metricTensor q v v := by
    have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (horizontalWeight q))
    have hmulX := mul_nonneg (sq_nonneg (horizontalWeight q)) hX
    rw [mul_pow, sq_abs]
    nlinarith
  have hb := Real.le_sqrt_of_sq_le hsq
  exact (le_div_iff₀ (horizontalWeight_pos q)).mpr (by nlinarith [hb])

theorem central_form_speed_bound {p m : ℕ} (q v : Space p m) :
    |v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i| ≤
      Real.sqrt (metricTensor q v v) / centralWeight q := by
  have hh := metricTensor_controls_central q v
  have hsq : (centralWeight q * |v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i|) ^ 2 ≤
      metricTensor q v v := by
    rw [mul_pow, sq_abs]
    exact hh
  have hb := Real.le_sqrt_of_sq_le hsq
  exact (le_div_iff₀ (centralWeight_pos q)).mpr (by nlinarith [hb])

/-- Actual central-coordinate velocity, including the horizontal area term. -/
theorem central_coordinate_speed_bound {p m : ℕ} (q v : Space p m) :
    |v.2.2.2| ≤
      (1 / centralWeight q + (∑ i, |q.2.1 i|) / horizontalWeight q) *
        Real.sqrt (metricTensor q v v) := by
  have hs : |∑ i, q.2.1 i * v.2.2.1 i| ≤
      (∑ i, |q.2.1 i|) * (Real.sqrt (metricTensor q v v) / horizontalWeight q) := by
    calc
      _ ≤ ∑ i, |q.2.1 i * v.2.2.1 i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |q.2.1 i| * |v.2.2.1 i| := by simp only [abs_mul]
      _ ≤ ∑ i, |q.2.1 i| *
          (Real.sqrt (metricTensor q v v) / horizontalWeight q) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (horizontal_y_speed_bound q v i) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have htri : |v.2.2.2| ≤
      |v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i| + |∑ i, q.2.1 i * v.2.2.1 i| := by
    simpa only [sub_add_cancel] using
      abs_add_le (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) (∑ i, q.2.1 i * v.2.2.1 i)
  calc
    _ ≤ Real.sqrt (metricTensor q v v) / centralWeight q +
        (∑ i, |q.2.1 i|) *
          (Real.sqrt (metricTensor q v v) / horizontalWeight q) := by
      linarith [central_form_speed_bound q v]
    _ = _ := by ring

theorem horizontalWeight_lower_on_region {p m : ℕ} (q : Space p m) (R : ℝ)
    (hR : radiusSquared q ≤ R ^ 2) : paperA R ≤ horizontalWeight q := by
  have hU : baseU q ≤ paperU R := by simp only [baseU, paperU]; linarith
  have hL : baseL q ≤ paperL R := by
    simp only [baseL, paperL]
    linarith [Real.log_le_log (baseU_pos q) hU]
  exact Real.rpow_le_rpow_of_nonpos (baseL_pos q) hL (by norm_num)

theorem centralWeight_lower_on_region {p m : ℕ} (q : Space p m) (R : ℝ)
    (hR : radiusSquared q ≤ R ^ 2) : paperB R ≤ centralWeight q := by
  have hU : baseU q ≤ paperU R := by simp only [baseU, paperU]; linarith
  have hL : baseL q ≤ paperL R := by
    simp only [baseL, paperL]
    linarith [Real.log_le_log (baseU_pos q) hU]
  have hpU := Real.rpow_le_rpow_of_nonpos (baseU_pos q) hU
    (show (-(1 : ℝ) / 2) ≤ 0 by norm_num)
  have hpL := Real.rpow_le_rpow_of_nonpos (baseL_pos q) hL
    (show (-(3 : ℝ) / 4) ≤ 0 by norm_num)
  have hmul := mul_le_mul hpU hpL
    (Real.rpow_pos_of_pos (paperL_pos R) _).le
    (Real.rpow_pos_of_pos (baseU_pos q) _).le
  exact mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem horizontal_x_speed_bound_on_region {p m : ℕ} (q v : Space p m)
    (R : ℝ) (hR : radiusSquared q ≤ R ^ 2) (i : Fin m) :
    |v.2.1 i| ≤ Real.sqrt (metricTensor q v v) / paperA R := by
  have hweights := horizontalWeight_lower_on_region q R hR
  have hmul := mul_le_mul_of_nonneg_right hweights (abs_nonneg (v.2.1 i))
  have hb := (le_div_iff₀ (horizontalWeight_pos q)).mp (horizontal_x_speed_bound q v i)
  exact (le_div_iff₀ (paperA_pos R)).mpr (by nlinarith)

theorem horizontal_y_speed_bound_on_region {p m : ℕ} (q v : Space p m)
    (R : ℝ) (hR : radiusSquared q ≤ R ^ 2) (i : Fin m) :
    |v.2.2.1 i| ≤ Real.sqrt (metricTensor q v v) / paperA R := by
  have hweights := horizontalWeight_lower_on_region q R hR
  have hmul := mul_le_mul_of_nonneg_right hweights (abs_nonneg (v.2.2.1 i))
  have hb := (le_div_iff₀ (horizontalWeight_pos q)).mp (horizontal_y_speed_bound q v i)
  exact (le_div_iff₀ (paperA_pos R)).mpr (by nlinarith)

theorem central_form_speed_bound_on_region {p m : ℕ} (q v : Space p m)
    (R : ℝ) (hR : radiusSquared q ≤ R ^ 2) :
    |v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i| ≤
      Real.sqrt (metricTensor q v v) / paperB R := by
  have hweights := centralWeight_lower_on_region q R hR
  have hmul := mul_le_mul_of_nonneg_right hweights
    (abs_nonneg (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i))
  have hb := (le_div_iff₀ (centralWeight_pos q)).mp (central_form_speed_bound q v)
  exact (le_div_iff₀ (paperB_pos R)).mpr (by nlinarith)

theorem central_coordinate_speed_bound_on_region {p m : ℕ} (q v : Space p m)
    (R : ℝ) (hR : radiusSquared q ≤ R ^ 2) :
    |v.2.2.2| ≤ (1 / paperB R + (∑ i, |q.2.1 i|) / paperA R) *
      Real.sqrt (metricTensor q v v) := by
  have hb := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (paperB_pos R) (centralWeight_lower_on_region q R hR)
  have ha := div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (q.2.1 i))
    (paperA_pos R) (horizontalWeight_lower_on_region q R hR)
  exact (central_coordinate_speed_bound q v).trans
    (mul_le_mul_of_nonneg_right (add_le_add hb ha) (Real.sqrt_nonneg _))

/-- Smooth approximation to the radius, defined even at the polar axis. -/
def smoothRadius {p m : ℕ} (ε : ℝ) (q : Space p m) : ℝ :=
  Real.sqrt (ε + radiusSquared q)

theorem radiusSquared_hasFDerivAt {p m : ℕ} (q : Space p m) :
    HasFDerivAt (@radiusSquared p m) ((2 : ℝ) • radialCovector q) q := by
  have h (i : Fin (p + 1)) :
      HasFDerivAt (fun z : Space p m => (z.1 i) ^ 2)
        ((2 * q.1 i) • du p m i) q := by
    simpa using (du p m i).hasFDerivAt.pow 2
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  have heq : (∑ i : Fin (p + 1), (2 * q.1 i) • du p m i) =
      (2 : ℝ) • radialCovector q := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [radialCovector, smul_apply, sum_apply, smul_eq_mul, du_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hs
  exact hs

theorem smoothRadius_contDiff {p m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (@smoothRadius p m ε) := by
  apply ((contDiff_const.add (radiusSquared_contDiff p m)).sqrt ?_).of_le (by simp)
  intro q
  have hs := radiusSquared_nonneg q
  positivity

theorem smoothRadius_hasFDerivAt {p m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : Space p m) :
    HasFDerivAt (@smoothRadius p m ε)
      ((Real.sqrt (ε + radiusSquared q))⁻¹ • radialCovector q) q := by
  have hs := radiusSquared_nonneg q
  have hn : ε + radiusSquared q ≠ 0 := by
    positivity
  have hh := ((radiusSquared_hasFDerivAt q).const_add ε).sqrt hn
  refine hh.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul]
  field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < ε + radiusSquared q)]
  <;> ring

/-- The smooth radial approximation has gradient norm at most one for the
actual metric, with no division by the vanishing true radius. -/
theorem smoothRadius_differential_bound {p m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q v : Space p m) :
    |fderiv ℝ (@smoothRadius p m ε) q v| ≤ Real.sqrt (metricTensor q v v) := by
  have hs := radiusSquared_nonneg q
  have hE : 0 < ε + radiusSquared q := by linarith
  have ht := Real.sqrt_pos.2 hE
  have hg := metricTensor_nonneg q v
  have hrad := radialCovector_square_le_metric q v
  have hεg := mul_nonneg hε.le hg
  have hprod :
      (Real.sqrt (ε + radiusSquared q) * Real.sqrt (metricTensor q v v)) ^ 2 =
        (ε + radiusSquared q) * metricTensor q v v := by
    rw [mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hg]
  have hbound : |∑ i, q.1 i * v.1 i| ≤
      Real.sqrt (ε + radiusSquared q) * Real.sqrt (metricTensor q v v) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))).mp
    rw [sq_abs, hprod]
    nlinarith
  have hdiv : |∑ i, q.1 i * v.1 i| / Real.sqrt (ε + radiusSquared q) ≤
      Real.sqrt (metricTensor q v v) :=
    (div_le_iff₀ ht).mpr (by nlinarith [hbound])
  rw [(smoothRadius_hasFDerivAt hε q).fderiv]
  simpa only [smul_apply, smul_eq_mul, radialCovector,
    sum_apply, Finset.sum_apply, du_apply, abs_mul, abs_inv,
    abs_div, abs_of_pos ht, inv_mul_eq_div] using hdiv

/-- Fundamental theorem of calculus applied to a smooth radial approximation,
with speed measured by the actual Cartesian tensor. -/
theorem smoothRadius_curve_variation {p m : ℕ} {ε a b : ℝ} (hε : 0 < ε)
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b) :
    ‖smoothRadius ε (γ b) - smoothRadius ε (γ a)‖ₑ ≤
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  have hcomp : ContDiff ℝ 1 (@smoothRadius p m ε ∘ γ) :=
    (smoothRadius_contDiff hε).comp hγ
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcomp.contDiffOn hab).trans
  apply lintegral_mono
  intro t
  change ‖deriv (@smoothRadius p m ε ∘ γ) t‖ₑ ≤
    ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t)))
  rw [fderiv_comp_deriv t (smoothRadius_hasFDerivAt hε (γ t)).differentiableAt
    ((hγ.differentiable one_ne_zero) t)]
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (smoothRadius_differential_bound hε (γ t) (deriv γ t))

/-- Passage to zero in the smoothing parameter gives the actual radial
variation estimate even when the curve crosses the polar axis. -/
theorem radius_curve_variation {p m : ℕ} {a b : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b) :
    ‖Real.sqrt (radiusSquared (γ b)) - Real.sqrt (radiusSquared (γ a))‖ₑ ≤
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  have hc : Continuous (fun ε : ℝ =>
      ‖Real.sqrt (ε + radiusSquared (γ b)) -
        Real.sqrt (ε + radiusSquared (γ a))‖ₑ) := by fun_prop
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖Real.sqrt (ε + radiusSquared (γ b)) -
        Real.sqrt (ε + radiusSquared (γ a))‖ₑ ≤
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smoothRadius_curve_variation hε γ hγ hab
  have ht := hc.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  simpa only [zero_add] using le_of_tendsto ht he

/-- A finite actual tensor length confines every intermediate point to an
explicit radial region, without requiring an existing minimizing geodesic. -/
theorem curve_radial_region {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (ht : t ∈ Icc a b)
    (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) :
    radiusSquared (γ t) ≤ (Real.sqrt (radiusSquared (γ a)) + T) ^ 2 := by
  have hv := radius_curve_variation γ hγ ht.1
  have hmono : (∫⁻ s in Icc a t,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
      ∫⁻ s in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s))) :=
    lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
  have hvar : |Real.sqrt (radiusSquared (γ t)) -
      Real.sqrt (radiusSquared (γ a))| ≤ T := by
    apply (ENNReal.ofReal_le_ofReal_iff hT).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hv.trans (hmono.trans hlen)
  have hroot : Real.sqrt (radiusSquared (γ t)) ≤
      Real.sqrt (radiusSquared (γ a)) + T := by
    linarith [le_abs_self (Real.sqrt (radiusSquared (γ t)) -
      Real.sqrt (radiusSquared (γ a)))]
  have hnonneg : 0 ≤ Real.sqrt (radiusSquared (γ a)) + T := by positivity
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (radiusSquared (γ t))) hnonneg).mpr hroot
  simpa only [Real.sq_sqrt (radiusSquared_nonneg (γ t))] using hsq

/-- Integrating an actual covector speed bound along a `C¹` curve. -/
theorem covector_curve_variation {p m : ℕ} {a b C : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b)
    (l : Space p m →L[ℝ] ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc a b,
      |l (deriv γ t)| ≤ C * Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) :
    ‖l (γ b) - l (γ a)‖ₑ ≤ ENNReal.ofReal C *
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  have hcomp : ContDiff ℝ 1 (l ∘ γ) := l.contDiff.comp hγ
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcomp.contDiffOn hab).trans
  calc
    _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal C *
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
      rw [fderiv_comp_deriv t l.differentiableAt ((hγ.differentiable one_ne_zero) t)]
      simp only [l.fderiv, Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hbound t ht)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem horizontal_x_curve_variation {p m : ℕ} {a b R : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b)
    (hregion : ∀ t ∈ Icc a b, radiusSquared (γ t) ≤ R ^ 2) (i : Fin m) :
    ‖(γ b).2.1 i - (γ a).2.1 i‖ₑ ≤ ENNReal.ofReal (1 / paperA R) *
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  apply covector_curve_variation γ hγ hab (dx p m i)
    (div_nonneg (by norm_num) (paperA_pos R).le)
  intro t ht
  simpa only [dx_apply, div_eq_mul_inv, one_mul, mul_comm] using
    horizontal_x_speed_bound_on_region (γ t) (deriv γ t) R (hregion t ht) i

theorem horizontal_y_curve_variation {p m : ℕ} {a b R : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b)
    (hregion : ∀ t ∈ Icc a b, radiusSquared (γ t) ≤ R ^ 2) (i : Fin m) :
    ‖(γ b).2.2.1 i - (γ a).2.2.1 i‖ₑ ≤ ENNReal.ofReal (1 / paperA R) *
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  apply covector_curve_variation γ hγ hab (dy p m i)
    (div_nonneg (by norm_num) (paperA_pos R).le)
  intro t ht
  simpa only [dy_apply, div_eq_mul_inv, one_mul, mul_comm] using
    horizontal_y_speed_bound_on_region (γ t) (deriv γ t) R (hregion t ht) i

theorem covector_bound_of_tensor_length {p m : ℕ} {a b C T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b)
    (l : Space p m →L[ℝ] ℝ) (hstart : l (γ a) = 0) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T)
    (hbound : ∀ s ∈ Icc a b,
      |l (deriv γ s)| ≤ C * Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s))) :
    |l (γ b)| ≤ C * T := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hT)).mp
  have hv := covector_curve_variation γ hγ hab l hC hbound
  rw [hstart, sub_zero, Real.enorm_eq_ofReal_abs] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hlen
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal C)).trans_eq
    (ENNReal.ofReal_mul hC).symm)

theorem curve_from_zero_radial_bound {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : γ a = 0)
    (ht : t ∈ Icc a b) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) : radiusSquared (γ t) ≤ T ^ 2 := by
  simpa [hstart, radiusSquared] using curve_radial_region γ hγ ht hT hlen

theorem curve_from_zero_x_bound {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : γ a = 0)
    (ht : t ∈ Icc a b) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) (i : Fin m) : |(γ t).2.1 i| ≤ T / paperA T := by
  have hpart : (∫⁻ s in Icc a t,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T :=
    (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans hlen
  have hb := covector_bound_of_tensor_length (C := 1 / paperA T) γ hγ ht.1 (dx p m i)
    (by simp [hstart]) (div_nonneg (by norm_num) (paperA_pos T).le) hT hpart
    (fun s hs => by
      have hrad := curve_from_zero_radial_bound γ hγ hstart
        (show s ∈ Icc a b from ⟨hs.1, hs.2.trans ht.2⟩) hT hlen
      simpa only [dx_apply, one_div, div_eq_mul_inv, one_mul, mul_comm] using
        horizontal_x_speed_bound_on_region (γ s) (deriv γ s) T hrad i)
  simpa only [dx_apply, one_div, div_eq_mul_inv, one_mul, mul_comm] using hb

theorem curve_from_zero_y_bound {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : γ a = 0)
    (ht : t ∈ Icc a b) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) (i : Fin m) : |(γ t).2.2.1 i| ≤ T / paperA T := by
  have hpart : (∫⁻ s in Icc a t,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T :=
    (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans hlen
  have hb := covector_bound_of_tensor_length (C := 1 / paperA T) γ hγ ht.1 (dy p m i)
    (by simp [hstart]) (div_nonneg (by norm_num) (paperA_pos T).le) hT hpart
    (fun s hs => by
      have hrad := curve_from_zero_radial_bound γ hγ hstart
        (show s ∈ Icc a b from ⟨hs.1, hs.2.trans ht.2⟩) hT hlen
      simpa only [dy_apply, one_div, div_eq_mul_inv, one_mul, mul_comm] using
        horizontal_y_speed_bound_on_region (γ s) (deriv γ s) T hrad i)
  simpa only [dy_apply, one_div, div_eq_mul_inv, one_mul, mul_comm] using hb

theorem curve_from_zero_z_bound {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : γ a = 0)
    (ht : t ∈ Icc a b) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) :
    |(γ t).2.2.2| ≤ (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T := by
  have hpart : (∫⁻ s in Icc a t,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T :=
    (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans hlen
  have hA := (paperA_pos T).le
  have hB := (paperB_pos T).le
  apply covector_bound_of_tensor_length γ hγ ht.1 (dz p m) (by simp [hstart])
    (show 0 ≤ 1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T by positivity) hT hpart
  intro s hs
  have hsfull : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  have hrad := curve_from_zero_radial_bound γ hγ hstart hsfull hT hlen
  have hsum : (∑ i : Fin m, |(γ s).2.1 i|) ≤ (m : ℝ) * (T / paperA T) := by
    calc
      _ ≤ ∑ _i : Fin m, T / paperA T :=
        Finset.sum_le_sum fun i _ => curve_from_zero_x_bound γ hγ hstart hsfull hT hlen i
      _ = _ := by simp
  have hcoef : 1 / paperB T + (∑ i : Fin m, |(γ s).2.1 i|) / paperA T ≤
      1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T := by
    linarith [div_le_div_of_nonneg_right hsum (paperA_pos T).le]
  exact (central_coordinate_speed_bound_on_region (γ s) (deriv γ s) T hrad).trans
    (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))

/-- Explicit Cartesian box size for a path of tensor length at most `T`
starting at the origin. -/
def originBoxBound (m : ℕ) (T : ℝ) : ℝ :=
  max T (max (T / paperA T)
    ((1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T))

theorem curve_from_zero_norm_bound {p m : ℕ} {a b t T : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hstart : γ a = 0)
    (ht : t ∈ Icc a b) (hT : 0 ≤ T)
    (hlen : (∫⁻ s in Icc a b,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T) : ‖γ t‖ ≤ originBoxBound m T := by
  have hBT : T ≤ originBoxBound m T := le_max_left _ _
  have hBX : T / paperA T ≤ originBoxBound m T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBZ : (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T ≤
      originBoxBound m T := (le_max_right _ _).trans (le_max_right _ _)
  have hB0 : 0 ≤ originBoxBound m T := hT.trans hBT
  have hrad := curve_from_zero_radial_bound γ hγ hstart ht hT hlen
  have hu : ‖(γ t).1‖ ≤ originBoxBound m T := by
    apply (pi_norm_le_iff_of_nonneg hB0).mpr
    intro i
    have hsingle : ((γ t).1 i) ^ 2 ≤ radiusSquared (γ t) :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((γ t).1 j))
        (Finset.mem_univ i)
    have habs : |(γ t).1 i| ≤ T := by
      apply (sq_le_sq₀ (abs_nonneg _) hT).mp
      rw [sq_abs]
      exact hsingle.trans hrad
    simpa only [Real.norm_eq_abs] using habs.trans hBT
  have hx : ‖(γ t).2.1‖ ≤ originBoxBound m T := by
    apply (pi_norm_le_iff_of_nonneg hB0).mpr
    intro i
    simpa only [Real.norm_eq_abs] using
      (curve_from_zero_x_bound γ hγ hstart ht hT hlen i).trans hBX
  have hy : ‖(γ t).2.2.1‖ ≤ originBoxBound m T := by
    apply (pi_norm_le_iff_of_nonneg hB0).mpr
    intro i
    simpa only [Real.norm_eq_abs] using
      (curve_from_zero_y_bound γ hγ hstart ht hT hlen i).trans hBX
  have hz : ‖(γ t).2.2.2‖ ≤ originBoxBound m T := by
    simpa only [Real.norm_eq_abs] using
      (curve_from_zero_z_bound γ hγ hstart ht hT hlen).trans hBZ
  simpa only [Prod.norm_def, max_le_iff] using And.intro hu (And.intro hx (And.intro hy hz))

/-- Compactness here uses the original Cartesian norm and topology. -/
theorem euclidean_norm_sublevel_isCompact {p m : ℕ} (C : ℝ) :
    IsCompact {q : Space p m | ‖q‖ ≤ C} := by
  simpa only [Metric.closedBall, dist_zero_right] using
    isCompact_closedBall (0 : Space p m) C

open Bundle Manifold
open scoped Manifold

/-- The Riemannian bundle of the actual tensor. It is explicit, rather than
a global replacement of the Cartesian model's original norm. -/
@[instance_reducible] def cartesianRiemannianBundle (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  ⟨(riemannianMetric p m).toRiemannianMetric⟩

local instance (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  cartesianRiemannianBundle p m

theorem tangent_norm_eq_sqrt_tensor {p m : ℕ} (q : Space p m)
    (v : TangentSpace 𝓘(ℝ, Space p m) q) :
    ‖v‖ = Real.sqrt (metricTensor q (NormedSpace.fromTangentSpace q v)
      (NormedSpace.fromTangentSpace q v)) := by
  rw [norm_eq_sqrt_real_inner]
  rfl

theorem tangent_enorm_eq_tensor_speed {p m : ℕ} (q : Space p m)
    (v : TangentSpace 𝓘(ℝ, Space p m) q) :
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt
      (metricTensor q (NormedSpace.fromTangentSpace q v)
        (NormedSpace.fromTangentSpace q v))) := by
  rw [← ofReal_norm, tangent_norm_eq_sqrt_tensor]

/-- The tensor integral used in the estimates is exactly Mathlib's
Riemannian path length for the constructed metric, not a surrogate distance. -/
theorem pathELength_eq_tensor_integral {p m : ℕ} (γ : ℝ → Space p m) (a b : ℝ) :
    pathELength 𝓘(ℝ, Space p m) γ a b =
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t))) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space p m) γ t 1‖ₑ =
    ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t)))
  rw [tangent_enorm_eq_tensor_speed]
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- The actual radius changes by at most actual Riemannian path length,
including on curves through the polar axis. -/
theorem radius_change_le_pathELength {p m : ℕ} {a b : ℝ}
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (hab : a ≤ b) :
    ‖Real.sqrt (radiusSquared (γ b)) - Real.sqrt (radiusSquared (γ a))‖ₑ ≤
      pathELength 𝓘(ℝ, Space p m) γ a b := by
  rw [pathELength_eq_tensor_integral]
  exact radius_curve_variation γ hγ hab

/-- A connected extended metric space has finite distance between any pair. -/
theorem connected_edist_ne_top {E : Type*} [EMetricSpace E] [PreconnectedSpace E]
    (x y : E) : edist x y ≠ ⊤ := by
  have hball : Metric.eball x ⊤ = Set.univ :=
    IsClopen.eq_univ ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
      ⟨x, by simp⟩
  have hy : y ∈ Metric.eball x ⊤ := by rw [hball]; trivial
  have hxy : edist x y < ⊤ := by
    simpa only [Metric.mem_eball, edist_comm] using hy
  exact ne_of_lt hxy

/-- The extended path distance attached by Mathlib to the actual tensor.
Its topology is definitionally the original Cartesian topology. -/
@[instance_reducible] def cartesianEMetricSpace (p m : ℕ) : EMetricSpace (Space p m) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Space p m) (Space p m)

/-- The ordinary finite path metric; finiteness follows from connectedness,
not from a completeness assumption or a postulated distance formula. -/
@[instance_reducible] def cartesianMetricSpace (p m : ℕ) : MetricSpace (Space p m) :=
  letI : EMetricSpace (Space p m) := cartesianEMetricSpace p m
  EMetricSpace.toMetricSpace (connected_edist_ne_top (E := Space p m))

/-- The distance field of the constructed metric is the actual Riemannian
path infimum. The distance instance is explicit to exclude the original
product metric on the Cartesian coordinate type. -/
theorem cartesianMetricSpace_edist_eq (p m : ℕ) (x y : Space p m) :
    @edist (Space p m) (cartesianMetricSpace p m).toEDist x y =
      riemannianEDist 𝓘(ℝ, Space p m) x y := rfl

/-- The new path metric induces exactly the original Cartesian topology. -/
theorem cartesianMetricSpace_topology (p m : ℕ) :
    (cartesianMetricSpace p m).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Space p m)) := rfl

theorem cartesianMetricSpace_isRiemannian (p m : ℕ) :
    letI : PseudoEMetricSpace (Space p m) :=
      (cartesianMetricSpace p m).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ, Space p m) (Space p m) := by
  letI : PseudoEMetricSpace (Space p m) :=
    (cartesianMetricSpace p m).toPseudoEMetricSpace
  exact ⟨fun _ _ => rfl⟩

/-- A ball for the actual Riemannian metric lies in an explicit bounded
Cartesian box. A near-minimizing `C¹` curve suffices; no geodesic or
Hopf--Rinow theorem is used to establish this estimate. -/
theorem cartesian_closedBall_zero_norm_bound {p m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∀ q ∈ @Metric.closedBall (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 r,
      ‖q‖ ≤ originBoxBound m (r + 1) := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  intro q hq
  have hr1 : 0 < r + 1 := by linarith
  have hd : riemannianEDist 𝓘(ℝ, Space p m) (0 : Space p m) q <
      ENNReal.ofReal (r + 1) := by
    change edist (0 : Space p m) q < ENNReal.ofReal (r + 1)
    rw [edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff hr1).mpr
    have hdist : dist (0 : Space p m) q ≤ r := by
      simpa only [Metric.mem_closedBall, dist_comm] using hq
    linarith
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hd (by norm_num : (0 : ℝ) < 1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have henergy : (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t)))) ≤
        ENNReal.ofReal (r + 1) := by
    rw [← pathELength_eq_tensor_integral]
    exact hlen.le
  have hb := curve_from_zero_norm_bound γ hγ' hγ0
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hr1.le henergy
  simpa only [hγ1] using hb

theorem cartesian_closedBall_zero_isCompact {p m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (@Metric.closedBall (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 r) := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  apply (euclidean_norm_sublevel_isCompact (p := p) (m := m)
    (originBoxBound m (r + 1))).of_isClosed_subset Metric.isClosed_closedBall
  exact cartesian_closedBall_zero_norm_bound hr

/-- Properness of the genuine path metric of the actual smooth tensor. -/
theorem cartesianMetricSpace_proper (p m : ℕ) :
    @ProperSpace (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  apply ProperSpace.of_seq_closedBall (x := (0 : Space p m))
    (r := fun r : ℝ => r) (l := Filter.atTop) tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact cartesian_closedBall_zero_isCompact hr

/-- Completeness follows from proved properness. -/
theorem cartesianMetricSpace_complete (p m : ℕ) :
    @CompleteSpace (Space p m) (cartesianMetricSpace p m).toUniformSpace := by
  exact @complete_of_proper (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (cartesianMetricSpace_proper p m)

#print axioms radialCovector_square_le_metric
#print axioms pathELength_eq_tensor_integral
#print axioms radius_change_le_pathELength
#print axioms cartesianMetricSpace_edist_eq
#print axioms cartesianMetricSpace_topology
#print axioms cartesianMetricSpace_isRiemannian
#print axioms cartesian_closedBall_zero_isCompact
#print axioms cartesianMetricSpace_proper
#print axioms cartesianMetricSpace_complete

end

end RicciVerification.Cartesian
