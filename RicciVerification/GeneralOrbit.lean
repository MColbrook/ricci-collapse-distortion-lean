module

public import RicciVerification.OrbitDistance
public import RicciVerification.HeisenbergTangent
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Left translations of the actual ambient Riemannian manifold

The affine differential is reused from `HeisenbergTangent`. Its pullback
preserves the full source tensor, including `dz - x · dy`. Invariance of
the actual path infimum is proved by translating genuine smooth curves.
No group-invariant distance is assumed. The calculus and path-infimum
infrastructure is reused from Mathlib, under Apache-2.0 at the pinned revision.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ContDiff ENNReal Manifold
open Set MeasureTheory Manifold Bundle

namespace RicciVerification.Cartesian.Orbit

noncomputable section

local instance (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  cartesianRiemannianBundle p m

def coordinates {m : ℕ} (h : HeisenbergPoint m) : HeisenbergCoordinates m :=
  (h.x, (h.y, h.z))

def leftLinear (p : ℕ) {m : ℕ} (h : HeisenbergPoint m) : Space p m →L[ℝ] Space p m :=
  (ContinuousLinearMap.id ℝ (Fin (p + 1) → ℝ)).prodMap (heisLeftLinear (coordinates h))

@[simp] theorem leftLinear_apply {p m : ℕ} (h : HeisenbergPoint m) (v : Space p m) :
    leftLinear p h v =
      (v.1, (v.2.1, (v.2.2.1, v.2.2.2 + ∑ j, h.x j * v.2.2.1 j))) := by
  change (v.1, heisLeftLinear (coordinates h) v.2) = _
  simp [coordinates]

/-- Full-manifold left translation; radial Cartesian coordinates are fixed. -/
def leftTranslation {p m : ℕ} (h : HeisenbergPoint m) (q : Space p m) : Space p m :=
  point h + leftLinear p h q

@[simp] theorem leftTranslation_apply {p m : ℕ} (h : HeisenbergPoint m)
    (q : Space p m) : leftTranslation h q =
      (q.1, (h.x + q.2.1, (h.y + q.2.2.1, h.z + q.2.2.2 + ∑ j, h.x j * q.2.2.1 j))) := by
  simp [leftTranslation, point, add_assoc]

theorem hasFDerivAt_leftTranslation {p m : ℕ} (h : HeisenbergPoint m)
    (q : Space p m) : HasFDerivAt (leftTranslation h) (leftLinear p h) q :=
  (leftLinear p h).hasFDerivAt.const_add (point h)

@[simp] theorem fderiv_leftTranslation {p m : ℕ} (h : HeisenbergPoint m)
    (q : Space p m) : fderiv ℝ (leftTranslation h) q = leftLinear p h :=
  (hasFDerivAt_leftTranslation h q).fderiv

theorem contDiff_leftTranslation {p m : ℕ} (h : HeisenbergPoint m) (n : ℕ∞ω) :
    ContDiff ℝ n (leftTranslation (p := p) h) :=
  contDiff_const.add (leftLinear p h).contDiff

theorem leftTranslation_point {p m : ℕ} (h k : HeisenbergPoint m) :
    leftTranslation (p := p) h (point k) = point (heisenbergMul h k) := by
  ext <;> simp [leftTranslation_apply, point, heisenbergMul]

theorem leftTranslation_mul {p m : ℕ} (h k : HeisenbergPoint m) (q : Space p m) :
    leftTranslation h (leftTranslation k q) = leftTranslation (heisenbergMul h k) q := by
  apply Prod.ext
  · simp only [leftTranslation_apply]
  · apply Prod.ext
    · funext i
      simp [leftTranslation_apply, heisenbergMul, add_assoc]
    · apply Prod.ext
      · funext i
        simp [leftTranslation_apply, heisenbergMul, add_assoc]
      · simp only [leftTranslation_apply, heisenbergMul, Pi.add_apply,
          mul_add, add_mul, Finset.sum_add_distrib]
        ring

@[simp] theorem leftTranslation_identity {p m : ℕ} (q : Space p m) :
    leftTranslation (heisenbergIdentity m) q = q := by
  ext <;> simp [leftTranslation_apply, heisenbergIdentity]

@[simp] theorem leftTranslation_inv_left {p m : ℕ} (h : HeisenbergPoint m)
    (q : Space p m) : leftTranslation (heisenbergInv h) (leftTranslation h q) = q := by
  rw [leftTranslation_mul, heisenbergInv_mul, leftTranslation_identity]

@[simp] theorem leftTranslation_inv_right {p m : ℕ} (h : HeisenbergPoint m)
    (q : Space p m) : leftTranslation h (leftTranslation (heisenbergInv h) q) = q := by
  rw [leftTranslation_mul, heisenbergMul_inv, leftTranslation_identity]

/-- Pullback invariance of the actual bilinear tensor, before taking lengths. -/
theorem metricTensor_leftTranslation {p m : ℕ} (h : HeisenbergPoint m)
    (q v w : Space p m) :
    metricTensor (leftTranslation h q) (leftLinear p h v) (leftLinear p h w) =
      metricTensor q v w := by
  have htheta (u : Space p m) :
      (leftLinear p h u).2.2.2 -
        ∑ j, (leftTranslation h q).2.1 j * (leftLinear p h u).2.2.1 j =
      u.2.2.2 - ∑ j, q.2.1 j * u.2.2.1 j := by
    simp only [leftLinear_apply, leftTranslation_apply, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  rw [metricTensor_apply, metricTensor_apply, htheta v, htheta w]
  simp only [leftLinear_apply, leftTranslation_apply, sphericalWeight, axisCorrection,
    horizontalWeight, centralWeight, baseU, baseL, radiusSquared]

/-- Left translation preserves genuine Riemannian lengths of smooth curves. -/
theorem pathELength_leftTranslation {p m : ℕ} (h : HeisenbergPoint m)
    (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ) (a b : ℝ) :
    pathELength 𝓘(ℝ, Space p m) (leftTranslation h ∘ γ) a b =
      pathELength 𝓘(ℝ, Space p m) γ a b := by
  rw [pathELength_eq_tensor_integral, pathELength_eq_tensor_integral]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  change ENNReal.ofReal (Real.sqrt (metricTensor ((leftTranslation h ∘ γ) t)
      (deriv (leftTranslation h ∘ γ) t) (deriv (leftTranslation h ∘ γ) t))) =
    ENNReal.ofReal (Real.sqrt (metricTensor (γ t) (deriv γ t) (deriv γ t)))
  rw [fderiv_comp_deriv t (hasFDerivAt_leftTranslation h (γ t)).differentiableAt
    ((hγ.differentiable one_ne_zero) t)]
  simp only [fderiv_leftTranslation, Function.comp_apply, metricTensor_leftTranslation]

theorem leftTranslation_distance_le {p m : ℕ} (h : HeisenbergPoint m)
    (q r : Space p m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
      (leftTranslation h q) (leftTranslation h r) ≤
        @dist (Space p m) (cartesianMetricSpace p m).toDist q r := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro T hdT
  have hT : 0 < T := lt_of_le_of_lt
    (@dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace q r) hdT
  have hed : riemannianEDist 𝓘(ℝ, Space p m) q r < ENNReal.ofReal T := by
    rw [← cartesianMetricSpace_edist_eq,
      @edist_dist (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hdT
  obtain ⟨γ, h0, h1, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0 : ℝ) < 1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have htrans : ContDiff ℝ 1 (leftTranslation h ∘ γ) :=
    (contDiff_leftTranslation h 1).comp hγ'
  have hlength : pathELength 𝓘(ℝ, Space p m) (leftTranslation h ∘ γ) 0 1 ≤
      ENNReal.ofReal T := by
    rw [pathELength_leftTranslation h γ hγ']
    exact hlen.le
  simpa only [Function.comp_apply, h0, h1] using
    distance_le_curve (leftTranslation h ∘ γ) htrans zero_le_one hT.le hlength

/-- Genuine full-manifold left-invariance, for the explicit constructed metric. -/
theorem leftTranslation_distance {p m : ℕ} (h : HeisenbergPoint m)
    (q r : Space p m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
      (leftTranslation h q) (leftTranslation h r) =
        @dist (Space p m) (cartesianMetricSpace p m).toDist q r := by
  apply le_antisymm (leftTranslation_distance_le h q r)
  simpa only [leftTranslation_inv_left] using
    leftTranslation_distance_le (heisenbergInv h) (leftTranslation h q) (leftTranslation h r)

theorem leftTranslation_isometry {p m : ℕ} (h : HeisenbergPoint m) :
    @Isometry (Space p m) (Space p m) (cartesianMetricSpace p m).toPseudoEMetricSpace
      (cartesianMetricSpace p m).toPseudoEMetricSpace (leftTranslation h) := by
  intro q r
  rw [@edist_dist (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace,
    @edist_dist (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace,
    leftTranslation_distance]

/-- The source's reduction of distances between orbit points to `h⁻¹h'`. -/
theorem orbit_pair_distance {p m : ℕ} (h k : HeisenbergPoint m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (point h) (point k) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0
        (point (heisenbergMul (heisenbergInv h) k)) := by
  have he := leftTranslation_distance (p := p) (heisenbergInv h) (point h) (point k)
  simpa only [leftTranslation_point, heisenbergInv_mul, point_identity] using he.symm

@[simp] theorem leftTranslation_zero {p m : ℕ} (h : HeisenbergPoint m) :
    leftTranslation (p := p) h 0 = point h := by simp [leftTranslation]

theorem orbit_inverse_distance {p m : ℕ} (h : HeisenbergPoint m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point (heisenbergInv h)) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point h) := by
  have he := leftTranslation_distance (p := p) (heisenbergInv h) 0 (point h)
  simpa only [leftTranslation_zero, leftTranslation_point, heisenbergInv_mul, point_identity,
    @dist_comm (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace] using he

theorem orbit_product_distance_le {p m : ℕ} (h k : HeisenbergPoint m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point (heisenbergMul h k)) ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point h) +
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point k) := by
  have ht := @dist_triangle (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (point h) (point (heisenbergMul h k))
  have he := leftTranslation_distance (p := p) h 0 (point k)
  rw [leftTranslation_zero, leftTranslation_point] at he
  rwa [he] at ht

@[simp] theorem inverse_X {m : ℕ} (j : Fin m) (t : ℝ) :
    heisenbergInv (heisenbergX j t) = heisenbergX j (-t) := by
  apply HeisenbergPoint.ext
  · funext i
    by_cases hi : i = j <;> simp [heisenbergInv, heisenbergX, hi]
  · funext i; simp [heisenbergInv, heisenbergX]
  · simp [heisenbergInv, heisenbergX]

@[simp] theorem inverse_Y {m : ℕ} (j : Fin m) (t : ℝ) :
    heisenbergInv (heisenbergY j t) = heisenbergY j (-t) := by
  apply HeisenbergPoint.ext
  · funext i; simp [heisenbergInv, heisenbergY]
  · funext i
    by_cases hi : i = j <;> simp [heisenbergInv, heisenbergY, hi]
  · simp [heisenbergInv, heisenbergY]

@[simp] theorem inverse_Z (m : ℕ) (t : ℝ) :
    heisenbergInv (heisenbergZ m t) = heisenbergZ m (-t) := by
  ext <;> simp [heisenbergInv, heisenbergZ]

theorem x_abs_distance {p m : ℕ} (j : Fin m) (t : ℝ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j |t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simpa only [xPoint, inverse_X] using
      (orbit_inverse_distance (p := p) (heisenbergX j t)).symm

theorem y_abs_distance {p m : ℕ} (j : Fin m) (t : ℝ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j |t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simpa only [yPoint, inverse_Y] using
      (orbit_inverse_distance (p := p) (heisenbergY j t)).symm

theorem z_abs_distance {p m : ℕ} (t : ℝ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m |t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simpa only [zPoint, inverse_Z] using
      (orbit_inverse_distance (p := p) (heisenbergZ m t)).symm

/-- A horizontal component lower bound for any endpoint in the manifold. -/
theorem x_component_lower {p m : ℕ} (q : Space p m) (j : Fin m)
    (ht : 2 ≤ |q.2.1 j|) :
    |q.2.1 j| * paperA |q.2.1 j| ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q <
      |q.2.1 j| * paperA |q.2.1 j| := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hT : 0 < T := lt_of_le_of_lt
    (@dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 q) hdT
  have hscale : |q.2.1 j| * paperA |q.2.1 j| ≤ |q.2.1 j| :=
    mul_le_of_le_one_right (abs_nonneg _) (paperA_le_one _)
  have hweights := paperA_antitone_nonneg hT.le (hTs.le.trans hscale)
  have hcoord := (coordinate_bounds_of_dist_lt hdT).1 j
  have hp := (le_div_iff₀ (paperA_pos T)).mp hcoord
  have hm := mul_le_mul_of_nonneg_left hweights (abs_nonneg (q.2.1 j))
  linarith

theorem y_component_lower {p m : ℕ} (q : Space p m) (j : Fin m)
    (ht : 2 ≤ |q.2.2.1 j|) :
    |q.2.2.1 j| * paperA |q.2.2.1 j| ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q <
      |q.2.2.1 j| * paperA |q.2.2.1 j| := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hT : 0 < T := lt_of_le_of_lt
    (@dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 q) hdT
  have hscale : |q.2.2.1 j| * paperA |q.2.2.1 j| ≤ |q.2.2.1 j| :=
    mul_le_of_le_one_right (abs_nonneg _) (paperA_le_one _)
  have hweights := paperA_antitone_nonneg hT.le (hTs.le.trans hscale)
  have hcoord := (coordinate_bounds_of_dist_lt hdT).2.1 j
  have hp := (le_div_iff₀ (paperA_pos T)).mp hcoord
  have hm := mul_le_mul_of_nonneg_left hweights (abs_nonneg (q.2.2.1 j))
  linarith

/-- The central endpoint lower bound includes paths with arbitrary horizontal motion. -/
theorem z_component_lower {p m : ℕ} (q : Space p m) (hm : m ≤ 2)
    (ht : 2 ≤ |q.2.2.2|) :
    centralScale |q.2.2.2| / 100 ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q <
      centralScale |q.2.2.2| / 100 := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hT0 : 0 < T := lt_of_le_of_lt
    (@dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 q) hdT
  have hc := (coordinate_bounds_of_dist_lt hdT).2.2
  have hTmin : (1 : ℝ) / 303 ≤ T := by
    by_cases hT1 : T ≤ 1
    · have hsmall := small_radius_cost_bound hm hT0.le hT1
      linarith
    · linarith
  have hcost := hc.trans (central_cost_bound hm hTmin)
  have hscale0 := centralScale_pos (show 0 < |q.2.2.2| by linarith)
  have hTroot : T ≤ Real.sqrt |q.2.2.2| := by
    have hscale := centralScale_le_sqrt (abs_nonneg q.2.2.2)
    linarith
  have hL := paperL_mono_nonneg hT0.le hTroot
  have hpow := Real.rpow_le_rpow (paperL_pos T).le hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 610 * T ^ 2 by positivity)
  have htotal : |q.2.2.2| ≤ 610 * T ^ 2 * paperL (Real.sqrt |q.2.2.2|) ^ ((3 : ℝ) / 4) := by
    nlinarith
  have hsq : T ^ 2 < (centralScale |q.2.2.2| / 100) ^ 2 :=
    (sq_lt_sq₀ hT0.le (by positivity)).mpr hTs
  have hstrict := mul_lt_mul_of_pos_right hsq
    (Real.rpow_pos_of_pos (paperL_pos (Real.sqrt |q.2.2.2|)) ((3 : ℝ) / 4))
  have hid := centralScale_square_identity (abs_nonneg q.2.2.2)
  nlinarith

def horizontalX {m : ℕ} (x : Fin m → ℝ) : HeisenbergPoint m := ⟨x, 0, 0⟩
def horizontalY {m : ℕ} (y : Fin m → ℝ) : HeisenbergPoint m := ⟨0, y, 0⟩

theorem horizontalX_add {m : ℕ} (x x' : Fin m → ℝ) :
    horizontalX (x + x') = heisenbergMul (horizontalX x) (horizontalX x') := by
  ext <;> simp [horizontalX, heisenbergMul]

theorem horizontalY_add {m : ℕ} (y y' : Fin m → ℝ) :
    horizontalY (y + y') = heisenbergMul (horizontalY y) (horizontalY y') := by
  ext <;> simp [horizontalY, heisenbergMul]

theorem horizontalX_single {m : ℕ} (j : Fin m) (t : ℝ) :
    horizontalX (Pi.single j t) = heisenbergX j t := by
  ext i <;> simp [horizontalX, heisenbergX, Pi.single_apply, eq_comm]

theorem horizontalY_single {m : ℕ} (j : Fin m) (t : ℝ) :
    horizontalY (Pi.single j t) = heisenbergY j t := by
  ext i <;> simp [horizontalY, heisenbergY, Pi.single_apply, eq_comm]

theorem horizontalX_distance_sum {p m : ℕ} (x : Fin m → ℝ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point (horizontalX x)) ≤
      ∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j (x j)) := by
  classical
  have hi (s : Finset (Fin m)) :
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (point (horizontalX (∑ j ∈ s, Pi.single j (x j)))) ≤
        ∑ j ∈ s, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j (x j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change @dist (Space p m) (cartesianMetricSpace p m).toDist 0 0 ≤ 0
      exact le_of_eq (@dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0)
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, horizontalX_add, horizontalX_single]
      have hb := orbit_product_distance_le (p := p)
        (horizontalX (Pi.single j (x j))) (horizontalX (∑ i ∈ s, Pi.single i (x i)))
      rw [horizontalX_single] at hb
      exact hb.trans (add_le_add le_rfl ih)
  have hx : (∑ j : Fin m, Pi.single j (x j)) = x := by
    funext j
    simp [Pi.single_apply]
  simpa only [hx] using hi Finset.univ

theorem horizontalY_distance_sum {p m : ℕ} (y : Fin m → ℝ) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point (horizontalY y)) ≤
      ∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j (y j)) := by
  classical
  have hi (s : Finset (Fin m)) :
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (point (horizontalY (∑ j ∈ s, Pi.single j (y j)))) ≤
        ∑ j ∈ s, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j (y j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change @dist (Space p m) (cartesianMetricSpace p m).toDist 0 0 ≤ 0
      exact le_of_eq (@dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0)
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, horizontalY_add, horizontalY_single]
      have hb := orbit_product_distance_le (p := p)
        (horizontalY (Pi.single j (y j))) (horizontalY (∑ i ∈ s, Pi.single i (y i)))
      rw [horizontalY_single] at hb
      exact hb.trans (add_le_add le_rfl ih)
  have hy : (∑ j : Fin m, Pi.single j (y j)) = y := by
    funext j
    simp [Pi.single_apply]
  simpa only [hy] using hi Finset.univ

/-- Exact source factorization, with the `y` translation first. -/
theorem y_x_z_factorization {m : ℕ} (h : HeisenbergPoint m) :
    heisenbergMul (heisenbergMul (horizontalY h.y) (horizontalX h.x))
      (heisenbergZ m h.z) = h := by
  ext <;> simp [heisenbergMul, horizontalY, horizontalX, heisenbergZ]

theorem general_orbit_distance_upper {p m : ℕ} (h : HeisenbergPoint m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point h) ≤
      (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j (h.x j))) +
      (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j (h.y j))) +
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m h.z) := by
  have h1 := orbit_product_distance_le (p := p)
    (heisenbergMul (horizontalY h.y) (horizontalX h.x)) (heisenbergZ m h.z)
  have h2 := orbit_product_distance_le (p := p) (horizontalY h.y) (horizontalX h.x)
  rw [y_x_z_factorization] at h1
  have hx := horizontalX_distance_sum (p := p) h.x
  have hy := horizontalY_distance_sum (p := p) h.y
  change _ ≤ _ + _ + @dist (Space p m) (cartesianMetricSpace p m).toDist 0
    (point (heisenbergZ m h.z))
  linarith

#print axioms metricTensor_leftTranslation
#print axioms pathELength_leftTranslation
#print axioms leftTranslation_distance
#print axioms leftTranslation_isometry
#print axioms orbit_pair_distance

end
end RicciVerification.Cartesian.Orbit
