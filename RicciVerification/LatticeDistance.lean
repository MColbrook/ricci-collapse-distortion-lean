module

public import RicciVerification.LatticeEstimates
import Mathlib.Tactic.Ring

/-!
# Uniform ambient distances on the source's dilated integer word balls

The comparisons below use the genuine ambient Riemannian distance. The
lower bounds permit arbitrary horizontal and radial motion along paths;
the upper bounds use actual left-invariance and the source's `y,x,z`
factorization. There is no assumed group distance or comparison hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace RicciVerification.Lattice

noncomputable section

open Cartesian Cartesian.Orbit

def dilated {m : ℕ} (n : ℕ) (h : Point m) : HeisenbergPoint m :=
  heisenbergDilation (n : ℝ) (realify h)

/-- A transparent abbreviation for the explicit actual ambient path metric. -/
def ambientNorm (p : ℕ) {m : ℕ} (h : HeisenbergPoint m) : ℝ :=
  @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point h)

theorem ambientNorm_nonneg (p : ℕ) {m : ℕ} (h : HeisenbergPoint m) :
    0 ≤ ambientNorm p h :=
  @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 (point h)

theorem abs_cast_int_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  have hp : (0 : ℤ) < |k| := abs_pos.mpr hk
  have hi : (1 : ℤ) ≤ |k| := by omega
  exact_mod_cast hi

theorem scaled_integer_range {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0)
    (hb : |k| ≤ 2 * (n : ℤ)) :
    (n : ℝ) ≤ (n : ℝ) * |(k : ℝ)| ∧
      (n : ℝ) * |(k : ℝ)| ≤ 2 * (n : ℝ)^2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : |(k : ℝ)| ≤ 2 * (n : ℝ) := by exact_mod_cast hb
  have hki := abs_cast_int_ge_one hk
  constructor <;> nlinarith

theorem horizontal_integer_scale {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0)
    (hb : |k| ≤ 2 * (n : ℤ)) :
    sourceA n * |(k : ℝ)| ≤
        256 * ((n : ℝ) * |(k : ℝ)| * paperA ((n : ℝ) * |(k : ℝ)|)) ∧
      (n : ℝ) * |(k : ℝ)| * paperA ((n : ℝ) * |(k : ℝ)|) ≤
        sourceA n * |(k : ℝ)| := by
  have hr := scaled_integer_range hn hk hb
  have hw := negative_power_on_lattice_range hn hr.1 hr.2
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 : ℝ) / 8 ≤ 1)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs0 : 0 ≤ (n : ℝ) * |(k : ℝ)| := mul_nonneg hn0 (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hw.1 hs0
  have h2 := mul_le_mul_of_nonneg_left hw.2 hs0
  rw [sourceA_eq_negative_power hn]
  simpa only [paperA, neg_div, mul_assoc, mul_comm, mul_left_comm] using And.intro h1 h2

theorem x_dilated_lower {p m n : ℕ} (hn : 2 ≤ n) (h : Point m) (j : Fin m)
    (hb : |h.x j| ≤ 2 * (n : ℤ)) :
    sourceA n * |((h.x j : ℤ) : ℝ)| ≤ 256 * ambientNorm p (dilated n h) := by
  by_cases hk : h.x j = 0
  · simp only [hk, Int.cast_zero, abs_zero, mul_zero]
    exact mul_nonneg (by norm_num) (ambientNorm_nonneg p _)
  · have hr := scaled_integer_range hn hk hb
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have ht : 2 ≤ |(point (p := p) (dilated n h)).2.1 j| := by
      simpa only [point, dilated, heisenbergDilation, realify, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] using hnR.trans hr.1
    have hc := x_component_lower (point (p := p) (dilated n h)) j ht
    have hc' : (n : ℝ) * |((h.x j : ℤ) : ℝ)| *
        paperA ((n : ℝ) * |((h.x j : ℤ) : ℝ)|) ≤ ambientNorm p (dilated n h) := by
      simpa only [point, dilated, heisenbergDilation, realify, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), ambientNorm] using hc
    exact (horizontal_integer_scale hn hk hb).1.trans
      (mul_le_mul_of_nonneg_left hc' (by norm_num))

theorem y_dilated_lower {p m n : ℕ} (hn : 2 ≤ n) (h : Point m) (j : Fin m)
    (hb : |h.y j| ≤ 2 * (n : ℤ)) :
    sourceA n * |((h.y j : ℤ) : ℝ)| ≤ 256 * ambientNorm p (dilated n h) := by
  by_cases hk : h.y j = 0
  · simp only [hk, Int.cast_zero, abs_zero, mul_zero]
    exact mul_nonneg (by norm_num) (ambientNorm_nonneg p _)
  · have hr := scaled_integer_range hn hk hb
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have ht : 2 ≤ |(point (p := p) (dilated n h)).2.2.1 j| := by
      simpa only [point, dilated, heisenbergDilation, realify, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] using hnR.trans hr.1
    have hc := y_component_lower (point (p := p) (dilated n h)) j ht
    have hc' : (n : ℝ) * |((h.y j : ℤ) : ℝ)| *
        paperA ((n : ℝ) * |((h.y j : ℤ) : ℝ)|) ≤ ambientNorm p (dilated n h) := by
      simpa only [point, dilated, heisenbergDilation, realify, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), ambientNorm] using hc
    exact (horizontal_integer_scale hn hk hb).1.trans
      (mul_le_mul_of_nonneg_left hc' (by norm_num))

theorem x_integer_upper {p m n : ℕ} (hn : 2 ≤ n) (j : Fin m) (k : ℤ)
    (hb : |k| ≤ 2 * (n : ℤ)) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j ((n : ℝ) * k)) ≤
      4 * (sourceA n * |(k : ℝ)|) := by
  by_cases hk : k = 0
  · subst k
    have hz : xPoint (p := p) j 0 = 0 := by ext <;> simp [xPoint, point, heisenbergX]
    simp only [Int.cast_zero, mul_zero, abs_zero, hz,
      @dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace, le_refl]
  · have hr := scaled_integer_range hn hk hb
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [x_abs_distance j ((n : ℝ) * k), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hu := x_distance_upper (p := p) j (hnR.trans hr.1)
    exact hu.trans (by nlinarith [(horizontal_integer_scale hn hk hb).2])

theorem y_integer_upper {p m n : ℕ} (hn : 2 ≤ n) (j : Fin m) (k : ℤ)
    (hb : |k| ≤ 2 * (n : ℤ)) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j ((n : ℝ) * k)) ≤
      4 * (sourceA n * |(k : ℝ)|) := by
  by_cases hk : k = 0
  · subst k
    have hz : yPoint (p := p) j 0 = 0 := by ext <;> simp [yPoint, point, heisenbergY]
    simp only [Int.cast_zero, mul_zero, abs_zero, hz,
      @dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace, le_refl]
  · have hr := scaled_integer_range hn hk hb
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [y_abs_distance j ((n : ℝ) * k), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hu := y_distance_upper (p := p) j (hnR.trans hr.1)
    exact hu.trans (by nlinarith [(horizontal_integer_scale hn hk hb).2])

theorem sqrt_scaled_integer (n : ℕ) (k : ℤ) :
    Real.sqrt |(n : ℝ)^2 * (k : ℝ)| = (n : ℝ) * Real.sqrt |(k : ℝ)| := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ)), Real.sqrt_mul (sq_nonneg (n : ℝ)),
    Real.sqrt_sq_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]

theorem central_integer_range {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0)
    (hb : |k| ≤ 4 * (n : ℤ)^2) :
    (n : ℝ) ≤ Real.sqrt |(n : ℝ)^2 * (k : ℝ)| ∧
      Real.sqrt |(n : ℝ)^2 * (k : ℝ)| ≤ 2 * (n : ℝ)^2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : |(k : ℝ)| ≤ 4 * (n : ℝ)^2 := by exact_mod_cast hb
  have hki := abs_cast_int_ge_one hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbelow : (n : ℝ)^2 ≤ (n : ℝ)^2 * |(k : ℝ)| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hki (sq_nonneg (n : ℝ))
  have habove : (n : ℝ)^2 * |(k : ℝ)| ≤ (2 * (n : ℝ)^2)^2 := by
    have h := mul_le_mul_of_nonneg_left hkR (sq_nonneg (n : ℝ))
    nlinarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
  constructor
  · calc
      (n : ℝ) = Real.sqrt ((n : ℝ)^2) := (Real.sqrt_sq hn0).symm
      _ ≤ _ := Real.sqrt_le_sqrt hbelow
  · calc
      _ ≤ Real.sqrt ((2 * (n : ℝ)^2)^2) := Real.sqrt_le_sqrt habove
      _ = _ := Real.sqrt_sq (by positivity)

theorem central_integer_scale {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0)
    (hb : |k| ≤ 4 * (n : ℤ)^2) :
    sourceA n * sourceEpsilon n * Real.sqrt |(k : ℝ)| ≤
        256 * centralScale |(n : ℝ)^2 * (k : ℝ)| ∧
      centralScale |(n : ℝ)^2 * (k : ℝ)| ≤
        sourceA n * sourceEpsilon n * Real.sqrt |(k : ℝ)| := by
  have hr := central_integer_range hn hk hb
  have hw := negative_power_on_lattice_range hn hr.1 hr.2
    (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num : (3 : ℝ) / 8 ≤ 1)
  have h1 := mul_le_mul_of_nonneg_left hw.1
    (Real.sqrt_nonneg |(n : ℝ)^2 * (k : ℝ)|)
  have h2 := mul_le_mul_of_nonneg_left hw.2
    (Real.sqrt_nonneg |(n : ℝ)^2 * (k : ℝ)|)
  rw [sourceA_mul_epsilon hn]
  simp only [centralScale, sqrt_scaled_integer, neg_div] at h1 h2 ⊢
  constructor <;> nlinarith

theorem z_dilated_lower {p m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2) (h : Point m)
    (hb : |h.z| ≤ 4 * (n : ℤ)^2) :
    sourceA n * sourceEpsilon n * Real.sqrt |(h.z : ℝ)| ≤
      25600 * ambientNorm p (dilated n h) := by
  by_cases hk : h.z = 0
  · simp only [hk, Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (by norm_num) (ambientNorm_nonneg p _)
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hi := abs_cast_int_ge_one hk
    have ht : 2 ≤ |(point (p := p) (dilated n h)).2.2.2| := by
      simp only [point, dilated, heisenbergDilation, realify, abs_mul,
        abs_of_nonneg (sq_nonneg (n : ℝ))]
      nlinarith
    have hc := z_component_lower (point (p := p) (dilated n h)) hm ht
    have hc' : centralScale |(n : ℝ)^2 * (h.z : ℝ)| / 100 ≤
        ambientNorm p (dilated n h) := by
      simpa only [point, dilated, heisenbergDilation, realify, ambientNorm] using hc
    have hs := (central_integer_scale hn hk hb).1
    nlinarith

theorem z_integer_upper {p m n : ℕ} (hn : 2 ≤ n) (k : ℤ)
    (hb : |k| ≤ 4 * (n : ℤ)^2) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m ((n : ℝ)^2 * k)) ≤
      4 * (sourceA n * sourceEpsilon n * Real.sqrt |(k : ℝ)|) := by
  by_cases hk : k = 0
  · subst k
    have hz : zPoint p m 0 = 0 := rfl
    simp only [Int.cast_zero, mul_zero, abs_zero, Real.sqrt_zero, hz,
      @dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace, le_refl]
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hi := abs_cast_int_ge_one hk
    have ht : 2 ≤ |(n : ℝ)^2 * (k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
      nlinarith
    rw [z_abs_distance]
    have hu := z_distance_upper (p := p) (m := m) ht
    exact hu.trans (by nlinarith [(central_integer_scale hn hk hb).2])

/-- Two-sided bounds for an actual integer displacement with the proved
coordinate ranges of a `2n`-letter word. -/
theorem dilated_profile_comparison {p m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2) (h : Point m)
    (hx : ∀ j, |h.x j| ≤ 2 * (n : ℤ))
    (hy : ∀ j, |h.y j| ≤ 2 * (n : ℤ))
    (hz : |h.z| ≤ 4 * (n : ℤ)^2) :
    sourceA n * (horizontalSize (realify h) + sourceEpsilon n * Real.sqrt |(h.z : ℝ)|) ≤
        30000 * ambientNorm p (dilated n h) ∧
      ambientNorm p (dilated n h) ≤
        8 * sourceA n * (horizontalSize (realify h) + sourceEpsilon n * Real.sqrt |(h.z : ℝ)|) := by
  have hA := sourceA_pos hn
  have hE := sourceEpsilon_pos hn
  have hd0 := ambientNorm_nonneg p (dilated n h)
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hsumx : sourceA n * (∑ j, |((h.x j : ℤ) : ℝ)|) ≤
      (m : ℝ) * (256 * ambientNorm p (dilated n h)) := by
    calc
      _ = ∑ j, sourceA n * |((h.x j : ℤ) : ℝ)| := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin m, 256 * ambientNorm p (dilated n h) :=
        Finset.sum_le_sum fun j _ => x_dilated_lower hn h j (hx j)
      _ = _ := by simp
  have hsumy : sourceA n * (∑ j, |((h.y j : ℤ) : ℝ)|) ≤
      (m : ℝ) * (256 * ambientNorm p (dilated n h)) := by
    calc
      _ = ∑ j, sourceA n * |((h.y j : ℤ) : ℝ)| := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin m, 256 * ambientNorm p (dilated n h) :=
        Finset.sum_le_sum fun j _ => y_dilated_lower hn h j (hy j)
      _ = _ := by simp
  have hsumz := z_dilated_lower (p := p) hn hm h hz
  have hH : horizontalSize (realify h) ≤
      (∑ j, |((h.x j : ℤ) : ℝ)|) + (∑ j, |((h.y j : ℤ) : ℝ)|) :=
    add_le_add (euclideanSize_le_sum_abs (fun j => (h.x j : ℝ)))
      (euclideanSize_le_sum_abs (fun j => (h.y j : ℝ)))
  have hHscaled := mul_le_mul_of_nonneg_left hH hA.le
  have hcoef : 512 * (m : ℝ) + 25600 ≤ 30000 := by linarith
  have hcoefd := mul_le_mul_of_nonneg_right hcoef hd0
  constructor
  · nlinarith
  · have hg : ambientNorm p (dilated n h) ≤
        (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (xPoint j ((n : ℝ) * (h.x j : ℝ)))) +
        (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (yPoint j ((n : ℝ) * (h.y j : ℝ)))) +
        @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (zPoint p m ((n : ℝ)^2 * (h.z : ℝ))) := by
      simpa only [ambientNorm, dilated, heisenbergDilation, realify] using
        general_orbit_distance_upper (p := p) (dilated n h)
    have hxu : (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (xPoint j ((n : ℝ) * (h.x j : ℝ)))) ≤
        4 * sourceA n * (∑ j, |((h.x j : ℤ) : ℝ)|) := by
      calc
        _ ≤ ∑ j, 4 * (sourceA n * |((h.x j : ℤ) : ℝ)|) :=
          Finset.sum_le_sum fun j _ => x_integer_upper hn j (h.x j) (hx j)
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hyu : (∑ j, @dist (Space p m) (cartesianMetricSpace p m).toDist 0
          (yPoint j ((n : ℝ) * (h.y j : ℝ)))) ≤
        4 * sourceA n * (∑ j, |((h.y j : ℤ) : ℝ)|) := by
      calc
        _ ≤ ∑ j, 4 * (sourceA n * |((h.y j : ℤ) : ℝ)|) :=
          Finset.sum_le_sum fun j _ => y_integer_upper hn j (h.y j) (hy j)
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hzu := z_integer_upper (p := p) (m := m) hn h.z hz
    have hxs := sum_abs_le_card_euclideanSize (fun j => (h.x j : ℝ))
    have hys := sum_abs_le_card_euclideanSize (fun j => (h.y j : ℝ))
    have hxm := mul_le_mul_of_nonneg_right hmR
      (euclideanSize_nonneg (fun j => (h.x j : ℝ)))
    have hym := mul_le_mul_of_nonneg_right hmR
      (euclideanSize_nonneg (fun j => (h.y j : ℝ)))
    have hsumH : (∑ j, |((h.x j : ℤ) : ℝ)|) + (∑ j, |((h.y j : ℤ) : ℝ)|) ≤
        2 * horizontalSize (realify h) := by
      dsimp [horizontalSize, realify]
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hsumH (show 0 ≤ 4 * sourceA n by positivity)
    have hcentral0 : 0 ≤ sourceA n * sourceEpsilon n * Real.sqrt |(h.z : ℝ)| := by positivity
    nlinarith

/-- Full Lemma 3.2, with explicit uniform constants, actual source integer
word balls, and the actual ambient Riemannian metric. -/
theorem source_lemma_3_2 {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    (horizontalSize (realify (h⁻¹ * k)) +
        sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) / 30000 ≤
      (@dist (Space p m) (cartesianMetricSpace p m).toDist 0
        (point (heisenbergDilation (n : ℝ) (realify (h⁻¹ * k))))) / sourceA n ∧
    (@dist (Space p m) (cartesianMetricSpace p m).toDist 0
        (point (heisenbergDilation (n : ℝ) (realify (h⁻¹ * k))))) / sourceA n ≤
      8 * (horizontalSize (realify (h⁻¹ * k)) +
        sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) := by
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  have hb := wordBall_coordinate_bounds (wordBall_difference hh hk)
  have hx : ∀ j, |(h⁻¹ * k).x j| ≤ 2 * (n : ℤ) := by
    intro j
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb.1 j
  have hy : ∀ j, |(h⁻¹ * k).y j| ≤ 2 * (n : ℤ) := by
    intro j
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb.2.1 j
  have hz : |(h⁻¹ * k).z| ≤ 4 * (n : ℤ)^2 := by
    have h := hb.2.2
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
    nlinarith
  have hc := dilated_profile_comparison (p := p) hn hm2 (h⁻¹ * k) hx hy hz
  have hA := sourceA_pos hn
  change _ ≤ ambientNorm p (dilated n (h⁻¹ * k)) / sourceA n ∧
    ambientNorm p (dilated n (h⁻¹ * k)) / sourceA n ≤ _
  constructor
  · apply (le_div_iff₀ hA).mpr
    nlinarith [hc.1]
  · apply (div_le_iff₀ hA).mpr
    nlinarith [hc.2]

theorem heisenbergDilation_inverse {m : ℕ} (t : ℝ) (h : HeisenbergPoint m) :
    heisenbergDilation t (heisenbergInv h) = heisenbergInv (heisenbergDilation t h) := by
  apply HeisenbergPoint.ext
  · funext j; simp [heisenbergDilation, heisenbergInv]
  · funext j; simp [heisenbergDilation, heisenbergInv]
  · simp only [heisenbergDilation, heisenbergInv, heisenberg_scaled_pairing]
    ring

theorem dilated_pair_distance {p m n : ℕ} (h k : Point m) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
        (point (dilated n h)) (point (dilated n k)) =
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (point (dilated n (h⁻¹ * k))) := by
  rw [orbit_pair_distance]
  congr 2
  simp only [dilated, realify_mul, realify_inv, heisenbergDilation_mul,
    heisenbergDilation_inverse]

/-- The same uniform comparison, directly as pair distances on `E_{m,n}`. -/
theorem source_lemma_3_2_pair {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    (horizontalSize (realify (h⁻¹ * k)) +
        sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) / 30000 ≤
      (@dist (Space p m) (cartesianMetricSpace p m).toDist
        (point (dilated n h)) (point (dilated n k))) / sourceA n ∧
    (@dist (Space p m) (cartesianMetricSpace p m).toDist
        (point (dilated n h)) (point (dilated n k))) / sourceA n ≤
      8 * (horizontalSize (realify (h⁻¹ * k)) +
        sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) := by
  rw [dilated_pair_distance]
  exact source_lemma_3_2 hp hm hn hh hk

#print axioms x_dilated_lower
#print axioms y_dilated_lower
#print axioms z_dilated_lower
#print axioms dilated_profile_comparison
#print axioms source_lemma_3_2
#print axioms dilated_pair_distance
#print axioms source_lemma_3_2_pair

end
end RicciVerification.Lattice
