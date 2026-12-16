module

public import RicciVerification.Completeness
public import RicciVerification.Heisenberg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual ambient orbit distances

The points are the source's Heisenberg translations at Cartesian radius
zero. Every distance below explicitly uses `cartesianMetricSpace`, whose
distance is the actual Riemannian path infimum. Coordinate estimates are
reused from the checked completeness proof; no distance estimate is assumed.
Mathlib's real-power, logarithm and path-length proofs are reused under
Apache-2.0 at the project's pinned revision.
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

@[simp] theorem point_identity (p m : ℕ) :
    point (p := p) (heisenbergIdentity m) = 0 := rfl

@[simp] theorem xPoint_coordinate {p m : ℕ} (j : Fin m) (t : ℝ) :
    (xPoint (p := p) j t).2.1 j = t := by simp [xPoint, point, heisenbergX]

@[simp] theorem yPoint_coordinate {p m : ℕ} (j : Fin m) (t : ℝ) :
    (yPoint (p := p) j t).2.2.1 j = t := by simp [yPoint, point, heisenbergY]

@[simp] theorem zPoint_coordinate (p m : ℕ) (t : ℝ) :
    (zPoint p m t).2.2.2 = t := rfl

theorem paperL_mono_nonneg {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    paperL S ≤ paperL T := by
  have hU : paperU S ≤ paperU T := by dsimp [paperU]; nlinarith
  dsimp [paperL]
  linarith [Real.log_le_log (paperU_pos S) hU]

theorem paperA_antitone_nonneg {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    paperA T ≤ paperA S :=
  Real.rpow_le_rpow_of_nonpos (paperL_pos S) (paperL_mono_nonneg hS hST) (by norm_num)

theorem paperA_le_one (r : ℝ) : paperA r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [paperL_ge_hundred r]) (by norm_num)

/-- Strictly exceeding the actual distance supplies a genuine near-minimizing
smooth curve, so the proved path-coordinate bounds apply to its endpoint. -/
theorem coordinate_bounds_of_dist_lt {p m : ℕ} {q : Space p m} {T : ℝ}
    (hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q < T) :
    (∀ i : Fin m, |q.2.1 i| ≤ T / paperA T) ∧
      (∀ i : Fin m, |q.2.2.1 i| ≤ T / paperA T) ∧
      |q.2.2.2| ≤ (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T := by
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Space p m) := (cartesianMetricSpace p m).toDist
  letI : EDist (Space p m) := (cartesianMetricSpace p m).toEDist
  have hT : 0 < T := lt_of_le_of_lt dist_nonneg hd
  have hed : riemannianEDist 𝓘(ℝ, Space p m) (0 : Space p m) q < ENNReal.ofReal T := by
    rw [← cartesianMetricSpace_edist_eq, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ, h0, h1, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0 : ℝ) < 1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have henergy : (∫⁻ s in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T := by
    rw [← pathELength_eq_tensor_integral]
    exact hlen.le
  have ht : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [h1] using curve_from_zero_x_bound γ hγ' h0 ht hT.le henergy i
  · intro i
    simpa only [h1] using curve_from_zero_y_bound γ hγ' h0 ht hT.le henergy i
  · simpa only [h1] using curve_from_zero_z_bound γ hγ' h0 ht hT.le henergy

theorem x_distance_lower {p m : ℕ} (j : Fin m) {t : ℝ} (ht : 2 ≤ t) :
    t * paperA t ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) <
      t * paperA t := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hd0 := @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (xPoint j t)
  have hT : 0 < T := lt_of_le_of_lt hd0 hdT
  have ht0 : 0 ≤ t := by linarith
  have hscale : t * paperA t ≤ t := mul_le_of_le_one_right ht0 (paperA_le_one t)
  have hTt : T ≤ t := hTs.le.trans hscale
  have hweights := paperA_antitone_nonneg hT.le hTt
  have hcoord : t ≤ T / paperA T := by
    simpa only [xPoint_coordinate, abs_of_nonneg ht0] using
      (coordinate_bounds_of_dist_lt hdT).1 j
  have hp := (le_div_iff₀ (paperA_pos T)).mp hcoord
  have hm := mul_le_mul_of_nonneg_left hweights ht0
  linarith

theorem y_distance_lower {p m : ℕ} (j : Fin m) {t : ℝ} (ht : 2 ≤ t) :
    t * paperA t ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) <
      t * paperA t := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hd0 := @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (yPoint j t)
  have hT : 0 < T := lt_of_le_of_lt hd0 hdT
  have ht0 : 0 ≤ t := by linarith
  have hscale : t * paperA t ≤ t := mul_le_of_le_one_right ht0 (paperA_le_one t)
  have hTt : T ≤ t := hTs.le.trans hscale
  have hweights := paperA_antitone_nonneg hT.le hTt
  have hcoord : t ≤ T / paperA T := by
    simpa only [yPoint_coordinate, abs_of_nonneg ht0] using
      (coordinate_bounds_of_dist_lt hdT).2.1 j
  have hp := (le_div_iff₀ (paperA_pos T)).mp hcoord
  have hm := mul_le_mul_of_nonneg_left hweights ht0
  linarith

theorem inverse_paperA (r : ℝ) : 1 / paperA r = paperL r ^ ((1 : ℝ) / 8) := by
  simp only [paperA, neg_div, Real.rpow_neg (paperL_pos r).le, one_div, inv_inv]

theorem inverse_paperB (r : ℝ) :
    1 / paperB r = 2 * Real.sqrt (paperU r) * paperL r ^ ((3 : ℝ) / 4) := by
  have hU := (paperU_pos r).le
  have hL := (paperL_pos r).le
  simp only [paperB, neg_div, Real.rpow_neg hU, Real.rpow_neg hL,
    ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.2 (paperU_pos r)).ne',
    (Real.rpow_pos_of_pos (paperL_pos r) ((3 : ℝ) / 4)).ne']
  <;> ring

theorem central_cost_identity (m : ℕ) (T : ℝ) :
    (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T =
      2 * T * Real.sqrt (paperU T) * paperL T ^ ((3 : ℝ) / 4) +
        (m : ℝ) * T ^ 2 * paperL T ^ ((1 : ℝ) / 4) := by
  have hpow : (paperL T ^ ((1 : ℝ) / 8)) ^ 2 = paperL T ^ ((1 : ℝ) / 4) := by
    have h := Real.rpow_mul_natCast (paperL_pos T).le ((1 : ℝ) / 8) 2
    norm_num at h
    exact h.symm
  have ha : (paperA T)⁻¹ = paperL T ^ ((1 : ℝ) / 8) := by
    simpa only [one_div] using inverse_paperA T
  have hdiv : T / paperA T = T * paperL T ^ ((1 : ℝ) / 8) := by
    rw [div_eq_mul_inv T (paperA T), ha]
  have hdiv2 : (m : ℝ) * (T / paperA T) / paperA T =
      (m : ℝ) * T * paperL T ^ ((1 : ℝ) / 4) := by
    rw [div_eq_mul_inv ((m : ℝ) * (T / paperA T)) (paperA T), hdiv, ha]
    calc
      _ = (m : ℝ) * T * (paperL T ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      _ = _ := by rw [hpow]
  rw [inverse_paperB, hdiv2]
  ring

theorem small_radius_cost_bound {m : ℕ} (hm : m ≤ 2) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T ≤ 606 * T := by
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hL1 : 1 ≤ paperL T := by linarith [paperL_ge_hundred T]
  have hL : paperL T ≤ 101 := by
    have hl := Real.log_le_sub_one_of_pos (paperU_pos T)
    dsimp [paperL, paperU] at *
    nlinarith
  have hp75 : paperL T ^ ((3 : ℝ) / 4) ≤ 101 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
    simp only [Real.rpow_one] at h
    exact h.trans hL
  have hp25 : paperL T ^ ((1 : ℝ) / 4) ≤ 101 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show ((1 : ℝ) / 4) ≤ 1 by norm_num)
    simp only [Real.rpow_one] at h
    exact h.trans hL
  have hsqrt : Real.sqrt (paperU T) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    dsimp [paperU]
    constructor <;> nlinarith
  have hprod := mul_le_mul hsqrt hp75
    (Real.rpow_pos_of_pos (paperL_pos T) _).le (by norm_num : (0 : ℝ) ≤ 2)
  have hprod2 := mul_le_mul hmR hp25
    (Real.rpow_pos_of_pos (paperL_pos T) _).le (by norm_num : (0 : ℝ) ≤ 2)
  have hfirst := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * T by positivity)
  have hsecond := mul_le_mul_of_nonneg_right hprod2 (sq_nonneg T)
  rw [central_cost_identity]
  nlinarith

theorem central_cost_bound {m : ℕ} (hm : m ≤ 2) {T : ℝ} (hT : (1 : ℝ) / 303 ≤ T) :
    (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T ≤
      610 * T ^ 2 * paperL T ^ ((3 : ℝ) / 4) := by
  have hT0 : 0 ≤ T := by linarith
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hL1 : 1 ≤ paperL T := by linarith [paperL_ge_hundred T]
  have hpow := Real.rpow_le_rpow_of_exponent_le hL1
    (show ((1 : ℝ) / 4) ≤ 3 / 4 by norm_num)
  have hsqrt : Real.sqrt (paperU T) ≤ 304 * T := by
    have h : Real.sqrt (paperU T) ≤ 1 + T := by
      apply Real.sqrt_le_iff.mpr
      dsimp [paperU]
      constructor <;> nlinarith
    linarith
  have hfirst := mul_le_mul_of_nonneg_right hsqrt
    (show 0 ≤ 2 * T * paperL T ^ ((3 : ℝ) / 4) by positivity)
  have hprod := mul_le_mul hmR hpow
    (Real.rpow_pos_of_pos (paperL_pos T) _).le (by norm_num : (0 : ℝ) ≤ 2)
  have hsecond := mul_le_mul_of_nonneg_right hprod (sq_nonneg T)
  rw [central_cost_identity]
  nlinarith

def centralScale (t : ℝ) : ℝ :=
  Real.sqrt t * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 8)

theorem centralScale_pos {t : ℝ} (ht : 0 < t) : 0 < centralScale t :=
  mul_pos (Real.sqrt_pos.2 ht) (Real.rpow_pos_of_pos (paperL_pos _) _)

theorem centralScale_le_sqrt {t : ℝ} (ht : 0 ≤ t) : centralScale t ≤ Real.sqrt t := by
  have hpow : paperL (Real.sqrt t) ^ (-(3 : ℝ) / 8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [paperL_ge_hundred (Real.sqrt t)]) (by norm_num)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg t) hpow

theorem centralScale_square_identity {t : ℝ} (ht : 0 ≤ t) :
    centralScale t ^ 2 * paperL (Real.sqrt t) ^ ((3 : ℝ) / 4) = t := by
  have hL := paperL_pos (Real.sqrt t)
  have hpow : (paperL (Real.sqrt t) ^ (-(3 : ℝ) / 8)) ^ 2 =
      paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) := by
    have h := Real.rpow_mul_natCast hL.le (-(3 : ℝ) / 8) 2
    norm_num at h
    simpa only [neg_div] using h.symm
  have hcancel : paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) *
      paperL (Real.sqrt t) ^ ((3 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hL]
    norm_num
  dsimp [centralScale]
  rw [mul_pow, Real.sq_sqrt ht, hpow]
  calc
    _ = t * (paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) *
        paperL (Real.sqrt t) ^ ((3 : ℝ) / 4)) := by ring
    _ = t := by rw [hcancel]; ring

theorem central_distance_lower {p m : ℕ} (hm : m ≤ 2) {t : ℝ} (ht : 2 ≤ t) :
    centralScale t / 100 ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) := by
  by_contra hh
  have hd : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) <
      centralScale t / 100 := lt_of_not_ge hh
  obtain ⟨T, hdT, hTs⟩ := exists_between hd
  have hd0 := @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (zPoint p m t)
  have hT0 : 0 < T := lt_of_le_of_lt hd0 hdT
  have ht0 : 0 ≤ t := by linarith
  have hc : t ≤ (1 / paperB T + (m : ℝ) * (T / paperA T) / paperA T) * T := by
    simpa only [zPoint_coordinate, abs_of_nonneg ht0] using
      (coordinate_bounds_of_dist_lt hdT).2.2
  have hTmin : (1 : ℝ) / 303 ≤ T := by
    by_cases hT1 : T ≤ 1
    · have hsmall := small_radius_cost_bound hm hT0.le hT1
      linarith
    · linarith
  have hcost := hc.trans (central_cost_bound hm hTmin)
  have hscale0 := centralScale_pos (show 0 < t by linarith)
  have hTroot : T ≤ Real.sqrt t := by
    have hscale := centralScale_le_sqrt ht0
    linarith
  have hL := paperL_mono_nonneg hT0.le hTroot
  have hpow := Real.rpow_le_rpow (paperL_pos T).le hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 610 * T ^ 2 by positivity)
  have htotal : t ≤ 610 * T ^ 2 * paperL (Real.sqrt t) ^ ((3 : ℝ) / 4) := by
    nlinarith
  have hsq : T ^ 2 < (centralScale t / 100) ^ 2 :=
    (sq_lt_sq₀ hT0.le (by positivity)).mpr hTs
  have hstrict := mul_lt_mul_of_pos_right hsq
    (Real.rpow_pos_of_pos (paperL_pos (Real.sqrt t)) ((3 : ℝ) / 4))
  have hid := centralScale_square_identity ht0
  nlinarith

/-- A finite-scale logarithmic comparison, proved directly for the source
logarithm rather than assumed as a regular-variation hypothesis. -/
theorem logarithm_at_rescaled_radius {T γ : ℝ} (hT : 0 ≤ T)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 3 / 8) :
    paperL T / 4 ≤ paperL (T * paperL T ^ (-γ)) := by
  have hL := paperL_pos T
  have hL1 : 1 ≤ paperL T := by linarith [paperL_ge_hundred T]
  have hw : 0 < paperL T ^ (-γ) := Real.rpow_pos_of_pos hL _
  have hw1 : paperL T ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hw2 : (paperL T ^ (-γ)) ^ 2 ≤ 1 := by nlinarith
  have hU : paperU T * (paperL T ^ (-γ)) ^ 2 ≤
      paperU (T * paperL T ^ (-γ)) := by
    dsimp [paperU]
    nlinarith
  have hlog := Real.log_le_log
    (mul_pos (paperU_pos T) (pow_pos hw 2)) hU
  rw [Real.log_mul (paperU_pos T).ne' (pow_ne_zero 2 hw.ne'),
    Real.log_pow, Real.log_rpow hL] at hlog
  norm_num at hlog
  have hlog0 : 0 ≤ Real.log (paperL T) := Real.log_nonneg hL1
  have hlogL : Real.log (paperL T) ≤ paperL T := Real.log_le_self hL.le
  have hmul := mul_le_mul (show 2 * γ ≤ (3 : ℝ) / 4 by linarith) hlogL hlog0
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  change paperL T / 4 ≤ 100 + Real.log (paperU (T * paperL T ^ (-γ)))
  have hdef : paperL T = 100 + Real.log (paperU T) := rfl
  nlinarith

theorem negative_power_compare_four {A B e C : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : B / 4 ≤ A) (he : 0 ≤ e) (hC : (4 : ℝ) ^ e ≤ C) :
    A ^ (-e) ≤ C * B ^ (-e) := by
  have hBA : B ≤ 4 * A := by linarith
  have hp := Real.rpow_le_rpow hB.le hBA he
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hA.le] at hp
  have hm := mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hA e).le
  have hr : B ^ e / A ^ e ≤ C :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hA e)).mpr (hp.trans hm)
  have hbound := mul_le_mul_of_nonneg_right hr
    (inv_nonneg.mpr (Real.rpow_pos_of_pos hB e).le)
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le]
  convert hbound using 1
  field_simp [(Real.rpow_pos_of_pos hA e).ne', (Real.rpow_pos_of_pos hB e).ne']

theorem paperA_at_horizontal_radius {t : ℝ} (ht : 0 ≤ t) :
    paperA (t * paperA t) ≤ 2 * paperA t := by
  have hquarter : paperL t / 4 ≤ paperL (t * paperA t) := by
    simpa only [paperA, neg_div] using
      logarithm_at_rescaled_radius ht (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        (show (1 : ℝ) / 8 ≤ 3 / 8 by norm_num)
  have hfour : (4 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show (1 : ℝ) / 8 ≤ 1 / 2 by norm_num)
    have hhalf : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith [Real.sqrt_nonneg (4 : ℝ)]
    exact h.trans_eq hhalf
  simpa only [paperA, neg_div] using negative_power_compare_four
    (paperL_pos (t * paperA t)) (paperL_pos t) hquarter
      (show (0 : ℝ) ≤ 1 / 8 by norm_num) hfour

theorem paperB_at_central_radius {t : ℝ} (ht : 0 < t) :
    t * paperB (centralScale t) ≤ 2 * centralScale t := by
  let R := centralScale t
  have hR : 0 < R := centralScale_pos ht
  have hquarter : paperL (Real.sqrt t) / 4 ≤ paperL R := by
    simpa only [R, centralScale, neg_div] using
      logarithm_at_rescaled_radius (Real.sqrt_nonneg t)
        (show (0 : ℝ) ≤ 3 / 8 by norm_num) (le_refl ((3 : ℝ) / 8))
  have hfour : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using h
  have hlogpow := negative_power_compare_four (paperL_pos R)
    (paperL_pos (Real.sqrt t)) hquarter (show (0 : ℝ) ≤ 3 / 4 by norm_num) hfour
  have hsqrt : R ≤ Real.sqrt (paperU R) := by
    apply Real.le_sqrt_of_sq_le
    dsimp [paperU]
    nlinarith
  have hUinv : (Real.sqrt (paperU R))⁻¹ ≤ R⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hR hsqrt
  have hB : paperB R ≤ (2 / R) * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) := by
    have hlogpow' : paperL R ^ (-(3 : ℝ) / 4) ≤
        4 * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) := by
      simpa only [neg_div] using hlogpow
    have hm := mul_le_mul hUinv hlogpow'
      (Real.rpow_pos_of_pos (paperL_pos R) _).le (inv_nonneg.mpr hR.le)
    have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hUeq : paperU R ^ (-(1 : ℝ) / 2) = (Real.sqrt (paperU R))⁻¹ := by
      rw [neg_div, Real.rpow_neg (paperU_pos R).le, ← Real.sqrt_eq_rpow]
    change (1 / 2 : ℝ) * (paperU R ^ (-(1 : ℝ) / 2) * paperL R ^ (-(3 : ℝ) / 4)) ≤ _
    rw [hUeq]
    calc
      _ ≤ (1 / 2 : ℝ) * (R⁻¹ * (4 * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4))) := hh
      _ = _ := by ring
  have hR2 : R ^ 2 = t * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) := by
    have hp0 := Real.rpow_mul_natCast (paperL_pos (Real.sqrt t)).le (-(3 : ℝ) / 8) 2
    norm_num at hp0
    have hp : paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4) =
        (paperL (Real.sqrt t) ^ (-(3 : ℝ) / 8)) ^ 2 := by
      simpa only [neg_div] using hp0
    dsimp [R, centralScale]
    rw [mul_pow, Real.sq_sqrt ht.le, ← hp]
  have heq : t * ((2 / R) * paperL (Real.sqrt t) ^ (-(3 : ℝ) / 4)) = 2 * R := by
    field_simp [hR.ne']
    nlinarith [hR2]
  exact (mul_le_mul_of_nonneg_left hB ht.le).trans_eq heq

def axisCoordinates (p : ℕ) (s : ℝ) : Fin (p + 1) → ℝ :=
  fun i => if i = 0 then s else 0

def radialVelocity (p m : ℕ) : Space p m := (axisCoordinates p 1, (0, (0, 0)))

def radialPoint {p m : ℕ} (R : ℝ) (h : HeisenbergPoint m) : Space p m :=
  point h + R • radialVelocity p m

theorem radialPoint_u {p m : ℕ} (R : ℝ) (h : HeisenbergPoint m) :
    (radialPoint (p := p) R h).1 = axisCoordinates p R := by
  funext i
  by_cases hi : i = 0 <;> simp [radialPoint, point, radialVelocity, axisCoordinates, hi]

theorem radiusSquared_of_axis {p m : ℕ} (q : Space p m) (R : ℝ)
    (hq : q.1 = axisCoordinates p R) : radiusSquared q = R ^ 2 := by
  classical
  simp [radiusSquared, hq, axisCoordinates, ite_pow]

theorem horizontalWeight_of_radiusSquared {p m : ℕ} (q : Space p m) (R : ℝ)
    (hq : radiusSquared q = R ^ 2) : horizontalWeight q = paperA R := by
  simp only [horizontalWeight, baseL, baseU, hq, paperA, paperL, paperU]

theorem centralWeight_of_radiusSquared {p m : ℕ} (q : Space p m) (R : ℝ)
    (hq : radiusSquared q = R ^ 2) : centralWeight q = paperB R := by
  simp only [centralWeight, baseL, baseU, hq, paperB, paperL, paperU]

theorem metric_radialVelocity {p m : ℕ} (q : Space p m) (R : ℝ)
    (hq : q.1 = axisCoordinates p R) :
    metricTensor q (radialVelocity p m) (radialVelocity p m) = 1 := by
  have hsq := radiusSquared_of_axis q R hq
  have hg : metricTensor q (radialVelocity p m) (radialVelocity p m) =
      sphericalWeight q + axisCorrection q * R ^ 2 := by
    classical
    simp [metricTensor_self_squares, radialVelocity, hq, axisCoordinates,
      ite_pow, ite_mul, mul_ite]
  rw [hg, ← hsq]
  exact sphericalWeight_add_correction q

theorem metric_x_velocity {p m : ℕ} (q : Space p m) (j : Fin m) :
    metricTensor q (xPoint j 1) (xPoint j 1) = (horizontalWeight q) ^ 2 := by
  classical
  simp [metricTensor_self_squares, xPoint, point, heisenbergX, ite_pow]

theorem metric_y_velocity {p m : ℕ} (q : Space p m) (j : Fin m)
    (hq : q.2.1 = 0) :
    metricTensor q (yPoint j 1) (yPoint j 1) = (horizontalWeight q) ^ 2 := by
  classical
  simp [metricTensor_self_squares, yPoint, point, heisenbergY, hq, ite_pow]

theorem metric_z_velocity {p m : ℕ} (q : Space p m) :
    metricTensor q (zPoint p m 1) (zPoint p m 1) = (centralWeight q) ^ 2 := by
  simp [metricTensor_self_squares, zPoint, point, heisenbergZ]

theorem line_hasDerivAt {p m : ℕ} (q v : Space p m) (s : ℝ) :
    HasDerivAt (fun t : ℝ => q + t • v) v s := by
  convert (hasDerivAt_const s q).add ((hasDerivAt_id s).smul_const v) using 1
  · funext t
    rfl
  · simp

theorem line_contDiff {p m : ℕ} (q v : Space p m) :
    ContDiff ℝ 1 (fun t : ℝ => q + t • v) := by fun_prop

theorem pathELength_eq_constant_speed {p m : ℕ} (γ : ℝ → Space p m) {T C : ℝ}
    (hC : 0 ≤ C)
    (hspeed : ∀ s, metricTensor (γ s) (deriv γ s) (deriv γ s) = C ^ 2) :
    pathELength 𝓘(ℝ, Space p m) γ 0 T = ENNReal.ofReal (T * C) := by
  rw [pathELength_eq_tensor_integral]
  calc
    _ = ∫⁻ _s in Icc (0 : ℝ) T, ENNReal.ofReal C := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s _
      change ENNReal.ofReal (Real.sqrt (metricTensor (γ s) (deriv γ s) (deriv γ s))) =
        ENNReal.ofReal C
      rw [hspeed, Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hC]
      congr 1
      ring

theorem distance_le_curve {p m : ℕ} (γ : ℝ → Space p m) (hγ : ContDiff ℝ 1 γ)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hlen : pathELength 𝓘(ℝ, Space p m) γ a b ≤ ENNReal.ofReal C) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (γ a) (γ b) ≤ C := by
  have hd := riemannianEDist_le_pathELength hγ.contMDiff.contMDiffOn rfl rfl hab
  have he : @edist (Space p m) (cartesianMetricSpace p m).toEDist (γ a) (γ b) ≤
      ENNReal.ofReal C := by
    rw [cartesianMetricSpace_edist_eq]
    exact hd.trans hlen
  rw [@edist_dist (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

theorem radial_distance_upper {p m : ℕ} (h : HeisenbergPoint m) {R : ℝ} (hR : 0 ≤ R) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist (point h) (radialPoint R h) ≤ R := by
  let γ : ℝ → Space p m := fun s => point h + s • radialVelocity p m
  have hγ := line_contDiff (point h) (radialVelocity p m)
  have hspeed : ∀ s, metricTensor (γ s) (deriv γ s) (deriv γ s) = (1 : ℝ) ^ 2 := by
    intro s
    rw [(line_hasDerivAt (point h) (radialVelocity p m) s).deriv]
    simpa only [one_pow] using metric_radialVelocity (γ s) s (radialPoint_u s h)
  have hlen := pathELength_eq_constant_speed (T := R) γ (by norm_num : (0 : ℝ) ≤ 1) hspeed
  have hb := distance_le_curve γ hγ hR hR (hlen.le.trans_eq (by simp))
  simpa [γ, radialPoint] using hb

def xLine {p m : ℕ} (R : ℝ) (j : Fin m) (s : ℝ) : Space p m :=
  radialPoint R (heisenbergIdentity m) + s • xPoint j 1

def yLine {p m : ℕ} (R : ℝ) (j : Fin m) (s : ℝ) : Space p m :=
  radialPoint R (heisenbergIdentity m) + s • yPoint j 1

def zLine (p m : ℕ) (R s : ℝ) : Space p m :=
  radialPoint R (heisenbergIdentity m) + s • zPoint p m 1

theorem xLine_eq_radialPoint {p m : ℕ} (R s : ℝ) (j : Fin m) :
    xLine (p := p) R j s = radialPoint R (heisenbergX j s) := by
  apply Prod.ext
  · simp [xLine, radialPoint, point, xPoint, heisenbergX]
  · apply Prod.ext
    · funext i
      by_cases hi : i = j <;> simp [xLine, radialPoint, point, xPoint, heisenbergX,
        heisenbergIdentity, radialVelocity, hi]
    · simp [xLine, radialPoint, point, xPoint, heisenbergX, heisenbergIdentity, radialVelocity]
      right
      funext i
      rfl

theorem yLine_eq_radialPoint {p m : ℕ} (R s : ℝ) (j : Fin m) :
    yLine (p := p) R j s = radialPoint R (heisenbergY j s) := by
  apply Prod.ext
  · simp [yLine, radialPoint, point, yPoint, heisenbergY]
  · apply Prod.ext
    · simp [yLine, radialPoint, point, yPoint, heisenbergY, heisenbergIdentity, radialVelocity]
      right
      funext i
      rfl
    · apply Prod.ext
      · funext i
        by_cases hi : i = j <;> simp [yLine, radialPoint, point, yPoint, heisenbergY,
          heisenbergIdentity, radialVelocity, hi]
      · simp [yLine, radialPoint, point, yPoint, heisenbergY, heisenbergIdentity, radialVelocity]

theorem zLine_eq_radialPoint {p m : ℕ} (R s : ℝ) :
    zLine p m R s = radialPoint R (heisenbergZ m s) := by
  simp [zLine, radialPoint, point, zPoint, heisenbergZ, heisenbergIdentity, radialVelocity]
  right
  funext i
  rfl

theorem xLine_radiusSquared {p m : ℕ} (R s : ℝ) (j : Fin m) :
    radiusSquared (xLine (p := p) R j s) = R ^ 2 := by
  apply radiusSquared_of_axis
  simp [xLine, xPoint, point, heisenbergX, radialPoint_u]

theorem yLine_radiusSquared {p m : ℕ} (R s : ℝ) (j : Fin m) :
    radiusSquared (yLine (p := p) R j s) = R ^ 2 := by
  apply radiusSquared_of_axis
  simp [yLine, yPoint, point, heisenbergY, radialPoint_u]

theorem zLine_radiusSquared {p m : ℕ} (R s : ℝ) :
    radiusSquared (zLine p m R s) = R ^ 2 := by
  apply radiusSquared_of_axis
  simp [zLine, zPoint, point, heisenbergZ, radialPoint_u]

theorem x_radial_translation_distance {p m : ℕ} (R : ℝ) (j : Fin m)
    {t : ℝ} (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergIdentity m)) (radialPoint R (heisenbergX j t)) ≤
        t * paperA R := by
  have hγ : ContDiff ℝ 1 (xLine (p := p) R j) :=
    line_contDiff (radialPoint R (heisenbergIdentity m)) (xPoint j 1)
  have hspeed : ∀ s, metricTensor (xLine (p := p) R j s)
      (deriv (xLine R j) s) (deriv (xLine R j) s) = (paperA R) ^ 2 := by
    intro s
    change metricTensor (xLine (p := p) R j s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • xPoint j 1) s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • xPoint j 1) s) = _
    rw [(line_hasDerivAt _ _ s).deriv, metric_x_velocity,
      horizontalWeight_of_radiusSquared _ R (xLine_radiusSquared R s j)]
  have hlen := pathELength_eq_constant_speed (T := t) (xLine (p := p) R j) (paperA_pos R).le hspeed
  have hb := distance_le_curve (xLine (p := p) R j) hγ ht
    (mul_nonneg ht (paperA_pos R).le) hlen.le
  have hstart : xLine (p := p) R j 0 = radialPoint R (heisenbergIdentity m) := by simp [xLine]
  simpa only [hstart, xLine_eq_radialPoint] using hb

theorem y_radial_translation_distance {p m : ℕ} (R : ℝ) (j : Fin m)
    {t : ℝ} (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergIdentity m)) (radialPoint R (heisenbergY j t)) ≤
        t * paperA R := by
  have hγ : ContDiff ℝ 1 (yLine (p := p) R j) :=
    line_contDiff (radialPoint R (heisenbergIdentity m)) (yPoint j 1)
  have hspeed : ∀ s, metricTensor (yLine (p := p) R j s)
      (deriv (yLine R j) s) (deriv (yLine R j) s) = (paperA R) ^ 2 := by
    intro s
    have hx : (yLine (p := p) R j s).2.1 = 0 := by
      simp [yLine, radialPoint, yPoint, point, heisenbergY, heisenbergIdentity, radialVelocity]
      funext i
      simp
    change metricTensor (yLine (p := p) R j s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • yPoint j 1) s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • yPoint j 1) s) = _
    rw [(line_hasDerivAt _ _ s).deriv, metric_y_velocity _ j hx,
      horizontalWeight_of_radiusSquared _ R (yLine_radiusSquared R s j)]
  have hlen := pathELength_eq_constant_speed (T := t) (yLine (p := p) R j) (paperA_pos R).le hspeed
  have hb := distance_le_curve (yLine (p := p) R j) hγ ht
    (mul_nonneg ht (paperA_pos R).le) hlen.le
  have hstart : yLine (p := p) R j 0 = radialPoint R (heisenbergIdentity m) := by simp [yLine]
  simpa only [hstart, yLine_eq_radialPoint] using hb

theorem z_radial_translation_distance {p m : ℕ} (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergIdentity m)) (radialPoint R (heisenbergZ m t)) ≤
        t * paperB R := by
  have hγ : ContDiff ℝ 1 (zLine p m R) :=
    line_contDiff (radialPoint R (heisenbergIdentity m)) (zPoint p m 1)
  have hspeed : ∀ s, metricTensor (zLine p m R s)
      (deriv (zLine p m R) s) (deriv (zLine p m R) s) = (paperB R) ^ 2 := by
    intro s
    change metricTensor (zLine p m R s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • zPoint p m 1) s)
      (deriv (fun u => radialPoint R (heisenbergIdentity m) + u • zPoint p m 1) s) = _
    rw [(line_hasDerivAt _ _ s).deriv, metric_z_velocity,
      centralWeight_of_radiusSquared _ R (zLine_radiusSquared R s)]
  have hlen := pathELength_eq_constant_speed (T := t) (zLine p m R) (paperB_pos R).le hspeed
  have hb := distance_le_curve (zLine p m R) hγ ht
    (mul_nonneg ht (paperB_pos R).le) hlen.le
  have hstart : zLine p m R 0 = radialPoint R (heisenbergIdentity m) := by simp [zLine]
  simpa only [hstart, zLine_eq_radialPoint] using hb

theorem x_distance_radial_bound {p m : ℕ} (j : Fin m) {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) ≤
      2 * R + t * paperA R := by
  have hout := radial_distance_upper (p := p) (heisenbergIdentity m) hR
  have hback : @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergX j t)) (xPoint j t) ≤ R := by
    rw [@dist_comm (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace]
    exact radial_distance_upper (heisenbergX j t) hR
  have htrans := x_radial_translation_distance (p := p) R j ht
  have htri := @dist_triangle4 (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (radialPoint R (heisenbergIdentity m))
      (radialPoint R (heisenbergX j t)) (xPoint j t)
  rw [point_identity] at hout
  linarith

theorem y_distance_radial_bound {p m : ℕ} (j : Fin m) {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) ≤
      2 * R + t * paperA R := by
  have hout := radial_distance_upper (p := p) (heisenbergIdentity m) hR
  have hback : @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergY j t)) (yPoint j t) ≤ R := by
    rw [@dist_comm (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace]
    exact radial_distance_upper (heisenbergY j t) hR
  have htrans := y_radial_translation_distance (p := p) R j ht
  have htri := @dist_triangle4 (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (radialPoint R (heisenbergIdentity m))
      (radialPoint R (heisenbergY j t)) (yPoint j t)
  rw [point_identity] at hout
  linarith

theorem z_distance_radial_bound {p m : ℕ} {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) ≤
      2 * R + t * paperB R := by
  have hout := radial_distance_upper (p := p) (heisenbergIdentity m) hR
  have hback : @dist (Space p m) (cartesianMetricSpace p m).toDist
      (radialPoint R (heisenbergZ m t)) (zPoint p m t) ≤ R := by
    rw [@dist_comm (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace]
    exact radial_distance_upper (heisenbergZ m t) hR
  have htrans := z_radial_translation_distance (p := p) (m := m) R ht
  have htri := @dist_triangle4 (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace
    (0 : Space p m) (radialPoint R (heisenbergIdentity m))
      (radialPoint R (heisenbergZ m t)) (zPoint p m t)
  rw [point_identity] at hout
  linarith

theorem x_distance_upper {p m : ℕ} (j : Fin m) {t : ℝ} (ht : 2 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) ≤
      4 * t * paperA t := by
  have ht0 : 0 ≤ t := by linarith
  have hb := x_distance_radial_bound (p := p) j (mul_nonneg ht0 (paperA_pos t).le) ht0
  have hw := paperA_at_horizontal_radius ht0
  have hm := mul_le_mul_of_nonneg_left hw ht0
  nlinarith

theorem y_distance_upper {p m : ℕ} (j : Fin m) {t : ℝ} (ht : 2 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) ≤
      4 * t * paperA t := by
  have ht0 : 0 ≤ t := by linarith
  have hb := y_distance_radial_bound (p := p) j (mul_nonneg ht0 (paperA_pos t).le) ht0
  have hw := paperA_at_horizontal_radius ht0
  have hm := mul_le_mul_of_nonneg_left hw ht0
  nlinarith

theorem z_distance_upper {p m : ℕ} {t : ℝ} (ht : 2 ≤ t) :
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) ≤
      4 * centralScale t := by
  have ht0 : 0 < t := by linarith
  have hb := z_distance_radial_bound (p := p) (m := m) (centralScale_pos ht0).le ht0.le
  have hw := paperB_at_central_radius ht0
  linarith

theorem horizontal_scale_eq_quotient (t : ℝ) :
    t * paperA t = t / paperL t ^ ((1 : ℝ) / 8) := by
  rw [paperA, neg_div, Real.rpow_neg (paperL_pos t).le]
  exact (div_eq_mul_inv _ _).symm

theorem centralScale_eq_quotient (t : ℝ) :
    centralScale t = Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8) := by
  rw [centralScale, neg_div, Real.rpow_neg (paperL_pos _).le]
  exact (div_eq_mul_inv _ _).symm

/-- Full Proposition 3.1 for the actual source metric, with explicit absolute
constants. The coordinate index `Fin m` is the source's `1,...,m` reindexed.
All distances are ambient; the proof permits paths leaving the orbit. -/
theorem source_proposition_3_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    {t : ℝ} (ht : 2 ≤ t) :
    (∀ j : Fin m,
      t / paperL t ^ ((1 : ℝ) / 8) ≤
        @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) ∧
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (xPoint j t) ≤
        4 * (t / paperL t ^ ((1 : ℝ) / 8)) ∧
      t / paperL t ^ ((1 : ℝ) / 8) ≤
        @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) ∧
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (yPoint j t) ≤
        4 * (t / paperL t ^ ((1 : ℝ) / 8))) ∧
    (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8)) / 100 ≤
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) ∧
    @dist (Space p m) (cartesianMetricSpace p m).toDist 0 (zPoint p m t) ≤
      4 * (Real.sqrt t / paperL (Real.sqrt t) ^ ((3 : ℝ) / 8)) := by
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [horizontal_scale_eq_quotient] using x_distance_lower (p := p) j ht
    · have h := x_distance_upper (p := p) j ht
      simpa only [mul_assoc, horizontal_scale_eq_quotient] using h
    · simpa only [horizontal_scale_eq_quotient] using y_distance_lower (p := p) j ht
    · have h := y_distance_upper (p := p) j ht
      simpa only [mul_assoc, horizontal_scale_eq_quotient] using h
  · simpa only [centralScale_eq_quotient] using central_distance_lower (p := p) hm2 ht
  · simpa only [centralScale_eq_quotient] using z_distance_upper (p := p) (m := m) ht

#print axioms x_distance_lower
#print axioms y_distance_lower
#print axioms central_distance_lower
#print axioms x_distance_upper
#print axioms y_distance_upper
#print axioms z_distance_upper
#print axioms source_proposition_3_1

end

end RicciVerification.Cartesian.Orbit
