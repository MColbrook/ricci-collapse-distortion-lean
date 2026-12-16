module

public import RicciVerification.OrbitDistance
public import RicciVerification.PointedGrowingInjectivity
public import RicciVerification.PointedFamilyCoefficients
public import RicciVerification.HeisenbergHopfMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual Riemannian balls of radius C*n^2 lie in the paper's exact growing
chart (radial n^3, horizontal n^4, symmetric central n^8). Near-minimizing
curves, rather than a coordinate proxy for distance, supply every bound.
The constants depend only on m and C; all p,m are allowed. The scalar
real-power and finite-sum proofs are reused from pinned Mathlib (Apache-2.0).
This does not assert the separate tensor or ambient-distance comparison. -/
@[expose] public section
open scoped BigOperators ContDiff ENNReal Manifold
open Set MeasureTheory Manifold Bundle Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

local instance (p m : ℕ) :
    RiemannianBundle (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) q) :=
  Cartesian.cartesianRiemannianBundle p m

 theorem firstLinear_norm_le_of_dist_lt {p m : ℕ} {q : Cartesian.Space p m} {T : ℝ}
    (hd : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 q < T) :
    ‖firstLinear p m q‖ ≤ T := by
  letI : PseudoMetricSpace (Cartesian.Space p m) :=
    (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  have hT : 0 < T := lt_of_le_of_lt dist_nonneg hd
  have hed : riemannianEDist 𝓘(ℝ, Cartesian.Space p m) (0 : Cartesian.Space p m) q <
      ENNReal.ofReal T := by
    rw [← Cartesian.cartesianMetricSpace_edist_eq, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0 : ℝ) < 1)
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have henergy : (∫⁻ s in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (Cartesian.metricTensor (γ s) (deriv γ s) (deriv γ s)))) ≤
        ENNReal.ofReal T := by
    rw [← Cartesian.pathELength_eq_tensor_integral]
    exact hlen.le
  have hb := Cartesian.curve_from_zero_radial_bound γ hγ' h0
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hT.le henergy
  have hs : ‖firstLinear p m q‖^2 ≤ T^2 := by
    rw [firstLinear_norm_sq]
    simpa only [h1] using hb
  exact (sq_le_sq₀ (norm_nonneg _) hT.le).mp hs

 theorem horizontal_coordinate_square_bound {T : ℝ} (hT : 0 ≤ T) :
    (T / paperA T)^2 ≤ 100*(1+T)^3 := by
  have hL : 1 ≤ paperL T := by linarith [paperL_ge_hundred T]
  have hp : (paperL T^((1 : ℝ)/8))^2 = paperL T^((1 : ℝ)/4) := by
    have h := Real.rpow_mul_natCast (paperL_pos T).le ((1 : ℝ)/8) 2
    norm_num at h
    exact h.symm
  have hlpow : paperL T^((1 : ℝ)/4) ≤ paperL T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ)/4 ≤ 1)
  have hdiv : T / paperA T = T*(paperL T^((1 : ℝ)/8)) := by
    rw [div_eq_mul_inv, ← one_div (paperA T), Cartesian.Orbit.inverse_paperA]
  rw [hdiv,mul_pow,hp]
  calc
    _ ≤ T^2*(100+2*T) := mul_le_mul_of_nonneg_left
      (hlpow.trans (Compact.paperL_le_linear hT)) (sq_nonneg T)
    _ ≤ 100*(1+T)^3 := by nlinarith [sq_nonneg T, mul_nonneg hT (sq_nonneg T)]

 theorem central_coordinate_cost_polynomial (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (1/paperB T+(m : ℝ)*(T/paperA T)/paperA T)*T ≤
      (200+100*(m : ℝ))*(1+T)^3 := by
  have hL : 1 ≤ paperL T := by linarith [paperL_ge_hundred T]
  have h34 : paperL T^((3 : ℝ)/4) ≤ paperL T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 : ℝ)/4 ≤ 1)
  have h14 : paperL T^((1 : ℝ)/4) ≤ paperL T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ)/4 ≤ 1)
  have hsqrt : Real.sqrt (paperU T) ≤ 1+T := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · dsimp [paperU]
      nlinarith
  have hl : paperL T ≤ 100*(1+T) := by
    have h := Compact.paperL_le_linear hT
    linarith
  have hfirst := mul_le_mul hsqrt (h34.trans hl)
    (Real.rpow_pos_of_pos (paperL_pos T) _).le (by linarith : 0 ≤ 1+T)
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2*T)
  have hsecond := mul_le_mul_of_nonneg_left (h14.trans hl)
    (by positivity : 0 ≤ (m : ℝ)*T^2)
  rw [Cartesian.Orbit.central_cost_identity]
  have hT2 : T^2 ≤ (1+T)^2 := by nlinarith
  have hTprod : T*(1+T) ≤ (1+T)^2 := by nlinarith
  have hb1 := mul_le_mul_of_nonneg_right hTprod (by positivity : 0 ≤ 200*(1+T))
  have hb2 := mul_le_mul_of_nonneg_right hT2 (by positivity : 0 ≤ 100*(m : ℝ)*(1+T))
  nlinarith

 theorem hopf_polynomial_bounds_of_dist_lt {p m : ℕ} {q : Cartesian.Space p m} {T : ℝ}
    (hd : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 q < T) :
    ‖(hopfCoordinates q).1‖^2 ≤ 200*((m : ℝ)+1)*(1+T)^3 ∧
      |(hopfCoordinates q).2| ≤ 200*((m : ℝ)+1)*(1+T)^3 := by
  have hT : 0 ≤ T := (lt_of_le_of_lt
    (@dist_nonneg (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 q) hd).le
  obtain ⟨hx,hy,hz⟩ := Cartesian.Orbit.coordinate_bounds_of_dist_lt hd
  have hs := horizontal_coordinate_square_bound hT
  have hx2 (i : Fin m) : (q.2.1 i)^2 ≤ 100*(1+T)^3 := by
    simpa only [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg _) (div_nonneg hT (paperA_pos T).le)).mpr (hx i)).trans hs
  have hy2 (i : Fin m) : (q.2.2.1 i)^2 ≤ 100*(1+T)^3 := by
    simpa only [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg _) (div_nonneg hT (paperA_pos T).le)).mpr (hy i)).trans hs
  have hxs : (∑ i, (q.2.1 i)^2) ≤ (m : ℝ)*(100*(1+T)^3) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hx2 i)
  have hys : (∑ i, (q.2.2.1 i)^2) ≤ (m : ℝ)*(100*(1+T)^3) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hy2 i)
  have hxy (i : Fin m) : |q.2.1 i*q.2.2.1 i| ≤ 100*(1+T)^3 := by
    have h := mul_le_mul (hx i) (hy i) (abs_nonneg _) (div_nonneg hT (paperA_pos T).le)
    rw [← abs_mul] at h
    exact h.trans (by nlinarith [hs])
  have hsum : |∑ i, q.2.1 i*q.2.2.1 i| ≤ (m : ℝ)*(100*(1+T)^3) := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hxy i))
  have hzc := hz.trans (central_coordinate_cost_polynomial m hT)
  have hW : 0 ≤ (1+T)^3 := by positivity
  constructor
  · change ‖HeisenbergHopf.horizontalLinear m q.2‖^2 ≤ _
    rw [HeisenbergHopf.horizontal_norm_sq]
    nlinarith
  · change |q.2.2.2-(1/2 : ℝ)*(∑ i, q.2.1 i*q.2.2.1 i)| ≤ _
    have he := abs_sub_le q.2.2.2 0 ((1/2 : ℝ)*(∑ i, q.2.1 i*q.2.2.1 i))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at he
    nlinarith

 theorem growingChart_eventually_contains_closedBall {p m : ℕ} {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      @Metric.closedBall (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 (C*(n : ℝ)^2) ⊆ growingChart n := by
  let K : ℝ := 200*((m : ℝ)+1)*(C+2)^3
  have hK : 0 < K := by dsimp [K]; positivity
  have hlarge : ∀ᶠ n : ℕ in atTop, max (C+1) (max 1 (K+1)) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge] with n hn
  have hnC : C+1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn1 : 1 < (n : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hn
  have hnK : K+1 < (n : ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn2 : 1 ≤ (n : ℝ)^2 := by nlinarith
  have hK2 : K < (n : ℝ)^2 := by nlinarith
  intro q hq
  have hd : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 q <
      C*(n : ℝ)^2+1 := by
    have hdist : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 q ≤
        C*(n : ℝ)^2 := by
      rw [@dist_comm (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 q]
      exact hq
    linarith
  have hrad := firstLinear_norm_le_of_dist_lt hd
  have hb := hopf_polynomial_bounds_of_dist_lt hd
  have hT : 0 ≤ C*(n : ℝ)^2+1 := by positivity
  have hW : 0 ≤ 1+(C*(n : ℝ)^2+1) := by positivity
  have hWn : 1+(C*(n : ℝ)^2+1) ≤ (C+2)*(n : ℝ)^2 := by nlinarith
  have hcube := pow_le_pow_left₀ hW hWn 3
  have hpoly : 200*((m : ℝ)+1)*(1+(C*(n : ℝ)^2+1))^3 ≤ K*(n : ℝ)^6 := by
    have hh := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 200*((m : ℝ)+1))
    convert hh using 1 <;> dsimp [K] <;> ring
  have hpow : K*(n : ℝ)^6 < (n : ℝ)^8 := by
    have hh := mul_lt_mul_of_pos_right hK2 (pow_pos hn0 6)
    convert hh using 1 <;> ring
  change ‖firstLinear p m q‖ < (n : ℝ)^3 ∧
    ‖(hopfCoordinates q).1‖ < (n : ℝ)^4 ∧ |(hopfCoordinates q).2| < (n : ℝ)^8
  refine ⟨?_,?_,(hb.2.trans hpoly).trans_lt hpow⟩
  · have hh := mul_lt_mul_of_pos_right hnC (pow_pos hn0 2)
    have haux : C*(n : ℝ)^2+1 ≤ (C+1)*(n : ℝ)^2 := by nlinarith
    have hh' : (C+1)*(n : ℝ)^2 < (n : ℝ)^3 := by nlinarith only [hh]
    exact hrad.trans_lt (haux.trans_lt hh')
  · have hh : ‖(hopfCoordinates q).1‖^2 < ((n : ℝ)^4)^2 := by
      nlinarith only [(hb.1.trans hpoly).trans_lt hpow]
    exact (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hn0.le 4)).mp hh

#print axioms firstLinear_norm_le_of_dist_lt
#print axioms horizontal_coordinate_square_bound
#print axioms central_coordinate_cost_polynomial
#print axioms hopf_polynomial_bounds_of_dist_lt
#print axioms growingChart_eventually_contains_closedBall

end
end RicciVerification.Pointed
