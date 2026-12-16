module

public import RicciVerification.GrushinRoundCapCoarseBounds

/-! Exact scalar case analysis for the cap-boundary UPPER estimate.
All radial weights may vanish. No division by a radius or height is used.
The three cases are endpoint height dominates, own radius comparable,
and the other radius dominates the source cross distance. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem cap_boundary_upper_weight_cases (V r s e h t v c : ℝ)
    (hV : 1≤V) (hr : 0≤r) (hs : 0≤s) (ht0 : 0≤t) (he0 : 0≤e) (hh0 : 0≤h)
    (hte : t≤e) (hhe : h≤e) (heUpper : e≤h+t) (hSum : h≤r+s) (hDiff : s-r≤h)
    (hv : (r+t)*v^2≤V*t^2) (hvCoarse : v^2≤V*t)
    (hc : max r s*c^2≤(10 : ℝ)^16*h^2) (hcCoarse : c^2≤72*(r+s)) :
    ((r+s+e)*v^2≤20*V*e^2) ∧ ((r+s+e)*c^2≤2880*((10 : ℝ)^16+1)*e^2) := by
  let M := max r s
  let R := r+s+e
  have hM0 : 0≤M := hr.trans (le_max_left _ _)
  have hR0 : 0≤R := add_nonneg (add_nonneg hr hs) he0
  have hV0 : 0≤V := (by norm_num : (0 : ℝ)≤1).trans hV
  have hMr : r≤M := le_max_left _ _
  have hMs : s≤M := le_max_right _ _
  have hR : R≤4*M+t := by dsimp [R];linarith only [hMr,hMs,heUpper,hSum]
  have ht2 := pow_le_pow_left₀ ht0 hte 2
  have hh2 := pow_le_pow_left₀ hh0 hhe 2
  have hc144 : c^2≤144*M := by linarith only [hcCoarse,hMr,hMs]
  have hcW : M*c^2≤(10 : ℝ)^16*h^2 := hc
  have hVe0 := mul_nonneg hV0 (sq_nonneg e)
  change R*v^2≤20*V*e^2 ∧ R*c^2≤2880*((10 : ℝ)^16+1)*e^2
  by_cases hMt : M≤t
  · have hR5t : R≤5*t := by linarith only [hR,hMt]
    have hR5W : R≤5*(r+t) := by linarith only [hR5t,hr]
    have hpv := mul_le_mul_of_nonneg_right hR5W (sq_nonneg v)
    have hvT : R*v^2≤5*V*t^2 := by nlinarith only [hpv,hv]
    have hvE := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (by norm_num : (0 : ℝ)≤5) hV0)
    have hpc := mul_le_mul_of_nonneg_left hc144 hR0
    have hRM := mul_le_mul hR5t hMt hM0 (mul_nonneg (by norm_num : (0 : ℝ)≤5) ht0)
    have hcT : R*c^2≤720*t^2 := by nlinarith only [hpc,hRM]
    have hcE := mul_le_mul_of_nonneg_left ht2 (by norm_num : (0 : ℝ)≤720)
    constructor
    · nlinarith only [hvT,hvE,hVe0]
    · nlinarith only [hcT,hcE,sq_nonneg e]
  · have htM : t<M := lt_of_not_ge hMt
    have hR5M : R≤5*M := by linarith only [hR,htM]
    by_cases hMrHalf : M/2≤r
    · have hR10W : R≤10*(r+t) := by linarith only [hR5M,hMrHalf,ht0]
      have hpv := mul_le_mul_of_nonneg_right hR10W (sq_nonneg v)
      have hvT : R*v^2≤10*V*t^2 := by nlinarith only [hpv,hv]
      have hvE := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (by norm_num : (0 : ℝ)≤10) hV0)
      have hpc := mul_le_mul_of_nonneg_right hR5M (sq_nonneg c)
      have hcH : R*c^2≤5*(10 : ℝ)^16*h^2 := by nlinarith only [hpc,hcW]
      have hcE := mul_le_mul_of_nonneg_left hh2 (by norm_num : (0 : ℝ)≤5*(10 : ℝ)^16)
      constructor
      · nlinarith only [hvT,hvE,hVe0]
      · nlinarith only [hcH,hcE,sq_nonneg e]
    · have hrSmall : r<M/2 := lt_of_not_ge hMrHalf
      have hrs : r≤s := by
        by_contra hn
        have hm : M=r := max_eq_left (le_of_not_ge hn)
        rw [hm] at hrSmall
        linarith only [hrSmall,hr]
      have hM2e : M≤2*e := by
        have hm : M=s := max_eq_right hrs
        rw [hm] at hrSmall ⊢
        linarith only [hrSmall,hDiff,hhe]
      have hM2 := pow_le_pow_left₀ hM0 hM2e 2
      have hRt := mul_le_mul hR5M htM.le ht0 (mul_nonneg (by norm_num : (0 : ℝ)≤5) hM0)
      have hpv := mul_le_mul_of_nonneg_left hvCoarse hR0
      have hVrt := mul_le_mul_of_nonneg_left hRt hV0
      have hVm2 := mul_le_mul_of_nonneg_left hM2 (mul_nonneg (by norm_num : (0 : ℝ)≤5) hV0)
      have hpc := mul_le_mul_of_nonneg_left hc144 hR0
      have hRM := mul_le_mul_of_nonneg_right hR5M hM0
      constructor
      · nlinarith only [hpv,hVrt,hVm2]
      · nlinarith only [hpc,hRM,hM2,sq_nonneg e]

 theorem cap_boundary_upper_sq_algebra (V r s e h t v c E : ℝ)
    (hV : 1≤V) (hr : 0≤r) (hs : 0≤s) (ht0 : 0≤t) (he0 : 0≤e) (hh0 : 0≤h) (hE0 : 0≤E)
    (hte : t≤e) (hhe : h≤e) (heUpper : e≤h+t) (hSum : h≤r+s) (hDiff : s-r≤h)
    (hv : (r+t)*v^2≤V*t^2) (hvCoarse : v^2≤V*t)
    (hc : max r s*c^2≤(10 : ℝ)^16*h^2) (hcCoarse : c^2≤72*(r+s)) (htri : E≤v+c) :
    (r+s+e)*E^2≤6000*(V+(10 : ℝ)^16+1)*e^2 := by
  have hb := cap_boundary_upper_weight_cases V r s e h t v c
    hV hr hs ht0 he0 hh0 hte hhe heUpper hSum hDiff hv hvCoarse hc hcCoarse
  have ht2 := pow_le_pow_left₀ hE0 htri 2
  have hE : E^2≤2*(v^2+c^2) := by nlinarith only [ht2,sq_nonneg (v-c)]
  have hR0 := add_nonneg (add_nonneg hr hs) he0
  have hw := mul_le_mul_of_nonneg_left hE hR0
  have hV0 : 0≤V := (by norm_num : (0 : ℝ)≤1).trans hV
  have hVe0 := mul_nonneg hV0 (sq_nonneg e)
  nlinarith only [hw,hb.1,hb.2,hVe0,sq_nonneg e]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.cap_boundary_upper_weight_cases
#print axioms RicciVerification.Grushin.Wu.cap_boundary_upper_sq_algebra
