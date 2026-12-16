module

public import RicciVerification.GrushinRoundUnboundedPairBounds

/-! Exact scalar comparison for the positive squared-radius ray. The
coordinate formula is used only where both radii are positive. It will
be combined with existing ACTUAL positive Grushin distance comparisons;
it is not a substitute definition of that metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundPositiveRay_quasidistance_sq (u v h e : ℝ) (hu : 0<u) (hv : 0<v)
    (hh : 0≤h) (he : 0≤e) (hpy : e^2=(u^2-v^2)^2+h^2) :
    ((u^2+v^2+e)*(|u-v|+min (Real.sqrt h) (h/max u v))^2≤100*e^2) ∧
    (e^2≤100*(u^2+v^2+e)*(|u-v|+min (Real.sqrt h) (h/max u v))^2) := by
  let M := max u v
  let A := |u-v|
  let D := |u^2-v^2|
  let R := u^2+v^2+e
  have hUM : u≤M := le_max_left _ _
  have hVM : v≤M := le_max_right _ _
  have hMp : 0<M := hu.trans_le hUM
  have hM0 : 0≤M := hMp.le
  have hA0 : 0≤A := abs_nonneg _
  have hD0 : 0≤D := abs_nonneg _
  have hR0 : 0≤R := by dsimp [R];positivity
  have hUMsq := pow_le_pow_left₀ hu.le hUM 2
  have hVMsq := pow_le_pow_left₀ hv.le hVM 2
  have hPyD : e^2=D^2+h^2 := by dsimp [D];rw [sq_abs];exact hpy
  have hD : D=A*(u+v) := by
    dsimp [D,A]
    rw [show u^2-v^2=(u-v)*(u+v) by ring,abs_mul,abs_of_pos (add_pos hu hv)]
  have hDM : D≤M^2 := by
    change |u^2-v^2|≤M^2
    rw [abs_le]
    constructor <;> nlinarith only [hUMsq,hVMsq,sq_nonneg u,sq_nonneg v]
  have hAM : A≤M := by
    change |u-v|≤M
    rw [abs_le]
    constructor <;> linarith only [hu.le,hv.le,hUM,hVM]
  have hMsum : M≤u+v := max_le (by linarith only [hv.le]) (by linarith only [hu.le])
  have hsumM : u+v≤2*M := by linarith only [hUM,hVM]
  have hMsumSq := pow_le_pow_left₀ hM0 hMsum 2
  have hsumMSq := pow_le_pow_left₀ (add_pos hu hv).le hsumM 2
  have hMA : M^2*A^2≤D^2 := by
    have hm := mul_le_mul_of_nonneg_right hMsumSq (sq_nonneg A)
    rw [hD,mul_pow]
    nlinarith only [hm]
  have hDA : D^2≤4*M^2*A^2 := by
    have hm := mul_le_mul_of_nonneg_right hsumMSq (sq_nonneg A)
    rw [hD,mul_pow]
    nlinarith only [hm]
  have hEupper : e≤D+h := by
    apply (sq_le_sq₀ he (add_nonneg hD0 hh)).mp
    nlinarith only [hPyD,mul_nonneg hD0 hh]
  have hhE : h≤e := by
    apply (sq_le_sq₀ hh he).mp
    nlinarith only [hPyD,sq_nonneg D]
  have hRup : R≤3*M^2+h := by dsimp [R];linarith only [hUMsq,hVMsq,hDM,hEupper]
  have hRlow : M^2≤R := by
    rcases le_total u v with h | h
    · dsimp [M,R]
      rw [max_eq_right h]
      nlinarith only [sq_nonneg u,he]
    · dsimp [M,R]
      rw [max_eq_left h]
      nlinarith only [sq_nonneg v,he]
  have hhR : h≤R := by dsimp [R];nlinarith only [hhE,sq_nonneg u,sq_nonneg v]
  have hs0 := Real.sqrt_nonneg h
  have hs2 := Real.sq_sqrt hh
  change R*(A+min (Real.sqrt h) (h/M))^2≤100*e^2 ∧ e^2≤100*R*(A+min (Real.sqrt h) (h/M))^2
  by_cases hnear : Real.sqrt h≤M
  · have hmin : h/M≤Real.sqrt h := (div_le_iff₀ hMp).mpr (by
      nlinarith only [hs2,mul_nonneg hs0 (sub_nonneg.mpr hnear)])
    rw [min_eq_right hmin]
    let B := h/M
    have hB0 : 0≤B := div_nonneg hh hM0
    have hMB : M*B=h := by dsimp [B];field_simp [hMp.ne'] <;> ring
    have hMBsq : M^2*B^2=h^2 := by
      have hp := congrArg (fun x : ℝ => x^2) hMB
      nlinarith only [hp]
    have hhM := pow_le_pow_left₀ hs0 hnear 2
    rw [hs2] at hhM
    have hR4 : R≤4*M^2 := by linarith only [hRup,hhM]
    have hQup : (A+B)^2≤2*(A^2+B^2) := by nlinarith only [sq_nonneg (A-B)]
    have hQlow : A^2+B^2≤(A+B)^2 := by nlinarith only [mul_nonneg hA0 hB0]
    change R*(A+B)^2≤100*e^2 ∧ e^2≤100*R*(A+B)^2
    constructor
    · have hmR := mul_le_mul_of_nonneg_right hR4 (sq_nonneg (A+B))
      have hmQ := mul_le_mul_of_nonneg_left hQup (mul_nonneg (by norm_num : (0 : ℝ)≤4) (sq_nonneg M))
      nlinarith only [hmR,hmQ,hMA,hMBsq,hPyD,sq_nonneg e]
    · have hmQ := mul_le_mul_of_nonneg_left hQlow (mul_nonneg (by norm_num : (0 : ℝ)≤4) (sq_nonneg M))
      have hmR := mul_le_mul_of_nonneg_right hRlow (sq_nonneg (A+B))
      have hplain : e^2≤4*M^2*(A+B)^2 := by
        nlinarith only [hDA,hMBsq,hPyD,hmQ,mul_nonneg (sq_nonneg M) (sq_nonneg B)]
      nlinarith only [hplain,hmR,mul_nonneg hR0 (sq_nonneg (A+B))]
  · have hfar : M≤Real.sqrt h := le_of_not_ge hnear
    have hmin : Real.sqrt h≤h/M := (le_div_iff₀ hMp).mpr (by
      nlinarith only [hs2,mul_nonneg hs0 (sub_nonneg.mpr hfar)])
    rw [min_eq_left hmin]
    have hhM := pow_le_pow_left₀ hM0 hfar 2
    rw [hs2] at hhM
    have hR4 : R≤4*h := by linarith only [hRup,hhM]
    have hQ0 : 0≤A+Real.sqrt h := add_nonneg hA0 hs0
    have hQup : A+Real.sqrt h≤2*Real.sqrt h := by linarith only [hAM,hfar]
    have hQupSq := pow_le_pow_left₀ hQ0 hQup 2
    have hQ4 : (A+Real.sqrt h)^2≤4*h := by nlinarith only [hQupSq,hs2]
    have hQlowSq := pow_le_pow_left₀ hs0 (show Real.sqrt h≤A+Real.sqrt h by linarith only [hA0]) 2
    rw [hs2] at hQlowSq
    constructor
    · have hm := mul_le_mul hR4 hQ4 (sq_nonneg (A+Real.sqrt h)) (mul_nonneg (by norm_num : (0 : ℝ)≤4) hh)
      nlinarith only [hm,hPyD,sq_nonneg D,sq_nonneg e]
    · have hDh : D≤h := hDM.trans hhM
      have hDsq := pow_le_pow_left₀ hD0 hDh 2
      have hm := mul_le_mul hhR hQlowSq hh hR0
      nlinarith only [hDsq,hPyD,hm,mul_nonneg hR0 (sq_nonneg (A+Real.sqrt h))]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPositiveRay_quasidistance_sq
