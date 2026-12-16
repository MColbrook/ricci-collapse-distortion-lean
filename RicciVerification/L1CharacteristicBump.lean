module

public import RicciVerification.L1IntrinsicSmooth
public import RicciVerification.L1IntrinsicDerivative
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Support

/-! Actual characteristic-coordinate bump insertion for Naor--Young's
constructive endpoint route. The coordinates come from the already
proved genuine global characteristic flow. Smoothness, compact support,
height and intrinsic derivative are proved for the actual inserted bump.
This does not assume or assert the later multiscale oscillation or
almost-orthogonality estimates. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicChart_add_time (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q st : ℝ × ℝ) (t : ℝ) :
    intrinsicChart ψ hψ q (st.1+t,st.2) =
      intrinsicFlow ψ hψ (intrinsicChart ψ hψ q st) t :=
  intrinsicFlow_add ψ hψ (q.1,q.2+st.2) st.1 t

/-- The actual anisotropic bump inserted in a characteristic tile. -/
def characteristicBump (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (q : ℝ × ℝ) (A W H : ℝ) (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  A*β (((intrinsicChartHomeomorph ψ hψ q).symm w).1/W,
    ((intrinsicChartHomeomorph ψ hψ q).symm w).2/H)

lemma characteristicBump_apply_chart (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q st : ℝ × ℝ) (A W H : ℝ) (β : ℝ × ℝ → ℝ) :
    characteristicBump ψ hψ q A W H β (intrinsicChart ψ hψ q st) =
      A*β (st.1/W,st.2/H) := by
  change A*β (((intrinsicChartHomeomorph ψ hψ q).symm
      ((intrinsicChartHomeomorph ψ hψ q) st)).1/W,
    ((intrinsicChartHomeomorph ψ hψ q).symm
      ((intrinsicChartHomeomorph ψ hψ q) st)).2/H) = _
  rw [Homeomorph.symm_apply_apply]

lemma characteristicBump_along_flow (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q st : ℝ × ℝ) (A W H : ℝ) (β : ℝ × ℝ → ℝ) (t : ℝ) :
    characteristicBump ψ hψ q A W H β
      (intrinsicFlow ψ hψ (intrinsicChart ψ hψ q st) t) =
      A*β ((st.1+t)/W,st.2/H) := by
  rw [← intrinsicChart_add_time,characteristicBump_apply_chart]

lemma characteristicBump_height (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (A W H : ℝ) (β : ℝ × ℝ → ℝ)
    (hβ : ∀ u, |β u| ≤ 1) (w : ℝ × ℝ) :
    |characteristicBump ψ hψ q A W H β w| ≤ |A| := by
  unfold characteristicBump
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg A) (hβ _)

/-- The inserted bump really is smooth when the actual graph and base
bump are smooth. Both scales may be arbitrary nonzero real numbers. -/
theorem characteristicBump_contDiff (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {n : ℕ∞} (hSmooth : ContDiff ℝ (n+1) ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ (n+1) β) :
    ContDiff ℝ (n+1) (characteristicBump ψ hψ q A W H β) := by
  unfold characteristicBump
  exact contDiff_const.mul (hβ.comp
    (((intrinsicChart_symm_contDiff ψ hψ hSmooth q).fst.div_const W).prodMk
      ((intrinsicChart_symm_contDiff ψ hψ hSmooth q).snd.div_const H)))

/-- Compact support is transported by an actual scaling homeomorphism
and the proved actual inverse characteristic chart. -/
theorem characteristicBump_hasCompactSupport (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (A W H : ℝ) (hW : W ≠ 0) (hH : H ≠ 0)
    {β : ℝ × ℝ → ℝ} (hβ : HasCompactSupport β) :
    HasCompactSupport (characteristicBump ψ hψ q A W H β) := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (Homeomorph.mulLeft₀ W⁻¹ (inv_ne_zero hW)).prodCongr
      (Homeomorph.mulLeft₀ H⁻¹ (inv_ne_zero hH))
  have he (st : ℝ × ℝ) : e st = (st.1/W,st.2/H) := by
    change (W⁻¹*st.1,H⁻¹*st.2) = _
    apply Prod.ext <;> simp only [div_eq_mul_inv,mul_comm]
  have hh : HasCompactSupport (fun st : ℝ × ℝ => β (st.1/W,st.2/H)) := by
    simpa only [Function.comp_def,he] using hβ.comp_homeomorph e
  have hg := hh.comp_homeomorph (intrinsicChartHomeomorph ψ hψ q).symm
  change HasCompactSupport (fun w : ℝ × ℝ => A*β
    (((intrinsicChartHomeomorph ψ hψ q).symm w).1/W,
      ((intrinsicChartHomeomorph ψ hψ q).symm w).2/H))
  simpa only [Function.comp_def,Pi.smul_def,Pi.mul_def,smul_eq_mul] using
    (hg.smul_left (f := fun _ : ℝ × ℝ => A))

/-- Exact source intrinsic derivative of the actual inserted bump:
its size is A/W, so source choices A=α⁻²ρ⁻ⁱ,W=ρ⁻ⁱ yield α⁻². -/
theorem characteristicBump_intrinsicDerivative (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q st : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β) :
    graphIntrinsicDerivative ψ (characteristicBump ψ hψ q A W H β)
      (intrinsicChart ψ hψ q st) =
      (A/W)*fderiv ℝ β (st.1/W,st.2/H) (1,0) := by
  have hB := characteristicBump_contDiff ψ hψ (n := 0) hSmooth q A W H hβ
  have hbDiff : DifferentiableAt ℝ (characteristicBump ψ hψ q A W H β)
      (intrinsicChart ψ hψ q st) := (hB.differentiable (by norm_num)) _
  have hd1 := graphIntrinsicDerivative_along_flow
    (f := characteristicBump ψ hψ q A W H β) hψ (intrinsicChart ψ hψ q st) 0
    (by simpa only [intrinsicFlow_zero] using hbDiff)
  have hfun : (fun t : ℝ => characteristicBump ψ hψ q A W H β
      (intrinsicFlow ψ hψ (intrinsicChart ψ hψ q st) t)) =
      (fun t : ℝ => A*β ((st.1+t)/W,st.2/H)) := by
    funext t
    exact characteristicBump_along_flow ψ hψ q st A W H β t
  rw [hfun] at hd1
  have hi : HasDerivAt (fun t : ℝ => ((st.1+t)/W,st.2/H))
      ((1/W),(0 : ℝ)) 0 :=
    (((hasDerivAt_id 0).const_add st.1).div_const W).prodMk
      (hasDerivAt_const 0 (st.2/H))
  have hb0 := (hβ.differentiable (by norm_num) ((st.1+(0 : ℝ))/W,st.2/H)).hasFDerivAt
  have hdβ : HasDerivAt (fun t : ℝ => β ((st.1+t)/W,st.2/H))
      (fderiv ℝ β (st.1/W,st.2/H) ((1/W),(0 : ℝ))) (0 : ℝ) := by
    simpa only [add_zero,Function.comp_def] using hb0.comp_hasDerivAt (0 : ℝ) hi
  have hd2 := hdβ.const_mul A
  have he := hd1.unique hd2
  simp only [intrinsicFlow_zero] at he
  have hv : ((1/W),(0 : ℝ)) = (1/W) • ((1,0) : ℝ × ℝ) := by
    apply Prod.ext <;> change _ = _ <;> simp
  rw [hv,map_smul,smul_eq_mul] at he
  exact he.trans (by ring)

#print axioms characteristicBump_contDiff
#print axioms characteristicBump_hasCompactSupport
#print axioms characteristicBump_intrinsicDerivative

end
end RicciVerification.L1Endpoint
