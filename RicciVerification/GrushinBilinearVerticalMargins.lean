module

public import RicciVerification.GrushinBilinearVerticalHeight

/-! Quantitative projected margins for vertical-Y ORIGINAL bend sections.
The min-branch crossing is paid by its exact real threshold; no sampled
strictness, inverse derivative or nonzero margin is assumed. The bounds
are scalar reference facts and do not yet identify physical child sections. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem verticalSectionCoordinate_lower_secant {μ a b level : ℝ} (hμ : 0≤μ)
    (hab : a≤b) (ha : a≤3) (hlevel : μ*b≤level)
    (hA : level-μ*a≤7/2) (hB : level-μ*b≤7/2) :
    (μ/7)*(b-a)≤verticalSectionCoordinate μ a level-verticalSectionCoordinate μ b level := by
  have hc : μ/7≤(2/7 : ℝ)*level+μ-(2/7)*μ*(a+b) := by
    nlinarith [mul_nonneg hμ (sub_nonneg.mpr ha)]
  have hm := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab)
  calc
    _ ≤ (b-a)*((2/7 : ℝ)*level+μ-(2/7)*μ*(a+b)) := by nlinarith
    _ = _ := by
      unfold verticalSectionCoordinate
      rw [min_eq_left hA,min_eq_left hB]
      ring

 theorem verticalSectionCoordinate_secant {μ a b level : ℝ} (hμ : 0<μ) (hμ1 : μ≤1)
    (hab : a≤b) (hb : b≤3) (hlevel : μ*b≤level) :
    (μ/7)*(b-a)≤verticalSectionCoordinate μ a level-verticalSectionCoordinate μ b level := by
  by_cases hA : level-μ*a≤7/2
  · have hB : level-μ*b≤7/2 := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hab)]
    exact verticalSectionCoordinate_lower_secant hμ.le hab (hab.trans hb) hlevel hA hB
  · have hA' : (7/2 : ℝ)<level-μ*a := lt_of_not_ge hA
    by_cases hB : level-μ*b≤7/2
    · let c : ℝ := (level-7/2)/μ
      have hca : a≤c := (le_div_iff₀ hμ).mpr (by linarith)
      have hcb : c≤b := (div_le_iff₀ hμ).mpr (by linarith)
      have hcc : level-μ*c=7/2 := by dsimp [c];field_simp [hμ.ne'] <;> ring
      have hclow := verticalSectionCoordinate_lower_secant hμ.le hcb (hcb.trans hb) hlevel
        (show level-μ*c≤7/2 by rw [hcc]) hB
      have hFa : verticalSectionCoordinate μ a level=7/2-a := by
        unfold verticalSectionCoordinate
        rw [min_eq_right hA'.le]
        ring
      have hFc : verticalSectionCoordinate μ c level=7/2-c := by
        unfold verticalSectionCoordinate
        rw [hcc,min_self]
        ring
      rw [hFc] at hclow
      rw [hFa]
      have hu : (μ/7)*(c-a)≤c-a := by
        nlinarith [mul_nonneg (show 0≤1-μ/7 by linarith) (sub_nonneg.mpr hca)]
      nlinarith
    · have hB' : (7/2 : ℝ)≤level-μ*b := (lt_of_not_ge hB).le
      unfold verticalSectionCoordinate
      rw [min_eq_right hA'.le,min_eq_right hB']
      nlinarith [mul_nonneg (show 0≤1-μ/7 by linarith) (sub_nonneg.mpr hab)]

 theorem verticalSectionCoordinate_axis_margins {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1) (hlow : μ*r≤level) :
    verticalSectionCoordinate μ r level+μ*r/7≤verticalSectionCoordinate μ 0 level ∧
      verticalSectionCoordinate μ 0 level+μ*r/7≤verticalSectionCoordinate μ (-r) level := by
  have hl0 : 0≤level := (mul_nonneg hμ.le hr0).trans hlow
  have h1 := verticalSectionCoordinate_secant hμ hμ1 hr0 hr hlow
  have h2 := verticalSectionCoordinate_secant hμ hμ1 (show -r≤0 by linarith)
    (by norm_num : (0 : ℝ)≤3) (by simpa using hl0 : μ*0≤level)
  constructor <;> nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.verticalSectionCoordinate_lower_secant
#print axioms RicciVerification.Grushin.Wu.verticalSectionCoordinate_secant
#print axioms RicciVerification.Grushin.Wu.verticalSectionCoordinate_axis_margins
