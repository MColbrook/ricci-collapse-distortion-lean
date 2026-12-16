module

public import RicciVerification.GrushinOriginalFibreOrder

/-! Exact scalar sections of the ORIGINAL bend when its reference Y is
physical vertical. The fixed mixed-height equation has an actual interval
solution, and its remaining projected coordinate is an explicit min formula.
These are reference scalar facts; actual signed-frame and interface bridges
remain separate. No numerical inverse or hidden existence premise is used. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def verticalMixedHeight (μ a t : ℝ) : ℝ := t+μ*bendY a t
 def verticalSectionCoordinate (μ a level : ℝ) : ℝ :=
    (1-(2/7)*a)*min (level-μ*a) (7/2)

 theorem continuous_verticalMixedHeight (μ a : ℝ) : Continuous (verticalMixedHeight μ a) := by
  unfold verticalMixedHeight bendY
  fun_prop

 theorem verticalMixedHeight_strictMono {μ a : ℝ} (hμ : 0≤μ) (ha : a≤7/2) :
    StrictMono (verticalMixedHeight μ a) := by
  intro s t hst
  have hy := bendY_monotone_of_le_half ha hst.le
  unfold verticalMixedHeight
  nlinarith [mul_nonneg hμ (sub_nonneg.mpr hy)]

 theorem verticalMixedHeight_endpoints (μ a : ℝ) :
    verticalMixedHeight μ a 0=μ*a ∧ verticalMixedHeight μ a 7=7+μ*(7/2) := by
  constructor <;> norm_num [verticalMixedHeight,bendY] <;> ring

 theorem verticalMixedHeight_exists {μ a level : ℝ}
    (hlow : μ*a≤level) (hhigh : level≤7+μ*(7/2)) :
    ∃t : ℝ,t∈Icc (0 : ℝ) 7 ∧ verticalMixedHeight μ a t=level := by
  have hl : level∈Icc (verticalMixedHeight μ a 0) (verticalMixedHeight μ a 7) := by
    rw [(verticalMixedHeight_endpoints μ a).1,(verticalMixedHeight_endpoints μ a).2]
    exact ⟨hlow,hhigh⟩
  exact intermediate_value_Icc (by norm_num : (0 : ℝ)≤7) (continuous_verticalMixedHeight μ a).continuousOn hl

 theorem bendZ_of_verticalMixedHeight {μ a t level : ℝ} (hμ : 0≤μ) (ha : a≤7/2)
    (he : verticalMixedHeight μ a t=level) : bendZ a t=verticalSectionCoordinate μ a level := by
  by_cases ht : t≤7/2
  · have hm : max (t-7/2) 0=0 := max_eq_right (by linarith)
    have heq : level-μ*a=t := by
      unfold verticalMixedHeight bendY at he
      rw [hm] at he
      nlinarith
    unfold verticalSectionCoordinate bendZ
    rw [heq,min_eq_left ht]
    ring
  · have hy : a≤bendY a t := by
      unfold bendY
      have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤2/7) (le_max_right (t-7/2) 0))
        (sub_nonneg.mpr ha)
      linarith
    have hl : (7/2 : ℝ)≤level-μ*a := by
      unfold verticalMixedHeight at he
      nlinarith [mul_nonneg hμ (sub_nonneg.mpr hy)]
    unfold verticalSectionCoordinate bendZ
    rw [min_eq_right (by linarith : (7/2 : ℝ)≤t),min_eq_right hl]
    ring

 theorem continuous_verticalSectionCoordinate (μ level : ℝ) :
    Continuous (fun a : ℝ => verticalSectionCoordinate μ a level) := by
  unfold verticalSectionCoordinate
  fun_prop

 theorem verticalSectionCoordinate_antitone {μ a b level : ℝ} (hμ : 0≤μ)
    (hab : a≤b) (hb : b≤7/2) (hlevel : μ*b≤level) :
    verticalSectionCoordinate μ b level≤verticalSectionCoordinate μ a level := by
  have hc : 1-(2/7 : ℝ)*b≤1-(2/7 : ℝ)*a := by linarith
  have hm : min (level-μ*b) (7/2)≤min (level-μ*a) (7/2) :=
    min_le_min (by nlinarith [mul_nonneg hμ (sub_nonneg.mpr hab)]) (le_refl _)
  have hp : 0≤min (level-μ*b) (7/2) := le_min (by linarith) (by norm_num)
  have hca : 0≤1-(2/7 : ℝ)*a := by linarith
  exact (mul_le_mul_of_nonneg_right hc hp).trans (mul_le_mul_of_nonneg_left hm hca)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.continuous_verticalMixedHeight
#print axioms RicciVerification.Grushin.Wu.verticalMixedHeight_strictMono
#print axioms RicciVerification.Grushin.Wu.verticalMixedHeight_endpoints
#print axioms RicciVerification.Grushin.Wu.verticalMixedHeight_exists
#print axioms RicciVerification.Grushin.Wu.bendZ_of_verticalMixedHeight
#print axioms RicciVerification.Grushin.Wu.continuous_verticalSectionCoordinate
#print axioms RicciVerification.Grushin.Wu.verticalSectionCoordinate_antitone
