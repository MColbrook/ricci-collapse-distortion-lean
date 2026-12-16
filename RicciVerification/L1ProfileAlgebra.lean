module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary scalar assembly for the actual endpoint profile. These
algebraic lemmas contain no assumed embedding or geometric result; the
actual map and actual group estimates discharge their numerical inputs. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.L1Endpoint

lemma cut_profile_algebra {H V N K : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hlo : (1/1152 : ℝ)*V ≤ N+K*H)
    (hhi : N ≤ K*(H+V)) :
    (H+V)/(1152*K+1153) ≤ H+N ∧ H+N ≤ (K+1)*(H+V) := by
  have hd : 0 < 1152*K+1153 := by positivity
  constructor
  · apply (div_le_iff₀ hd).2
    nlinarith
  · nlinarith

lemma inverse_alpha_profile_algebra {H W a ε : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W)
    (ha : 0 < a) (he : 0 ≤ ε) (hlo : 1 ≤ a*ε) (hhi : a*ε ≤ 142) :
    (H+ε*W)/142 ≤ H+W/a ∧ H+W/a ≤ H+ε*W := by
  have hdiv : 0 ≤ W/a := div_nonneg hW ha.le
  have heq : (W/a)*a = W := div_mul_cancel₀ _ ha.ne'
  have h1 := mul_le_mul_of_nonneg_right hlo hdiv
  have h2 := mul_le_mul_of_nonneg_right hhi hdiv
  have hprod : a*ε*(W/a) = ε*W := by rw [show a*ε*(W/a) = ε*((W/a)*a) by ring,heq]
  rw [hprod] at h1 h2
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 142)).2
    nlinarith
  · nlinarith

/-- Actual cut and inverse-alpha profile comparisons combine with one
absolute constant, preserving the full horizontal-plus-central profile. -/
theorem endpoint_profile_algebra {H W N K a ε : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (ha : 0 < a) (he : 0 ≤ ε)
    (hαlo : 1 ≤ a*ε) (hαhi : a*ε ≤ 142)
    (hlo : (1/1152 : ℝ)*(W/a) ≤ N+K*H) (hhi : N ≤ K*(H+W/a)) :
    (H+ε*W)/(142*(1152*K+1153)) ≤ H+N ∧
      H+N ≤ (K+1)*(H+ε*W) := by
  have hp := inverse_alpha_profile_algebra hH hW ha he hαlo hαhi
  have hc := cut_profile_algebra hH (div_nonneg hW ha.le) hN hK hlo hhi
  have hd : 0 < 1152*K+1153 := by positivity
  constructor
  · calc
      _ = ((H+ε*W)/142)/(1152*K+1153) := by rw [div_div]
      _ ≤ (H+W/a)/(1152*K+1153) := (div_le_div_iff_of_pos_right hd).2 hp.1
      _ ≤ _ := hc.1
  · exact hc.2.trans (mul_le_mul_of_nonneg_left hp.2 (by positivity))

#print axioms cut_profile_algebra
#print axioms inverse_alpha_profile_algebra
#print axioms endpoint_profile_algebra

end RicciVerification.L1Endpoint
