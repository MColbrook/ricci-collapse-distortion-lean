module

public import RicciVerification.CompactBaseHessian
public import RicciVerification.CompactMeridianEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact scalar profile bounds in Proposition 5.2. These concern actual
derivatives of H_S(s)=f(S sin(s/S)); identifying the actual metric curvature
with those quantities is separate geometric work. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace RicciVerification.Comparison
noncomputable section

def profile (S s : ℝ) : ℝ := paperF (Compact.meridianRadius S s)

theorem profile_contDiff (S : ℝ) : ContDiff ℝ ∞ (profile S) :=
  Compact.globalSphereWarp_contDiff S

theorem profile_pos {S s : ℝ} (hS : 0 < S) (hs : s ∈ Set.Ioo 0 (Real.pi*S)) :
    0 < profile S s :=
  paperF_pos (mul_pos hS (Compact.meridian_sin_pos hS hs))

private theorem hF (t : ℝ) : HasDerivAt paperF (deriv paperF t) t :=
  (paperF_hasDerivAt t).differentiableAt.hasDerivAt
private theorem hF2 (t : ℝ) : HasDerivAt (deriv paperF) (deriv (deriv paperF) t) t :=
  (paperF_deriv_hasDerivAt t).differentiableAt.hasDerivAt

theorem profile_deriv {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    deriv (profile S) s = deriv paperF (Compact.meridianRadius S s) * Real.cos (Compact.θ S s) :=
  Compact.meridianWarp_deriv hS hF s

theorem profile_deriv_square_le_one {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    (deriv (profile S) s)^2 ≤ 1 := by
  have hf := paperF_deriv_bounds (Compact.meridianRadius S s)
  have hfsq : (deriv paperF (Compact.meridianRadius S s))^2 ≤ 1 := by nlinarith
  have hc : (Real.cos (Compact.θ S s))^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Compact.θ S s), sq_nonneg (Real.sin (Compact.θ S s))]
  rw [profile_deriv hS, mul_pow]
  exact (mul_le_mul hfsq hc (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by ring)

/-- The actual normalized radial curvature expression has the source margin. -/
theorem profile_radial_lower {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) :
    1 / (2*S^2) ≤ -(deriv (deriv (profile S)) s / profile S s) := by
  let r := Compact.meridianRadius S s
  have hr : 0 < r := mul_pos hS (Compact.meridian_sin_pos hS hs)
  have hff : 0 ≤ -(deriv (deriv paperF) r / paperF r) := by
    have h := paperF_secondDeriv_ratio hr.ne'
    have hv := paperV_lt_one r
    have hu := paperU_pos r
    rw [neg_div] at h
    nlinarith
  have hbase := div_le_div_of_nonneg_right
    (Compact.paperF_scaled_logDerivative_lower hr.ne') (sq_nonneg S)
  have hcos := mul_nonneg (sq_nonneg (Real.cos (Compact.θ S s))) hff
  change 1 / (2*S^2) ≤
    -(deriv (deriv (Compact.meridianWarp paperF S)) s / Compact.meridianWarp paperF S s)
  rw [Compact.meridianWarp_secondDeriv_ratio hS.ne' hF hF2]
  change 1 / (2*S^2) ≤
    -((Real.cos (Compact.θ S s))^2 * (deriv (deriv paperF) r / paperF r) -
      (r / S^2) * (deriv paperF r / paperF r))
  calc
    _ = ((1 : ℝ)/2) / S^2 := by ring
    _ ≤ (r * (deriv paperF r / paperF r)) / S^2 := hbase
    _ ≤ (Real.cos (Compact.θ S s))^2 * (-(deriv (deriv paperF) r / paperF r)) +
        (r * (deriv paperF r / paperF r)) / S^2 := le_add_of_nonneg_left hcos
    _ = _ := by ring

theorem profile_second_product_nonpos {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) :
    profile S s * deriv (deriv (profile S)) s ≤ 0 := by
  have hp := profile_pos hS hs
  have h := profile_radial_lower hS hs
  have hn : 0 ≤ 1 / (2*S^2) := by positivity
  have hratio : deriv (deriv (profile S)) s / profile S s ≤ 0 := by linarith
  have he := div_mul_cancel₀ (deriv (deriv (profile S)) s) hp.ne'
  have hd : deriv (deriv (profile S)) s ≤ 0 := by
    have hz := mul_nonpos_of_nonpos_of_nonneg hratio hp.le
    rw [he] at hz
    exact hz
  exact mul_nonpos_of_nonneg_of_nonpos hp.le hd

theorem profile_spherical_lower {S s p : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) (hp : 1 ≤ p) :
    1 / (2*S^2) ≤ (p-1) * (1-(deriv (profile S) s)^2) / (profile S s)^2 -
      deriv (deriv (profile S)) s / profile S s := by
  have hd := profile_deriv_square_le_one hS.ne' s
  have hnon : 0 ≤ (p-1) * (1-(deriv (profile S) s)^2) / (profile S s)^2 := by positivity
  have hrad := profile_radial_lower hS hs
  linarith

end
end RicciVerification.Comparison
