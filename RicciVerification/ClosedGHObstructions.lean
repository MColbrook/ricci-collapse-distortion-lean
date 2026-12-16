module

public import RicciVerification.ClosedFiniteObstructions
public import RicciVerification.ClosedGHParameter
import Mathlib.Tactic.Linarith

/-! Actual closed finite obstructions expressed in the canonical GH
collapse parameter. The same pole images and normalized ambient distances
are retained. The conversion uses the proved exact logarithmic comparison;
positive constants remain fixed before every target and finite parameter.
No L1 endpoint or complete numbered closed theorem is assumed. -/
@[expose] public section
open Filter
open scoped ENNReal ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v
namespace RicciVerification.Closed
noncomputable section

 def hilbertGHLowerConstant : ℝ := hilbertLowerConstant/logarithmicFactor^((1 : ℝ)/4)
 def banachGHLowerConstant (q κ : ℝ) : ℝ :=
    banachLowerConstant q κ/logarithmicFactor^(1/q-(1 : ℝ)/4)
 def lsGHLowerConstant (s : ℝ≥0∞) : ℝ :=
    lsLowerConstant s/logarithmicFactor^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4))

 theorem hilbertGHLowerConstant_pos : 0 < hilbertGHLowerConstant :=
    div_pos hilbertLowerConstant_pos (Real.rpow_pos_of_pos logarithmicFactor_pos _)
 theorem banachGHLowerConstant_pos {q κ : ℝ} (hκ : 0 < κ) : 0 < banachGHLowerConstant q κ :=
    div_pos (banachLowerConstant_pos hκ) (Real.rpow_pos_of_pos logarithmicFactor_pos _)
 theorem lsGHLowerConstant_pos {s : ℝ≥0∞} (hs1 : 1 < s.toReal) : 0 < lsGHLowerConstant s :=
    div_pos (lsLowerConstant_pos hs1) (Real.rpow_pos_of_pos logarithmicFactor_pos _)

 theorem hilbert_gh_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (f : configuration p m n hn → H) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          hilbertGHLowerConstant*Real.log (1/delta p m n)^((1 : ℝ)/4) ≤ D := by
  filter_upwards [hilbert_lower_eventually (p := p) (m := m) hp hm] with n hN
  intro hn 𝕜 _ H _ _ f D a hD ha hmap
  exact lower_bound_in_delta (p := p) (m := m) (by omega) hn
    (by norm_num : (0 : ℝ) ≤ 1/4) hilbertLowerConstant_pos
    (hN hn 𝕜 H f D a hD ha hmap)

 theorem banach_gh_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        BanachSubmission.HasSpherePowerModulus E q κ →
        ∀ (f : configuration p m n hn → E) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          banachGHLowerConstant q κ*Real.log (1/delta p m n)^(1/q-1/4) ≤ D := by
  have hq0 : 0 < q := by linarith
  have hβ : 0 ≤ 1/q-(1 : ℝ)/4 := by
    have hh : (1 : ℝ)/4 ≤ 1/q := one_div_le_one_div_of_le hq0 hq4.le
    linarith
  filter_upwards [banach_lower_eventually (p := p) (m := m) hp hm hq hq4 hκ] with n hN
  intro hn E _ _ _ hmod f D a hD ha hmap
  exact lower_bound_in_delta (p := p) (m := m) (by omega) hn hβ
    (banachLowerConstant_pos hκ) (hN hn E hmod f D a hD ha hmap)

 theorem ls_gh_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (f : configuration p m n hn → MeasureTheory.Lp ℝ s μ) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          lsGHLowerConstant s*Real.log (1/delta p m n)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  filter_upwards [ls_lower_eventually (p := p) (m := m) hp hm hs1 hsTop] with n hN
  intro hn α _ μ f D a hD ha hmap
  exact lower_bound_in_delta (p := p) (m := m) (by omega) hn (le_max_left _ _)
    (lsLowerConstant_pos hs1) (hN hn α μ f D a hD ha hmap)

#print axioms hilbertGHLowerConstant_pos
#print axioms banachGHLowerConstant_pos
#print axioms lsGHLowerConstant_pos
#print axioms hilbert_gh_lower_eventually
#print axioms banach_gh_lower_eventually
#print axioms ls_gh_lower_eventually

end
end RicciVerification.Closed
