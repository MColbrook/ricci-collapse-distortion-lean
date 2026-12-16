module

public import RicciVerification.ClosedFiniteObstructions
public import RicciVerification.CompactVolumeParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual small-volume Hilbert, original power-convex Banach and scalar
Ls lower bounds on the same closed pole images. For every sufficiently
small volume one actual n is chosen before the target, with canonical
open unit-ball volume at least twice that volume at every center.
The constants and thresholds are positive and fixed before the volume.
This component leaves the arbitrary-measure L1 endpoint separate. -/
@[expose] public section
open Filter
open scoped ENNReal ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v
namespace RicciVerification.Closed
noncomputable section

 def volumeLogDenominator (p m : ℕ) : ℝ := 64*((p+2*m+2 : ℕ) : ℝ)
 theorem volumeLogDenominator_pos (p m : ℕ) : 0 < volumeLogDenominator p m := by
  have hd : 0 < p+2*m+2 := by omega
  exact mul_pos (by norm_num) (by exact_mod_cast hd)

 def hilbertVolumeLowerConstant (p m : ℕ) : ℝ :=
    hilbertLowerConstant/(volumeLogDenominator p m)^((1 : ℝ)/4)
 def banachVolumeLowerConstant (p m : ℕ) (q κ : ℝ) : ℝ :=
    banachLowerConstant q κ/(volumeLogDenominator p m)^(1/q-(1 : ℝ)/4)
 def lsVolumeLowerConstant (p m : ℕ) (s : ℝ≥0∞) : ℝ :=
    lsLowerConstant s/(volumeLogDenominator p m)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4))

 theorem hilbertVolumeLowerConstant_pos (p m : ℕ) : 0 < hilbertVolumeLowerConstant p m :=
    div_pos hilbertLowerConstant_pos (Real.rpow_pos_of_pos (volumeLogDenominator_pos p m) _)
 theorem banachVolumeLowerConstant_pos (p m : ℕ) {q κ : ℝ} (hκ : 0 < κ) :
    0 < banachVolumeLowerConstant p m q κ :=
    div_pos (banachLowerConstant_pos hκ) (Real.rpow_pos_of_pos (volumeLogDenominator_pos p m) _)
 theorem lsVolumeLowerConstant_pos (p m : ℕ) {s : ℝ≥0∞} (hs1 : 1 < s.toReal) :
    0 < lsVolumeLowerConstant p m s :=
    div_pos (lsLowerConstant_pos hs1) (Real.rpow_pos_of_pos (volumeLogDenominator_pos p m) _)

 theorem lower_bound_in_volume {p m n : ℕ} {vol β c D : ℝ}
    (hv : 0 < vol) (hv1 : vol ≤ 1) (hβ : 0 ≤ β) (hc : 0 < c)
    (hlog : Real.log (1/vol)/(volumeLogDenominator p m) ≤ Real.log (n : ℝ))
    (hbound : c*Real.log (n : ℝ)^β ≤ D) :
    (c/(volumeLogDenominator p m)^β)*Real.log (1/vol)^β ≤ D := by
  have hln : 0 ≤ Real.log (1/vol) := Real.log_nonneg ((one_le_div hv).2 hv1)
  have h := Real.rpow_le_rpow (div_nonneg hln (volumeLogDenominator_pos p m).le) hlog hβ
  rw [Real.div_rpow hln (volumeLogDenominator_pos p m).le] at h
  calc
    _ = c*(Real.log (1/vol)^β/(volumeLogDenominator p m)^β) := by ring
    _ ≤ c*Real.log (n : ℝ)^β := mul_le_mul_of_nonneg_left h hc.le
    _ ≤ D := hbound

 theorem hilbert_volume_obstruction {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∃ vol0 : ℝ, 0 < vol0 ∧ vol0 ≤ 1 ∧ ∀ vol : ℝ, 0 < vol → vol < vol0 →
      ∃ n : ℕ, ∃ hn : 2 ≤ n,
        (∀ o : Compact.Manifold p m, 2*vol ≤ Compact.normalizedUnitBallVolume p m
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (f : configuration p m n hn → H) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          hilbertVolumeLowerConstant p m*Real.log (1/vol)^((1 : ℝ)/4) ≤ D := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hilbert_lower_eventually (p := p) (m := m) hp hm)
  obtain ⟨vol0,hvol0,hvol01,hselect⟩ := Compact.normalizedUnitBallVolume_parameter_selection hp hm N
  refine ⟨vol0,hvol0,hvol01,?_⟩
  intro vol hv hvsmall
  obtain ⟨n,hn,hnN,hlog,hvol⟩ := hselect vol hv hvsmall
  refine ⟨n,hn,hvol,?_⟩
  intro 𝕜 _ H _ _ f D a hD ha hmap
  exact lower_bound_in_volume (p := p) (m := m) hv (hvsmall.le.trans hvol01)
    (by norm_num : (0 : ℝ) ≤ 1/4) hilbertLowerConstant_pos hlog
    (hN n hnN hn 𝕜 H f D a hD ha hmap)

 theorem banach_volume_obstruction {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) :
    ∃ vol0 : ℝ, 0 < vol0 ∧ vol0 ≤ 1 ∧ ∀ vol : ℝ, 0 < vol → vol < vol0 →
      ∃ n : ℕ, ∃ hn : 2 ≤ n,
        (∀ o : Compact.Manifold p m, 2*vol ≤ Compact.normalizedUnitBallVolume p m
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        BanachSubmission.HasSpherePowerModulus E q κ →
        ∀ (f : configuration p m n hn → E) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          banachVolumeLowerConstant p m q κ*Real.log (1/vol)^(1/q-1/4) ≤ D := by
  have hq0 : 0 < q := by linarith
  have hβ : 0 ≤ 1/q-(1 : ℝ)/4 := by
    have hh : (1 : ℝ)/4 ≤ 1/q := one_div_le_one_div_of_le hq0 hq4.le
    linarith
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (banach_lower_eventually (p := p) (m := m) hp hm hq hq4 hκ)
  obtain ⟨vol0,hvol0,hvol01,hselect⟩ := Compact.normalizedUnitBallVolume_parameter_selection hp hm N
  refine ⟨vol0,hvol0,hvol01,?_⟩
  intro vol hv hvsmall
  obtain ⟨n,hn,hnN,hlog,hvol⟩ := hselect vol hv hvsmall
  refine ⟨n,hn,hvol,?_⟩
  intro E _ _ _ hmod f D a hD ha hmap
  exact lower_bound_in_volume (p := p) (m := m) hv (hvsmall.le.trans hvol01)
    hβ (banachLowerConstant_pos hκ) hlog (hN n hnN hn E hmod f D a hD ha hmap)

 theorem ls_volume_obstruction {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∃ vol0 : ℝ, 0 < vol0 ∧ vol0 ≤ 1 ∧ ∀ vol : ℝ, 0 < vol → vol < vol0 →
      ∃ n : ℕ, ∃ hn : 2 ≤ n,
        (∀ o : Compact.Manifold p m, 2*vol ≤ Compact.normalizedUnitBallVolume p m
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (f : configuration p m n hn → MeasureTheory.Lp ℝ s μ) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          lsVolumeLowerConstant p m s*Real.log (1/vol)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ls_lower_eventually (p := p) (m := m) hp hm hs1 hsTop)
  obtain ⟨vol0,hvol0,hvol01,hselect⟩ := Compact.normalizedUnitBallVolume_parameter_selection hp hm N
  refine ⟨vol0,hvol0,hvol01,?_⟩
  intro vol hv hvsmall
  obtain ⟨n,hn,hnN,hlog,hvol⟩ := hselect vol hv hvsmall
  refine ⟨n,hn,hvol,?_⟩
  intro α _ μ f D a hD ha hmap
  exact lower_bound_in_volume (p := p) (m := m) hv (hvsmall.le.trans hvol01)
    (le_max_left _ _) (lsLowerConstant_pos hs1) hlog (hN n hnN hn α μ f D a hD ha hmap)

#print axioms volumeLogDenominator_pos
#print axioms hilbertVolumeLowerConstant_pos
#print axioms banachVolumeLowerConstant_pos
#print axioms lsVolumeLowerConstant_pos
#print axioms lower_bound_in_volume
#print axioms hilbert_volume_obstruction
#print axioms banach_volume_obstruction
#print axioms ls_volume_obstruction

end
end RicciVerification.Closed
