module

public import RicciVerification.ClosedFiniteConfiguration
public import RicciVerification.BanachSubmissionStatement
public import RicciVerification.BanachLsLower
public import RicciVerification.PositiveRicci
import Mathlib.Tactic.Linarith

/-! Genuine lower bounds for the same finite pole subsets in the actual
normalized closed metrics. The already proved open Hilbert, original
power-convex Banach, and arbitrary-measure scalar Ls obstructions pull
back through the actual chart image and normalization. The positive
constants are fixed before the target, dimension and finite parameter.
No L1 endpoint, logarithmic GH-rate conversion or full closed theorem
is assumed or asserted by this component. -/
@[expose] public section
open Filter
open scoped ENNReal ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v
namespace RicciVerification.Closed
noncomputable section

 def hilbertLowerConstant : ℝ := HilbertVertical.hilbertObstructionConstant/2
 def banachLowerConstant (q κ : ℝ) : ℝ := BanachVertical.banachObstructionConstant q κ/2
 def lsLowerConstant (s : ℝ≥0∞) : ℝ := BanachSubmission.sharpLsLowerConstant s/2

 theorem hilbertLowerConstant_pos : 0 < hilbertLowerConstant :=
    div_pos HilbertVertical.hilbertObstructionConstant_pos (by norm_num)
 theorem banachLowerConstant_pos {q κ : ℝ} (hκ : 0 < κ) : 0 < banachLowerConstant q κ :=
    div_pos (BanachVertical.banachObstructionConstant_pos hκ) (by norm_num)
 theorem lsLowerConstant_pos {s : ℝ≥0∞} (hs1 : 1 < s.toReal) : 0 < lsLowerConstant s :=
    div_pos (BanachSubmission.sharpLsLowerConstant_pos hs1) (by norm_num)

/-- One absolute constant and one geometric eventual threshold work for
every real or complex Hilbert target, of arbitrary dimension. -/
 theorem hilbert_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (f : configuration p m n hn → H) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          hilbertLowerConstant*Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  filter_upwards [normalized_embedding_eventually_pullback (p := p) (m := m) hp hm] with n hN
  intro hn 𝕜 _ H _ _ f D a hD ha hmap
  obtain ⟨b,hb,hpull⟩ := hN hn
  have hff := hpull H f D a hD ha hmap
  let toSource : HilbertVertical.orbitConfiguration p m n → OpenConfiguration p m n :=
    fun x => ⟨x.val,by
      dsimp only [OpenConfiguration]
      rw [LatticeData.configuration_eq_actual]
      exact x.property⟩
  have hbound := HilbertVertical.source_rclike_hilbert_distortion_lower (𝕜 := 𝕜) hp hm hn
    (fun x => f (fromOpen hn (toSource x))) (mul_pos ha hb)
    (fun x y => hff (toSource x) (toSource y))
  dsimp only [hilbertLowerConstant]
  nlinarith only [hbound]

/-- The original unit-sphere power modulus, with its source exponent,
is retained for every Banach target and the same finite pole images. -/
 theorem banach_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        BanachSubmission.HasSpherePowerModulus E q κ →
        ∀ (f : configuration p m n hn → E) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          banachLowerConstant q κ*Real.log (n : ℝ)^(1/q-1/4) ≤ D := by
  filter_upwards [normalized_embedding_eventually_pullback (p := p) (m := m) hp hm] with n hN
  intro hn E _ _ _ hmod f D a hD ha hmap
  obtain ⟨b,hb,hpull⟩ := hN hn
  have hbound := BanachSubmission.source_finite_banach_lower hq hq4 hκ hmod hp hm hn
    (Cartesian.riemannianMetric p m) (Cartesian.cartesianMetricSpace p m)
    (Cartesian.source_lemma_2_1 hp hm).1 (fun x => f (fromOpen hn x))
    (mul_pos ha hb) (hpull E f D a hD ha hmap)
  dsimp only [banachLowerConstant]
  nlinarith only [hbound]

/-- Full lower power for every finite scalar1<s<infinity and every
underlying measure, including the zero-power range s>=4. -/
 theorem ls_lower_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (f : configuration p m n hn → MeasureTheory.Lp ℝ s μ) (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
          lsLowerConstant s*Real.log (n : ℝ)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  letI : Fact (1 ≤ s) := ⟨(ENNReal.toReal_le_toReal (by norm_num) hsTop).mp
    (by simpa using hs1.le)⟩
  filter_upwards [normalized_embedding_eventually_pullback (p := p) (m := m) hp hm] with n hN
  intro hn α _ μ f D a hD ha hmap
  obtain ⟨b,hb,hpull⟩ := hN hn
  have hbound := BanachSubmission.source_finite_ls_lower μ hs1 hsTop hp hm hn
    (Cartesian.riemannianMetric p m) (Cartesian.cartesianMetricSpace p m)
    (Cartesian.source_lemma_2_1 hp hm).1 (fun x => f (fromOpen hn x))
    (mul_pos ha hb) (hpull (MeasureTheory.Lp ℝ s μ) f D a hD ha hmap)
  dsimp only [lsLowerConstant]
  nlinarith only [hbound]

#print axioms hilbertLowerConstant_pos
#print axioms banachLowerConstant_pos
#print axioms lsLowerConstant_pos
#print axioms hilbert_lower_eventually
#print axioms banach_lower_eventually
#print axioms ls_lower_eventually

end
end RicciVerification.Closed
