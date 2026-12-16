module

public import RicciVerification.GrushinVerticalScalarOrder

/-! Metric bounds for a convex vertical mixture with a directed-compatible
height function. The horizontal coordinates are unchanged. Lower bounds
use the stronger directed data estimate, not merely ordinary Lipschitz
continuity. All hypotheses here are explicit generic hypotheses; the actual
original tube/exterior height supplier is constructed separately. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def monotoneVerticalMix (h : ThreeSpace→ℝ) (δ : ℝ) (q : ThreeSpace) : ThreeSpace :=
  joinCrossHeight (crossCoordinates q) ((1-δ)*q 2+δ*h q)

@[simp] theorem monotoneVerticalMix_height (h : ThreeSpace→ℝ) (δ : ℝ) (q : ThreeSpace) :
    monotoneVerticalMix h δ q 2=(1-δ)*q 2+δ*h q := rfl

@[simp] theorem monotoneVerticalMix_cross (h : ThreeSpace→ℝ) (δ : ℝ) (q : ThreeSpace) :
    crossCoordinates (monotoneVerticalMix h δ q)=crossCoordinates q :=
  crossCoordinates_joinCrossHeight _ _

 theorem monotoneVerticalMix_upper {h : ThreeSpace→ℝ} {L : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hδ0 : 0≤δ) (hδ1 : δ≤1) (x y : ThreeSpace) :
    dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y)≤(2+(L : ℝ))*dist x y := by
  have hA : 0≤1-δ := sub_nonneg.mpr hδ1
  have hz := coordinate_abs_sub_le_dist x y 2
  have hh := hLip.dist_le_mul x y
  rw [Real.dist_eq] at hh
  have hm : |((1-δ)*x 2+δ*h x)-((1-δ)*y 2+δ*h y)|≤
      (1-δ)*|x 2-y 2|+δ*|h x-h y| := by
    rw [show ((1-δ)*x 2+δ*h x)-((1-δ)*y 2+δ*h y)=
      (1-δ)*(x 2-y 2)+δ*(h x-h y) by ring]
    calc
      _ ≤ |(1-δ)*(x 2-y 2)|+|δ*(h x-h y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hδ0]
  have hz' := mul_le_mul_of_nonneg_left hz hA
  have hh' := mul_le_mul_of_nonneg_left hh hδ0
  have hs := dist_le_cross_add_height (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y)
  rw [monotoneVerticalMix_cross,monotoneVerticalMix_cross,
    monotoneVerticalMix_height,monotoneVerticalMix_height] at hs
  have hc := crossCoordinates_dist_le x y
  have hb : 0≤((L : ℝ)*(1-δ))*dist x y :=
    mul_nonneg (mul_nonneg L.coe_nonneg hA) dist_nonneg
  nlinarith [dist_nonneg (x:=x) (y:=y)]

/-- Ordered data prevent arbitrary vertical collapse, while allowing a
horizontal error controlled by the original directed constant. -/
theorem monotoneVerticalMix_height_lower {h : ThreeSpace→ℝ} {K : NNReal} {δ : ℝ}
    (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y) (hδ0 : 0≤δ) (x y : ThreeSpace) :
    (1-δ)*|x 2-y 2|≤
      |monotoneVerticalMix h δ x 2-monotoneVerticalMix h δ y 2|+
        δ*(K : ℝ)*dist (crossCoordinates x) (crossCoordinates y) := by
  rw [monotoneVerticalMix_height,monotoneVerticalMix_height]
  by_cases hz : x 2≤y 2
  · have hd := hDir x y
    rw [directedHeightCost,max_eq_right (sub_nonpos.mpr hz),add_zero] at hd
    have hm := mul_le_mul_of_nonneg_left hd hδ0
    rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    nlinarith [neg_le_abs (((1-δ)*x 2+δ*h x)-((1-δ)*y 2+δ*h y))]
  · have hd := hDir y x
    rw [directedHeightCost,max_eq_right (by linarith : y 2-x 2≤0),add_zero,
      dist_comm (crossCoordinates y) (crossCoordinates x)] at hd
    have hm := mul_le_mul_of_nonneg_left hd hδ0
    rw [abs_of_nonneg (by linarith : 0≤x 2-y 2)]
    nlinarith [le_abs_self (((1-δ)*x 2+δ*h x)-((1-δ)*y 2+δ*h y))]

 theorem monotoneVerticalMix_lower {h : ThreeSpace→ℝ} {K : NNReal} {δ : ℝ}
    (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hδ0 : 0≤δ) (hδ1 : δ<1) (x y : ThreeSpace) :
    dist x y≤(1+(1+δ*(K : ℝ))/(1-δ))*
      dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y) := by
  have hA : 0<1-δ := sub_pos.mpr hδ1
  have ht := monotoneVerticalMix_height_lower hDir hδ0 x y
  have hc : dist (crossCoordinates x) (crossCoordinates y)≤
      dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y) := by
    simpa only [monotoneVerticalMix_cross] using crossCoordinates_dist_le
      (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y)
  have hz := coordinate_abs_sub_le_dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y) 2
  have hcm := mul_le_mul_of_nonneg_left hc (mul_nonneg hδ0 K.coe_nonneg)
  have h1 : (1-δ)*|x 2-y 2|≤(1+δ*(K : ℝ))*
      dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y) := by nlinarith
  have h2 : |x 2-y 2|≤((1+δ*(K : ℝ))*
      dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y))/(1-δ) :=
    (le_div_iff₀ hA).mpr (by nlinarith [h1])
  have h3 : |x 2-y 2|≤((1+δ*(K : ℝ))/(1-δ))*
      dist (monotoneVerticalMix h δ x) (monotoneVerticalMix h δ y) := by
    calc
      _ ≤ _ := h2
      _ = _ := by ring
  have hs := dist_le_cross_add_height x y
  nlinarith

 theorem monotoneVerticalMix_lipschitz {h : ThreeSpace→ℝ} {L : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hδ0 : 0≤δ) (hδ1 : δ≤1) :
    LipschitzWith (2+L) (monotoneVerticalMix h δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_add,NNReal.coe_ofNat] using monotoneVerticalMix_upper hLip hδ0 hδ1 x y

 theorem monotoneVerticalMix_inverse_constant_pos {K : NNReal} {δ : ℝ}
    (hδ0 : 0≤δ) (hδ1 : δ<1) : 0<1+(1+δ*(K : ℝ))/(1-δ) := by
  have hA : 0<1-δ := sub_pos.mpr hδ1
  positivity

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_height
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_cross
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_upper
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_height_lower
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_lower
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_lipschitz
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_inverse_constant_pos
