module

public import RicciVerification.L1IntrinsicFlow
public import Mathlib.Topology.Order.IntermediateValue

/-! Genuine noncrossing and strip preservation of intrinsic characteristic
curves. These facts make the later characteristic tiles an actual tiling,
rather than an assumed partition. All statements concern the already
constructed global Picard flow and exact real coordinates. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
open scoped NNReal
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicFlow_injective (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (s : ℝ) :
    Function.Injective (fun q => intrinsicFlow ψ hψ q s) := by
  intro q q' he
  have hh := congrArg (fun w => intrinsicFlow ψ hψ w (-s)) he
  simpa only [intrinsicFlow_inv] using hh

/-- Genuine vertical ordering, proved by uniqueness and the intermediate
value theorem, for every real time, including negative times. -/
theorem intrinsicFlow_vertical_strictMono (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s : ℝ) :
    StrictMono (fun z : ℝ => (intrinsicFlow ψ hψ (x,z) s).2) := by
  intro a b hab
  have ha : Continuous (fun t : ℝ => (intrinsicFlow ψ hψ (x,a) t).2) :=
    ((intrinsicFlow_continuous ψ hψ).comp (continuous_id.prodMk continuous_const)).snd
  have hb : Continuous (fun t : ℝ => (intrinsicFlow ψ hψ (x,b) t).2) :=
    ((intrinsicFlow_continuous ψ hψ).comp (continuous_id.prodMk continuous_const)).snd
  have hnever (t : ℝ) :
      (intrinsicFlow ψ hψ (x,b) t).2-(intrinsicFlow ψ hψ (x,a) t).2 ≠ 0 := by
    intro hh
    have he : intrinsicFlow ψ hψ (x,b) t = intrinsicFlow ψ hψ (x,a) t :=
      Prod.ext (by rw [intrinsicFlow_fst,intrinsicFlow_fst]) (sub_eq_zero.mp hh)
    have he' := congrArg Prod.snd (intrinsicFlow_injective ψ hψ t he)
    exact hab.ne' he'
  by_contra hh
  have hs : (intrinsicFlow ψ hψ (x,b) s).2-(intrinsicFlow ψ hψ (x,a) s).2 ≤ 0 := by
    linarith
  have h0 : 0 ≤ (intrinsicFlow ψ hψ (x,b) 0).2-(intrinsicFlow ψ hψ (x,a) 0).2 := by
    simp only [intrinsicFlow_zero]
    linarith
  obtain ⟨t,ht⟩ := intermediate_value_univ s 0 (hb.sub ha) (show (0 : ℝ) ∈
    Icc ((intrinsicFlow ψ hψ (x,b) s).2-(intrinsicFlow ψ hψ (x,a) s).2)
      ((intrinsicFlow ψ hψ (x,b) 0).2-(intrinsicFlow ψ hψ (x,a) 0).2) from ⟨hs,h0⟩)
  exact hnever t ht

/-- Where ψ vanishes on a horizontal line, that actual line is a complete
characteristic. This follows from genuine ODE uniqueness. -/
theorem intrinsicFlow_boundary (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (c : ℝ) (hc : ∀ x : ℝ, ψ (x,c) = 0) (x s : ℝ) :
    intrinsicFlow ψ hψ (x,c) s = (x+s,c) := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => (x+r,c))
      (intrinsicField ψ (x+t,c)) t := by
    have he : intrinsicField ψ (x+t,c) = ((1 : ℝ),(0 : ℝ)) := by
      simp only [intrinsicField,hc,neg_zero]
    rw [he]
    exact ((hasDerivAt_id t).const_add x).prodMk (hasDerivAt_const t c)
  have he := congrFun (ODE.eq_globalSolution (intrinsicField ψ)
    (intrinsicField_lipschitz hψ) hd) s
  simpa only [intrinsicFlow,add_zero] using he.symm

/-- Actual strip preservation, supplying both vertical boundaries needed
for every finite characteristic grid. -/
theorem intrinsicFlow_preserves_strip (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (h0 : ∀ x : ℝ, ψ (x,0) = 0)
    (h1 : ∀ x : ℝ, ψ (x,1) = 0) (x z s : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (intrinsicFlow ψ hψ (x,z) s).2 ∈ Ioo (0 : ℝ) 1 := by
  have hlo := intrinsicFlow_vertical_strictMono ψ hψ x s hz.1
  have hhi := intrinsicFlow_vertical_strictMono ψ hψ x s hz.2
  change (intrinsicFlow ψ hψ (x,0) s).2 < (intrinsicFlow ψ hψ (x,z) s).2 at hlo
  change (intrinsicFlow ψ hψ (x,z) s).2 < (intrinsicFlow ψ hψ (x,1) s).2 at hhi
  rw [intrinsicFlow_boundary ψ hψ 0 h0] at hlo
  rw [intrinsicFlow_boundary ψ hψ 1 h1] at hhi
  exact ⟨hlo,hhi⟩

#print axioms intrinsicFlow_vertical_strictMono
#print axioms intrinsicFlow_boundary
#print axioms intrinsicFlow_preserves_strip

end
end RicciVerification.L1Endpoint
