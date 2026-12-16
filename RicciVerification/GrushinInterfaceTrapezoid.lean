module

public import RicciVerification.GrushinInterfaceScalar
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Basic

/-! The exact full image of the generic adjacent-interface scalar model.
All transverse and longitudinal preimages are retained. The resulting
closed trapezoid is convex. This remains a reference interface model;
identification with actual signed child frames is a separate obligation.
Canonical Mathlib IVT and convex interval proofs are reused, Apache-2.0. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def referenceInterfaceSection (r μ k A B C D : ℝ) : Set (ℝ×ℝ) :=
    {q | ∃y b : ℝ,|y|≤r ∧ |b|≤r ∧ q=(interfaceJoined μ k A B C D y b,y)}

 def referenceInterfaceTrapezoid (r μ k A B C D : ℝ) : Set (ℝ×ℝ) :=
    {q | |q.2|≤r ∧ interfaceBranch μ k A B q.2 r≤q.1 ∧
      q.1≤ interfaceBranch μ k C D q.2 (-r)}

 theorem interfaceJoined_lower_endpoint {r μ k : ℝ} (hk : |k|≤μ*r) (A B C D y : ℝ) :
    interfaceJoined μ k A B C D y r=interfaceBranch μ k A B y r :=
  interfaceJoined_high (abs_le.mp hk).2

 theorem interfaceJoined_upper_endpoint {r μ k : ℝ} (hk : |k|≤μ*r) (A B C D y : ℝ) :
    interfaceJoined μ k A B C D y (-r)=interfaceBranch μ k C D y (-r) := by
  apply interfaceJoined_low
  linarith [(abs_le.mp hk).1]

 theorem referenceInterfaceSection_eq_trapezoid {r μ k A B C D : ℝ}
    (hr0 : 0≤r) (hr : r≤7/16) (hμ : 0<μ)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1) (hk : |k|≤μ*r) :
    referenceInterfaceSection r μ k A B C D=referenceInterfaceTrapezoid r μ k A B C D := by
  have hnr : |(-r : ℝ)|≤r := by simp only [abs_neg,abs_of_nonneg hr0,le_refl]
  have hrr : |r|≤r := by simp only [abs_of_nonneg hr0,le_refl]
  ext q
  constructor
  · rintro ⟨y,b,hy,hb,rfl⟩
    have hbr := abs_le.mp hb
    have hl := interfaceJoined_secant hμ hr hA hB hC hD hy hb hrr hk hbr.2
    have hu := interfaceJoined_secant hμ hr hA hB hC hD hy hnr hb hk hbr.1
    rw [interfaceJoined_lower_endpoint hk] at hl
    rw [interfaceJoined_upper_endpoint hk] at hu
    refine ⟨hy,?_,?_⟩
    · nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hbr.2)]
    · nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hbr.1)]
  · intro hq
    have hy : |q.2|≤r := hq.1
    have hmem : q.1∈Icc (interfaceJoined μ k A B C D q.2 r)
        (interfaceJoined μ k A B C D q.2 (-r)) := by
      rw [interfaceJoined_lower_endpoint hk,interfaceJoined_upper_endpoint hk]
      exact hq.2
    obtain ⟨b,hb,he⟩ := intermediate_value_Icc' (show -r≤r by linarith)
      (continuous_interfaceJoined μ k A B C D q.2).continuousOn hmem
    refine ⟨q.2,b,hy,abs_le.mpr hb,?_⟩
    exact Prod.ext he.symm rfl

 theorem interfaceBranch_affine_y (μ k A B b a c y z : ℝ) (hac : a+c=1) :
    interfaceBranch μ k A B (a*y+c*z) b=
      a*interfaceBranch μ k A B y b+c*interfaceBranch μ k A B z b := by
  unfold interfaceBranch interfaceFactor
  calc
    _ = (a+c)*(k-μ*b)+(k-μ*b)*(2/7)*(A*(a*y+c*z)+B*b*(a+c)) := by rw [hac];ring
    _ = _ := by ring

 theorem referenceInterfaceTrapezoid_convex (r μ k A B C D : ℝ) :
    Convex ℝ (referenceInterfaceTrapezoid r μ k A B C D) := by
  intro x hx y hy a b ha hb hab
  change |a*x.2+b*y.2|≤r ∧
    interfaceBranch μ k A B (a*x.2+b*y.2) r≤a*x.1+b*y.1 ∧
    a*x.1+b*y.1≤ interfaceBranch μ k C D (a*x.2+b*y.2) (-r)
  refine ⟨?_,?_,?_⟩
  · exact abs_le.mpr ((convex_Icc (-r) r) (abs_le.mp hx.1) (abs_le.mp hy.1) ha hb hab)
  · rw [interfaceBranch_affine_y μ k A B r a b x.2 y.2 hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · rw [interfaceBranch_affine_y μ k C D (-r) a b x.2 y.2 hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)

 theorem referenceInterfaceSection_convex {r μ k A B C D : ℝ}
    (hr0 : 0≤r) (hr : r≤7/16) (hμ : 0<μ)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1) (hk : |k|≤μ*r) :
    Convex ℝ (referenceInterfaceSection r μ k A B C D) := by
  rw [referenceInterfaceSection_eq_trapezoid hr0 hr hμ hA hB hC hD hk]
  exact referenceInterfaceTrapezoid_convex r μ k A B C D

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.interfaceJoined_lower_endpoint
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_upper_endpoint
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceSection_eq_trapezoid
#print axioms RicciVerification.Grushin.Wu.interfaceBranch_affine_y
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceTrapezoid_convex
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceSection_convex
