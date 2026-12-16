module

public import RicciVerification.GrushinHomeomorphFamilyInverseBounds
public import Mathlib.Logic.Equiv.Prod

/-! A jointly continuous family of homeomorphisms gives a genuine total
space homeomorphism. The actual inverse equations reuse Mathlib's
Equiv.prodCongrRight (copyright Microsoft Corporation, 2015; Leonardo de
Moura and Mario Carneiro, Apache-2.0). Metric bounds reuse canonical
LipschitzWith.prod_fst/prodMk, with the canonical max product metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

 def homeomorphFamilyTotalSpace (F : X→ Y≃ₜY)
    (hf : Continuous (fun p : X×Y => F p.1 p.2))
    (hi : Continuous (fun p : X×Y => (F p.1).symm p.2)) : X×Y≃ₜX×Y where
  toEquiv := Equiv.prodCongrRight (fun x => (F x).toEquiv)
  continuous_toFun := continuous_fst.prodMk hf
  continuous_invFun := continuous_fst.prodMk hi

 theorem homeomorphFamilyTotalSpace_apply (F : X→ Y≃ₜY)
    (hf : Continuous (fun p : X×Y => F p.1 p.2))
    (hi : Continuous (fun p : X×Y => (F p.1).symm p.2)) (p : X×Y) :
    homeomorphFamilyTotalSpace F hf hi p=(p.1,F p.1 p.2) := rfl

 theorem homeomorphFamilyTotalSpace_symm_apply (F : X→ Y≃ₜY)
    (hf : Continuous (fun p : X×Y => F p.1 p.2))
    (hi : Continuous (fun p : X×Y => (F p.1).symm p.2)) (p : X×Y) :
    (homeomorphFamilyTotalSpace F hf hi).symm p=(p.1,(F p.1).symm p.2) := rfl

 theorem homeomorphFamilyTotalSpace_lipschitz (F : X→ Y≃ₜY)
    (hf : Continuous (fun p : X×Y => F p.1 p.2))
    (hi : Continuous (fun p : X×Y => (F p.1).symm p.2))
    {C : NNReal} (h : LipschitzWith C (fun p : X×Y => F p.1 p.2)) :
    LipschitzWith (max 1 C) (homeomorphFamilyTotalSpace F hf hi) := by
  change LipschitzWith (max 1 C) (fun p : X×Y => (p.1,F p.1 p.2))
  have hp : LipschitzWith (1 : NNReal) (@Prod.fst X Y) := LipschitzWith.prod_fst
  exact hp.prodMk h

 theorem homeomorphFamilyTotalSpace_inverse_lipschitz (F : X→ Y≃ₜY)
    (hf : Continuous (fun p : X×Y => F p.1 p.2))
    (hi : Continuous (fun p : X×Y => (F p.1).symm p.2))
    {C : NNReal} (h : LipschitzWith C (fun p : X×Y => (F p.1).symm p.2)) :
    LipschitzWith (max 1 C) (homeomorphFamilyTotalSpace F hf hi).symm := by
  change LipschitzWith (max 1 C) (fun p : X×Y => (p.1,(F p.1).symm p.2))
  have hp : LipschitzWith (1 : NNReal) (@Prod.fst X Y) := LipschitzWith.prod_fst
  exact hp.prodMk h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.homeomorphFamilyTotalSpace
#print axioms RicciVerification.Grushin.Wu.homeomorphFamilyTotalSpace_apply
#print axioms RicciVerification.Grushin.Wu.homeomorphFamilyTotalSpace_symm_apply
#print axioms RicciVerification.Grushin.Wu.homeomorphFamilyTotalSpace_lipschitz
#print axioms RicciVerification.Grushin.Wu.homeomorphFamilyTotalSpace_inverse_lipschitz
