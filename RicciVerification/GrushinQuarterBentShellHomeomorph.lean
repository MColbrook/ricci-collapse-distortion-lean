module

public import RicciVerification.GrushinQuarterMarkedSourceCoordinates
public import RicciVerification.GrushinFiniteLRoundShellBoundary

/-! Four genuine bent finite building blocks, obtained by precomposing
the ORIGINAL L round shell with actual source quarter-turn isometries.
One absolute bilateral constant works for ALL four. Exact original inner,
outer and full cap-annulus markings are retained. No quarter-equivariance
of the asymmetric finite I shell or infinite recursion is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lFiniteRoundShellHomeomorph quarterRoundAnnulusHomeomorph

 def lQuarterFiniteRoundShellHomeomorph (t : Fin 4) : roundAnnulusCylinder≃ₜclosure (lBlock\lThickCore) :=
    (quarterRoundAnnulusHomeomorph t).trans lFiniteRoundShellHomeomorph

 theorem lQuarterFiniteRoundShellHomeomorph_apply (t : Fin 4) (q : roundAnnulusCylinder) :
    lQuarterFiniteRoundShellHomeomorph t q=lFiniteRoundShellHomeomorph (quarterRoundAnnulusHomeomorph t q) := rfl

 theorem lQuarterFiniteRoundShellHomeomorph_uniform_bilateral :
    ∃C : NNReal,1≤C ∧ ∀t : Fin 4,LipschitzWith C (lQuarterFiniteRoundShellHomeomorph t) ∧
      LipschitzWith C (lQuarterFiniteRoundShellHomeomorph t).symm := by
  obtain ⟨C,hC,hf,hi⟩ := lFiniteRoundShellHomeomorph_bilateral_lipschitz
  refine ⟨C,hC,?_⟩
  intro t
  constructor
  · have h := hf.comp (quarterRoundAnnulusHomeomorph_isometry t).lipschitzWith
    unfold lQuarterFiniteRoundShellHomeomorph
    change LipschitzWith C (fun q => lFiniteRoundShellHomeomorph (quarterRoundAnnulusHomeomorph t q))
    simpa only [mul_one,Function.comp_def] using h
  · have h := (quarterRoundAnnulusHomeomorph_symm_isometry t).lipschitzWith.comp hi
    unfold lQuarterFiniteRoundShellHomeomorph
    change LipschitzWith C (fun q => (quarterRoundAnnulusHomeomorph t).symm (lFiniteRoundShellHomeomorph.symm q))
    simpa only [one_mul,Function.comp_def] using h

 theorem lQuarterFiniteRoundShellHomeomorph_inner (t : Fin 4) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    (lQuarterFiniteRoundShellHomeomorph t (iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),z)) : UnitSpace)=
      (lClosedStripSystem.gluedHomeomorph
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z
          (iRoundShellCornerDirection (quarterCircleDirection t θ))) : UnitSpace) := by
  rw [lQuarterFiniteRoundShellHomeomorph_apply,quarterRoundAnnulusHomeomorph_parameter,
    lFiniteRoundShellHomeomorph_inner]

 theorem lQuarterFiniteRoundShellHomeomorph_outer (t : Fin 4) (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    (lQuarterFiniteRoundShellHomeomorph t q : UnitSpace)=lMarkedRoundAnnulusMap (quarterInput t (q : UnitSpace)) := by
  have hq' : ‖crossCoordinates (quarterRoundAnnulusHomeomorph t q : UnitSpace)‖=1 := by
    rw [quarterRoundAnnulusHomeomorph_apply,crossCoordinates_quarterInput,quarterCross_norm,hq]
  rw [lQuarterFiniteRoundShellHomeomorph_apply,lFiniteRoundShellHomeomorph_outer _ hq',
    quarterRoundAnnulusHomeomorph_apply]

 theorem lQuarterFiniteRoundShellHomeomorph_cap (t : Fin 4) (q : roundAnnulusCylinder)
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    (lQuarterFiniteRoundShellHomeomorph t q : UnitSpace)=lMarkedRoundAnnulusMap (quarterInput t (q : UnitSpace)) := by
  have hq' : (quarterRoundAnnulusHomeomorph t q : UnitSpace) 2=0 ∨
      (quarterRoundAnnulusHomeomorph t q : UnitSpace) 2=1 := by
    simpa only [quarterRoundAnnulusHomeomorph_apply,quarterInput_height] using hq
  rw [lQuarterFiniteRoundShellHomeomorph_apply,lFiniteRoundShellHomeomorph_cap _ hq',
    quarterRoundAnnulusHomeomorph_apply]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph_uniform_bilateral
#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.lQuarterFiniteRoundShellHomeomorph_cap
