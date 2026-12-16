module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.Abel

/-! The two linear submersions in the transverse intersection argument.
Primary Codex AI authored these proofs, informed by the disclosed read-only
CK5.7 strategy discussion. A transverse difference map is an actual
continuous linear equivalence. Surjectivity of the two total family
maps DERIVES the surjectivity of the opposite intersection-coordinate
maps. No projection-surjectivity conclusion is assumed. This is the
linear component only; the smooth implicit function and neighborhoods
must be supplied separately. Canonical continuous-linear-equivalence and
abelian-group normalization proofs retain the original pinned Mathlib
Apache 2.0 attribution and contributors' notices.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace RicciVerification.TransverseFamiliesLinear
variable {M N A B X : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Total line-family submersion and transversality force the surface
coordinate to vary submersively when the line parameters vary. -/
theorem first_projection_surjective
    (T : (M×N)≃L[ℝ] X) (f : M→L[ℝ] X) (g : N→L[ℝ] X) (b : B→L[ℝ] X)
    (hT : ∀u v,T (u,v)=f u-g v)
    (hfamily : Function.Surjective (fun z : N×B => g z.1+b z.2)) :
    Function.Surjective (fun z : B => (T.symm (b z)).1) := by
  intro u
  obtain ⟨⟨v,z⟩,hz⟩ := hfamily (f u)
  have he : b z=T (u,v) := by
    rw [hT]
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hz)
  refine ⟨z,?_⟩
  change (T.symm (b z)).1=u
  rw [he,T.symm_apply_apply]

/-- Total surface-family submersion and transversality force the line
coordinate to vary submersively when the surface parameters vary. -/
theorem second_projection_surjective
    (T : (M×N)≃L[ℝ] X) (f : M→L[ℝ] X) (g : N→L[ℝ] X) (a : A→L[ℝ] X)
    (hT : ∀u v,T (u,v)=f u-g v)
    (hfamily : Function.Surjective (fun z : M×A => f z.1+a z.2)) :
    Function.Surjective (fun z : A => (T.symm (-a z)).2) := by
  intro v
  obtain ⟨⟨u,z⟩,hz⟩ := hfamily (g v)
  have he : T (u,v)=-a z := by
    rw [hT,←hz]
    simp only [sub_add_eq_sub_sub,sub_self,zero_sub]
  refine ⟨z,?_⟩
  change (T.symm (-a z)).2=v
  rw [←he,T.symm_apply_apply]

end RicciVerification.TransverseFamiliesLinear

#print axioms RicciVerification.TransverseFamiliesLinear.first_projection_surjective
#print axioms RicciVerification.TransverseFamiliesLinear.second_projection_surjective
