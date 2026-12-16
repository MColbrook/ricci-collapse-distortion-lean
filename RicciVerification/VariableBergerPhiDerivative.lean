module

public import RicciVerification.VariableBergerSmoothPhi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import Mathlib.Tactic.Module

/-! The genuine reference covariant derivative of the native Hopf
endomorphism on all product tangent vectors. Its fibrewise linearity is
provided by the actual induced Hom connection. The previously checked
radial and sphere-lift formulas determine it on a spanning family. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

abbrev PhiModel (m : ℕ) := ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))

 theorem contMDiff_Phi (m : ℕ) :
    ContMDiff (model m) ((model m).prod 𝓘(ℝ, PhiModel m →L[ℝ] PhiModel m)) ∞
      (fun q : Space m =>
        TotalSpace.mk' (PhiModel m →L[ℝ] PhiModel m)
          (E := fun q : Space m => TangentSpace (model m) q →L[ℝ] TangentSpace (model m) q)
          q (Phi q)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro Y hY
  exact contMDiff_Phi_field hY

 theorem referenceConnection_hom_Phi {m : ℕ} (q : Space m)
    (u v : TangentSpace (model m) q) :
    ((referenceConnection m).hom (referenceConnection m) Phi q u) v =
      eta q v • (u - u.1 • radialField q) -
        (referenceForm q u v - u.1 * v.1) • Xi q := by
  have hPhi := (contMDiff_Phi m).mdifferentiableAt (x := q) (by simp)
  have hR := (referenceConnection m).hom_apply (referenceConnection m) hPhi
    ((contMDiff_radial m).mdifferentiableAt (x := q) (by simp)) u
  rw [referenceConnection_Phi_radial, referenceConnection_radial] at hR
  have hRzero : ((referenceConnection m).hom (referenceConnection m) Phi q u)
      (radialField q) = 0 := by
    simpa [eta_apply, referenceForm_apply, radialField, Phi_apply] using hR
  let Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z :=
    fun z => TauCeti.sphereTangentProj z (Hopf.inclusionTangent q.2 v.2)
  have hY : ContMDiff (Hopf.model m) (Hopf.model m).tangent ∞
      (fun z : Hopf.Sphere m => (⟨z, Y z⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) :=
    TauCeti.contMDiff_sphereTangentProj contMDiff_id contMDiff_const
  have hYq : Y q.2 = v.2 :=
    TauCeti.sphereTangentProj_mfderiv_subtypeVal q.2 v.2
  have hLift : ContMDiff (model m) (model m).tangent ∞
      (fun y : Space m => (⟨y, liftField Y y⟩ : TangentBundle (model m) (Space m))) := by
    have hz := TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ) (n := ∞)
    convert! contMDiff_prodVectorField hz hY using 1
    funext y
    rw [prodVectorField_pair]
    rfl
  have hL := (referenceConnection m).hom_apply (referenceConnection m) hPhi
    (hLift.mdifferentiableAt (x := q) (by simp)) u
  rw [referenceConnection_Phi_lift hY] at hL
  have hL' : ((referenceConnection m).hom (referenceConnection m) Phi q u)
      (liftField Y q) = eta q (liftField Y q) • (u - u.1 • radialField q) -
        (referenceForm q u (liftField Y q) - u.1 * (liftField Y q).1) • Xi q := by
    rw [hL]
    module
  have hv : v = v.1 • radialField q + liftField Y q := by
    apply Prod.ext
    · change v.1 = v.1 * 1 + 0
      ring
    · change v.2 = v.1 • (0 : TangentSpace (Hopf.model m) q.2) + Y q.2
      simp only [zero_smul, smul_zero, zero_add, hYq]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, hRzero, smul_zero, zero_add, hL']
  simp only [eta_apply, referenceForm_apply, liftField, hYq, mul_zero, zero_add, sub_zero]
  simp only [add_sub_cancel_left]

/-- The actual full reference connection formula, for any smooth field,
with no hypotheses about its special radial or sphere dependence. -/
theorem referenceConnection_Phi {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q : Space m => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (fun y => Phi y (Y y)) q u =
      Phi q (referenceConnection m Y q u) +
        eta q (Y q) • (u - u.1 • radialField q) -
          (referenceForm q u (Y q) - u.1 * (Y q).1) • Xi q := by
  have h := (referenceConnection m).hom_apply (referenceConnection m)
    ((contMDiff_Phi m).mdifferentiableAt (x := q) (by simp))
    (hY.mdifferentiableAt (x := q) (by simp)) u
  rw [referenceConnection_hom_Phi] at h
  rw [← (eq_sub_iff_add_eq.mp h)]
  module

#print axioms contMDiff_Phi
#print axioms referenceConnection_hom_Phi
#print axioms referenceConnection_Phi

end
end RicciVerification.VariableBerger