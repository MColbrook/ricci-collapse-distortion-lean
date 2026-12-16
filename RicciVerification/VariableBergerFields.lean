module

public import RicciVerification.VariableBergerGeometry
public import TauCeti.Geometry.Manifold.VectorField.Constant
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-! Actual product fields and the captured reference round product connection. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def referenceForm {m : ℕ} (q : Space m) :
    TangentSpace (model m) q →L[ℝ] TangentSpace (model m) q →L[ℝ] ℝ :=
  Cartesian.squareCovector (ContinuousLinearMap.fst ℝ ℝ (TangentSpace (Hopf.model m) q.2)) +
    (Hopf.roundForm q.2).bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ (TangentSpace (Hopf.model m) q.2))
      (ContinuousLinearMap.snd ℝ ℝ (TangentSpace (Hopf.model m) q.2))

theorem referenceForm_apply {m : ℕ} (q : Space m) (v w : TangentSpace (model m) q) :
    referenceForm q v w = v.1 * w.1 + Hopf.roundForm q.2 v.2 w.2 := by
  simp [referenceForm, Cartesian.squareCovector_apply, ContinuousLinearMap.bilinearComp_apply]
  rfl

theorem referenceForm_eq_inner {m : ℕ} (q : Space m) (v w : TangentSpace (model m) q) :
    referenceForm q v w = inner ℝ v w := by
  rw [referenceForm_apply, inner_tangentSpace_prod]
  simp [tangentSpaceProdEquiv_apply, Hopf.roundForm_eq_inner, mul_comm]
  rfl

def eta {m : ℕ} (q : Space m) : TangentSpace (model m) q →L[ℝ] ℝ :=
  (Hopf.eta q.2).comp (ContinuousLinearMap.snd ℝ ℝ (TangentSpace (Hopf.model m) q.2))

def Phi {m : ℕ} (q : Space m) : TangentSpace (model m) q →L[ℝ] TangentSpace (model m) q :=
  (0 : TangentSpace (model m) q →L[ℝ] ℝ).prod
    ((Hopf.Phi q.2).comp (ContinuousLinearMap.snd ℝ ℝ (TangentSpace (Hopf.model m) q.2)))

def Xi {m : ℕ} (q : Space m) : TangentSpace (model m) q := liftField Hopf.Xi q

@[simp] theorem eta_apply {m : ℕ} (q : Space m) (v : TangentSpace (model m) q) :
    eta q v = Hopf.eta q.2 v.2 := rfl
@[simp] theorem Phi_apply {m : ℕ} (q : Space m) (v : TangentSpace (model m) q) :
    Phi q v = (0, Hopf.Phi q.2 v.2) := rfl

theorem referenceForm_radial {m : ℕ} (q : Space m) (v : TangentSpace (model m) q) :
    referenceForm q (radialField q) v = v.1 := by
  simp [referenceForm_apply, radialField]

theorem referenceForm_Xi {m : ℕ} (q : Space m) (v : TangentSpace (model m) q) :
    referenceForm q (Xi q) v = eta q v := by
  simp [referenceForm_apply, Xi, liftField, Hopf.Xi_inclusion]

theorem prodVectorField_pair {m : ℕ}
    (X : (r : ℝ) → TangentSpace 𝓘(ℝ, ℝ) r)
    (Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z) (q : Space m) :
    prodVectorField X Y q = (X q.1, Y q.2) := by
  have h := tangentSpaceProdEquiv_prodVectorField X Y q
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

theorem contMDiff_radial (m : ℕ) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q : Space m => (⟨q, radialField q⟩ : TangentBundle (model m) (Space m))) := by
  haveI : IsManifold (Hopf.model m) 1 (Hopf.Sphere m) := inferInstance
  convert! contMDiff_prodVectorField (TauCeti.contMDiff_tangentBundle_mk_const (1 : ℝ))
    (contMDiff_zeroSection ℝ (TangentSpace (Hopf.model m))) using 1
  · funext q
    simp [prodVectorField_pair, radialField]
  · infer_instance

theorem mdifferentiableAt_lift {m : ℕ}
    {Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z} {q : Space m}
    (hY : MDifferentiableAt (Hopf.model m) (Hopf.model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) q.2) :
    MDifferentiableAt (model m) (model m).tangent
      (fun q : Space m => (⟨q, liftField Y q⟩ : TangentBundle (model m) (Space m))) q := by
  convert! mdifferentiableAt_prodVectorField
    ((TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ) (n := 1)).mdifferentiableAt one_ne_zero) hY using 1
  funext q
  simp [prodVectorField_pair, liftField]

theorem referenceConnection_prodField {m : ℕ}
    {X : (r : ℝ) → TangentSpace 𝓘(ℝ, ℝ) r}
    {Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z} {q : Space m}
    (hX : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun r => (⟨r, X r⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) q.1)
    (hY : MDifferentiableAt (Hopf.model m) (Hopf.model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) q.2)
    (u : TangentSpace (model m) q) :
    referenceConnection m (prodVectorField X Y) q u =
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ X q.1 u.1,
        Hopf.roundConnection m Y q.2 u.2) := by
  have h := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hX hY u
  rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply] at h
  convert! h using 1

theorem referenceConnection_radial {m : ℕ} (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m radialField q u = 0 := by
  have hr := (TauCeti.contMDiff_tangentBundle_mk_const (1 : ℝ) (n := 1)).mdifferentiableAt
    (x := q.1) one_ne_zero
  have hzero : ContMDiff (Hopf.model m) (Hopf.model m).tangent 1
      (fun z : Hopf.Sphere m => (⟨z, 0⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) :=
    contMDiff_zeroSection ℝ (TangentSpace (Hopf.model m))
  have hz := hzero.mdifferentiableAt (x := q.2) one_ne_zero
  have hfun : (@radialField m) = prodVectorField (fun _ : ℝ => (1 : ℝ))
      (fun z : Hopf.Sphere m => (0 : TangentSpace (Hopf.model m) z)) := by
    funext y
    rw [prodVectorField_pair]
    rfl
  rw [hfun, referenceConnection_prodField hr hz]
  simp [Hopf.roundConnection]
  change ((0 : ℝ), (CovariantDerivative.leviCivitaConnection (Hopf.model m) (Hopf.Sphere m)
    (0 : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z) q.2) u.2) = (0, 0)
  rw [CovariantDerivative.zero]
  rfl

theorem referenceConnection_Xi {m : ℕ} (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m Xi q u = Phi q u := by
  have hr := (TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ) (n := 1)).mdifferentiableAt
    (x := q.1) one_ne_zero
  have hx := (Hopf.contMDiff_Xi m).mdifferentiableAt (x := q.2) (by simp)
  have hfun : (@Xi m) = prodVectorField (fun _ : ℝ => (0 : ℝ)) Hopf.Xi := by
    funext y
    rw [prodVectorField_pair]
    rfl
  rw [hfun, referenceConnection_prodField hr hx]
  simp [Phi_apply, Hopf.roundConnection_Xi]

#print axioms referenceForm_eq_inner
#print axioms contMDiff_radial
#print axioms mdifferentiableAt_lift
#print axioms referenceConnection_prodField
#print axioms referenceConnection_radial
#print axioms referenceConnection_Xi

end
end RicciVerification.VariableBerger
