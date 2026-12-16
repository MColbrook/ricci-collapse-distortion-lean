module

public import RicciVerification.VariableBergerFields

/-! Actual reference covariant derivative of the native Hopf endomorphism
on genuine sphere lifts and the radial field; these span each product tangent. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

theorem referenceConnection_lift {m : ℕ}
    {Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z} {q : Space m}
    (hY : MDifferentiableAt (Hopf.model m) (Hopf.model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) q.2)
    (u : TangentSpace (model m) q) :
    referenceConnection m (liftField Y) q u = (0, Hopf.roundConnection m Y q.2 u.2) := by
  have hr := (TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ) (n := 1)).mdifferentiableAt
    (x := q.1) one_ne_zero
  have hfun : liftField Y = prodVectorField (fun _ : ℝ => (0 : ℝ)) Y := by
    funext y
    rw [prodVectorField_pair]
    rfl
  rw [hfun, referenceConnection_prodField hr hY]
  simp

theorem referenceConnection_Phi_lift {m : ℕ}
    {Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z}
    (hY : ContMDiff (Hopf.model m) (Hopf.model m).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (fun y => Phi y (liftField Y y)) q u =
      Phi q (referenceConnection m (liftField Y) q u) +
      eta q (liftField Y q) • (u - u.1 • radialField q) -
      (referenceForm q u (liftField Y q) - u.1 * (liftField Y q).1) • Xi q := by
  have hy := hY.mdifferentiableAt (x := q.2) (by simp)
  have hphi := (Hopf.contMDiff_Phi_field hY).mdifferentiableAt (x := q.2) (by simp)
  have hfun : (fun y : Space m => Phi y (liftField Y y)) =
      liftField (fun z => Hopf.Phi z (Y z)) := by funext y; rfl
  rw [hfun, referenceConnection_lift hphi, referenceConnection_lift hy,
    Hopf.roundConnection_Phi hY, Phi_apply, referenceForm_apply, eta_apply]
  let U : TangentSpace (Hopf.model m) q.2 := u.2
  have hsp : u - u.1 • radialField q = (0, U) := by
    change (u.1 - u.1 * 1, U - u.1 • (0 : TangentSpace (Hopf.model m) q.2)) = (0, U)
    simp
  rw [hsp]
  dsimp only [liftField, Xi]
  have heq :
      ((0 : ℝ), Hopf.Phi q.2 (Hopf.roundConnection m Y q.2 u.2) +
        Hopf.eta q.2 (Y q.2) • U - Hopf.roundForm q.2 u.2 (Y q.2) • Hopf.Xi q.2) =
      (0, Hopf.Phi q.2 (Hopf.roundConnection m Y q.2 u.2)) +
        Hopf.eta q.2 (Y q.2) • ((0 : ℝ), U) -
        Hopf.roundForm q.2 u.2 (Y q.2) • ((0 : ℝ), Hopf.Xi q.2) := by
    apply Prod.ext
    · change (0 : ℝ) = 0 + _ * 0 - _ * 0
      ring
    · rfl
  convert! heq using 1 <;> simp only [U, mul_zero, zero_mul, zero_add, sub_zero]

theorem referenceConnection_Phi_radial {m : ℕ} (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (fun y => Phi y (radialField y)) q u =
      Phi q (referenceConnection m radialField q u) +
      eta q (radialField q) • (u - u.1 • radialField q) -
      (referenceForm q u (radialField q) - u.1 * (radialField q).1) • Xi q := by
  have hf : (fun y : Space m => Phi y (radialField y)) = 0 := by
    funext y
    simp [Phi_apply, radialField]
    rfl
  rw [hf, referenceConnection_radial]
  simp [referenceForm_apply, radialField, eta_apply]
  rfl

#print axioms referenceConnection_lift
#print axioms referenceConnection_Phi_lift
#print axioms referenceConnection_Phi_radial

end
end RicciVerification.VariableBerger
