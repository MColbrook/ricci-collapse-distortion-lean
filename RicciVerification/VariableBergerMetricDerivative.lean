module

public import RicciVerification.VariableBergerFields

/-! Genuine reference covariant derivatives of the varying metric. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold FiberBundle
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

theorem referenceForm_symm {m : ℕ} (q : Space m) (u v : TangentSpace (model m) q) :
    referenceForm q u v = referenceForm q v u := by
  rw [referenceForm_eq_inner, referenceForm_eq_inner, real_inner_comm]

theorem radial_unit {m : ℕ} (q : Space m) : referenceForm q (radialField q) (radialField q) = 1 := by
  rw [referenceForm_radial]
  rfl

theorem Xi_unit {m : ℕ} (q : Space m) : referenceForm q (Xi q) (Xi q) = 1 := by
  rw [referenceForm_Xi, eta_apply]
  exact Hopf.eta_Xi q.2

theorem radial_Xi_orthogonal {m : ℕ} (q : Space m) : referenceForm q (radialField q) (Xi q) = 0 := by
  rw [referenceForm_radial]
  rfl

theorem Phi_radial {m : ℕ} (q : Space m) : Phi q (radialField q) = 0 := by
  rw [Phi_apply]
  change ((0 : ℝ), Hopf.Phi q.2 0) = (0, 0)
  rw [map_zero]

theorem Phi_Xi {m : ℕ} (q : Space m) : Phi q (Xi q) = 0 := by
  rw [Phi_apply]
  change ((0 : ℝ), Hopf.Phi q.2 (Hopf.Xi q.2)) = (0, 0)
  rw [Hopf.Phi_Xi]

theorem Phi_skew {m : ℕ} (q : Space m) (u v : TangentSpace (model m) q) :
    referenceForm q (Phi q u) v = -referenceForm q u (Phi q v) := by
  rw [referenceForm_apply, referenceForm_apply, Phi_apply, Phi_apply]
  simpa only [zero_mul, mul_zero, zero_add, add_zero] using Hopf.Phi_skew q.2 u.2 v.2

theorem referenceConnection_torsion (m : ℕ) : (referenceConnection m).torsion = 0 := by
  change (CovariantDerivative.leviCivitaConnection (model m) (Space m)).torsion = 0
  exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero (model m)

theorem referenceForm_deriv {m : ℕ}
    {Y Z : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m) (fun y : Space m => referenceForm y (Y y) (Z y)) q u =
      referenceForm q (referenceConnection m Y q u) (Z q) +
        referenceForm q (Y q) (referenceConnection m Z q u) := by
  let X : (y : Space m) → TangentSpace (model m) y :=
    FiberBundle.extend (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) u
  have hx : X q = u := by simp [X]
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection (model m)).mvfderiv_inner_eq X hY hZ
  simpa only [referenceForm_eq_inner, referenceConnection, hx] using h

theorem radial_deriv {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m) (fun y : Space m => (Y y).1) q u =
      (referenceConnection m Y q u).1 := by
  have hr := (contMDiff_radial m).mdifferentiableAt (x := q) (by simp)
  have h := referenceForm_deriv hr hY u
  simpa [referenceForm_radial, referenceConnection_radial] using h

theorem eta_deriv {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m) (fun y : Space m => eta y (Y y)) q u =
      referenceForm q (Phi q u) (Y q) + eta q (referenceConnection m Y q u) := by
  have hx : MDifferentiableAt (model m) (model m).tangent
      (fun q : Space m => (⟨q, Xi q⟩ : TangentBundle (model m) (Space m))) q :=
    mdifferentiableAt_lift ((Hopf.contMDiff_Xi m).mdifferentiableAt (x := q.2) (by simp))
  have h := referenceForm_deriv hx hY u
  simpa only [referenceForm_Xi, referenceConnection_Xi] using h

theorem referenceForm_mdifferentiableAt {m : ℕ}
    {Y Z : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m))) q) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => referenceForm y (Y y) (Z y)) q := by
  simpa only [referenceForm_eq_inner] using hY.inner_bundle hZ

theorem radial_mdifferentiableAt {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun y : Space m => (Y y).1) q := by
  simpa only [referenceForm_radial] using referenceForm_mdifferentiableAt
    ((contMDiff_radial m).mdifferentiableAt (x := q) (by simp)) hY

theorem eta_mdifferentiableAt {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun y : Space m => eta y (Y y)) q := by
  have hx : MDifferentiableAt (model m) (model m).tangent
      (fun q : Space m => (⟨q, Xi q⟩ : TangentBundle (model m) (Space m))) q :=
    mdifferentiableAt_lift ((Hopf.contMDiff_Xi m).mdifferentiableAt (x := q.2) (by simp))
  simpa only [referenceForm_Xi] using referenceForm_mdifferentiableAt hx hY

theorem radial_comp_mvfderiv {m : ℕ} (f : ℝ → ℝ) (q : Space m)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m) (fun y : Space m => f y.1) q u = deriv f q.1 * u.1 := by
  have h := TauCeti.mvfderiv_comp_fst_apply_eq_smul_deriv f q u
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using h

theorem riemannianMetric_inner_reference {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    (q : Space m) (v w : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q v w =
      A q.1 * referenceForm q v w + (1 - A q.1) * (v.1 * w.1) +
        (B q.1 - A q.1) * (eta q v * eta q w) := by
  rw [riemannianMetric_inner, referenceForm_apply, eta_apply, eta_apply]
  ring

theorem riemannianMetric_inner_deriv {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    {Y Z : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m)
      (fun y : Space m => (riemannianMetric m A B hA hB hAp hBp).inner y (Y y) (Z y)) q u =
      (riemannianMetric m A B hA hB hAp hBp).inner q (referenceConnection m Y q u) (Z q) +
      (riemannianMetric m A B hA hB hAp hBp).inner q (Y q) (referenceConnection m Z q u) +
      deriv A q.1 * u.1 *
        (referenceForm q (Y q) (Z q) - (Y q).1 * (Z q).1 - eta q (Y q) * eta q (Z q)) +
      deriv B q.1 * u.1 * (eta q (Y q) * eta q (Z q)) +
      (B q.1 - A q.1) * (referenceForm q (Phi q u) (Y q) * eta q (Z q) +
        eta q (Y q) * referenceForm q (Phi q u) (Z q)) := by
  have hAr : MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun y : Space m => A y.1) q :=
    (hA.contMDiff.mdifferentiableAt (x := q.1) (by simp)).comp q mdifferentiableAt_fst
  have hBr : MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun y : Space m => B y.1) q :=
    (hB.contMDiff.mdifferentiableAt (x := q.1) (by simp)).comp q mdifferentiableAt_fst
  have hG := referenceForm_mdifferentiableAt hY hZ
  have hRY := radial_mdifferentiableAt hY
  have hRZ := radial_mdifferentiableAt hZ
  have hEY := eta_mdifferentiableAt hY
  have hEZ := eta_mdifferentiableAt hZ
  have hD : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => (Y y).1 * (Z y).1) q := hRY.mul hRZ
  have hE : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => eta y (Y y) * eta y (Z y)) q := hEY.mul hEZ
  have hOA : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => 1 - A y.1) q := mdifferentiableAt_const.sub hAr
  have hBA : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => B y.1 - A y.1) q := hBr.sub hAr
  have hT1 : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => A y.1 * referenceForm y (Y y) (Z y)) q := hAr.mul hG
  have hT2 : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => (1 - A y.1) * ((Y y).1 * (Z y).1)) q := hOA.mul hD
  have hT3 : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => (B y.1 - A y.1) * (eta y (Y y) * eta y (Z y))) q := hBA.mul hE
  have hT12 : MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y : Space m => A y.1 * referenceForm y (Y y) (Z y) +
        (1 - A y.1) * ((Y y).1 * (Z y).1)) q := hT1.add hT2
  have hfun : (fun y : Space m => (riemannianMetric m A B hA hB hAp hBp).inner y (Y y) (Z y)) =
      (fun y : Space m => A y.1 * referenceForm y (Y y) (Z y) +
        (1 - A y.1) * ((Y y).1 * (Z y).1) +
        (B y.1 - A y.1) * (eta y (Y y) * eta y (Z y))) :=
    funext (fun y => riemannianMetric_inner_reference A B hA hB hAp hBp y (Y y) (Z y))
  rw [hfun, mvfderiv_fun_add hT12 hT3, mvfderiv_fun_add hT1 hT2,
    mvfderiv_fun_mul hAr hG, mvfderiv_fun_mul hOA hD, mvfderiv_fun_mul hBA hE,
    mvfderiv_fun_sub mdifferentiableAt_const hAr, mvfderiv_fun_sub hBr hAr,
    mvfderiv_fun_mul hRY hRZ, mvfderiv_fun_mul hEY hEZ]
  simp only [add_apply, sub_apply, smul_apply]
  rw [radial_comp_mvfderiv, radial_comp_mvfderiv, referenceForm_deriv hY hZ u,
    radial_deriv hY u, radial_deriv hZ u, eta_deriv hY u, eta_deriv hZ u,
    riemannianMetric_inner_reference, riemannianMetric_inner_reference]
  simp only [mvfderiv_const]
  have hz : (0 : TangentSpace (model m) q →L[ℝ] ℝ) u = 0 := rfl
  rw [hz]
  ring

#print axioms referenceConnection_torsion
#print axioms referenceForm_deriv
#print axioms riemannianMetric_inner_reference
#print axioms riemannianMetric_inner_deriv

end
end RicciVerification.VariableBerger
