module

public import RicciVerification.HopfGeometry
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! Actual round Levi-Civita derivative identities for the canonical Hopf fields.

Reuses the genuine isometric-immersion Gauss formula and canonical round
Levi-Civita/metric-compatibility APIs from TauCeti at pinned commit
`c7c4564a2d2b8569c6b0b754ab2de02515355909`, The Tau Ceti contributors,
Apache-2.0 (`LICENSES/Apache-2.0.txt`). Smooth local extension is Mathlib's
actual vector-bundle extension, not an assumed geometric formula. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold VectorField FiberBundle
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Hopf
noncomputable section
attribute [local instance] Compact.hopfDimension

theorem contMDiff_Xi (m : ℕ) :
    ContMDiff (model m) (model m).tangent ∞
      (fun z : Sphere m => (⟨z, Xi z⟩ : TangentBundle (model m) (Sphere m))) := by
  apply TauCeti.contMDiff_tangentBundle_sphere_iff.mpr
  change ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (fun z : Sphere m => inclusionTangent z (Xi z))
  have hI : ContDiff ℝ ∞ (fun v : Ambient m => Complex.I • v) :=
    ContDiff.const_smul Complex.I contDiff_id
  have h := hI.contMDiff.comp (contMDiff_coe_sphere (n := 2 * m + 1) (m := ∞))
  simp only [Xi_inclusion]
  convert! h using 1

theorem contMDiff_Phi_field {m : ℕ} {Y : (z : Sphere m) → TangentSpace (model m) z}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun z : Sphere m => (⟨z, Phi z (Y z)⟩ : TangentBundle (model m) (Sphere m))) := by
  have hpush := TauCeti.contMDiff_tangentBundle_sphere_iff.mp hY
  change ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (fun z : Sphere m => inclusionTangent z (Y z)) at hpush
  have hZ : ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (Subtype.val : Sphere m → Ambient m) :=
    contMDiff_coe_sphere
  have hI : ContDiff ℝ ∞ (fun v : Ambient m => Complex.I • v) :=
    ContDiff.const_smul Complex.I contDiff_id
  have hIZ := hI.contMDiff.comp hZ
  have hIY := hI.contMDiff.comp hpush
  have hinner : ContDiff ℝ ∞ (fun v : Ambient m × Ambient m => inner ℝ v.1 v.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hη : ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun z : Sphere m => eta z (Y z)) := by
    convert! hinner.contMDiff.comp (hIZ.prodMk_space hpush) using 1
  apply TauCeti.contMDiff_tangentBundle_sphere_iff.mpr
  change ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞
    (fun z : Sphere m => inclusionTangent z (Phi z (Y z)))
  simp only [Phi_inclusion]
  convert! hIY.add (hη.smul hZ) using 1

theorem inclusionTangent_proj {m : ℕ} (z : Sphere m) (a : Ambient m) :
    inclusionTangent z (TauCeti.sphereTangentProj z a) = a - inner ℝ (z : Ambient m) a • (z : Ambient m) := by
  change mvfderiv (model m) (Subtype.val : Sphere m → Ambient m) z _ = _
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.mfderiv_subtypeVal_sphereTangentProj z a

theorem roundConnection_eq_proj {m : ℕ}
    {Y : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    roundConnection m Y z u = TauCeti.sphereTangentProj z
      (mvfderiv (model m) (fun y : Sphere m => inclusionTangent y (Y y)) z u) := by
  let X : (y : Sphere m) → TangentSpace (model m) y :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin (2 * m + 1))) u
  have hX : MDifferentiableAt (model m) (model m).tangent
      (fun y : Sphere m => (⟨y, X y⟩ : TangentBundle (model m) (Sphere m))) z :=
    mdifferentiableAt_extend (model m) (EuclideanSpace ℝ (Fin (2 * m + 1))) u
  have hu : X z = u := by simp [X]
  apply ext_inner_right ℝ
  intro w
  have hGauss := (isLeviCivitaConnection_leviCivitaConnection (I := model m)).inner_apply_eq_inner_mvfderiv
    (contMDiff_coe_sphere (n := 2 * m + 1) (m := 2) z)
    (Filter.Eventually.of_forall (fun y v w => TauCeti.inner_tangentSpace_sphere y v w)) hX hY w
  rw [hu] at hGauss
  change inner ℝ ((CovariantDerivative.leviCivitaConnection (model m) (Sphere m)) Y z u) w = _
  rw [hGauss, ← roundForm_eq_inner, roundForm_apply, inclusionTangent_proj,
    inner_sub_left, real_inner_smul_left, radius_inner_tangent, mul_zero, sub_zero]
  rfl

theorem roundConnection_inclusion {m : ℕ}
    {Y : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    inclusionTangent z (roundConnection m Y z u) =
      mvfderiv (model m) (fun y : Sphere m => inclusionTangent y (Y y)) z u +
        roundForm z u (Y z) • (z : Ambient m) := by
  have hι : MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
      (Subtype.val : Sphere m → Ambient m) z :=
    (contMDiff_coe_sphere (n := 2 * m + 1) (m := 1) z).mdifferentiableAt one_ne_zero
  have hpush := TauCeti.mdifferentiableAt_mvfderiv_apply
    (contMDiff_coe_sphere (n := 2 * m + 1) (m := 2) z) le_rfl hY
  change MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
    (fun y : Sphere m => inclusionTangent y (Y y)) z at hpush
  have hfun : (fun y : Sphere m => inner ℝ (y : Ambient m) (inclusionTangent y (Y y))) =
      (fun _ : Sphere m => (0 : ℝ)) := funext (fun y => radius_inner_tangent y (Y y))
  have hd := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hι hpush u
  rw [hfun, mvfderiv_const] at hd
  have hrad : inner ℝ (z : Ambient m)
      (mvfderiv (model m) (fun y : Sphere m => inclusionTangent y (Y y)) z u) =
        -roundForm z u (Y z) := by
    change 0 = inner ℝ (inclusionTangent z u) (inclusionTangent z (Y z)) +
      inner ℝ (z : Ambient m)
        (mvfderiv (model m) (fun y : Sphere m => inclusionTangent y (Y y)) z u) at hd
    rw [roundForm_apply]
    linarith
  rw [roundConnection_eq_proj hY, inclusionTangent_proj, hrad, neg_smul, sub_neg_eq_add]

theorem roundConnection_Xi {m : ℕ} (z : Sphere m) (u : TangentSpace (model m) z) :
    roundConnection m Xi z u = Phi z u := by
  rw [roundConnection_eq_proj ((contMDiff_Xi m).mdifferentiableAt (x := z) (by simp))]
  have hfun : (fun y : Sphere m => inclusionTangent y (Xi y)) =
      (fun y : Sphere m => Complex.I • (y : Ambient m)) := funext Xi_inclusion
  rw [hfun, TauCeti.mvfderiv_const_smul
    ((contMDiff_coe_sphere (n := 2 * m + 1) (m := 1) z).mdifferentiableAt one_ne_zero) Complex.I]
  rfl

theorem roundConnection_torsion (m : ℕ) : (roundConnection m).torsion = 0 := by
  change (CovariantDerivative.leviCivitaConnection (model m) (Sphere m)).torsion = 0
  exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero (model m)

theorem roundConnection_roundForm_deriv {m : ℕ}
    {Y Z : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun z : Sphere m => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    mvfderiv (model m) (fun y : Sphere m => roundForm y (Y y) (Z y)) z u =
      roundForm z (roundConnection m Y z u) (Z z) +
        roundForm z (Y z) (roundConnection m Z z u) := by
  let X : (y : Sphere m) → TangentSpace (model m) y :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin (2 * m + 1))) u
  have hx : X z = u := by simp [X]
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection (model m)).mvfderiv_inner_eq X hY hZ
  simpa only [roundForm_eq_inner, roundConnection, hx] using h

theorem roundConnection_eta_deriv {m : ℕ}
    {Y : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    mvfderiv (model m) (fun y : Sphere m => eta y (Y y)) z u =
      roundForm z (Phi z u) (Y z) + eta z (roundConnection m Y z u) := by
  have hXi := (contMDiff_Xi m).mdifferentiableAt (x := z) (by simp)
  have h := roundConnection_roundForm_deriv hXi hY u
  simpa only [roundForm_Xi, roundConnection_Xi] using h

#print axioms contMDiff_Xi
#print axioms contMDiff_Phi_field
#print axioms roundConnection_eq_proj
#print axioms roundConnection_inclusion
#print axioms roundConnection_Xi
#print axioms roundConnection_torsion
#print axioms roundConnection_roundForm_deriv
#print axioms roundConnection_eta_deriv

end
end RicciVerification.Hopf
