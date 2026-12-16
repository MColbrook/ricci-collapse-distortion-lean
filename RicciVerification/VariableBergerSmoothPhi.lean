module

public import RicciVerification.VariableBergerPhi
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.TangentBundle

/-! Smoothness of the genuine native Hopf endomorphism applied to any
smooth product tangent field. Reuses pinned TauCeti sphere tangent
projection and product tangent-bundle equivalences (Apache-2.0). -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

 theorem contMDiff_sphereComponent {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (Hopf.model m).tangent ∞
      (fun q : Space m =>
        (⟨q.2, (Y q).2⟩ : TangentBundle (Hopf.model m) (Hopf.Sphere m))) := by
  have hprod := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ))
    (M := ℝ) (I' := Hopf.model m) (M' := Hopf.Sphere m) (n := ∞)).comp hY
  convert! contMDiff_snd.comp hprod using 1

 theorem contMDiff_Phi_field {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q : Space m =>
        (⟨q, Phi q (Y q)⟩ : TangentBundle (model m) (Space m))) := by
  have hpush : ContMDiff (model m) 𝓘(ℝ, Hopf.Ambient m) ∞
      (fun q : Space m => Hopf.inclusionTangent q.2 (Y q).2) := by
    convert! TauCeti.contMDiff_coe_sphereTangentEquiv.comp
      (contMDiff_sphereComponent hY) using 1
    funext q
    exact TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv q.2 (Y q).2
  have hI : ContDiff ℝ ∞ (fun v : Hopf.Ambient m => Complex.I • v) :=
    ContDiff.const_smul Complex.I contDiff_id
  have hbase : ContMDiff (model m) (Hopf.model m) ∞
      (Prod.snd : Space m → Hopf.Sphere m) := contMDiff_snd
  have hrad : ContMDiff (model m) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : Space m → ℝ) := contMDiff_fst
  have hphi := TauCeti.contMDiff_sphereTangentProj (n := 2 * m + 1)
    hbase (hI.contMDiff.comp hpush)
  have hz := (TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ) (n := ∞)).comp hrad
  convert! (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (M := ℝ) (I' := Hopf.model m) (M' := Hopf.Sphere m) (n := ∞)).comp
      (hz.prodMk hphi) using 1

#print axioms contMDiff_sphereComponent
#print axioms contMDiff_Phi_field

end
end RicciVerification.VariableBerger