module

public import RicciVerification.WarpedMetric
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! Genuine globally smooth signed polar parametrization. The standard
round sphere, its actual tangent inclusion, and the actual ambient polar
Frechet derivative are retained. The exact pullback tensor formula is
proved on positive radii from the previously checked polar bridge. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance signedPolarSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 abbrev SignedPolarSpace (p m : ℕ) := Reduced.Space m × Cartesian.RoundSphere p
 abbrev signedPolarModel (p m : ℕ) := (𝓘(ℝ,Reduced.Space m)).prod (𝓡 p)
 def signedRadius {p m : ℕ} (q : SignedPolarSpace p m) : ℝ := Reduced.radial q.1
 def signedAngular {p m : ℕ} (q : SignedPolarSpace p m) : Fin (p+1) → ℝ :=
    Cartesian.spatialCoordinates p (q.2 : Cartesian.AngularAmbient p)
 def signedGroup {p m : ℕ} (q : SignedPolarSpace p m) : Cartesian.GroupCoordinates m := q.1.2
 def signedPolarParameter {p m : ℕ} (q : SignedPolarSpace p m) : ℝ × Cartesian.Space p m :=
    (signedRadius q,(signedAngular q,signedGroup q))
 def signedPolarMap {p m : ℕ} (q : SignedPolarSpace p m) : Cartesian.Space p m :=
    Cartesian.polarMap (signedPolarParameter q)

 theorem signedRadius_smooth (p m : ℕ) :
    ContMDiff (signedPolarModel p m) 𝓘(ℝ,ℝ) ∞ (@signedRadius p m) :=
    (Cartesian.du 0 m 0).contDiff.contMDiff.comp contMDiff_fst
 theorem signedAngular_smooth (p m : ℕ) :
    ContMDiff (signedPolarModel p m) 𝓘(ℝ,Fin (p+1) → ℝ) ∞ (@signedAngular p m) :=
    (Cartesian.spatialCoordinates p).contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (n := p) (m := ∞)).comp contMDiff_snd)
 theorem signedGroup_smooth (p m : ℕ) :
    ContMDiff (signedPolarModel p m) 𝓘(ℝ,Cartesian.GroupCoordinates m) ∞ (@signedGroup p m) :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Cartesian.GroupCoordinates m)).contDiff.contMDiff.comp contMDiff_fst
 theorem signedPolarParameter_smooth (p m : ℕ) :
    ContMDiff (signedPolarModel p m) 𝓘(ℝ,ℝ × Cartesian.Space p m) ∞ (@signedPolarParameter p m) :=
    (signedRadius_smooth p m).prodMk_space
      ((signedAngular_smooth p m).prodMk_space (signedGroup_smooth p m))
 theorem signedPolarMap_smooth (p m : ℕ) :
    ContMDiff (signedPolarModel p m) 𝓘(ℝ,Cartesian.Space p m) ∞ (@signedPolarMap p m) :=
    (Cartesian.polarMap_contDiff p m).contMDiff.comp (signedPolarParameter_smooth p m)

 theorem signedRadius_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (v : TangentSpace (signedPolarModel p m) q) :
    mvfderiv (signedPolarModel p m) signedRadius q v=
      Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1) := by
  change mvfderiv (signedPolarModel p m) ((Cartesian.du 0 m 0) ∘ Prod.fst) q v=_
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (Cartesian.du 0 m 0).differentiableAt mdifferentiableAt_fst v,ContinuousLinearMap.fderiv]
  change Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1
    (mfderiv (signedPolarModel p m) 𝓘(ℝ,Reduced.Space m) Prod.fst q v))=_
  rw [TauCeti.mfderiv_fst_apply]

 theorem signedGroup_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (v : TangentSpace (signedPolarModel p m) q) :
    mvfderiv (signedPolarModel p m) signedGroup q v=(NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1).2 := by
  change mvfderiv (signedPolarModel p m) ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Cartesian.GroupCoordinates m)) ∘ Prod.fst) q v=_
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Cartesian.GroupCoordinates m)).differentiableAt mdifferentiableAt_fst v,ContinuousLinearMap.fderiv]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1
    (mfderiv (signedPolarModel p m) 𝓘(ℝ,Reduced.Space m) Prod.fst q v)).2=_
  rw [TauCeti.mfderiv_fst_apply]

 theorem signedAngular_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (v : TangentSpace (signedPolarModel p m) q) :
    mvfderiv (signedPolarModel p m) signedAngular q v=Cartesian.sphereTangentCoordinates q.2 v.2 := by
  have hU : MDifferentiableAt (𝓡 p) 𝓘(ℝ,Cartesian.AngularAmbient p)
      (Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) q.2 :=
    (contMDiff_coe_sphere (n := p) (m := 1)).mdifferentiableAt one_ne_zero
  change mvfderiv (signedPolarModel p m)
    ((Cartesian.spatialCoordinates p) ∘ (Subtype.val ∘ Prod.snd)) q v=_
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (Cartesian.spatialCoordinates p).differentiableAt (hU.comp q mdifferentiableAt_snd) v,
    ContinuousLinearEquiv.fderiv]
  rw [mvfderiv_comp_apply q hU mdifferentiableAt_snd]
  change Cartesian.spatialCoordinates p (mvfderiv (𝓡 p) Subtype.val q.2
    (mfderiv (signedPolarModel p m) (𝓡 p) Prod.snd q v))=_
  rw [TauCeti.mfderiv_snd_apply]
  rfl

 theorem signedPolarParameter_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (v : TangentSpace (signedPolarModel p m) q) :
    mvfderiv (signedPolarModel p m) signedPolarParameter q v=
      (Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1),
        (Cartesian.sphereTangentCoordinates q.2 v.2,(NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1).2)) := by
  have hR := (signedRadius_smooth p m).mdifferentiableAt (x := q) (by simp)
  have hA := (signedAngular_smooth p m).mdifferentiableAt (x := q) (by simp)
  have hG := (signedGroup_smooth p m).mdifferentiableAt (x := q) (by simp)
  change mvfderiv (signedPolarModel p m) (fun z => (signedRadius z,(signedAngular z,signedGroup z))) q v=_
  rw [hR.mvfderiv_prodMk_apply (hA.prodMk_space hG) v,hA.mvfderiv_prodMk_apply hG v,
    signedRadius_mvfderiv,signedAngular_mvfderiv,signedGroup_mvfderiv]

 theorem signedPolarMap_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (v : TangentSpace (signedPolarModel p m) q) :
    mvfderiv (signedPolarModel p m) signedPolarMap q v=
      Cartesian.polarDerivative (Reduced.radial q.1) (signedAngular q,q.1.2)
        (Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1),
          (Cartesian.sphereTangentCoordinates q.2 v.2,(NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1).2)) := by
  change mvfderiv (signedPolarModel p m) (Cartesian.polarMap ∘ signedPolarParameter) q v=_
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (I := signedPolarModel p m) (g := @signedPolarParameter p m) (φ := @Cartesian.polarMap p m) (x := q)
    (Cartesian.polarMap_hasFDerivAt (signedRadius q) (signedAngular q,q.1.2)).differentiableAt
    ((signedPolarParameter_smooth p m).mdifferentiableAt (x := q) (by simp)) v,
    Cartesian.polarMap_fderiv,signedPolarParameter_mvfderiv]
  rfl

 theorem signedPolarMap_metric_pairing {p m : ℕ} (q : SignedPolarSpace p m)
    (hr : 0<Reduced.radial q.1) (v w : TangentSpace (signedPolarModel p m) q) :
    Cartesian.metricTensor (signedPolarMap q)
      (mvfderiv (signedPolarModel p m) signedPolarMap q v)
      (mvfderiv (signedPolarModel p m) signedPolarMap q w)=
      Cartesian.metricTensor q.1 (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1) (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1)+
      (paperF (Reduced.radial q.1))^2*Cartesian.roundBilinearForm q.2 v.2 w.2 := by
  rw [signedPolarMap_mvfderiv,signedPolarMap_mvfderiv]
  have h := Cartesian.polar_metric_on_sphere_tangents hr q.2 q.1.2
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1).2 (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1).2 v.2 w.2
    (Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
    (Reduced.radial (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))
  simp only [Cartesian.polarMap_fderiv] at h
  simp only [signedPolarMap,signedPolarParameter,signedRadius,signedAngular,signedGroup]
  rw [h,Reduced.metricTensor_apply]
  simp only [heisTheta]
  ring

#print axioms signedPolarMap_smooth
#print axioms signedPolarMap_mvfderiv
#print axioms signedPolarMap_metric_pairing
end
end RicciVerification.Blowdown