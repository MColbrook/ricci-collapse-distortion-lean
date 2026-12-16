module

public import RicciVerification.SignedPolarMap
public import RicciVerification.MovingBlowdownTensor
public import RicciVerification.BlowdownSphereProduct

/-! Actual moving polar coordinates for the finite-sphere regime.
The Euclidean factor is converted by its proved literal coordinate
isomorphism and the genuine affine moving diffeomorphism. The standard
round sphere is unchanged. Every derivative below is an actual mfderiv
or mvfderiv; the global signed polar map is smooth even where it ceases
to be a local diffeomorphism. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance movingPolarSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def movingSphereBase (m : ℕ) (r R : ℝ) (z : FlatSpace m) : Reduced.Space m :=
    movingChart m r R ((flatCoordinates m).symm z)

 theorem movingSphereBase_hasFDerivAt {m : ℕ} (r R : ℝ) (z : FlatSpace m) :
    HasFDerivAt (movingSphereBase m r R)
      ((movingLinear m r R).comp (flatCoordinates m).symm.toContinuousLinearMap) z :=
    (movingChart_hasFDerivAt r R ((flatCoordinates m).symm z)).comp z
      (flatCoordinates m).symm.hasFDerivAt

 theorem movingSphereBase_contDiff (m : ℕ) (r R : ℝ) :
    ContDiff ℝ ∞ (movingSphereBase m r R) :=
    (movingChart_contDiff m r R).comp (flatCoordinates m).symm.contDiff

 def movingSphereCoordinates (p m : ℕ) (r R : ℝ) : SphereProductSpace p m → SignedPolarSpace p m :=
    Prod.map (movingSphereBase m r R) id

 theorem movingSphereCoordinates_smooth (p m : ℕ) (r R : ℝ) :
    ContMDiff (sphereProductModel p m) (signedPolarModel p m) ∞ (movingSphereCoordinates p m r R) :=
    (movingSphereBase_contDiff m r R).contMDiff.prodMap contMDiff_id

 def movingSphereBaseDiffeomorph (m : ℕ) (r R : ℝ) (hR : R≠0) :
    FlatSpace m ≃ₘ[ℝ] Reduced.Space m :=
    (flatDiffeomorph m).symm.trans (movingDiffeomorph m r R hR)

 def movingSphereCoordinatesDiffeomorph (p m : ℕ) (r R : ℝ) (hR : R≠0) :
    Diffeomorph (sphereProductModel p m) (signedPolarModel p m)
      (SphereProductSpace p m) (SignedPolarSpace p m) ∞ :=
    (movingSphereBaseDiffeomorph m r R hR).prodCongr (Diffeomorph.refl (𝓡 p) (Cartesian.RoundSphere p) ∞)

 theorem movingSphereCoordinatesDiffeomorph_apply {p m : ℕ} {r R : ℝ} (hR : R≠0)
    (q : SphereProductSpace p m) :
    movingSphereCoordinatesDiffeomorph p m r R hR q=movingSphereCoordinates p m r R q := rfl

 theorem movingSphereCoordinates_mfderiv_fst {p m : ℕ} (r R : ℝ) (q : SphereProductSpace p m)
    (v : TangentSpace (sphereProductModel p m) q) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (movingSphereBase m r R q.1)
      (mfderiv (sphereProductModel p m) (signedPolarModel p m)
        (movingSphereCoordinates p m r R) q v).1=
      movingLinear m r R ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)) := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (movingSphereBase m r R q.1)
    (mfderiv (sphereProductModel p m) (signedPolarModel p m)
      (Prod.map (movingSphereBase m r R) id) q v).1=_
  rw [TauCeti.mfderiv_prodMap_apply_fst mdifferentiableAt_id v,mfderiv_eq_fderiv]
  change fderiv ℝ (movingSphereBase m r R) q.1 (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)=_
  rw [(movingSphereBase_hasFDerivAt r R q.1).fderiv]
  rfl

 theorem movingSphereCoordinates_mfderiv_snd {p m : ℕ} (r R : ℝ) (q : SphereProductSpace p m)
    (v : TangentSpace (sphereProductModel p m) q) :
    (mfderiv (sphereProductModel p m) (signedPolarModel p m)
      (movingSphereCoordinates p m r R) q v).2=v.2 := by
  have hf := (movingSphereBase_contDiff m r R).contMDiff.mdifferentiableAt (x := q.1) (by simp)
  change (mfderiv (sphereProductModel p m) (signedPolarModel p m)
    (Prod.map (movingSphereBase m r R) id) q v).2=_
  rw [mfderiv_prodMap hf mdifferentiableAt_id,mfderiv_id]
  rfl

 def movingPolarMap (p m : ℕ) (r R : ℝ) : SphereProductSpace p m → Cartesian.Space p m :=
    signedPolarMap ∘ movingSphereCoordinates p m r R

 theorem movingPolarMap_smooth (p m : ℕ) (r R : ℝ) :
    ContMDiff (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) ∞ (movingPolarMap p m r R) :=
    (signedPolarMap_smooth p m).comp (movingSphereCoordinates_smooth p m r R)

 theorem movingPolarMap_mvfderiv {p m : ℕ} (r R : ℝ) (q : SphereProductSpace p m)
    (v : TangentSpace (sphereProductModel p m) q) :
    mvfderiv (sphereProductModel p m) (movingPolarMap p m r R) q v=
      mvfderiv (signedPolarModel p m) signedPolarMap (movingSphereCoordinates p m r R q)
        (mfderiv (sphereProductModel p m) (signedPolarModel p m)
          (movingSphereCoordinates p m r R) q v) := by
  exact mvfderiv_comp_apply q
    ((signedPolarMap_smooth p m).mdifferentiableAt (x := movingSphereCoordinates p m r R q) (by simp))
    ((movingSphereCoordinates_smooth p m r R).mdifferentiableAt (x := q) (by simp)) v

 theorem movingPolarMap_metric_pairing {p m : ℕ} {r R : ℝ} (hR : R≠0)
    (q : SphereProductSpace p m)
    (hr : 0<Reduced.radial (movingSphereBase m r R q.1))
    (v w : TangentSpace (sphereProductModel p m) q) :
    R⁻¹^2*Cartesian.metricTensor (movingPolarMap p m r R q)
      (mvfderiv (sphereProductModel p m) (movingPolarMap p m r R) q v)
      (mvfderiv (sphereProductModel p m) (movingPolarMap p m r R) q w)=
      movingTensor m r R ((flatCoordinates m).symm q.1)
        ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
        ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))+
      (paperF (Reduced.radial (movingSphereBase m r R q.1))/R)^2*Cartesian.roundBilinearForm q.2 v.2 w.2 := by
  rw [movingPolarMap_mvfderiv,movingPolarMap_mvfderiv]
  have h : Cartesian.metricTensor (signedPolarMap (movingSphereCoordinates p m r R q))
      (mvfderiv (signedPolarModel p m) signedPolarMap (movingSphereCoordinates p m r R q)
        (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q v))
      (mvfderiv (signedPolarModel p m) signedPolarMap (movingSphereCoordinates p m r R q)
        (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q w))=
      Cartesian.metricTensor (movingSphereBase m r R q.1)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (movingSphereBase m r R q.1)
          (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q v).1)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (movingSphereBase m r R q.1)
          (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q w).1)+
      (paperF (Reduced.radial (movingSphereBase m r R q.1)))^2*Cartesian.roundBilinearForm q.2
        (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q v).2
        (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q w).2 :=
    signedPolarMap_metric_pairing (movingSphereCoordinates p m r R q) hr
      (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q v)
      (mfderiv (sphereProductModel p m) (signedPolarModel p m) (movingSphereCoordinates p m r R) q w)
  rw [movingSphereCoordinates_mfderiv_fst,movingSphereCoordinates_mfderiv_fst,
    movingSphereCoordinates_mfderiv_snd,movingSphereCoordinates_mfderiv_snd] at h
  change R⁻¹^2*Cartesian.metricTensor (signedPolarMap (movingSphereCoordinates p m r R q)) _ _=_
  rw [h]
  have hm : movingTensor m r R ((flatCoordinates m).symm q.1)
      ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
      ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))=
      R⁻¹^2*Cartesian.metricTensor (movingSphereBase m r R q.1)
        (movingLinear m r R ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)))
        (movingLinear m r R ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))) := rfl
  rw [hm]
  have hdiv : (paperF (Reduced.radial (movingSphereBase m r R q.1))/R)^2=
      R⁻¹^2*(paperF (Reduced.radial (movingSphereBase m r R q.1)))^2 := by
    field_simp [hR]
    <;> ring
  rw [hdiv]
  ring

#print axioms movingSphereCoordinatesDiffeomorph_apply
#print axioms movingSphereCoordinates_mfderiv_fst
#print axioms movingSphereCoordinates_mfderiv_snd
#print axioms movingPolarMap_smooth
#print axioms movingPolarMap_metric_pairing
end
end RicciVerification.Blowdown