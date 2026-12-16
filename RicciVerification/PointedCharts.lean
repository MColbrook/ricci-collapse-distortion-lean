module

public import RicciVerification.PoleBlowup
public import RicciVerification.HeisenbergHopfDiffeomorph
public import RicciVerification.HopfBlowupInvertible
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith

/-! Genuine full pointed maps from the paper's Cartesian coordinates to
the fixed canonical product of spheres. The first map is the smooth
Cartesian sine-meridian map; the second is the actual Hopf blowup after
the exact real Heisenberg polynomial diffeomorphism. The pulled tensor
is computed using actual Frechet/manifold differentials. No smooth limit,
distance convergence, exhaustion or first-exit conclusion is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 def firstLinear (p m : ℕ) : Cartesian.Space p m →L[ℝ] Cartesian.AngularAmbient p :=
    (Cartesian.spatialCoordinates p).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin (p+1) → ℝ) (Cartesian.GroupCoordinates m))

 def groupLinear (p m : ℕ) : Cartesian.Space p m →L[ℝ] Cartesian.GroupCoordinates m :=
    ContinuousLinearMap.snd ℝ (Fin (p+1) → ℝ) (Cartesian.GroupCoordinates m)

 def hopfCoordinates {p m : ℕ} (q : Cartesian.Space p m) : HopfBlowup.Coordinates m :=
    HeisenbergHopf.coordinates (groupLinear p m q)

 theorem hopfCoordinates_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@hopfCoordinates p m) :=
    (HeisenbergHopf.contDiff_coordinates m).comp (groupLinear p m).contDiff

 def ambientMap {p m : ℕ} (S : ℝ) (q : Cartesian.Space p m) : Compact.Ambient p m :=
    (PoleRegularity.poleAmbient p (S⁻¹,firstLinear p m q),
      HopfBlowup.ambientMap (Compact.κ S) (hopfCoordinates q))

 def sphereMap (p m : ℕ) (S : ℝ) (hS : 0 < S) (q : Cartesian.Space p m) :
    Compact.Manifold p m :=
    (PoleRegularity.poleSphere p (S⁻¹,firstLinear p m q),
      HopfBlowup.sphereMap (Compact.κ S) (Compact.κ_pos hS).le (hopfCoordinates q))

 theorem ambientMap_contDiff {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    ContDiff ℝ ∞ (@ambientMap p m S) :=
  ((PoleRegularity.poleAmbient_contDiff p).comp
    (contDiff_const.prodMk (firstLinear p m).contDiff)).prodMk
    ((HopfBlowup.contDiff_ambientMap (Compact.κ_pos hS).le).comp (hopfCoordinates_contDiff p m))

 theorem sphereMap_contMDiff (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiff 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) ∞ (sphereMap p m S hS) := by
  have hc : ContMDiff 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,ℝ × Cartesian.AngularAmbient p) ∞
      (fun q : Cartesian.Space p m => (S⁻¹,firstLinear p m q)) :=
    contMDiff_const.prodMk_space (firstLinear p m).contDiff.contMDiff
  have hp := (PoleRegularity.poleSphere_contMDiff p).comp hc
  have hh := (HopfBlowup.sphereMap_contMDiff (Compact.κ_pos hS).le).comp
    (hopfCoordinates_contDiff p m).contMDiff
  exact hp.prodMk hh

 theorem inclusion_sphereMap (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    Compact.inclusion ∘ sphereMap p m S hS = @ambientMap p m S := rfl

 theorem sphereMap_injOn {p m : ℕ} {S a b : ℝ} (hS : 0 < S)
    (hperiod : Compact.κ S*(b-a) < Real.pi) :
    Set.InjOn (sphereMap p m S hS)
      {q | S⁻¹*‖firstLinear p m q‖ < Real.pi ∧
        (hopfCoordinates q).2 ∈ Set.Icc a b} := by
  intro q hq r hr heq
  have hp := PoleRegularity.poleSphere_injOn (p := p) (inv_pos.mpr hS)
    hq.1 hr.1 (congrArg Prod.fst heq)
  have hh := HopfBlowup.sphereMap_injOn_central_interval
    (Compact.κ_pos hS) hperiod hq.2 hr.2 (congrArg Prod.snd heq)
  apply Prod.ext
  · exact (Cartesian.spatialCoordinates p).symm.injective hp
  · exact (HeisenbergHopf.coordinatesDiffeomorph m).injective hh

/-- The actual ambient pullback of the supplied compact tensor. -/
 def pullbackTensor {p m : ℕ} (S : ℝ) (q : Cartesian.Space p m) :
    Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ :=
  (Compact.tensor S (ambientMap S q)).bilinearComp
    (fderiv ℝ (ambientMap S) q) (fderiv ℝ (ambientMap S) q)

 theorem pullbackTensor_contDiff {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    ContDiff ℝ ∞ (@pullbackTensor p m S) := by
  have hf := ambientMap_contDiff (p := p) (m := m) hS
  have hd : ContDiff ℝ ∞ (fderiv ℝ (@ambientMap p m S)) := hf.fderiv_right (by simp)
  have hg := (Compact.tensor_contDiff p m S).comp hf
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [pullbackTensor,ContinuousLinearMap.bilinearComp_apply]
  exact (hg.clm_apply (hd.clm_apply contDiff_const)).clm_apply (hd.clm_apply contDiff_const)

 theorem inclusion_sphereMap_mvfderiv {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Cartesian.Space p m) (u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q) :
    mvfderiv (Compact.model p m) Compact.inclusion (sphereMap p m S hS q)
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q u) =
      fderiv ℝ (ambientMap S) q (NormedSpace.fromTangentSpace q u) := by
  have hg := (Compact.inclusion_contMDiff p m).mdifferentiableAt
    (x := sphereMap p m S hS q) (by simp)
  have hf := (sphereMap_contMDiff p m S hS).mdifferentiableAt (x := q) (by simp)
  rw [←mvfderiv_comp_apply q hg hf u,inclusion_sphereMap]
  rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply]
  rfl

 theorem pullbackTensor_eq_native_inner {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q v w : Cartesian.Space p m) :
    pullbackTensor S q v w =
      (Compact.riemannianMetric p m S hS).inner (sphereMap p m S hS q)
        (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
          ((NormedSpace.fromTangentSpace q).symm v))
        (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
          ((NormedSpace.fromTangentSpace q).symm w)) := by
  rw [Compact.riemannianMetric_inner,inclusion_sphereMap_mvfderiv,
    inclusion_sphereMap_mvfderiv]
  simp only [pullbackTensor,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

#print axioms sphereMap_contMDiff
#print axioms sphereMap_injOn
#print axioms pullbackTensor_contDiff
#print axioms inclusion_sphereMap_mvfderiv
#print axioms pullbackTensor_eq_native_inner

end
end RicciVerification.Pointed
