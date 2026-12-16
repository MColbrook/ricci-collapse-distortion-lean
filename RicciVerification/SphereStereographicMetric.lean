module

public import RicciVerification.SphereStereographicTangent
public import RicciVerification.CompactTensorComparison
public import TauCeti.Topology.UniformSpace.HeineCantor
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Operator.NormedSpace

/-! True round-metric pullbacks in stereographic coordinates and uniform
Euclidean tangent limits on compact sets. The actual manifold differential
is identified with the genuine Frechet derivative. Canonical smooth sphere,
chain-rule and compact uniformity proofs are reused with attribution in
SphereStereographicTangent and the pinned Mathlib/Tau Ceti sources. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance stereoMetricSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def sphereStereoTensor (p : ℕ) (w : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (fderiv ℝ (sphereStereoAmbient p) w) (fderiv ℝ (sphereStereoAmbient p) w)

 theorem sphereStereoChart_inclusion_mfderiv (p : ℕ) (w : EuclideanSpace ℝ (Fin p))
    (v : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) w) :
    Cartesian.sphereInclusionTangent (sphereStereoChart p w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (sphereStereoChart p) w v)=
        fderiv ℝ (sphereStereoAmbient p) w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v) := by
  have hU : MDifferentiableAt (𝓡 p) 𝓘(ℝ,Cartesian.AngularAmbient p)
      (Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) (sphereStereoChart p w) :=
    (contMDiff_coe_sphere (n := p) (m := 1)).mdifferentiableAt one_ne_zero
  have hF := (sphereStereoChart_contMDiff p).mdifferentiableAt (x := w) (by simp)
  have he := mvfderiv_comp_apply w hU hF v
  change mvfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (sphereStereoAmbient p) w v=
    Cartesian.sphereInclusionTangent (sphereStereoChart p w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (sphereStereoChart p) w v) at he
  rw [TauCeti.mvfderiv_eq_fderiv_apply] at he
  exact he.symm

 theorem sphereStereoChart_round_pairing (p : ℕ) (w : EuclideanSpace ℝ (Fin p))
    (v v' : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) w) :
    Cartesian.roundBilinearForm (sphereStereoChart p w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (sphereStereoChart p) w v)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (sphereStereoChart p) w v')=
        sphereStereoTensor p w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v') := by
  change inner ℝ (Cartesian.sphereInclusionTangent _ _) (Cartesian.sphereInclusionTangent _ _)=_
  rw [sphereStereoChart_inclusion_mfderiv,sphereStereoChart_inclusion_mfderiv]
  rfl

 theorem sphereStereoTensor_zero (p : ℕ) : sphereStereoTensor p 0=innerSL ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change inner ℝ (fderiv ℝ (sphereStereoAmbient p) 0 v) (fderiv ℝ (sphereStereoAmbient p) 0 w)=inner ℝ v w
  rw [(sphereStereoAmbient_hasFDerivAt_zero p).fderiv]
  exact sphereStereoLinear_inner p v w

 theorem sphereStereoTensor_continuous (p : ℕ) : Continuous (sphereStereoTensor p) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro v'
  change ContinuousAt (fun q => inner ℝ (fderiv ℝ (sphereStereoAmbient p) q v)
    (fderiv ℝ (sphereStereoAmbient p) q v')) w
  exact ((sphereStereoAmbient_continuous_fderiv p).continuousAt.clm_apply continuousAt_const).inner
    ((sphereStereoAmbient_continuous_fderiv p).continuousAt.clm_apply continuousAt_const)

 theorem sphereStereoTensor_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (p : ℕ) (hη : Tendsto η l (𝓝 0)) {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i w => sphereStereoTensor p (η i • w)) (fun _ => innerSL ℝ) l K := by
  have hJoint : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin p) => sphereStereoTensor p (z.1 • z.2)) :=
    (sphereStereoTensor_continuous p).comp (continuous_fst.smul continuous_snd)
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun η w => sphereStereoTensor p (η • w)) (q := (0 : ℝ))
    (fun w _ => hJoint.continuousAt)
  have hs : TendstoUniformlyOn (fun i w => sphereStereoTensor p (η i • w))
      (fun w => sphereStereoTensor p ((0 : ℝ) • w)) l K := fun U hU => hη (h U hU)
  exact hs.congr_right (fun w _ => by simp only [zero_smul,sphereStereoTensor_zero])

 theorem sphereStereoTensor_eventually_relative_bounds {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (p : ℕ) (hη : Tendsto η l (𝓝 0)) {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l,∀w∈K,∀v : EuclideanSpace ℝ (Fin p),
      (1-ε)*inner ℝ v v≤sphereStereoTensor p (η i • w) v v ∧
      sphereStereoTensor p (η i • w) v v≤(1+ε)*inner ℝ v v :=
    Geometry.compact_tensor_bounds_of_tendstoUniformlyOn hK (fun _ => innerSL ℝ)
      continuousOn_const (fun _ _ v hv => real_inner_self_pos.mpr hv)
      (fun i w => sphereStereoTensor p (η i • w)) (sphereStereoTensor_tendstoUniformlyOn p hη hK) hε

#print axioms sphereStereoChart_inclusion_mfderiv
#print axioms sphereStereoChart_round_pairing
#print axioms sphereStereoTensor_zero
#print axioms sphereStereoTensor_continuous
#print axioms sphereStereoTensor_tendstoUniformlyOn
#print axioms sphereStereoTensor_eventually_relative_bounds
end
end RicciVerification.Blowdown
