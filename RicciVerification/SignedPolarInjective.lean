module

public import RicciVerification.SignedPolarMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! Genuine injectivity and local invertibility of signed polar coordinates
on the positive radial region. Global injectivity reuses the already
proved canonical sphere polar diffeomorphism. Differential injectivity
comes from the actual positive base metric and actual round tangent
pairing; no local diffeomorphism or ambient lower distance is assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance signedInjectiveSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 theorem signedPolarMap_injOn_positive (p m : ℕ) :
    Set.InjOn (@signedPolarMap p m) {q | 0<Reduced.radial q.1} := by
  intro q hq q' hq' he
  let a : Cartesian.PolarDomain p m := (⟨Reduced.radial q.1,hq⟩,q.2,q.1.2)
  let b : Cartesian.PolarDomain p m := (⟨Reduced.radial q'.1,hq'⟩,q'.2,q'.1.2)
  have he' : Cartesian.polarChartToCartesian a=Cartesian.polarChartToCartesian b :=
    Subtype.ext he
  have hab : a=b := (Cartesian.polarDiffeomorph p m).injective he'
  have hrad : Reduced.radial q.1=Reduced.radial q'.1 :=
    congrArg (fun z : Cartesian.PolarDomain p m => (z.1 : ℝ)) hab
  have hang : q.2=q'.2 := congrArg (fun z : Cartesian.PolarDomain p m => z.2.1) hab
  have hgroup : q.1.2=q'.1.2 := congrArg (fun z : Cartesian.PolarDomain p m => z.2.2) hab
  apply Prod.ext ?_ hang
  apply Prod.ext ?_ hgroup
  funext i
  have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
  simpa only [Reduced.radial,hi] using hrad

 theorem signedPolarMap_pairing_positive {p m : ℕ} (q : SignedPolarSpace p m)
    (hr : 0<Reduced.radial q.1) (v : TangentSpace (signedPolarModel p m) q) (hv : v≠0) :
    0<Cartesian.metricTensor (signedPolarMap q)
      (mvfderiv (signedPolarModel p m) signedPolarMap q v)
      (mvfderiv (signedPolarModel p m) signedPolarMap q v) := by
  rw [signedPolarMap_metric_pairing q hr]
  have hbase := Cartesian.metricTensor_nonneg q.1 (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)
  have hf : 0<(paperF (Reduced.radial q.1))^2 := sq_pos_of_pos (paperF_pos hr)
  by_cases h1 : v.1=0
  · have h2 : v.2≠0 := by
      intro h2
      exact hv (Prod.ext h1 h2)
    have hp := Cartesian.roundBilinearForm_positive q.2 v.2 h2
    exact add_pos_of_nonneg_of_pos hbase (mul_pos hf hp)
  · have h1' : NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1≠0 := by
      intro he
      exact h1 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).injective (by simpa only [map_zero] using he))
    have hb := Cartesian.metricTensor_positive q.1 _ h1'
    have hs : 0≤Cartesian.roundBilinearForm q.2 v.2 v.2 := by
      by_cases h2 : v.2=0
      · rw [h2,map_zero]
      · exact (Cartesian.roundBilinearForm_positive q.2 v.2 h2).le
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg hf.le hs)

 theorem signedPolarMap_injective_mvfderiv {p m : ℕ} (q : SignedPolarSpace p m)
    (hr : 0<Reduced.radial q.1) :
    Function.Injective (mvfderiv (signedPolarModel p m) signedPolarMap q) := by
  intro v w he
  by_contra hne
  have hv : v-w≠0 := sub_ne_zero.mpr hne
  have hd : mvfderiv (signedPolarModel p m) signedPolarMap q (v-w)=0 := by rw [map_sub,he,sub_self]
  have hp := signedPolarMap_pairing_positive q hr (v-w) hv
  rw [hd,map_zero] at hp
  exact lt_irrefl _ hp

 theorem signedPolar_model_finrank (p m : ℕ) :
    Module.finrank ℝ (Reduced.Space m × EuclideanSpace ℝ (Fin p))=
      Module.finrank ℝ (Cartesian.Space p m) := by
  simp [Reduced.Space,Cartesian.Space]
  omega

 theorem signedPolarMap_isLocalDiffeomorphAt {p m : ℕ} (q : SignedPolarSpace p m)
    (hr : 0<Reduced.radial q.1) :
    IsLocalDiffeomorphAt (signedPolarModel p m) 𝓘(ℝ,Cartesian.Space p m) ∞ signedPolarMap q := by
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (signedPolarMap_smooth p m).contMDiffOn isOpen_univ (Set.mem_univ q) BoundarylessManifold.isInteriorPoint (by simp)
    (TauCeti.injective_mvfderiv_iff.mp (signedPolarMap_injective_mvfderiv q hr))
    (signedPolar_model_finrank p m)

#print axioms signedPolarMap_injOn_positive
#print axioms signedPolarMap_pairing_positive
#print axioms signedPolarMap_injective_mvfderiv
#print axioms signedPolarMap_isLocalDiffeomorphAt
end
end RicciVerification.Blowdown