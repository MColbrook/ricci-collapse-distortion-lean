module

public import RicciVerification.PointedCompactInjectivity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import Mathlib.Tactic.Linarith

/-! Native differential and local inverse consequences of a quantitative
lower bound for the actual pointed pullback metric. The comparison
hypothesis is stated explicitly here and is supplied separately by the
proved compact uniform convergence and source positivity. These are
conditional bridge lemmas, not an assumed chart or convergence result. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem sphereMap_mfderiv_injective_of_lower {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) (q : Cartesian.Space p m)
    (hbound : ∀ v : Cartesian.Space p m,
      c*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v) :
    Function.Injective
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q) := by
  let L := mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
  have hk : ∀ u, L u = 0 → u = 0 := by
    intro u hu
    by_contra hne
    let v := NormedSpace.fromTangentSpace q u
    have hv : v ≠ 0 := by
      intro hz
      apply hne
      apply (NormedSpace.fromTangentSpace q).injective
      simpa only [map_zero] using hz
    have hzero : pullbackTensor S q v v = 0 := by
      rw [pullbackTensor_eq_native_inner hS]
      simp only [v,ContinuousLinearEquiv.symm_apply_apply]
      change (Compact.riemannianMetric p m S hS).inner (sphereMap p m S hS q) (L u) (L u) = 0
      rw [hu]
      simp only [map_zero]
    have hb := hbound v
    rw [hzero] at hb
    exact (not_lt_of_ge hb) (mul_pos hc (Cartesian.metricTensor_positive q v hv))
  intro u v huv
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub,huv,sub_self]

 theorem pointed_model_finrank (p m : ℕ) :
    Module.finrank ℝ (Cartesian.Space p m) =
      Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1))) := by
  simp [Cartesian.Space]
  omega

 theorem sphereMap_isLocalDiffeomorphAt_of_lower {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) (q : Cartesian.Space p m)
    (hbound : ∀ v : Cartesian.Space p m,
      c*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) ∞
      (sphereMap p m S hS) q := by
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (sphereMap_contMDiff p m S hS).contMDiffOn isOpen_univ (Set.mem_univ q)
    BoundarylessManifold.isInteriorPoint (by simp)
    (sphereMap_mfderiv_injective_of_lower hS hc q hbound) (pointed_model_finrank p m)

/-- Genuine smooth inverse on an open neighbourhood of a compact set:
this is the actual native pointed map as an open partial diffeomorphism. -/
 theorem exists_partialDiffeomorph_of_lower {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) {K : Set (Cartesian.Space p m)} (hK : IsCompact K)
    (hinj : Set.InjOn (sphereMap p m S hS) K)
    (hbound : ∀ q ∈ K, ∀ v : Cartesian.Space p m,
      c*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m)
        (Cartesian.Space p m) (Compact.Manifold p m) ∞,
      K ⊆ e.source ∧ (fun q => e q) = sphereMap p m S hS := by
  obtain ⟨U,hU,hKU,hIU,hLoc⟩ :=
    hinj.exists_isOpen_superset_isLocalDiffeomorphOn hK
      (fun q hq => sphereMap_isLocalDiffeomorphAt_of_lower hS hc q (hbound q hq))
  exact ⟨hLoc.partialDiffeomorphOfInjOn hU hIU,
    by simpa only [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source] using hKU,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hLoc hU hIU⟩

#print axioms sphereMap_mfderiv_injective_of_lower
#print axioms sphereMap_isLocalDiffeomorphAt_of_lower
#print axioms exists_partialDiffeomorph_of_lower

end
end RicciVerification.Pointed
