module

import Mathlib.Tactic.NormNum

public import RicciVerification.PointedRelativeComparison
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-! Native pointed charts on a fixed relatively compact open source
domain. The open domain is independent of the cap parameter; the actual
partial diffeomorphism has exactly that source for every sufficiently
large parameter. No chart or metric comparison hypothesis is assumed. -/
@[expose] public section
open Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem sphereMap_eventually_partialDiffeomorph_on_open {p m : ℕ}
    {U : Set (Cartesian.Space p m)} (hU : IsOpen U) (hcl : IsCompact (closure U)) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S,
      ∃ e : PartialDiffeomorph 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m)
          (Cartesian.Space p m) (Compact.Manifold p m) ∞,
        e.source = U ∧ (fun q => e q) = sphereMap p m S hS := by
  obtain ⟨V,hV,hUV,hInj⟩ := sphereMap_eventually_injective_neighbourhood hcl
  filter_upwards [pullbackTensor_eventually_relative_bounds hcl (by norm_num : (0 : ℝ) < 1/2),
    hInj] with S hbound hI
  intro hS
  have hinj : Set.InjOn (sphereMap p m S hS) U :=
    (hI hS).mono (subset_closure.trans hUV)
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) ∞
      (sphereMap p m S hS) U := by
    intro q
    apply sphereMap_isLocalDiffeomorphAt_of_lower hS (by norm_num : (0 : ℝ) < 1/2)
    intro v
    simpa only [show (1-(1/2 : ℝ)) = (1/2 : ℝ) by norm_num] using (hbound q (subset_closure q.property) v).1
  exact ⟨hloc.partialDiffeomorphOfInjOn hU hinj,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source hloc hU hinj,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hloc hU hinj⟩

#print axioms sphereMap_eventually_partialDiffeomorph_on_open

end
end RicciVerification.Pointed
