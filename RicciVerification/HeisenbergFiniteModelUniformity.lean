module

public import RicciVerification.HeisenbergFiniteTileModels
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Order.Basic

/-! Uniformity over the actual finite alphabet of whole tile profiles.
Primary GPT-6 assembly reuses the owned positive-scale L1 continuity of
actual finite tile profiles. Canonical Filter.eventually_all and ordered
Tendsto APIs retain Jeremy Avigad's, Mario Carneiro's, Johannes Holzl's,
Yury Kudryashov's and the original pinned Lean/Mathlib authors' Apache2
attribution.

Q and n are fixed before the parameter or its code is chosen. For each
positive reference scale, the L1 profile error tends to zero uniformly
over the finite code type. Consequently the code may vary arbitrarily
along any filter and scale family converging to that reference scale.
All ranks including zero, empty Q and n=0 are included. No uniformity in
Q,n or the reference scale is asserted. This supplies the finite-family
step; it is not compactness, classification or the NY endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped Topology
namespace RicciVerification.HeisenbergFiniteModelUniformity
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergFiniteTileModels

 theorem eventually_all_codes_integral_norm_sub_lt {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (Q : Finset (Lattice.Point m)) (n : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ s : ℝ in 𝓝 s0,∀code : Q→Fin (n+1),
      (∫x : CoordinateSpace m,
        ‖alphabetTileProfile Q n code s x-alphabetTileProfile Q n code s0 x‖ ∂volume)<ε := by
  apply Filter.eventually_all.mpr
  intro code
  exact (tendsto_integral_norm_sub_alphabetTileProfile hs0 Q n code).eventually
    (gt_mem_nhds hε)

 theorem tendsto_integral_norm_sub_varying_code
    {m : ℕ} {ι : Type*} {l : Filter ι} {scales : ι→ℝ} {s0 : ℝ}
    (hs0 : 0<s0) (hscales : Tendsto scales l (𝓝 s0))
    (Q : Finset (Lattice.Point m)) (n : ℕ) (codes : ι→Q→Fin (n+1)) :
    Tendsto
      (fun i : ι => ∫x : CoordinateSpace m,
        ‖alphabetTileProfile Q n (codes i) (scales i) x-
          alphabetTileProfile Q n (codes i) s0 x‖ ∂volume)
      l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun i => hb.trans_le
      (integral_nonneg (fun x : CoordinateSpace m => norm_nonneg
        (alphabetTileProfile Q n (codes i) (scales i) x-
          alphabetTileProfile Q n (codes i) s0 x))))
  · intro b hb
    exact (hscales.eventually (eventually_all_codes_integral_norm_sub_lt hs0 Q n hb)).mono
      (fun i hi => hi (codes i))

end
end RicciVerification.HeisenbergFiniteModelUniformity

#print axioms RicciVerification.HeisenbergFiniteModelUniformity.eventually_all_codes_integral_norm_sub_lt
#print axioms RicciVerification.HeisenbergFiniteModelUniformity.tendsto_integral_norm_sub_varying_code
