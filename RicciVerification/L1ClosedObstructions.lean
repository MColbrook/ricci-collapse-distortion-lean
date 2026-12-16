module

public import RicciVerification.L1ClosedEndpointTransfer
public import RicciVerification.L1FiniteDistortion
import Mathlib.Tactic.NormNum

/-! Unconditional arbitrary-measure L1 obstructions in actual closed metrics.
Author: primary Codex AI. Instantiates the separately credited exact finite,
GH and all-center volume transfers with the ACTUAL proved H5 L1 obstruction.
There is no NY, finite-lower, geometry or volume conclusion premise. The same
original normalized metrics and finite pole images are retained, and n is
chosen before all measures/maps. Pinned Lean/Mathlib/Tau Ceti canonical
provenance and the earlier owned proof attribution are retained unchanged.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open Filter MeasureTheory
open scoped ENNReal ContDiff Manifold
universe u
namespace RicciVerification.L1ClosedObstructions
noncomputable section
open RicciVerification.Closed L1ClosedEndpointTransfer

theorem finiteLowerSupplier : FiniteL1Lower.{u} L1FiniteDistortion.obstructionConstant := by
  intro p n hp hn Ω _ μ f D a _hD ha hmap
  exact L1FiniteDistortion.source_finite_l1_lower μ hp hn
    (Cartesian.riemannianMetric p 2) (Cartesian.cartesianMetricSpace p 2)
    (Cartesian.source_lemma_2_1 hp (Or.inr rfl)).1 f ha hmap

theorem closed_lower_eventually {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
          closedConstant L1FiniteDistortion.obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤D :=
  closed_lower_eventually_of_source finiteLowerSupplier hp

theorem gh_lower_eventually {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
          ghConstant L1FiniteDistortion.obstructionConstant*Real.log (1/delta p 2 n)^((1 : ℝ)/4)≤D :=
  gh_lower_eventually_of_source L1FiniteDistortion.obstructionConstant_pos finiteLowerSupplier hp

theorem whole_manifold_gh_lower_eventually {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        (f : Compact.Manifold p 2 → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*@dist (Compact.Manifold p 2)
            (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*@dist (Compact.Manifold p 2)
            (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y) →
          ghConstant L1FiniteDistortion.obstructionConstant*Real.log (1/delta p 2 n)^((1 : ℝ)/4)≤D :=
  whole_manifold_gh_lower_eventually_of_source L1FiniteDistortion.obstructionConstant_pos finiteLowerSupplier hp

theorem volume_obstruction {p : ℕ} (hp : 9≤p) :
    ∃v0 : ℝ,0<v0 ∧ v0≤1 ∧ ∀v : ℝ,0<v → v<v0 →
      ∃n : ℕ,∃hn : 2≤n,
        (∀o : Compact.Manifold p 2,2*v≤Compact.normalizedUnitBallVolume p 2
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
        ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
          (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
          (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
            ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
              volumeConstant L1FiniteDistortion.obstructionConstant p*Real.log (1/v)^((1 : ℝ)/4)≤D :=
  volume_obstruction_of_source L1FiniteDistortion.obstructionConstant_pos finiteLowerSupplier hp

theorem whole_manifold_volume_obstruction {p : ℕ} (hp : 9≤p) :
    ∃v0 : ℝ,0<v0 ∧ v0≤1 ∧ ∀v : ℝ,0<v → v<v0 →
      ∃n : ℕ,∃hn : 2≤n,
        (∀o : Compact.Manifold p 2,v<Compact.normalizedUnitBallVolume p 2
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
        ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
          (f : Compact.Manifold p 2 → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
          (∀x y,a*@dist (Compact.Manifold p 2)
              (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y≤‖f y-f x‖ ∧
            ‖f y-f x‖≤D*a*@dist (Compact.Manifold p 2)
              (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y) →
            volumeConstant L1FiniteDistortion.obstructionConstant p*Real.log (1/v)^((1 : ℝ)/4)≤D :=
  whole_manifold_volume_obstruction_of_source L1FiniteDistortion.obstructionConstant_pos finiteLowerSupplier hp

end
end RicciVerification.L1ClosedObstructions

#print axioms RicciVerification.L1ClosedObstructions.finiteLowerSupplier
#print axioms RicciVerification.L1ClosedObstructions.closed_lower_eventually
#print axioms RicciVerification.L1ClosedObstructions.gh_lower_eventually
#print axioms RicciVerification.L1ClosedObstructions.whole_manifold_gh_lower_eventually
#print axioms RicciVerification.L1ClosedObstructions.volume_obstruction
#print axioms RicciVerification.L1ClosedObstructions.whole_manifold_volume_obstruction
