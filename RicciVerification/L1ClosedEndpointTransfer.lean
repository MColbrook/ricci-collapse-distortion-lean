module

public import RicciVerification.ClosedGHObstructions
public import RicciVerification.ClosedSmallVolumeObstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact closed/GH/volume transfers for the arbitrary-measure L1 endpoint.
Author: primary Codex AI. Reuses the actual normalized finite pole images,
source chart pullback, exact GH logarithmic comparison and common all-center
unit-ball volume selection, with the separately credited original suppliers.
Canonical eventual filters, real powers and ordered algebra retain pinned
Lean/Mathlib Apache2 notices. No native execution trust is used.
These transfer lemmas take an EXPLICIT finite-source L1 lower-bound supplier;
the final unconditional L1 obstruction must instantiate it. The finite sets,
normalization, same geometric thresholds, arbitrary underlying measures,
common scale and every-center strict volume conclusion are retained. No
unproved NY premise is hidden: the displayed supplier remains a conditional
auxiliary input until the separately proved source endpoint is connected.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open Filter
open scoped ENNReal ContDiff Manifold
open MeasureTheory
universe u
namespace RicciVerification.L1ClosedEndpointTransfer
noncomputable section
open RicciVerification.Closed

/-- One constant precedes every source parameter, finite scale and measure. -/
def FiniteL1Lower (c : ℝ) : Prop :=
  ∀(p n : ℕ),9≤p → 2≤n →
    ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
      (f : OpenConfiguration p 2 n → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
      (∀x y,a*@dist (Cartesian.Space p 2) (Cartesian.cartesianMetricSpace p 2).toDist x.val y.val≤‖f y-f x‖ ∧
        ‖f y-f x‖≤D*a*@dist (Cartesian.Space p 2) (Cartesian.cartesianMetricSpace p 2).toDist x.val y.val) →
          c*Real.log (n : ℝ)^((1 : ℝ)/4)≤D

def closedConstant (c : ℝ) : ℝ := c/2

def ghConstant (c : ℝ) : ℝ := closedConstant c/logarithmicFactor^((1 : ℝ)/4)

def volumeConstant (c : ℝ) (p : ℕ) : ℝ := closedConstant c/(volumeLogDenominator p 2)^((1 : ℝ)/4)

theorem closedConstant_pos {c : ℝ} (hc : 0<c) : 0<closedConstant c := div_pos hc (by norm_num)

theorem ghConstant_pos {c : ℝ} (hc : 0<c) : 0<ghConstant c :=
  div_pos (closedConstant_pos hc) (Real.rpow_pos_of_pos logarithmicFactor_pos _)

theorem volumeConstant_pos {c : ℝ} (hc : 0<c) (p : ℕ) : 0<volumeConstant c p :=
  div_pos (closedConstant_pos hc) (Real.rpow_pos_of_pos (volumeLogDenominator_pos p 2) _)

theorem closed_lower_eventually_of_source {c : ℝ} (hfinite : FiniteL1Lower.{u} c)
    {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
        (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
            closedConstant c*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  filter_upwards [normalized_embedding_eventually_pullback (p:=p) (m:=2) hp (Or.inr rfl)] with n hN
  intro hn α _ μ f D a hD ha hmap
  obtain ⟨b,hb,hpull⟩ := hN hn
  have hbound := hfinite p n hp hn α μ (fun x => f (fromOpen hn x)) (2*D) (a*b)
    (by positivity) (mul_pos ha hb) (hpull (Lp ℝ 1 μ) f D a hD ha hmap)
  unfold closedConstant
  linarith only [hbound]

theorem gh_lower_eventually_of_source {c : ℝ} (hc : 0<c) (hfinite : FiniteL1Lower.{u} c)
    {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
        (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
            ghConstant c*Real.log (1/delta p 2 n)^((1 : ℝ)/4)≤D := by
  filter_upwards [closed_lower_eventually_of_source hfinite hp] with n hN
  intro hn α _ μ f D a hD ha hmap
  exact lower_bound_in_delta (p:=p) (m:=2) (by omega) hn
    (by norm_num : (0 : ℝ)≤1/4) (closedConstant_pos hc) (hN hn α μ f D a hD ha hmap)

theorem volume_obstruction_of_source {c : ℝ} (hc : 0<c) (hfinite : FiniteL1Lower.{u} c)
    {p : ℕ} (hp : 9≤p) :
    ∃v0 : ℝ,0<v0 ∧ v0≤1 ∧ ∀v : ℝ,0<v → v<v0 →
      ∃n : ℕ,∃hn : 2≤n,
        (∀o : Compact.Manifold p 2,2*v≤Compact.normalizedUnitBallVolume p 2
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
        ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
          (f : configuration p 2 n hn → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
          (∀x y,a*normalizedDistance hn x y≤‖f y-f x‖ ∧
            ‖f y-f x‖≤D*a*normalizedDistance hn x y) →
              volumeConstant c p*Real.log (1/v)^((1 : ℝ)/4)≤D := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (closed_lower_eventually_of_source hfinite hp)
  obtain ⟨v0,hv0,hv01,hselect⟩ := Compact.normalizedUnitBallVolume_parameter_selection hp (Or.inr rfl) N
  refine ⟨v0,hv0,hv01,?_⟩
  intro v hv hvsmall
  obtain ⟨n,hn,hnN,hlog,hvol⟩ := hselect v hv hvsmall
  refine ⟨n,hn,hvol,?_⟩
  intro α _ μ f D a hD ha hmap
  exact lower_bound_in_volume (p:=p) (m:=2) hv (hvsmall.le.trans hv01)
    (by norm_num : (0 : ℝ)≤1/4) (closedConstant_pos hc) hlog (hN n hnN hn α μ f D a hD ha hmap)

/-- Restriction to the actual pole subset gives the WHOLE manifold bound. -/
theorem whole_manifold_gh_lower_eventually_of_source {c : ℝ} (hc : 0<c)
    (hfinite : FiniteL1Lower.{u} c) {p : ℕ} (hp : 9≤p) :
    ∀ᶠn : ℕ in atTop,∀hn : 2≤n,
      ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
        (f : Compact.Manifold p 2 → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
        (∀x y,a*@dist (Compact.Manifold p 2)
            (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*@dist (Compact.Manifold p 2)
            (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y) →
          ghConstant c*Real.log (1/delta p 2 n)^((1 : ℝ)/4)≤D := by
  filter_upwards [gh_lower_eventually_of_source hc hfinite hp] with n hN
  intro hn α _ μ f D a hD ha hmap
  exact hN hn α μ (fun x => f x.val) D a hD ha (fun x y => hmap x.val y.val)

/-- The chosen n precedes every center, measure and map; the volume is STRICT. -/
theorem whole_manifold_volume_obstruction_of_source {c : ℝ} (hc : 0<c)
    (hfinite : FiniteL1Lower.{u} c) {p : ℕ} (hp : 9≤p) :
    ∃v0 : ℝ,0<v0 ∧ v0≤1 ∧ ∀v : ℝ,0<v → v<v0 →
      ∃n : ℕ,∃hn : 2≤n,
        (∀o : Compact.Manifold p 2,v<Compact.normalizedUnitBallVolume p 2
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o) ∧
        ∀(α : Type u) [MeasurableSpace α] (μ : Measure α)
          (f : Compact.Manifold p 2 → Lp ℝ 1 μ) (D a : ℝ),0≤D → 0<a →
          (∀x y,a*@dist (Compact.Manifold p 2)
              (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y≤‖f y-f x‖ ∧
            ‖f y-f x‖≤D*a*@dist (Compact.Manifold p 2)
              (Compact.normalizedMetricSpace p 2 (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist x y) →
            volumeConstant c p*Real.log (1/v)^((1 : ℝ)/4)≤D := by
  obtain ⟨v0,hv0,hv01,hselect⟩ := volume_obstruction_of_source hc hfinite hp
  refine ⟨v0,hv0,hv01,?_⟩
  intro v hv hvsmall
  obtain ⟨n,hn,hvol,hbound⟩ := hselect v hv hvsmall
  refine ⟨n,hn,?_,?_⟩
  · intro o
    have h := hvol o
    linarith only [h,hv]
  · intro α _ μ f D a hD ha hmap
    exact hbound α μ (fun x => f x.val) D a hD ha (fun x y => hmap x.val y.val)

end
end RicciVerification.L1ClosedEndpointTransfer

#print axioms RicciVerification.L1ClosedEndpointTransfer.FiniteL1Lower
#print axioms RicciVerification.L1ClosedEndpointTransfer.closedConstant
#print axioms RicciVerification.L1ClosedEndpointTransfer.ghConstant
#print axioms RicciVerification.L1ClosedEndpointTransfer.volumeConstant
#print axioms RicciVerification.L1ClosedEndpointTransfer.closedConstant_pos
#print axioms RicciVerification.L1ClosedEndpointTransfer.ghConstant_pos
#print axioms RicciVerification.L1ClosedEndpointTransfer.volumeConstant_pos
#print axioms RicciVerification.L1ClosedEndpointTransfer.closed_lower_eventually_of_source
#print axioms RicciVerification.L1ClosedEndpointTransfer.gh_lower_eventually_of_source
#print axioms RicciVerification.L1ClosedEndpointTransfer.volume_obstruction_of_source
#print axioms RicciVerification.L1ClosedEndpointTransfer.whole_manifold_gh_lower_eventually_of_source
#print axioms RicciVerification.L1ClosedEndpointTransfer.whole_manifold_volume_obstruction_of_source
