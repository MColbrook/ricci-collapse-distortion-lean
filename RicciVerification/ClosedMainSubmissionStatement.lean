module

public import RicciVerification.ClosedMainGeometry
public import RicciVerification.L1ClosedObstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Full closed and volume source results, with actual common witnesses.
Author: primary Codex AI. Reuses the separately attributed actual normalized
Riemannian geometry, finite pole-image transfers, Hilbert obstruction and
unconditional arbitrary-measure L1 endpoint. The volume index is selected
ONCE after the common eventual Hilbert/L1 threshold, BEFORE every center,
Hilbert target, measure or map. Thus both bounds use the SAME smooth metric
and genuine path distance. The strict volume bound follows from the proved
all-center lower bound 2*volume. Filter reindexing, real powers and algebra
retain the pinned Lean/Mathlib/Tau Ceti attribution. No native trust is used.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open Filter MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
universe u v w
namespace RicciVerification.ClosedMainSubmission
noncomputable section
open MainSubmission ClosedMainGeometry
attribute [local instance] Compact.poleDimension Compact.hopfDimension

theorem hilbert_whole_of_subset {p m : ℕ} {d : MetricSpace (Space p m)}
    {E : Set (Space p m)} {b : ℝ} (h : HilbertDistortionLower.{u,v} d E b) :
    HilbertDistortionLower.{u,v} d Set.univ b := by
  intro 𝕜 H _ _ _ f D a hD ha hmap
  exact h 𝕜 H (fun x => f ⟨x.val,Set.mem_univ _⟩) D a hD ha
    (fun x y => hmap ⟨x.val,Set.mem_univ _⟩ ⟨y.val,Set.mem_univ _⟩)

theorem scalar_whole_of_subset {p m : ℕ} {d : MetricSpace (Space p m)}
    {E : Set (Space p m)} {s : ℝ≥0∞} {b : ℝ} (h : ScalarDistortionLower.{w} d E s b) :
    ScalarDistortionLower.{w} d Set.univ s b := by
  intro Ω _ μ f D a hD ha hmap
  exact h Ω μ (fun x => f ⟨x.val,Set.mem_univ _⟩) D a hD ha
    (fun x y => hmap ⟨x.val,Set.mem_univ _⟩ ⟨y.val,Set.mem_univ _⟩)

theorem hilbert_raw_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ j : ℕ in atTop,HilbertDistortionLower.{u,v} (dG p m j) (finiteSet p m j)
      (Closed.hilbertLowerConstant*Real.log (index j : ℝ)^((1 : ℝ)/4)) := by
  filter_upwards [index_tendsto.eventually (Closed.hilbert_lower_eventually hp hm)] with j hN
  intro 𝕜 H _ _ _ f D a hD ha hmap
  exact hN (index_ge_two j) 𝕜 H f D a (zero_le_one.trans hD) ha hmap

theorem scalar_raw_eventually {p : ℕ} (hp : 9 ≤ p) :
    ∀ᶠ j : ℕ in atTop,ScalarDistortionLower.{w} (dG p 2 j) (finiteSet p 2 j) 1
      (L1ClosedEndpointTransfer.closedConstant L1FiniteDistortion.obstructionConstant*
        Real.log (index j : ℝ)^((1 : ℝ)/4)) := by
  filter_upwards [index_tendsto.eventually (L1ClosedObstructions.closed_lower_eventually hp)] with j hN
  intro Ω _ μ f D a hD ha hmap
  exact hN (index_ge_two j) Ω μ f D a (zero_le_one.trans hD) ha hmap

theorem raw_bounds_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ j : ℕ in atTop,
      HilbertDistortionLower.{u,v} (dG p m j) (finiteSet p m j)
        (Closed.hilbertLowerConstant*Real.log (index j : ℝ)^((1 : ℝ)/4)) ∧
      (m=2 → ScalarDistortionLower.{w} (dG p m j) (finiteSet p m j) 1
        (L1ClosedEndpointTransfer.closedConstant L1FiniteDistortion.obstructionConstant*
          Real.log (index j : ℝ)^((1 : ℝ)/4))) := by
  by_cases hm2 : m=2
  · subst m
    filter_upwards [hilbert_raw_eventually hp (Or.inr rfl),scalar_raw_eventually hp] with j hH hL
    exact ⟨hH,fun _ => hL⟩
  · filter_upwards [hilbert_raw_eventually hp hm] with j hH
    exact ⟨hH,fun h => (hm2 h).elim⟩

theorem hilbert_gh_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ j : ℕ in atTop,HilbertDistortionLower.{u,v} (dG p m j) (finiteSet p m j)
      (Closed.hilbertGHLowerConstant*Real.log (1/Closed.delta p m (index j))^((1 : ℝ)/4)) := by
  filter_upwards [index_tendsto.eventually (Closed.hilbert_gh_lower_eventually hp hm)] with j hN
  intro 𝕜 H _ _ _ f D a hD ha hmap
  exact hN (index_ge_two j) 𝕜 H f D a (zero_le_one.trans hD) ha hmap

theorem scalar_gh_eventually {p : ℕ} (hp : 9 ≤ p) :
    ∀ᶠ j : ℕ in atTop,ScalarDistortionLower.{w} (dG p 2 j) (finiteSet p 2 j) 1
      (L1ClosedEndpointTransfer.ghConstant L1FiniteDistortion.obstructionConstant*
        Real.log (1/Closed.delta p 2 (index j))^((1 : ℝ)/4)) := by
  filter_upwards [index_tendsto.eventually (L1ClosedObstructions.gh_lower_eventually hp)] with j hN
  intro Ω _ μ f D a hD ha hmap
  exact hN (index_ge_two j) Ω μ f D a (zero_le_one.trans hD) ha hmap

theorem gh_bounds_eventually {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ j : ℕ in atTop,
      HilbertDistortionLower.{u,v} (dG p m j) (finiteSet p m j)
        (Closed.hilbertGHLowerConstant*Real.log (1/Closed.delta p m (index j))^((1 : ℝ)/4)) ∧
      HilbertDistortionLower.{u,v} (dG p m j) Set.univ
        (Closed.hilbertGHLowerConstant*Real.log (1/Closed.delta p m (index j))^((1 : ℝ)/4)) ∧
      (m=2 → ScalarDistortionLower.{w} (dG p m j) (finiteSet p m j) 1
        (L1ClosedEndpointTransfer.ghConstant L1FiniteDistortion.obstructionConstant*
          Real.log (1/Closed.delta p m (index j))^((1 : ℝ)/4)) ∧
        ScalarDistortionLower.{w} (dG p m j) Set.univ 1
          (L1ClosedEndpointTransfer.ghConstant L1FiniteDistortion.obstructionConstant*
            Real.log (1/Closed.delta p m (index j))^((1 : ℝ)/4))) := by
  by_cases hm2 : m=2
  · subst m
    filter_upwards [hilbert_gh_eventually hp (Or.inr rfl),scalar_gh_eventually hp] with j hH hL
    exact ⟨hH,hilbert_whole_of_subset hH,fun _ => ⟨hL,scalar_whole_of_subset hL⟩⟩
  · filter_upwards [hilbert_gh_eventually hp hm] with j hH
    exact ⟨hH,hilbert_whole_of_subset hH,fun h => (hm2 h).elim⟩

theorem source_closed_families {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ClosedFamiliesResult.{u,v,w} p m Closed.hilbertGHLowerConstant
      (L1ClosedEndpointTransfer.ghConstant L1FiniteDistortion.obstructionConstant) := by
  refine ⟨gFamily p m,hFamily p m,dG p m,dH p m,projection p m,finiteSet p m,error,
    gPath p m,hPath p m,?_⟩
  dsimp only
  simp only [gGH_equals,hGH_equals]
  exact ⟨geometry_at hp hm,projection_meridian p m,projection_approximates hp hm,
    error_tendsto,delta_bounds hp hm,deltaG_tendsto hp hm,deltaH_tendsto hp hm,
    finite_sets hp hm,diameterRatio_tendsto hp hm,gh_bounds_eventually hp hm⟩

theorem source_theorem_1_2 : FullClosedResult.{u,v,w} := by
  refine ⟨Closed.hilbertGHLowerConstant,
    L1ClosedEndpointTransfer.ghConstant L1FiniteDistortion.obstructionConstant,
    Closed.hilbertGHLowerConstant_pos,
    L1ClosedEndpointTransfer.ghConstant_pos L1FiniteDistortion.obstructionConstant_pos,?_,?_⟩
  · intro d hd
    refine ⟨d-4,by omega,by omega,by omega,source_closed_families (by omega) (Or.inl rfl)⟩
  · intro d hd
    refine ⟨d-6,by omega,by omega,by omega,source_closed_families (by omega) (Or.inr rfl)⟩

def volumeLConstant (p m : ℕ) : ℝ :=
  L1ClosedEndpointTransfer.closedConstant L1FiniteDistortion.obstructionConstant/
    (Closed.volumeLogDenominator p m)^((1 : ℝ)/4)

theorem volumeLConstant_pos (p m : ℕ) : 0 < volumeLConstant p m :=
  div_pos (L1ClosedEndpointTransfer.closedConstant_pos L1FiniteDistortion.obstructionConstant_pos)
    (Real.rpow_pos_of_pos (Closed.volumeLogDenominator_pos p m) _)

theorem source_volume_examples {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∃ v0 : ℝ,0 < v0 ∧ v0 ≤ 1 ∧ ∀ volume : ℝ,0 < volume → volume < v0 →
      VolumeExample.{u,v,w} p m (Closed.hilbertVolumeLowerConstant p m)
        (volumeLConstant p m) volume := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (raw_bounds_eventually.{u,v,w} hp hm)
  obtain ⟨v0,hv0,hv01,hselect⟩ := Compact.normalizedUnitBallVolume_parameter_selection hp hm (N+2)
  refine ⟨v0,hv0,hv01,?_⟩
  intro volume hv hvsmall
  obtain ⟨n,hn,hnN,hlog,hvol⟩ := hselect volume hv hvsmall
  let j : ℕ := n-2
  have hidx : index j=n := by unfold index j;omega
  have hjN : N ≤ j := by unfold j;omega
  have hraw := hN j hjN
  have hgeom := geometry_at hp hm j
  refine ⟨gFamily p m j,dG p m j,gPath p m j,hgeom.1,hgeom.2.2.1,?_,?_,?_⟩
  · intro o
    rw [volume_agrees]
    have hvol' : 2*volume ≤ Compact.normalizedUnitBallVolume p m (cap j) (cap_pos j) o := by
      simpa only [cap,hidx] using hvol o
    linarith only [hvol',hv]
  · intro 𝕜 H _ _ _ f D a hD ha hmap
    have hbound := hraw.1 𝕜 H (fun x => f ⟨x.val,Set.mem_univ _⟩) D a hD ha
      (fun x y => hmap ⟨x.val,Set.mem_univ _⟩ ⟨y.val,Set.mem_univ _⟩)
    rw [hidx] at hbound
    exact Closed.lower_bound_in_volume (p:=p) (m:=m) hv (hvsmall.le.trans hv01)
      (by norm_num : (0 : ℝ) ≤ 1/4) Closed.hilbertLowerConstant_pos hlog hbound
  · intro hm2
    subst m
    intro Ω _ μ f D a hD ha hmap
    have hbound := hraw.2 rfl Ω μ (fun x => f ⟨x.val,Set.mem_univ _⟩) D a hD ha
      (fun x y => hmap ⟨x.val,Set.mem_univ _⟩ ⟨y.val,Set.mem_univ _⟩)
    rw [hidx] at hbound
    exact Closed.lower_bound_in_volume (p:=p) (m:=2) hv (hvsmall.le.trans hv01)
      (by norm_num : (0 : ℝ) ≤ 1/4)
      (L1ClosedEndpointTransfer.closedConstant_pos L1FiniteDistortion.obstructionConstant_pos) hlog hbound

theorem source_corollary_5_3 : FullVolumeResult.{u,v,w} := by
  constructor
  · intro d hd
    let p := d-4
    have hp : 9 ≤ p := by unfold p;omega
    obtain ⟨v0,hv0,hv01,hvol⟩ := source_volume_examples.{u,v,w} hp (Or.inl rfl)
    exact ⟨p,hp,by unfold p;omega,Closed.hilbertVolumeLowerConstant p 1,volumeLConstant p 1,
      v0,Closed.hilbertVolumeLowerConstant_pos p 1,volumeLConstant_pos p 1,hv0,hv01,hvol⟩
  · intro d hd
    let p := d-6
    have hp : 9 ≤ p := by unfold p;omega
    obtain ⟨v0,hv0,hv01,hvol⟩ := source_volume_examples.{u,v,w} hp (Or.inr rfl)
    exact ⟨p,hp,by unfold p;omega,Closed.hilbertVolumeLowerConstant p 2,volumeLConstant p 2,
      v0,Closed.hilbertVolumeLowerConstant_pos p 2,volumeLConstant_pos p 2,hv0,hv01,hvol⟩

end
end RicciVerification.ClosedMainSubmission

#print axioms RicciVerification.ClosedMainSubmission.hilbert_whole_of_subset
#print axioms RicciVerification.ClosedMainSubmission.scalar_whole_of_subset
#print axioms RicciVerification.ClosedMainSubmission.hilbert_raw_eventually
#print axioms RicciVerification.ClosedMainSubmission.scalar_raw_eventually
#print axioms RicciVerification.ClosedMainSubmission.raw_bounds_eventually
#print axioms RicciVerification.ClosedMainSubmission.hilbert_gh_eventually
#print axioms RicciVerification.ClosedMainSubmission.scalar_gh_eventually
#print axioms RicciVerification.ClosedMainSubmission.gh_bounds_eventually
#print axioms RicciVerification.ClosedMainSubmission.source_closed_families
#print axioms RicciVerification.ClosedMainSubmission.source_theorem_1_2
#print axioms RicciVerification.ClosedMainSubmission.volumeLConstant
#print axioms RicciVerification.ClosedMainSubmission.volumeLConstant_pos
#print axioms RicciVerification.ClosedMainSubmission.source_volume_examples
#print axioms RicciVerification.ClosedMainSubmission.source_corollary_5_3
