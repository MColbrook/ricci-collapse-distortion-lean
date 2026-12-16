module

public import RicciVerification.H3ForwardBoundaryRigidity
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A genuine second horizontal essential-boundary point through every first.

Primary Codex AI authored this topological/propagation argument. A punctured
horizontal parameter plane is the actual real product R x R minus zero,
not an asserted manifold identification. Its connectedness is the canonical
punctured real vector-space theorem. The actual horizontal exponential map
is continuous. If its puncture avoided the essential boundary, the two open
disjoint essential phases would separate that connected parameter plane.
It must therefore have just one phase. The actual opposed unit-X endpoints
then force their center into that phase by the already proved forward
propagation, contradicting the center's actual restricted-support boundary.

The actual nested-AE four-pointed flags for BOTH phases remain explicit inputs.
They are supplied by the separately authored actual pointed/zero-defect
assemblies. No boundary-line existence, ambient phase coverage, ordinary
convexity, boundary plane or classification is assumed. The conclusion is an
actual nonzero horizontal direction with a second boundary point; whole-line
closure is the separate rigidity theorem under construction.

Canonical punctured-space connectedness and connected separation retain the
pinned Mathlib Analysis.Normed.Module.Connected / Topology.Connected.Basic
original Apache 2.0 attribution: Sebastien Gouezel (2023) for punctured-space
connectedness, and Johannes Hoelzl, Mario Carneiro and Yury Kudryashov (2017)
for connected separation. Their exact notices remain in the pinned dependency. Support, product-Haar and finite-dimensional interfaces
retain their original contributors and notices. Imported owned derivations
and AI authorship remain recorded in their files. This source is AI-authored;
independent source reviews and native acceptance are distinct evidence.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3BoundaryHorizontalNeighbor
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3PointDirectionLineCoordinates
  H3ForwardBoundaryRigidity EssentialPhase

/-- An essential interior is contained in its actual support under full support. -/
theorem phaseInterior_subset_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (F : Set X) (hF : MeasurableSet F) :
    phaseInterior μ F⊆phaseSupport μ F := by
  intro x hx
  have hc : x∈phaseSupport μ F ∪ phaseSupport μ Fᶜ := by
    rw [phaseSupport_union_compl μ F hF.nullMeasurableSet,Measure.support_eq_univ]
    exact mem_univ x
  exact hc.resolve_right hx

/-- Connectedness of the ACTUAL punctured parameter plane forces one phase;
no global or AE ambient coverage is used. -/
theorem punctured_plane_one_phase
    (F : Set CoordinatePoint) (p : CoordinatePoint)
    (hD : Disjoint (phaseInterior (volume : Measure CoordinatePoint) F)
      (phaseInterior (volume : Measure CoordinatePoint) Fᶜ))
    (hcover : ∀v : Horizontal,v≠0 →
      H3CoordinateIdentification.rightFlow v 1 p∈phaseInterior volume F ∪ phaseInterior volume Fᶜ) :
    (∀v : Horizontal,v≠0 → H3CoordinateIdentification.rightFlow v 1 p∈phaseInterior volume F) ∨
      (∀v : Horizontal,v≠0 → H3CoordinateIdentification.rightFlow v 1 p∈phaseInterior volume Fᶜ) := by
  let f : Horizontal→CoordinatePoint := fun v => H3CoordinateIdentification.rightFlow v 1 p
  have hf : Continuous f := by
    have hi : Continuous (fun v : Horizontal => ((v,(1 : ℝ)),p)) := by fun_prop
    exact H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hi
  have hrank : 1<Module.rank ℝ Horizontal := by
    rw [←Module.finrank_eq_rank]
    norm_num [Horizontal,Module.finrank_prod,Module.finrank_self]
  have hs : IsPreconnected ({0}ᶜ : Set Horizontal) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : Horizontal)).isPreconnected
  have hU : IsOpen (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) F) :=
    (phaseInterior_isOpen volume F).preimage hf
  have hV : IsOpen (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) Fᶜ) :=
    (phaseInterior_isOpen volume Fᶜ).preimage hf
  have hd : Disjoint (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) F)
      (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) Fᶜ) := by
    apply Set.disjoint_left.mpr
    intro v hu hv
    exact Set.disjoint_left.mp hD hu hv
  have hc : ({0}ᶜ : Set Horizontal)⊆
      (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) F) ∪
        (f ⁻¹' phaseInterior (volume : Measure CoordinatePoint) Fᶜ) := by
    intro v hv
    exact hcover v (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hv)
  rcases hs.subset_or_subset hU hV hd hc with h|h
  · exact Or.inl (fun v hv => h (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hv))
  · exact Or.inr (fun v hv => h (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hv))

/-- Actual physical X-axis flow through p, including its central coordinate. -/
theorem unit_axis_flow_linePoint (p : CoordinatePoint) (delta : ℝ) :
    H3CoordinateIdentification.rightFlow (delta,0) 1 p=
      linePoint (lineParameters p ((1 : ℝ),0)) (p.1.1+delta) := by
  ext <;> simp [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,linePoint,lineParameters] <;> ring

/-- The punctured plane cannot be homogeneous in either essential phase at a
boundary center. The two unit-X endpoints suffice for the contradiction. -/
theorem boundary_excludes_homogeneous_punctured_plane
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (p : CoordinatePoint) (hp : p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (hall : ∀v : Horizontal,v≠0 →
      H3CoordinateIdentification.rightFlow v 1 p∈phaseInterior (volume : Measure CoordinatePoint) F) :
    False := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure CoordinatePoint) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure ℝ)
  have hminus := hall (-1,0) (by norm_num : ((-1 : ℝ),0)≠(0 : Horizontal))
  have hplus := hall (1,0) (by norm_num : ((1 : ℝ),0)≠(0 : Horizontal))
  rw [unit_axis_flow_linePoint] at hminus hplus
  have hsupport := phaseInterior_subset_support volume F hF hminus
  have hmid := forward_segment_of_phaseInterior F hF hflags
    (lineParameters p ((1 : ℝ),0)) (p.1.1+ -1) p.1.1 (p.1.1+1)
      (by linarith) (by linarith) hsupport hplus
  rw [linePoint_lineParameters] at hmid
  exact hmid hp.2

/-- A nonzero direction changes the actual horizontal coordinates at time one. -/
theorem rightFlow_one_ne_of_ne_zero (p : CoordinatePoint) (v : Horizontal) (hv : v≠0) :
    H3CoordinateIdentification.rightFlow v 1 p≠p := by
  intro he
  apply hv
  change v=((0 : ℝ),(0 : ℝ))
  have hx := congrArg (fun q : CoordinatePoint => q.1.1) he
  have hy := congrArg (fun q : CoordinatePoint => q.1.2) he
  simp only [H3CoordinateIdentification.rightFlow,one_smul,pointCoordinates_horizontalExp,
    coordinateMul] at hx hy
  exact Prod.ext (by linarith) (by linarith)

/-- Every actual boundary point has an ACTUAL distinct horizontal boundary
neighbor. This does not assume that the whole joining line is boundary. -/
theorem exists_boundary_horizontal_neighbor
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (hflagsC : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags Fᶜ x v w)
    (p : CoordinatePoint) (hp : p∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∃v : Horizontal,v≠0 ∧ H3CoordinateIdentification.rightFlow v 1 p∈
      phaseBoundary (volume : Measure CoordinatePoint) F := by
  classical
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure CoordinatePoint) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure ℝ)
  by_contra hn
  have hcover : ∀v : Horizontal,v≠0 →
      H3CoordinateIdentification.rightFlow v 1 p∈phaseInterior volume F ∪ phaseInterior volume Fᶜ := by
    intro v hv
    rw [←compl_phaseBoundary]
    exact fun h => hn ⟨v,hv,h⟩
  rcases punctured_plane_one_phase F p
    (phaseInteriors_disjoint_of_isOpenPosMeasure volume F hF) hcover with h|hc
  · exact boundary_excludes_homogeneous_punctured_plane F hF hflags p hp h
  · have hpC : p∈phaseBoundary (volume : Measure CoordinatePoint) Fᶜ := by
      change p∈phaseSupport volume Fᶜ ∩ phaseSupport volume Fᶜᶜ
      exact ⟨hp.2,by simpa only [compl_compl] using hp.1⟩
    exact boundary_excludes_homogeneous_punctured_plane Fᶜ hF.compl hflagsC p hpC hc

end
end RicciVerification.H3BoundaryHorizontalNeighbor

#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.phaseInterior_subset_support
#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.punctured_plane_one_phase
#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.unit_axis_flow_linePoint
#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.boundary_excludes_homogeneous_punctured_plane
#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.rightFlow_one_ne_of_ne_zero
#print axioms RicciVerification.H3BoundaryHorizontalNeighbor.exists_boundary_horizontal_neighbor
