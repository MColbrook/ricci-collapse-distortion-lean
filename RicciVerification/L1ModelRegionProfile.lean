module

public import RicciVerification.L1SelectedPivotPhaseLocalization
public import RicciVerification.L1CriticalRegionProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Model-to-profile regional estimate with the actual graph error fully paid.
Author: primary Codex AI. Reuses the independently credited selected-pivot
regional model/graph/phase bridge, exact original critical hierarchy, and
actual graph/Whitney profile budget. Pinned canonical finite membership,
source casts and kernel arithmetic retain Lean/Mathlib Apache2 notices.
The data are literal normalized vertical finite models with their actual
wide errors, coefficient coherence and minimum-scale guards. An attained
root in an actual inside-crossing boundary set supplies its own original
crossing. The selected graph, both anchor phases, original skeleton,
disagreement cover, all stopping-radius positivity/caps and fifth-power
error mass are DERIVED. The local region estimate holds for every finiteK,
retaining the ORIGINAL explicit horizon418*Rtop<=N. There is no graph,
disagreement-cover, stop-cost, region-profile or NY conclusion premise.
Summing actual region-top costs still requires the concrete stopping budget.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1ModelRegionProfile
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentRegionAncestors L1CommonRegionCellGeometry HeisenbergWideModelFamily
open L1RegionalGraph L1RegionalWhitneyBudget L1GraphPhaseLocalization
open L1SelectedPivotGraph L1SelectedPivotPhaseLocalization L1GraphLeftTranslation
open L1BandProfileBounds L1CriticalRegionProfile L1ResolvedBoundaryGraph
attribute [local instance] Classical.propDecidable

def modelRegionProfileConstant (C : ℕ) : ℝ := regionalProfileConstant C 15 28672 208

theorem modelRegionProfileConstant_pos (C : ℕ) : 0<modelRegionProfileConstant C := by
  unfold modelRegionProfileConstant regionalProfileConstant L1WordBallOverlap.overlapConstant graphPerimeterConstant
  positivity

theorem attained_root_crossing (F : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (A : Finset (Point 2)) (hF : ∀p∈F,p∈A ∧ ∃step : Letter 2,p*step.value∉A) :
    top.2∈A ∧ ∃step : Letter 2,top.2*step.value∉A := by
  have hroot := region_contains_root F T Continue top htop
  have hnode := (Finset.mem_filter.mp hroot).1
  have hnet := ((mem_hierarchyNodes F T top.1 top.2).mp hnode).2
  exact hF top.2 (innerNet_subset F top.1 hnet)

theorem actual_models_regional_profile_bound
    (A F : Finset (Point 2)) (C N T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (hF : ∀p∈F,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (kappa D W : ℕ) (hkappa : 57877≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : 209≤W)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (hreg : SourceRegularThrough A C N) (hN : 418*innerRadius top.1≤N)
    (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (hsmall : (C : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (models : CellTag → AffineModel)
    (hmodels : RegionalModelData A (coherentRegion F T Continue top) top W epsilon models)
    (K : ℕ) :
    ‖∑v∈coherentRegion F T Continue top,bandVector A 15 v K‖≤
      modelRegionProfileConstant C*(innerRadius top.1 : ℝ)^5 := by
  obtain ⟨ha,step,hout⟩ := attained_root_crossing F T Continue top htop A hF
  have hRN : innerRadius top.1≤N := by nlinarith only [hN]
  obtain ⟨side,j,Q,f,_hpivot,hQ,_hne,hsep,_hreg',_hglobal,_hlocal,hfull,
      _hslope,_hper,_hinterp,hcover⟩ :=
    exists_selected_graph_disagreement_cover A F C N T Continue top htop kappa D W 208 30
      (by omega) hD hW hWdom (by omega) (by omega) hactive hreg hRN
      step ha hout epsilon hepsilon hsmall models hmodels
  have hactive' (v : CellTag) (hv : v∈coherentRegion F T Continue top) :
      kappa≤ innerRadius v.1 := by have hr := hactive v hv;omega
  exact regional_cut_profile_paid hreg (by omega : 1≤208) Continue top htop
    (by norm_num at hkappa ⊢;exact hkappa) (by omega : 1≤28672) hactive' hN f hfull
    side (Equiv.swap (1 : Fin 2) j)
    (phaseOrientation ((axisModel side (Equiv.swap (1 : Fin 2) j) (models top)).alpha 1)) Q hQ hsep hcover

end
end RicciVerification.L1ModelRegionProfile

#print axioms RicciVerification.L1ModelRegionProfile.modelRegionProfileConstant
#print axioms RicciVerification.L1ModelRegionProfile.modelRegionProfileConstant_pos
#print axioms RicciVerification.L1ModelRegionProfile.attained_root_crossing
#print axioms RicciVerification.L1ModelRegionProfile.actual_models_regional_profile_bound
