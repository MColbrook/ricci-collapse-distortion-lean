module

public import RicciVerification.L1SelectedGraphProfile
public import RicciVerification.L1WhitneyBoundaryMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual regional stopping-radius and graph/error profile budget.
Author: primary Codex AI. Reuses separately credited actual finite minimum,
regional root geometry, original signed-crossing regularity, selected-frame
graph profiles, disagreement incidences and disjoint variable-radius packing.
Canonical finite minima, powers, casts, norm order and kernel arithmetic retain
pinned Lean/Mathlib Apache2 notices. No native trust supports the constants.
Every stopping radius is positive from literal active node radii, and its
cap is derived by evaluating the actual minimum at the attained top. Actual
selected boundary balls therefore have a paid fifth-power mass under the
ORIGINAL explicit horizon (2*Ldom+2)*Rtop<=N. Genuine band endpoints lie in
an enlarged root ball. The final regional cut estimate is conditional only
on the displayed actual graph-phase disagreement cover; the selected-model
phase localization supplier must derive that cover. Total region-top mass
and the arbitrary-cut NY theorem are not asserted here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1RegionalWhitneyBudget
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentStoppingDistance L1CommonRegionCellGeometry L1CoherentRegionAncestors
open L1RegionalGraph L1WhitneyBoundaryMass L1GraphPhaseLocalization
open L1ScaleBandBoundaryCover L1BandProfileBounds L1WordBallOverlap
open L1HierarchyProfileCover L1LocalTranslatedGraphProfile L1GraphErrorIncidence
open L1RegionalBandOverlap L1RegionalErrorProfile L1SelectedGraphProfile
open L1SelectedPivotGraph L1AxisRegularity L1ResolvedBoundaryGraph L1GraphLeftTranslation
open L1ResolvedBoundaryConeFree
attribute [local instance] Classical.propDecidable

theorem stoppingDistance_min_radius (nodes : Finset CellTag) (hne : nodes.Nonempty)
    (D : ℕ) (hactive : ∀v∈nodes,D≤ innerRadius v.1) (q : Point 2) :
    D≤stoppingDistance nodes q := by
  obtain ⟨v,hv,he⟩ := stoppingDistance_attains nodes hne q
  rw [he]
  have h := hactive v hv
  unfold nodeCost
  omega

theorem radiusKappa_pos_from_active (nodes : Finset CellTag) (hne : nodes.Nonempty)
    (kappa : ℕ) (hkappa : 1≤kappa) (hactive : ∀v∈nodes,kappa≤ innerRadius v.1)
    (q : Point 2) : 1≤radiusKappa kappa nodes q := by
  have hd := stoppingDistance_min_radius nodes hne kappa hactive q
  unfold radiusKappa
  exact (Nat.le_div_iff_mul_le (by omega : 0<kappa)).mpr (by simpa using hd)

theorem regional_radius_cap (F : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa Ldom : ℕ) (q : Point 2) (hq : q∈leftWordBall top.2 (Ldom*innerRadius top.1)) :
    radiusKappa kappa (coherentRegion F T Continue top) q+1≤(Ldom+2)*innerRadius top.1 := by
  have hd := stoppingDistance_le_cost (coherentRegion F T Continue top) q top
    (region_contains_root F T Continue top htop)
  have hword := (wordDistance_le_iff top.2 q _).mpr hq
  rw [wordDistance_symm top.2 q] at hword
  have hdiv : radiusKappa kappa (coherentRegion F T Continue top) q≤
      stoppingDistance (coherentRegion F T Continue top) q := Nat.div_le_self _ _
  have hr := innerRadius_pos top.1
  unfold nodeCost at hd
  nlinarith only [hd,hword,hdiv,hr]

theorem regional_selected_boundary_mass
    {A F : Finset (Point 2)} {C N T Ldom kappa : ℕ}
    (hreg : SourceRegularThrough A C N) (hLdom : 1≤Ldom)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (hN : (2*Ldom+2)*innerRadius top.1≤N) (Q : Finset (Point 2))
    (hQ : Q⊆regionalBoundary A top Ldom)
    (hsep : ∀p∈Q,∀q∈Q,p≠q →
      ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
        radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    (∑q∈Q,((radiusKappa kappa (coherentRegion F T Continue top) q+1 : ℕ) : ℝ)^5)≤
      (C : ℝ)^10*((2*Ldom+2 : ℕ) : ℝ)^5*(innerRadius top.1 : ℝ)^5 := by
  let radius := radiusKappa kappa (coherentRegion F T Continue top)
  have hsize : Ldom*innerRadius top.1+(Ldom+2)*innerRadius top.1=(2*Ldom+2)*innerRadius top.1 := by ring
  have hcenters (q : Point 2) (hq : q∈Q) : q∈leftWordBall top.2 (Ldom*innerRadius top.1) :=
    ((mem_regionalBoundary A top Ldom q).mp (hQ hq)).2.1
  have hcap (q : Point 2) (hq : q∈Q) : radius q+1≤(Ldom+2)*innerRadius top.1 :=
    regional_radius_cap F T Continue top htop kappa Ldom q (hcenters q hq)
  have hcross (q : Point 2) (hq : q∈Q) : q∈A ∧ ∃step : Letter 2,q*step.value∉A := by
    have h := (mem_regionalBoundary A top Ldom q).mp (hQ hq)
    exact ⟨h.1,h.2.2⟩
  have hR : 1≤Ldom*innerRadius top.1 := by have hr := innerRadius_pos top.1;nlinarith
  have hm := sourceRegularThrough_variable_boundary_mass hreg top.2 radius hR
    (by rw [hsize];exact hN) hcenters hcap hcross hsep
  rw [hsize] at hm
  have hr : (∑q∈Q,((radius q+1 : ℕ) : ℝ)^5)≤
      (C : ℝ)^10*(((2*Ldom+2)*innerRadius top.1 : ℕ) : ℝ)^5 := by exact_mod_cast hm
  simpa only [Nat.cast_mul,mul_pow,mul_assoc] using hr

theorem regional_band_endpoints (F : Finset (Point 2)) (T H k : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion F T Continue top) (hband : InBand v.1 k)
    (x : Point 2) (hx : x∈leftWordBall v.2 (H*innerRadius v.1)) :
    x∈leftWordBall top.2 ((H+15)*innerRadius top.1) ∧
      x*central 2 (k : ℤ)∈leftWordBall top.2 ((H+15)*innerRadius top.1) := by
  have hroot := region_neighborhood_containment F T H Continue top v hv hx
  have hxWord := (wordDistance_le_iff top.2 x _).mpr hroot
  have hcentral : wordDistance x (x*central 2 (k : ℤ))≤8*innerRadius v.1+2 := by
    apply (wordDistance_le_iff x _ _).mpr
    apply (mem_leftWordBall x _).mpr
    simpa only [inv_mul_cancel_left] using central_nat_mem_wordBall (0 : Fin 2) k (innerRadius v.1) hband.2
  have hr := (region_node_bounds F T Continue top v hv).1
  have hR := innerRadius_pos top.1
  have ht := wordDistance_triangle top.2 x (x*central 2 (k : ℤ))
  constructor <;> apply (wordDistance_le_iff top.2 _ _).mp <;>
    nlinarith only [hxWord,hcentral,hr,hR,ht]

def regionalProfileConstant (C H E Ldom : ℕ) : ℝ :=
  (overlapConstant H : ℝ)*(4*(12 : ℝ)^5*graphPerimeterConstant*(H+5 : ℕ)^5+
    972*(E : ℝ)^6*(C : ℝ)^10*(2*Ldom+2 : ℕ)^5)

theorem regional_cut_profile_paid
    {A F : Finset (Point 2)} {C N T H E Ldom kappa K : ℕ}
    (hreg : SourceRegularThrough A C N) (hLdom : 1≤Ldom)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa) (hE : 1≤E)
    (hactive : ∀v∈coherentRegion F T Continue top,kappa≤ innerRadius v.1)
    (hN : (2*Ldom+2)*innerRadius top.1≤N)
    (f : HeisenbergPoint 1 → ℝ → ℝ) (hf : FullPolygonSlope (3/4 : ℝ) f)
    (side : Bool) (e : Equiv.Perm (Fin 2)) (upper : Bool)
    (Q : Finset (Point 2)) (hQ : Q⊆regionalBoundary A top Ldom)
    (hsep : ∀p∈Q,∀q∈Q,p≠q →
      ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
        radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<boundaryPairGauge p q)
    (hcover : ∀x∈leftWordBall top.2 ((H+15)*innerRadius top.1),
      ¬(x∈A ↔ orientedGraphPhase upper (latticeGraph f) (axisEquiv side e x)) →
        ∃q∈Q,x∈leftWordBall q (E*(radiusKappa kappa (coherentRegion F T Continue top) q+1))) :
    ‖∑v∈coherentRegion F T Continue top,bandVector A H v K‖≤
      regionalProfileConstant C H E Ldom*(innerRadius top.1 : ℝ)^5 := by
  let nodes := coherentRegion F T Continue top
  have hnodes : nodes⊆hierarchyNodes F T := fun v hv => (Finset.mem_filter.mp hv).1
  have hne : nodes.Nonempty := ⟨top,region_contains_root F T Continue top htop⟩
  have hradius (q : Point 2) (_hq : q∈Q) : 1≤radiusKappa kappa nodes q :=
    radiusKappa_pos_from_active nodes hne kappa (by omega) hactive q
  have hstart (v : CellTag) (hv : v∈nodes) (k : ℕ) (hb : InBand v.1 k)
      (x : Point 2) (hx : x∈leftWordBall v.2 (H*innerRadius v.1)) :
      x∈leftWordBall top.2 ((H+15)*innerRadius top.1) :=
    (regional_band_endpoints F T H k Continue top v hv hb x hx).1
  have hend (v : CellTag) (hv : v∈nodes) (k : ℕ) (hb : InBand v.1 k)
      (x : Point 2) (hx : x∈leftWordBall v.2 (H*innerRadius v.1)) :
      x*central 2 (k : ℤ)∈leftWordBall top.2 ((H+15)*innerRadius top.1) :=
    (regional_band_endpoints F T H k Continue top v hv hb x hx).2
  have hcomp := actual_cut_regional_phase_comparison A F T H E kappa K nodes hnodes hkappa hE
    (fun p => orientedGraphPhase upper (latticeGraph f) (axisEquiv side e p)) Q hradius
    (fun v hv k hb x hx => hcover x (hstart v hv k hb x hx))
    (fun v hv k hb x hx => hcover (x*central 2 (k : ℤ)) (hend v hv k hb x hx))
  have hg0 := selected_regional_graph_bound (by norm_num : (0 : ℝ)≤3/4)
    (by norm_num : (3/4 : ℝ)<1) f hf side e upper F T H K Continue top
  have hg : ‖∑v∈nodes,bandPhaseVector
      (fun p => orientedGraphPhase upper (latticeGraph f) (axisEquiv side e p)) H v K‖≤
      (overlapConstant H : ℝ)*4*(12 : ℝ)^5*graphPerimeterConstant*
        ((H+5 : ℕ) : ℝ)^5*(innerRadius top.1 : ℝ)^5 :=
    hg0.trans_eq (by push_cast <;> ring)
  have hm := regional_selected_boundary_mass hreg hLdom Continue top htop hN Q hQ hsep
  have he := mul_le_mul_of_nonneg_left hm
    (by positivity : 0≤(overlapConstant H : ℝ)*972*(E : ℝ)^6)
  have hbound := hcomp.trans (add_le_add hg he)
  exact hbound.trans_eq (by unfold regionalProfileConstant;ring)

end
end RicciVerification.L1RegionalWhitneyBudget

#print axioms RicciVerification.L1RegionalWhitneyBudget.stoppingDistance_min_radius
#print axioms RicciVerification.L1RegionalWhitneyBudget.radiusKappa_pos_from_active
#print axioms RicciVerification.L1RegionalWhitneyBudget.regional_radius_cap
#print axioms RicciVerification.L1RegionalWhitneyBudget.regional_selected_boundary_mass
#print axioms RicciVerification.L1RegionalWhitneyBudget.regional_band_endpoints
#print axioms RicciVerification.L1RegionalWhitneyBudget.regionalProfileConstant
#print axioms RicciVerification.L1RegionalWhitneyBudget.regional_cut_profile_paid
