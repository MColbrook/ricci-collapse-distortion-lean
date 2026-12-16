module

public import RicciVerification.L1SelectedPivotGraph
public import RicciVerification.L1VerticalModelPhaseAnchors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual selected-frame phases and original-coordinate disagreement cover.

Author: source_inventory Codex AI, exclusively authorized for this new leaf
and excluded from independent body review. This author's selected-pivot,
regional/common-cell/ancestor, affine phase and earlier shared NY/CK planning
contributions are disclosed. Root retains authorship of GraphPhaseLocalization
and VerticalModelPhaseAnchors; Reuse retains the actual graph, axis-regularity
and real-axis symmetry suppliers. Pinned Lean/Mathlib finite-set, group,
Boolean, absolute-value and ordered-ring APIs retain their Apache 2.0 notices
and original contributors. No canonical implementation is copied or altered.

A literal inside crossing at the ORIGINAL root, original regularity and the
SAME finite root-model error derive both actual anchor phases after the
selected integral axis map. The sign of the selected coefficient determines
the graph orientation; neither sign is discarded. For points in the actual
root ball H*R, all intermediate column crossings lie in (6H+16)*R. They
therefore belong to the mapped ORIGINAL boundary set when 6H+16<=Ldom.
The stability balls fit the actual image of modelRegion W when
6H+17<=W. No image of a model box is identified with a canonical box.

Actual graph tracking then places each disagreement point in an ORIGINAL
word ball centered at an ORIGINAL skeleton point, with radius
28672*(radiusKappa(q)+1). Both the skeleton and its radius are pulled back
through the genuine group equivalence, which fixes the actual central
elements. No chosen-net, cell or stopping-label equivariance is assumed.
The final theorem constructs the selected frame and graph from the regional
model data; opposite anchors and the desired disagreement cover are not
premises. The explicit root-crossing hypothesis is necessary because an
abstract region root is not automatically an inside crossing.

The result is still conditional on actual successful vertical regional
models, component coherence, the original horizon, minimum radius and
scalar error guards. It does not derive those data for every region,
bound angular stops, assert cut/graph equality or complete a corona/NY
argument. Focused native checks, if authorized, concern this new changed
leaf with cached imports only; no full audit or Comparator is claimed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1SelectedPivotPhaseLocalization
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1AxisRegularity
open L1CoherentStoppingHierarchy L1CoherentStoppingDistance L1CommonRegionCellGeometry
open L1RegionalGraph HeisenbergWideModelFamily L1SelectedPivotGraph
open L1ResolvedBoundaryConeFree L1ResolvedBoundaryGraph L1PolygonConeGraphExtension
open L1GraphPhaseLocalization L1VerticalModelPhaseAnchors
open L1MacroscopicChargePacking L1BoundaryNetMass HilbertVertical
attribute [local instance] Classical.propDecidable

def phaseOrientation (c : ℝ) : Bool := decide (0<c)

theorem phaseOrientation_true (c : ℝ) : phaseOrientation c=true ↔ 0<c := by
  simp only [phaseOrientation,decide_eq_true_eq]

theorem phaseOrientation_false (c : ℝ) (hc : c≠0) :
    phaseOrientation c=false ↔ c<0 := by
  rw [phaseOrientation,decide_eq_false_iff_not]
  exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hc,fun h => not_lt_of_ge h.le⟩

theorem axis_vertical_unit (side : Bool) (e : Equiv.Perm (Fin 2))
    (m : AffineModel) (hm : VerticalUnitModel m) :
    VerticalUnitModel (axisModel side e m) := by
  refine ⟨hm.1,?_⟩
  have ha := _root_.Equiv.sum_comp e (fun i => |m.alpha i|)
  have hb := _root_.Equiv.sum_comp e (fun i => |m.beta i|)
  cases side
  · simpa only [axisModel,Bool.false_eq_true,ite_false] using
      (congrArg₂ (fun a b : ℝ => a+b) ha hb).trans hm.2
  · simpa only [axisModel,ite_true,abs_neg,add_comm] using
      (congrArg₂ (fun a b : ℝ => a+b) hb ha).trans
        (by simpa only [add_comm] using hm.2)

theorem word_ball_subset_modelRegion (a : Point 2) {R K W : ℕ}
    (hR : 1≤R) (hKW : K≤W) (hW : 1≤W) :
    leftWordBall a (K*R)⊆modelRegion W a R := by
  have hWR : 1≤W*R := by nlinarith only [hR,hW]
  intro p hp
  apply (source_integer_box_geometry a hWR).1
  exact (mem_leftWordBall a p).mpr
    (wordBall_mono (Nat.mul_le_mul_right R hKW) ((mem_leftWordBall a p).mp hp))

theorem root_error_below_radius
    {A : Finset (Point 2)} {B D R W : ℕ} {epsilon : ℝ}
    (hD : 1≤D) (hDR : D≤R) (hepsilon : 0≤epsilon)
    (hsmall : (B : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (a : Point 2) (m : AffineModel)
    (herr : modelError W A a R m<epsilon*(R : ℝ)^6) :
    B^6*(affineDisagreement A (modelRegion W a R)
      m.alpha m.beta m.gamma m.d).card<R^6 :=
  (model_error_at_floor_scale hD hDR hepsilon hsmall a m herr).trans_le
    (Nat.pow_le_pow_left (Nat.div_le_self R D) 6)

theorem selected_frame_anchors
    {A : Finset (Point 2)} {B N R W H : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (step : Letter 2)
    (ha : a∈A) (hout : a*step.value∉A) (hR : 1≤R) (hRN : R≤N)
    (m : AffineModel) (hm : VerticalUnitModel m)
    (side : Bool) (e : Equiv.Perm (Fin 2))
    (hpivot : (1/4 : ℝ)≤|(axisModel side e m).alpha 1|)
    (hW : 6*H+17≤W)
    (hsmall : B^6*(affineDisagreement A (modelRegion W a R)
      m.alpha m.beta m.gamma m.d).card<R^6)
    (p : Point 2) (hp : p∈leftWordBall a (H*R)) :
    let a' := axisEquiv side e a
    let p' := axisEquiv side e p
    let A' := axisCut side e A
    let upper := phaseOrientation ((axisModel side e m).alpha 1)
    lowAnchor a' H R≤p'.x 1 ∧ p'.x 1≤highAnchor a' H R ∧
      (columnPoint p' (lowAnchor a' H R)∈A' ↔ upper=false) ∧
      (columnPoint p' (highAnchor a' H R)∈A' ↔ upper=true) ∧
      ∀t : ℤ,lowAnchor a' H R≤t → t≤highAnchor a' H R →
        columnPoint p' t∈leftWordBall a' ((6*H+16)*R) := by
  let a' := axisEquiv side e a
  let p' := axisEquiv side e p
  let A' := axisCut side e A
  let m' := axisModel side e m
  let U := modelRegion W a R
  have hreg' := sourceRegularThrough_axisCut side e A B N hreg
  have hcross := (axisCut_inside_crossing_iff side e A a step).mpr ⟨ha,hout⟩
  have hm' := axis_vertical_unit side e m hm
  have hcard : (affineDisagreement A' (transformCut (axisEquiv side e) U)
      m'.alpha m'.beta 0 m'.d).card=
      (affineDisagreement A U m.alpha m.beta m.gamma m.d).card := by
    simpa only [A',m',axisModel,hm.1] using axis_affineDisagreement_card side e A U m hm.1
  have herr : B^6*(affineDisagreement A' (transformCut (axisEquiv side e) U)
      m'.alpha m'.beta 0 m'.d).card<R^6 := by rw [hcard];exact hsmall
  have hTU : leftWordBall a' ((6*H+17)*R)⊆transformCut (axisEquiv side e) U :=
    axis_ball_subset side e a _ U (word_ball_subset_modelRegion a hR hW (by omega))
  have hp' : p'∈leftWordBall a' (H*R) := (axis_ball_mem side e a p _).mpr hp
  have h := regular_model_anchors hreg' a' (axisLetterEquiv side e step)
    hcross.1 hcross.2 hR hRN m'.alpha m'.beta m'.d hm'.2 hpivot H hTU herr p' hp'
  have hne : m'.alpha 1≠0 := by intro hz;rw [hz,abs_zero] at hpivot;norm_num at hpivot
  exact ⟨h.1,h.2.1,h.2.2.1.trans (phaseOrientation_false _ hne).symm,
    h.2.2.2.1.trans (phaseOrientation_true _).symm,h.2.2.2.2⟩

theorem sliceBasePoint_realify (p : Point 2) :
    sliceBasePoint (realify p)=realify (sliceBase p) := rfl

theorem mem_pulled_skeleton (side : Bool) (e : Equiv.Perm (Fin 2))
    (S : Finset (Point 2)) (p : Point 2) :
    p∈transformCut (axisEquiv side e).symm S ↔ axisEquiv side e p∈S := by
  simpa only [MulEquiv.symm_apply_apply] using
    mem_transformCut (axisEquiv side e).symm S (axisEquiv side e p)

/-- Actual tracking of column crossings derives the desired original cover. -/
theorem selected_disagreement_cover
    {A : Finset (Point 2)} {B N R W H Ldom : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (step : Letter 2)
    (ha : a∈A) (hout : a*step.value∉A) (hR : 1≤R) (hRN : R≤N)
    (m : AffineModel) (hm : VerticalUnitModel m)
    (side : Bool) (e : Equiv.Perm (Fin 2))
    (hpivot : (1/4 : ℝ)≤|(axisModel side e m).alpha 1|)
    (hW : 6*H+17≤W) (hLdom : 6*H+16≤Ldom)
    (hsmall : B^6*(affineDisagreement A (modelRegion W a R)
      m.alpha m.beta m.gamma m.d).card<R^6)
    (nodes : Finset CellTag) (kappa : ℕ) (S : Finset (Point 2))
    (f : HeisenbergPoint 1→ℝ→ℝ)
    (htracking : ∀b∈transformCut (axisEquiv side e) (actualBoundaryStarts A a (Ldom*R)),
      ∃q∈S,b∈leftWordBall q (3584*(transportedRadius side e kappa nodes q+1)) ∧
        graphHeightGap f (realify b)≤25088*((transportedRadius side e kappa nodes q : ℝ)+1)) :
    ∀p∈leftWordBall a (H*R),
      ¬(p∈A ↔ orientedGraphPhase (phaseOrientation ((axisModel side e m).alpha 1))
        (fun h y => f (realify h) (y : ℝ)) (axisEquiv side e p)) →
      ∃q∈transformCut (axisEquiv side e).symm S,
        p∈leftWordBall q (28672*(radiusKappa kappa nodes q+1)) := by
  let A' := axisCut side e A
  let a' := axisEquiv side e a
  let upper := phaseOrientation ((axisModel side e m).alpha 1)
  let fg : Point 1→ℤ→ℝ := fun h y => f (realify h) (y : ℝ)
  let T := leftWordBall a' (H*R)
  have hanchors : ∀p∈T,lowAnchor a' H R≤p.x 1 ∧ p.x 1≤highAnchor a' H R ∧
      (slicePoint (sliceBase p) (p.y 1) (lowAnchor a' H R)∈A' ↔ upper=false) ∧
      (slicePoint (sliceBase p) (p.y 1) (highAnchor a' H R)∈A' ↔ upper=true) := by
    intro y hy
    obtain ⟨p,rfl⟩ := (axisEquiv side e).surjective y
    have hp := (axis_ball_mem side e a p _).mp hy
    have h := selected_frame_anchors hreg a step ha hout hR hRN m hm side e hpivot hW hsmall p hp
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have htrack : ∀p∈T,∀b∈boundaryStarts A',sliceBase b=sliceBase p → b.y 1=p.y 1 →
      lowAnchor a' H R≤b.x 1 → b.x 1≤highAnchor a' H R →
        ∃q∈S,b∈leftWordBall q (3584*(transportedRadius side e kappa nodes q+1)) ∧
          |(b.x 1 : ℝ)-fg (sliceBase b) (b.y 1)|≤
            ((25088*(transportedRadius side e kappa nodes q+1) : ℕ) : ℝ) := by
    intro y hy b hb hbase hby hlt hth
    obtain ⟨p,rfl⟩ := (axisEquiv side e).surjective y
    have hp := (axis_ball_mem side e a p _).mp hy
    have h := selected_frame_anchors hreg a step ha hout hR hRN m hm side e hpivot hW hsmall p hp
    have hbcol : b=columnPoint (axisEquiv side e p) (b.x 1) := by
      change b=slicePoint (sliceBase (axisEquiv side e p)) ((axisEquiv side e p).y 1) (b.x 1)
      rw [←hbase,←hby,L1Perimeter.slicePoint_reconstruct]
    have hbBall : b∈leftWordBall a' ((6*H+16)*R) := by
      rw [hbcol]
      exact h.2.2.2.2 _ hlt hth
    let b0 := (axisEquiv side e).symm b
    have hb0Ball : b0∈leftWordBall a (Ldom*R) := by
      apply (axis_ball_mem side e a b0 _).mp
      rw [MulEquiv.apply_symm_apply]
      exact (mem_leftWordBall a' b).mpr (wordBall_mono
        (Nat.mul_le_mul_right R hLdom) ((mem_leftWordBall a' b).mp hbBall))
    obtain ⟨hbA,s,hs⟩ := Finset.mem_filter.mp hb
    obtain ⟨s0,hs0⟩ := (axisLetterEquiv side e).surjective s
    have hb0cross : b0∈A ∧ b0*s0.value∉A := by
      apply (axisCut_inside_crossing_iff side e A b0 s0).mp
      simpa only [b0,MulEquiv.apply_symm_apply,hs0] using And.intro hbA hs
    have hbV : b0∈actualBoundaryStarts A a (Ldom*R) :=
      (mem_actualBoundaryStarts_iff A a b0 _).mpr ⟨hb0cross.1,hb0Ball,s0,hb0cross.2⟩
    have hbV' : b∈transformCut (axisEquiv side e) (actualBoundaryStarts A a (Ldom*R)) := by
      have hmem := (mem_transformCut (axisEquiv side e) (actualBoundaryStarts A a (Ldom*R)) b0).mpr hbV
      simpa only [b0,MulEquiv.apply_symm_apply] using hmem
    obtain ⟨q,hq,hball,hgap⟩ := htracking b hbV'
    refine ⟨q,hq,hball,?_⟩
    have hgap' : |(b.x 1 : ℝ)-fg (sliceBase b) (b.y 1)|≤
        25088*((transportedRadius side e kappa nodes q : ℝ)+1) := by
      rw [graphHeightGap,sliceBasePoint_realify] at hgap
      simpa only [fg,realify] using hgap
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hgap'
  intro p hp hbad
  have hp' : axisEquiv side e p∈T := (axis_ball_mem side e a p _).mpr hp
  have hbad' : ¬(axisEquiv side e p∈A' ↔ orientedGraphPhase upper fg (axisEquiv side e p)) := by
    simpa only [A',axisCut,mem_transformCut] using hbad
  obtain ⟨q,hq,hball⟩ := disagreement_ball_cover A' T fg upper
    (fun _ => lowAnchor a' H R) (fun _ => highAnchor a' H R) S
    (fun q => 3584*(transportedRadius side e kappa nodes q+1))
    (fun q => 25088*(transportedRadius side e kappa nodes q+1))
    hanchors htrack (axisEquiv side e p) hp' hbad'
  let q0 := (axisEquiv side e).symm q
  refine ⟨q0,(mem_pulled_skeleton side e S q0).mpr ?_,?_⟩
  · simpa only [q0,MulEquiv.apply_symm_apply] using hq
  · apply (axis_ball_mem side e q0 p _).mp
    rw [MulEquiv.apply_symm_apply]
    have hr : transportedRadius side e kappa nodes q=radiusKappa kappa nodes q0 := rfl
    simpa only [hr,show 3584*(radiusKappa kappa nodes q0+1)+
      25088*(radiusKappa kappa nodes q0+1)=28672*(radiusKappa kappa nodes q0+1) by ring] using hball

/-- The actual frame, graph, original skeleton and disagreement cover are
constructed from regional data. No anchor or cover is an input. -/
theorem exists_selected_graph_disagreement_cover
    (A F : Finset (Point 2)) (B N T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa D W Ldom H : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : Ldom+1≤W) (hLdom : 32≤Ldom)
    (hcolumn : 6*H+16≤Ldom)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (hreg : SourceRegularThrough A B N) (horizon : innerRadius top.1≤N)
    (step : Letter 2) (ha : top.2∈A) (hout : top.2*step.value∉A)
    (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (hsmall : (B : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (models : CellTag→AffineModel)
    (hmodels : RegionalModelData A (coherentRegion F T Continue top) top W epsilon models) :
    ∃side : Bool,∃j : Fin 2,∃(S : Finset (Point 2))(f : HeisenbergPoint 1→ℝ→ℝ),
      DominantPivot (models top) side j ∧
      let e := Equiv.swap (1 : Fin 2) j
      let A' := axisCut side e A
      let upper := phaseOrientation ((axisModel side e (models top)).alpha 1)
      S⊆regionalBoundary A top Ldom ∧ S.Nonempty ∧
      (∀p∈S,∀q∈S,p≠q →
        ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
          radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
            boundaryPairGauge p q) ∧
      SourceRegularThrough A' B N ∧
      (∀K : ℕ,cutVerticalVector A' K=cutVerticalVector A K) ∧
      (∀(U : Finset (Point 2))(K : ℕ),
        localCutVerticalVector A' (transformCut (axisEquiv side e) U) K=
          localCutVerticalVector A U K) ∧
      FullPolygonSlope (3/4 : ℝ) f ∧
      HasRealPolygonSlope (3/4 : ℝ) (fun h y => f (realify h) (y : ℝ)) ∧
      (∀R : ℕ,1≤R →
        ‖graphVerticalVector (roundedGraph (fun h y => f (realify h) (y : ℝ)))
          ((ballFinset 1 R).product (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖≤
            4*graphPerimeterConstant*(R : ℝ)^5) ∧
      (∀q∈S,f (sliceBasePoint (realify (axisEquiv side e q)))
          ((axisEquiv side e q).y (1 : Fin 2) : ℝ)=
            ((axisEquiv side e q).x (1 : Fin 2) : ℝ)) ∧
      ∀p∈leftWordBall top.2 (H*innerRadius top.1),
        ¬(p∈A ↔ orientedGraphPhase upper
          (fun h y => f (realify h) (y : ℝ)) (axisEquiv side e p)) →
        ∃q∈S,p∈leftWordBall q
          (28672*(radiusKappa kappa (coherentRegion F T Continue top) q+1)) := by
  have hroot := region_contains_root F T Continue top htop
  have hne : (regionalBoundary A top Ldom).Nonempty := by
    refine ⟨top.2,(mem_regionalBoundary A top Ldom top.2).mpr ⟨ha,?_,step,hout⟩⟩
    apply (mem_leftWordBall top.2 top.2).mpr
    simpa only [inv_mul_cancel] using one_mem_wordBall 2 (Ldom*innerRadius top.1)
  obtain ⟨side,j,hpivot,hreg',hglobal,hlocal,S',f,hsub,hne',hsep,_hcone,hinterp,hfull,
      hslope,hper,htracking⟩ :=
    exists_selected_pivot_regional_graph A F B N T Continue top htop kappa D W Ldom
      hkappa hD hW hWdom hLdom hactive hreg horizon epsilon hepsilon hsmall models hmodels hne
  let e := Equiv.swap (1 : Fin 2) j
  let S := transformCut (axisEquiv side e).symm S'
  have hsubS : S⊆regionalBoundary A top Ldom := by
    intro p hp
    exact (mem_transformCut _ _ p).mp
      (hsub ((mem_pulled_skeleton side e S' p).mp hp))
  have hneS : S.Nonempty := by
    obtain ⟨q,hq⟩ := hne'
    refine ⟨(axisEquiv side e).symm q,(mem_pulled_skeleton side e S' _).mpr ?_⟩
    simpa only [MulEquiv.apply_symm_apply] using hq
  have hsepS : ∀p∈S,∀q∈S,p≠q →
      ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
        radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
          boundaryPairGauge p q := by
    intro p hp q hq hpq
    have h := hsep (axisEquiv side e p) ((mem_pulled_skeleton side e S' p).mp hp)
      (axisEquiv side e q) ((mem_pulled_skeleton side e S' q).mp hq)
      (fun he => hpq ((axisEquiv side e).injective he))
    simpa only [e,transportedRadius,MulEquiv.symm_apply_apply,axis_pairGauge] using h
  have hrootdata := hmodels top hroot
  have hrooterror := root_error_below_radius (by omega : 1≤D) (hactive top hroot)
    hepsilon hsmall top.2 (models top) hrootdata.2.1
  have hpivot' : (1/4 : ℝ)≤|(axisModel side e (models top)).alpha 1| :=
    (axisModel_root_dominant (models top) side j hpivot).1
  have hcover := selected_disagreement_cover hreg top.2 step ha hout
    (Nat.succ_le_iff.mpr (innerRadius_pos top.1)) horizon (models top) hrootdata.1
    side e hpivot' (by omega : 6*H+17≤W) hcolumn hrooterror
    (coherentRegion F T Continue top) kappa S' f (by
      intro b hb
      obtain ⟨q,hq,_hr,hball,hgap⟩ := htracking b hb
      exact ⟨q,hq,hball,hgap⟩)
  refine ⟨side,j,S,f,hpivot,hsubS,hneS,hsepS,hreg',hglobal,hlocal,hfull,hslope,hper,?_,hcover⟩
  intro q hq
  exact hinterp (axisEquiv side e q) ((mem_pulled_skeleton side e S' q).mp hq)

end
end RicciVerification.L1SelectedPivotPhaseLocalization
end

#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.phaseOrientation
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.phaseOrientation_true
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.phaseOrientation_false
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.axis_vertical_unit
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.word_ball_subset_modelRegion
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.root_error_below_radius
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.selected_frame_anchors
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.sliceBasePoint_realify
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.mem_pulled_skeleton
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.selected_disagreement_cover
#print axioms RicciVerification.L1SelectedPivotPhaseLocalization.exists_selected_graph_disagreement_cover
