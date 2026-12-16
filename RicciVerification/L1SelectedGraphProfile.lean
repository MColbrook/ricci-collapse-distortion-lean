module

public import RicciVerification.L1RegionalErrorProfile
public import RicciVerification.L1SelectedPivotGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Regional graph-phase bounds in the selected integral frame.
Author: primary Codex AI. The actual selected-axis maps, central fixation,
word-ball transport and separately credited graph estimate are reused, as
are the proved original-region bands, overlap and exact finite truncation.
Canonical finite sums, norm monotonicity and kernel algebra retain pinned
Lean/Mathlib Apache2 notices. No native execution trust supports the bound.
The phase may be either side of the actual graph. All hierarchy cells and
stopping radii remain in their ORIGINAL coordinates: only the pointwise
phase and finite containing root ball are transported. No canonical chosen
net/cell equivariance, graph/cut equality or final corona estimate is used.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1SelectedGraphProfile
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1ScaleBandBoundaryCover L1BandProfileBounds L1WordBallOverlap
open L1HierarchyProfileCover L1LocalTranslatedGraphProfile L1GraphErrorIncidence
open L1RegionalBandOverlap L1RegionalErrorProfile L1GraphPhaseLocalization
open L1SelectedPivotGraph L1AxisRegularity L1ResolvedBoundaryGraph L1GraphLeftTranslation
attribute [local instance] Classical.propDecidable

theorem regional_phase_overlap (P : Point 2 → Prop) (B : Finset (Point 2))
    (T H K : ℕ) (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) :
    ‖∑v∈coherentRegion B T Continue top,bandPhaseVector P H v K‖≤
      (overlapConstant H : ℝ)*‖finiteProfile
        (fun k => phasePerimeter P (leftWordBall top.2 ((H+5)*innerRadius top.1)) (k : ℤ)/(k : ℝ))
        (min ((innerRadius top.1)^2) K)‖ := by
  let S := coherentRegion B T Continue top
  let R := (H+5)*innerRadius top.1
  let N := (innerRadius top.1)^2
  let u : ℕ → ℝ := fun k => phasePerimeter P (leftWordBall top.2 R) (k : ℤ)/(k : ℝ)
  let V := truncatedProfile u N K
  have hdom : ‖∑v∈S,bandPhaseVector P H v K‖≤‖(overlapConstant H : ℝ) • V‖ := by
    apply finite_ltwo_norm_mono
    · intro k
      rw [sum_vector_apply_general]
      apply Finset.sum_nonneg
      intro v _
      simp only [bandPhaseVector,PiLp.toLp_apply,phasePerimeter]
      split_ifs <;> positivity
    · intro k
      rw [sum_vector_apply_general]
      simp only [bandPhaseVector,PiLp.toLp_apply]
      have hS : S⊆hierarchyNodes B T := fun v hv => (Finset.mem_filter.mp hv).1
      by_cases hk : k.val+1≤N
      · have h := same_band_overlap B T H (k.val+1) S hS (leftWordBall top.2 R)
          (fun x => |phaseIndicator P (x*central 2 ((k.val+1 : ℕ) : ℤ))-phaseIndicator P x|)
          (fun _ => abs_nonneg _) (fun v hv => region_neighborhood_containment B T H Continue top v hv)
        have hd := div_le_div_of_nonneg_right h (Nat.cast_nonneg (k.val+1))
        have hterm (v : CellTag) :
            (if InBand v.1 (k.val+1) then phasePerimeter P (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ) else 0)/((k.val+1 : ℕ) : ℝ)=
              if InBand v.1 (k.val+1) then phasePerimeter P (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) else 0 := by split_ifs <;> simp
        change ((∑v∈S,if InBand v.1 (k.val+1) then
            phasePerimeter P (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ) else 0)/
              ((k.val+1 : ℕ) : ℝ))≤(overlapConstant H : ℝ)*
                phasePerimeter P (leftWordBall top.2 R) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) at hd
        rw [Finset.sum_div] at hd
        simp_rw [hterm] at hd
        simpa only [PiLp.smul_apply,smul_eq_mul,V,truncatedProfile,finiteProfile,
          PiLp.toLp_apply,hk,ite_true,u,mul_div_assoc] using hd
      · have hn (v : CellTag) (hv : v∈S) : ¬InBand v.1 (k.val+1) := by
          intro hb
          exact hk (hb.2.trans (Nat.pow_le_pow_left (region_node_bounds B T Continue top v hv).1 2))
        have hz : (∑v∈S,if InBand v.1 (k.val+1) then phasePerimeter P (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) else 0)=0 := by
          apply Finset.sum_eq_zero
          intro v hv
          rw [if_neg (hn v hv)]
        rw [hz]
        simp only [PiLp.smul_apply,smul_eq_mul,V,truncatedProfile,finiteProfile,PiLp.toLp_apply,hk,ite_false,mul_zero]
        exact le_rfl
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hdom
  exact hdom.trans_eq (congrArg (fun x : ℝ => (overlapConstant H : ℝ)*x) (truncatedProfile_norm u N K))

theorem oriented_phase_edge (upper : Bool) (f : Point 1 → ℤ → ℝ) (p q : Point 2) :
    |phaseIndicator (orientedGraphPhase upper f) q-phaseIndicator (orientedGraphPhase upper f) p|=
      |epigraphIndicator (roundedGraph f) q-epigraphIndicator (roundedGraph f) p| := by
  have hround (p : Point 2) : p∈intrinsicEpigraph (roundedGraph f) ↔ p∈realHeightEpigraph f := by
    rw [realHeightEpigraph_eq_rounded]
  cases upper <;> by_cases hp : p∈realHeightEpigraph f <;> by_cases hq : q∈realHeightEpigraph f <;>
    norm_num [phaseIndicator,orientedGraphPhase,epigraphIndicator,hround,hp,hq]

theorem phasePerimeter_axis (side : Bool) (e : Equiv.Perm (Fin 2)) (upper : Bool)
    (f : Point 1 → ℤ → ℝ) (U : Finset (Point 2)) (k : ℤ) :
    phasePerimeter (fun p => orientedGraphPhase upper f (axisEquiv side e p)) U k=
      localGraphPerimeter (roundedGraph f) (transformCut (axisEquiv side e) U) k := by
  unfold phasePerimeter localGraphPerimeter transformCut
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change |phaseIndicator (orientedGraphPhase upper f) (axisEquiv side e (p*central 2 k))-
      phaseIndicator (orientedGraphPhase upper f) (axisEquiv side e p)|=
    |epigraphIndicator (roundedGraph f) (axisEquiv side e p*central 2 k)-epigraphIndicator (roundedGraph f) (axisEquiv side e p)|
  rw [map_mul,axis_central]
  exact oriented_phase_edge upper f _ _

theorem selected_phase_profile (side : Bool) (e : Equiv.Perm (Fin 2)) (upper : Bool)
    (f : Point 1 → ℤ → ℝ) (a : Point 2) (R K : ℕ) :
    finiteProfile (fun k => phasePerimeter
      (fun p => orientedGraphPhase upper f (axisEquiv side e p)) (leftWordBall a R) (k : ℤ)/(k : ℝ)) K=
      localGraphVector (roundedGraph f) (leftWordBall (axisEquiv side e a) R) K := by
  apply PiLp.ext
  intro k
  change phasePerimeter (fun p => orientedGraphPhase upper f (axisEquiv side e p))
      (leftWordBall a R) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ)=_
  rw [phasePerimeter_axis,
    leftWordBall_transformCut (axisEquiv side e) (axisEquiv_wordBall_iff side e)]
  rfl

theorem selected_regional_graph_bound {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    (f : HeisenbergPoint 1 → ℝ → ℝ) (hf : FullPolygonSlope lam f)
    (side : Bool) (e : Equiv.Perm (Fin 2)) (upper : Bool)
    (B : Finset (Point 2)) (T H K : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) :
    ‖∑v∈coherentRegion B T Continue top,bandPhaseVector
      (fun p => orientedGraphPhase upper (latticeGraph f) (axisEquiv side e p)) H v K‖≤
      (overlapConstant H : ℝ)*(12 : ℝ)^5*graphPerimeterConstant*
        (((H+5)*innerRadius top.1 : ℕ) : ℝ)^5/(1-lam) := by
  have hp := regional_phase_overlap
    (fun p => orientedGraphPhase upper (latticeGraph f) (axisEquiv side e p)) B T H K Continue top
  rw [selected_phase_profile] at hp
  let R := (H+5)*innerRadius top.1
  have hR : 1≤R := by have hr := innerRadius_pos top.1;dsimp only [R];nlinarith
  have hrR : innerRadius top.1≤R := by
    dsimp only [R]
    nlinarith only [Nat.zero_le (H*innerRadius top.1)]
  have hK : min ((innerRadius top.1)^2) K≤R^2 :=
    (min_le_left _ _).trans (Nat.pow_le_pow_left hrR 2)
  have hb := full_graph_local_bound hlam0 hlam f hf (axisEquiv side e top.2) hR hK
  apply hp.trans
  calc
    _≤(overlapConstant H : ℝ)*((12 : ℝ)^5*graphPerimeterConstant*(R : ℝ)^5/(1-lam)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (overlapConstant H))
    _=_ := by ring

end
end RicciVerification.L1SelectedGraphProfile

#print axioms RicciVerification.L1SelectedGraphProfile.regional_phase_overlap
#print axioms RicciVerification.L1SelectedGraphProfile.oriented_phase_edge
#print axioms RicciVerification.L1SelectedGraphProfile.phasePerimeter_axis
#print axioms RicciVerification.L1SelectedGraphProfile.selected_phase_profile
#print axioms RicciVerification.L1SelectedGraphProfile.selected_regional_graph_bound
