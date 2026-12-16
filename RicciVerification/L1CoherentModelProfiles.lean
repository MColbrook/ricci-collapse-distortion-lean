module

public import RicciVerification.L1ModelRegionProfile
public import RicciVerification.L1UniformCoronaParameters
public import RicciVerification.L1ActualCoronaStoppingPacking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Concrete coherent model profiles and the actual local corona sum.
Author: primary Codex AI. Reuses the separately credited uniform parameter
construction, actual complete-child stopping rule and chosen vertical models,
original critical hierarchy cover and derived selected-frame regional bound.
Canonical finite sums, subset counting, casts and kernel algebra retain pinned
Lean/Mathlib Apache2 notices. No native trust supports any estimate.
Eligibility and actual coefficient coherence of EVERY node in an eligible
region are proved from the literal stopping recursion. Thus all finite model,
minimum-radius and graph-phase guards are derived. Ineligible root regions
are actual singletons. The original local cut profile is consequently paid
by the ACTUAL fifth-power mass of constructed roots within32R, with one fixed
boundary hierarchy B=actualBoundaryStarts(A,parent,100R). No desired profile,
graph, disagreement-cover or root-mass bound is an input to that comparison.
The separately constructed stopping budget must still bound its actual RHS.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CoherentModelProfiles
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentRegionAncestors L1CommonRegionCellGeometry L1CoherentStoppingDistance
open L1CriticalRegionProfile L1BandProfileBounds L1ModelRegionProfile
open L1RegionalGraph HeisenbergWideModelFamily L1VerticalModelPrevalence
open L1UniformCoronaParameters L1ActualCoronaStoppingPacking
open L1MacroscopicChargePacking L1BoundaryNetMass
attribute [local instance] Classical.propDecidable

theorem nonself_node_eligible (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (theta : ℝ) (v : CellTag) (hv : v∈hierarchyNodes F T)
    (hself : nodeLabel F T (coronaContinue F eligible coefficient theta) v≠v) : eligible v := by
  have hv' := (mem_hierarchyNodes F T v.1 v.2).mp hv
  have hj : v.1<T := by
    by_contra hnot
    have he : v.1=T := by omega
    apply hself
    simp only [nodeLabel,he,Nat.sub_self,stoppingLabel]
    exact Prod.ext he.symm rfl
  let d := T-(v.1+1)
  let q := parentPoint F v.1 v.2
  have hdepth : T-v.1=d+1 := by dsimp only [d];omega
  have hlevel : T-(d+1)=v.1 := by dsimp only [d];omega
  let top := stoppingLabel F T (coronaContinue F eligible coefficient theta) d q
  have hrec : nodeLabel F T (coronaContinue F eligible coefficient theta) v=
      if coronaContinue F eligible coefficient theta v.1 q top then top else v := by
    have h := complete_children_label F T (coronaContinue F eligible coefficient theta) d q v.2
      (by rw [hlevel])
    simpa only [nodeLabel,hdepth,hlevel,top,Prod.eta] using h
  by_cases hc : coronaContinue F eligible coefficient theta v.1 q top
  · exact hc.2.1 v.2 (child_mem_parent F v.1 v.2 hv'.2)
  · rw [if_neg hc] at hrec
    exact False.elim (hself hrec)

theorem eligible_region_nodes (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (theta : ℝ) (top : CellTag) (hgood : eligible top) (v : CellTag)
    (hv : v∈coherentRegion F T (coronaContinue F eligible coefficient theta) top) : eligible v := by
  by_cases he : v=top
  · exact he.symm ▸ hgood
  · apply nonself_node_eligible F T eligible coefficient theta v (Finset.mem_filter.mp hv).1
    intro hself
    exact he (hself.symm.trans (Finset.mem_filter.mp hv).2)

variable {C : ℕ}

def actualCriterion (p : UniformParameters C 1) (F A : Finset (Point 2)) :
    ℕ → Point 2 → CellTag → Prop := actualContinue F A p.W p.cutoff p.epsilon 1

theorem actual_region_model_data (p : UniformParameters C 1) (F A : Finset (Point 2))
    (T : ℕ) (top : CellTag)
    (hgood : L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A top) :
    RegionalModelData A (coherentRegion F T (actualCriterion p F A) top) top p.W p.epsilon
      (chosenModel p.W p.epsilon A) := by
  intro v hv
  have hve := eligible_region_nodes F T (L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A)
    (chosenCoefficients p.W p.epsilon A) (1/4096) top hgood v hv
  have hn := chosen_normalized p.W p.epsilon A v
  refine ⟨⟨hn.1,?_⟩,chosen_error hve,?_⟩
  · simpa only [horizontalMass,Fin.sum_univ_two,add_assoc] using hn.2
  · have hc := nodeLabel_close F T (L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A)
      (chosenCoefficients p.W p.epsilon A) (1/4096) (by norm_num) v (Finset.mem_filter.mp hv).1
    have he : nodeLabel F T
        (coronaContinue F (L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A)
          (chosenCoefficients p.W p.epsilon A) (1/4096)) v=top := (Finset.mem_filter.mp hv).2
    rw [he] at hc
    have ha0 := hc 0
    have ha1 := hc 1
    have hb0 := hc 2
    have hb1 := hc 3
    change |(chosenModel p.W p.epsilon A v).alpha 0-(chosenModel p.W p.epsilon A top).alpha 0|≤1/4096 at ha0
    change |(chosenModel p.W p.epsilon A v).alpha 1-(chosenModel p.W p.epsilon A top).alpha 1|≤1/4096 at ha1
    change |(chosenModel p.W p.epsilon A v).beta 0-(chosenModel p.W p.epsilon A top).beta 0|≤1/4096 at hb0
    change |(chosenModel p.W p.epsilon A v).beta 1-(chosenModel p.W p.epsilon A top).beta 1|≤1/4096 at hb1
    intro i
    fin_cases i
    · exact ⟨ha0.trans (by norm_num),hb0.trans (by norm_num)⟩
    · exact ⟨ha1.trans (by norm_num),hb1.trans (by norm_num)⟩

theorem actual_region_min_radius (p : UniformParameters C 1) (F A : Finset (Point 2))
    (T : ℕ) (top : CellTag)
    (hgood : L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A top)
    (v : CellTag) (hv : v∈coherentRegion F T (actualCriterion p F A) top) :
    localizationDivisor≤ innerRadius v.1 := by
  have h := eligible_region_nodes F T (L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A)
    (chosenCoefficients p.W p.epsilon A) (1/4096) top hgood v hv
  exact p.cutoff_localization.trans h.1

theorem eligible_region_profile (p : UniformParameters C 1) (F A : Finset (Point 2))
    (N T : ℕ) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T (actualCriterion p F A)))
    (hF : ∀q∈F,q∈A ∧ ∃step : Letter 2,q*step.value∉A)
    (hreg : SourceRegularThrough A C N) (hN : 418*innerRadius top.1≤N)
    (hgood : L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A top)
    (K : ℕ) :
    ‖∑v∈coherentRegion F T (actualCriterion p F A) top,bandVector A 15 v K‖≤
      modelRegionProfileConstant C*(innerRadius top.1 : ℝ)^5 := by
  exact actual_models_regional_profile_bound A F C N T (actualCriterion p F A) top htop hF
    fixedKappa localizationDivisor p.W (by norm_num [fixedKappa,whitneyThreshold])
    (by exact le_max_left _ _) p.window_geometry p.window_anchors
    (actual_region_min_radius p F A T top hgood) hreg hN p.epsilon p.epsilon_pos.le p.epsilon_floor
    (chosenModel p.W p.epsilon A) (actual_region_model_data p F A T top hgood) K

def profileCoefficient (C : ℕ) : ℝ := max (modelRegionProfileConstant C) (7776*(15 : ℝ)^6)

theorem profileCoefficient_pos (C : ℕ) : 0<profileCoefficient C :=
  (modelRegionProfileConstant_pos C).trans_le (le_max_left _ _)

theorem every_region_profile (p : UniformParameters C 1) (F A : Finset (Point 2))
    (N T : ℕ) (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T (actualCriterion p F A)))
    (hF : ∀q∈F,q∈A ∧ ∃step : Letter 2,q*step.value∉A)
    (hreg : SourceRegularThrough A C N) (hN : 418*innerRadius top.1≤N) (K : ℕ) :
    ‖∑v∈coherentRegion F T (actualCriterion p F A) top,bandVector A 15 v K‖≤
      profileCoefficient C*radiusWeight top := by
  by_cases hgood : L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A top
  · exact (eligible_region_profile p F A N T top htop hF hreg hN hgood K).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hroot := region_contains_root F T (actualCriterion p F A) top htop
    have he := ineligible_region_eq_singleton F T
      (L1ActualCoronaStoppingPacking.eligibleNode p.W p.cutoff p.epsilon A)
      (chosenCoefficients p.W p.epsilon A) (1/4096) top hgood hroot
    change coherentRegion F T (actualCriterion p F A) top={top} at he
    rw [he,Finset.sum_singleton]
    exact (bandVector_radius_five A 15 (by omega) top K).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem criticalRoots_subset_rootNodes (F : Finset (Point 2)) (a : Point 2) (R T : ℕ)
    (hT : innerRadius T≤R) (Continue : ℕ → Point 2 → CellTag → Prop) :
    criticalRoots F a R T Continue⊆rootNodes F T Continue a (32*R) := by
  intro top htop
  obtain ⟨hlabel,hnear,_hr⟩ := critical_root_near F a R T hT Continue top htop
  have hroot := region_contains_root F T Continue top hlabel
  have hn := (Finset.mem_filter.mp hroot).1
  have hs := (Finset.mem_filter.mp hroot).2
  apply Finset.mem_filter.mpr
  refine ⟨hn,hs,(mem_leftWordBall a top.2).mpr ?_⟩
  exact wordBall_mono (by omega : 21*R≤32*R) ((mem_leftWordBall a top.2).mp hnear)

theorem actual_local_profile_le_root_mass (p : UniformParameters C 1)
    (A : Finset (Point 2)) (N : ℕ) (a : Point 2) (R T K : ℕ)
    (hreg : SourceRegularThrough A C N) (hT : innerRadius T≤R)
    (hK : K≤(innerRadius T)^2) (hN : 418*R≤N) :
    ‖localCutVerticalVector A (leftWordBall a R) K‖≤
      profileCoefficient C*(∑top∈rootNodes (actualBoundaryStarts A a (100*R)) T
        (actualCriterion p (actualBoundaryStarts A a (100*R)) A) a (32*R),radiusWeight top) := by
  let F := actualBoundaryStarts A a (100*R)
  let criterion := actualCriterion p F A
  have hfirst := local_profile_regions_bound A F a R T K (enlarged_boundary_cover A a R T hT) hK criterion
  have hF (q : Point 2) (hq : q∈F) : q∈A ∧ ∃step : Letter 2,q*step.value∉A := by
    have h := (mem_actualBoundaryStarts_iff A a q (100*R)).mp hq
    exact ⟨h.1,h.2.2⟩
  have hbound (top : CellTag) (htop : top∈criticalRoots F a R T criterion) :
      ‖∑v∈coherentRegion F T criterion top,bandVector A 15 v K‖≤profileCoefficient C*radiusWeight top := by
    obtain ⟨hlabel,_hnear,hr⟩ := critical_root_near F a R T hT criterion top htop
    have hRN : 418*innerRadius top.1≤N := (Nat.mul_le_mul_left 418 hr).trans hN
    exact every_region_profile p F A N T top hlabel hF hreg hRN K
  calc
    _≤∑top∈criticalRoots F a R T criterion,‖∑v∈coherentRegion F T criterion top,bandVector A 15 v K‖ := hfirst
    _≤∑top∈criticalRoots F a R T criterion,profileCoefficient C*radiusWeight top := Finset.sum_le_sum hbound
    _=profileCoefficient C*(∑top∈criticalRoots F a R T criterion,radiusWeight top) := (Finset.mul_sum _ _ _).symm
    _≤profileCoefficient C*(∑top∈rootNodes F T criterion a (32*R),radiusWeight top) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (criticalRoots_subset_rootNodes F a R T hT criterion) (fun v _ _ => weight_nonneg v))
        (profileCoefficient_pos C).le

end
end RicciVerification.L1CoherentModelProfiles

#print axioms RicciVerification.L1CoherentModelProfiles.nonself_node_eligible
#print axioms RicciVerification.L1CoherentModelProfiles.eligible_region_nodes
#print axioms RicciVerification.L1CoherentModelProfiles.actualCriterion
#print axioms RicciVerification.L1CoherentModelProfiles.actual_region_model_data
#print axioms RicciVerification.L1CoherentModelProfiles.actual_region_min_radius
#print axioms RicciVerification.L1CoherentModelProfiles.eligible_region_profile
#print axioms RicciVerification.L1CoherentModelProfiles.profileCoefficient
#print axioms RicciVerification.L1CoherentModelProfiles.profileCoefficient_pos
#print axioms RicciVerification.L1CoherentModelProfiles.every_region_profile
#print axioms RicciVerification.L1CoherentModelProfiles.criticalRoots_subset_rootNodes
#print axioms RicciVerification.L1CoherentModelProfiles.actual_local_profile_le_root_mass
