module

public import RicciVerification.L1RegionalWhitneyBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Actual critical profile cover and finite coherent-region assembly.
Author: primary Codex AI. Reuses separately credited actual cut first-crossing,
inner-label word geometry, stopping labels, nonnegative finite covers and
Euclidean norm estimates. Canonical finite filters/images, sums and kernel
arithmetic retain pinned Lean/Mathlib Apache2 notices.
One enlarged boundary set is fixed BEFORE its actual nets/cells are chosen.
A literal set inclusion of boundary STARTS suffices for first-crossing cover;
no identification of separately chosen nets is made. Actual contributing
centers lie within R+15r. Their actual coherent labels lie within21R if the
hierarchy top radius is at mostR. The original local profile is paid by the
sum of whole-region profile norms of these ACTUAL labels, which can then be
bounded by the concrete good-region and bad-singleton budgets. No useful
Continue criterion, root-mass bound or final NY result is a premise here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CriticalRegionProfile
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentStoppingDistance L1CommonRegionCellGeometry L1CoherentRegionAncestors
open L1ScaleBandBoundaryCover L1BandProfileBounds L1HierarchyProfileCover
open L1RegionalBandOverlap L1RegionalErrorProfile L1MacroscopicChargePacking
open L1BoundaryNetMass
attribute [local instance] Classical.propDecidable

def criticalNodes (B : Finset (Point 2)) (a : Point 2) (R T : ℕ) : Finset CellTag :=
  (hierarchyNodes B T).filter (fun v => v.2∈leftWordBall a (R+15*innerRadius v.1))

def criticalRoots (B : Finset (Point 2)) (a : Point 2) (R T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) : Finset CellTag :=
  (criticalNodes B a R T).image (nodeLabel B T Continue)

theorem mem_criticalNodes (B : Finset (Point 2)) (a : Point 2) (R T : ℕ) (v : CellTag) :
    v∈criticalNodes B a R T ↔
      v∈hierarchyNodes B T ∧ v.2∈leftWordBall a (R+15*innerRadius v.1) :=
  Finset.mem_filter

theorem enlarged_boundary_cover (A : Finset (Point 2)) (a : Point 2) (R T : ℕ)
    (hT : innerRadius T≤R) :
    actualBoundaryStarts A a (R+10*innerRadius T)⊆actualBoundaryStarts A a (100*R) := by
  intro b hb
  obtain ⟨hbA,hball,hcross⟩ := (mem_actualBoundaryStarts_iff A a b _).mp hb
  apply (mem_actualBoundaryStarts_iff A a b _).mpr
  refine ⟨hbA,(mem_leftWordBall a b).mpr ?_,hcross⟩
  exact wordBall_mono (by nlinarith only [hT] : R+10*innerRadius T≤100*R)
    ((mem_leftWordBall a b).mp hball)

theorem critical_band_node_cover (A B : Finset (Point 2)) (a x : Point 2)
    (R T j k : ℕ) (hB : actualBoundaryStarts A a (R+10*innerRadius T)⊆B)
    (hx : x∈leftWordBall a R) (hj : j≤T) (hk : InBand j k)
    (hdiff : ¬(x∈A ↔ x*central 2 (k : ℤ)∈A)) :
    ∃c∈innerNet B j,c∈leftWordBall a (R+15*innerRadius j) ∧ x∈leftWordBall c (15*innerRadius j) := by
  obtain ⟨b,hb,hbx⟩ := vertical_change_inside_crossing A x
    (Nat.succ_le_iff.mpr (innerRadius_pos j)) hk.2 hdiff
  have hbB : b∈B := by
    apply hB
    obtain ⟨hbA,hbc⟩ := Finset.mem_filter.mp hb
    apply (mem_actualBoundaryStarts_iff A a b _).mpr
    refine ⟨hbA,?_,hbc⟩
    have hw := mul_mem_wordBall ((mem_leftWordBall a x).mp hx) ((mem_leftWordBall x b).mp hbx)
    apply (mem_leftWordBall a b).mpr
    exact wordBall_mono (by have hr := innerRadius_monotone hj;omega : R+10*innerRadius j≤R+10*innerRadius T)
      (by simpa only [mul_assoc,mul_inv_cancel_left] using hw)
  let c : InnerVertex B j := innerLabel B j ⟨b,hbB⟩
  have hcb := innerLabel_wordBall B j ⟨b,hbB⟩
  have hxb : b⁻¹*x∈wordBall 2 (10*innerRadius j) := by
    have h := inv_mem_wordBall ((mem_leftWordBall x b).mp hbx)
    simpa only [mul_inv_rev,inv_inv] using h
  have hcx : x∈leftWordBall c.val (15*innerRadius j) := by
    apply (mem_leftWordBall c.val x).mpr
    have h := mul_mem_wordBall hcb hxb
    simpa only [mul_assoc,mul_inv_cancel_left,
      show 5*innerRadius j+10*innerRadius j=15*innerRadius j by omega] using h
  have hxc : wordDistance x c.val≤15*innerRadius j := by
    rw [wordDistance_symm x c.val]
    exact (wordDistance_le_iff c.val x _).mpr hcx
  have hax := (wordDistance_le_iff a x R).mpr hx
  have htri := wordDistance_triangle a x c.val
  exact ⟨c.val,c.property,(wordDistance_le_iff a c.val _).mp (by omega),hcx⟩

theorem critical_scale_perimeter_cover (A B : Finset (Point 2)) (a : Point 2)
    (R T j k : ℕ) (hB : actualBoundaryStarts A a (R+10*innerRadius T)⊆B)
    (hj : j≤T) (hk : InBand j k) :
    rightLocalCutPerimeter A (leftWordBall a R) (central 2 (k : ℤ))≤
      ∑c∈(innerNet B j).filter (fun c => c∈leftWordBall a (R+15*innerRadius j)),
        rightLocalCutPerimeter A (leftWordBall c (15*innerRadius j)) (central 2 (k : ℤ)) := by
  apply finite_cover_nonzero_sum (leftWordBall a R)
    ((innerNet B j).filter (fun c => c∈leftWordBall a (R+15*innerRadius j)))
    (fun c => leftWordBall c (15*innerRadius j))
    (fun x => |cutIndicator A (x*central 2 (k : ℤ))-cutIndicator A x|)
    (fun _ => abs_nonneg _) ?_
  intro x hx hne
  have hd : ¬(x∈A ↔ x*central 2 (k : ℤ)∈A) := by
    intro he
    apply hne
    by_cases hA : x∈A
    · simp only [cutIndicator,if_pos hA,if_pos (he.mp hA),sub_self,abs_zero]
    · have hB : x*central 2 (k : ℤ)∉A := fun h => hA (he.mpr h)
      simp only [cutIndicator,if_neg hA,if_neg hB,sub_self,abs_zero]
  obtain ⟨c,hc,hnear,hxc⟩ := critical_band_node_cover A B a x R T j k hB hx hj hk hd
  exact ⟨c,Finset.mem_filter.mpr ⟨hc,hnear⟩,hxc⟩

theorem critical_hierarchy_profile_cover (A B : Finset (Point 2)) (a : Point 2)
    (R T K : ℕ) (hB : actualBoundaryStarts A a (R+10*innerRadius T)⊆B)
    (hK : K≤(innerRadius T)^2) :
    ‖localCutVerticalVector A (leftWordBall a R) K‖≤
      ‖∑v∈criticalNodes B a R T,bandVector A 15 v K‖ := by
  apply finite_ltwo_norm_mono _ _ (localCutVerticalVector_nonneg A _ K)
  intro k
  obtain ⟨j,hj,hband⟩ := exists_band (show 1≤k.val+1 by omega)
    ((show k.val+1≤K by omega).trans hK)
  let C := (innerNet B j).filter (fun c => c∈leftWordBall a (R+15*innerRadius j))
  have hp := critical_scale_perimeter_cover A B a R T j (k.val+1) hB hj hband
  have hdiv := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (k.val+1))
  have hlevel : localCutVerticalVector A (leftWordBall a R) K k≤
      ∑c∈C,bandVector A 15 (j,c) K k := by
    simpa only [bandVector,PiLp.toLp_apply,hband,ite_true,localCutVerticalVector,Finset.sum_div] using hdiv
  have himage : (∑v∈C.image (fun c => (j,c)),bandVector A 15 v K k)=
      ∑c∈C,bandVector A 15 (j,c) K k := by
    rw [Finset.sum_image]
    intro c _ d _ he
    exact congrArg Prod.snd he
  have hsub : C.image (fun c => (j,c))⊆criticalNodes B a R T := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    have hc' := Finset.mem_filter.mp hc
    exact (mem_criticalNodes B a R T (j,c)).mpr
      ⟨(mem_hierarchyNodes B T j c).mpr ⟨hj,hc'.1⟩,hc'.2⟩
  calc
    _≤∑c∈C,bandVector A 15 (j,c) K k := hlevel
    _=∑v∈C.image (fun c => (j,c)),bandVector A 15 v K k := himage.symm
    _≤∑v∈criticalNodes B a R T,bandVector A 15 v K k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => bandVector_nonneg A 15 v K k)
    _=(∑v∈criticalNodes B a R T,bandVector A 15 v K) k := (sum_vector_apply_general K _ _ k).symm

theorem critical_root_near (B : Finset (Point 2)) (a : Point 2) (R T : ℕ)
    (hT : innerRadius T≤R) (Continue : ℕ → Point 2 → CellTag → Prop)
    (top : CellTag) (htop : top∈criticalRoots B a R T Continue) :
    top∈(hierarchyNodes B T).image (nodeLabel B T Continue) ∧
      top.2∈leftWordBall a (21*R) ∧ innerRadius top.1≤R := by
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp htop
  have hv' := (mem_criticalNodes B a R T v).mp hv
  have hreg : v∈coherentRegion B T Continue top := Finset.mem_filter.mpr ⟨hv'.1,he⟩
  obtain ⟨hvr,htopv⟩ := region_node_bounds B T Continue top v hreg
  have hbounds := nodeLabel_bounds B T Continue v hv'.1
  have htopT : top.1≤T := by simpa only [he] using hbounds.2.1
  have htr : innerRadius top.1≤R := (innerRadius_monotone htopT).trans hT
  have hav := (wordDistance_le_iff a v.2 _).mpr hv'.2
  have hvt : wordDistance v.2 top.2≤5*innerRadius top.1 := by
    rw [wordDistance_symm v.2 top.2]
    exact (wordDistance_le_iff top.2 v.2 _).mpr htopv
  have htri := wordDistance_triangle a v.2 top.2
  exact ⟨Finset.mem_image.mpr ⟨v,hv'.1,he⟩,
    (wordDistance_le_iff a top.2 _).mp (by nlinarith only [hav,hvt,htri,hvr,htr]),htr⟩

theorem local_profile_regions_bound (A B : Finset (Point 2)) (a : Point 2)
    (R T K : ℕ) (hB : actualBoundaryStarts A a (R+10*innerRadius T)⊆B)
    (hK : K≤(innerRadius T)^2) (Continue : ℕ → Point 2 → CellTag → Prop) :
    ‖localCutVerticalVector A (leftWordBall a R) K‖≤
      ∑top∈criticalRoots B a R T Continue,‖∑v∈coherentRegion B T Continue top,bandVector A 15 v K‖ := by
  have hfirst := critical_hierarchy_profile_cover A B a R T K hB hK
  have hdom : ‖∑v∈criticalNodes B a R T,bandVector A 15 v K‖≤
      ‖∑top∈criticalRoots B a R T Continue,∑v∈coherentRegion B T Continue top,bandVector A 15 v K‖ := by
    apply finite_ltwo_norm_mono
    · intro k
      rw [sum_vector_apply_general]
      exact Finset.sum_nonneg (fun v _ => bandVector_nonneg A 15 v K k)
    · intro k
      have h := finite_cover_nonzero_sum (criticalNodes B a R T)
        (criticalRoots B a R T Continue) (coherentRegion B T Continue)
        (fun v => bandVector A 15 v K k) (fun v => bandVector_nonneg A 15 v K k) ?_
      · simpa only [finite_vector_sum_apply] using h
      · intro v hv _
        exact ⟨nodeLabel B T Continue v,Finset.mem_image_of_mem _ hv,
          Finset.mem_filter.mpr ⟨((mem_criticalNodes B a R T v).mp hv).1,rfl⟩⟩
  exact (hfirst.trans hdom).trans (norm_sum_le _ _)

end
end RicciVerification.L1CriticalRegionProfile

#print axioms RicciVerification.L1CriticalRegionProfile.criticalNodes
#print axioms RicciVerification.L1CriticalRegionProfile.criticalRoots
#print axioms RicciVerification.L1CriticalRegionProfile.mem_criticalNodes
#print axioms RicciVerification.L1CriticalRegionProfile.enlarged_boundary_cover
#print axioms RicciVerification.L1CriticalRegionProfile.critical_band_node_cover
#print axioms RicciVerification.L1CriticalRegionProfile.critical_scale_perimeter_cover
#print axioms RicciVerification.L1CriticalRegionProfile.critical_hierarchy_profile_cover
#print axioms RicciVerification.L1CriticalRegionProfile.critical_root_near
#print axioms RicciVerification.L1CriticalRegionProfile.local_profile_regions_bound
