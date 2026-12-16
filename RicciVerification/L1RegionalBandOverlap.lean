module

public import RicciVerification.L1GraphErrorIncidence
public import RicciVerification.L1CoherentRegionAncestors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Finite regional bands: exact truncation and actual bounded overlap.
Author: primary Codex AI. Reuses the separately credited actual hierarchy,
unique shift bands, separated source balls and translated graph theorem.
Canonical finite filters/images, square norms, casts and kernel algebra retain
pinned Lean/Mathlib Apache2 attribution. Numerical constants are proof producing.
At each central shift exactly one hierarchy level contributes. Its ACTUAL
centers are a subset of the corresponding separated net; the proved overlap
bound therefore applies without a number-of-levels loss. Genuine coherent
region neighborhoods fit in the actual enlarged root ball. A finite truncation
identity handles global vector horizons larger than a regional top radius.
No region error estimate, top-mass budget or final NY theorem is assumed here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1RegionalBandOverlap
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentRegionAncestors L1ScaleBandBoundaryCover L1BandProfileBounds
open L1WordBallOverlap L1HierarchyProfileCover L1LocalTranslatedGraphProfile
open L1CommonRegionCellGeometry L1ResolvedBoundaryGraph L1GraphLeftTranslation
attribute [local instance] Classical.propDecidable

def finiteProfile (u : ℕ → ℝ) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => u (k.val+1))

theorem finiteProfile_norm_sq (u : ℕ → ℝ) (K : ℕ) :
    ‖finiteProfile u K‖^2=∑k∈Finset.Ioc 0 K,(u k)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [finiteProfile,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [←Finset.sum_range (fun k => (u (k+1))^2)]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

def truncatedProfile (u : ℕ → ℝ) (N K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  finiteProfile (fun k => if k≤N then u k else 0) K

theorem truncatedProfile_norm (u : ℕ → ℝ) (N K : ℕ) :
    ‖truncatedProfile u N K‖=‖finiteProfile u (min N K)‖ := by
  have hterm (k : ℕ) : (if k≤N then u k else 0)^2=if k≤N then (u k)^2 else 0 := by
    split_ifs <;> simp
  have hs : ‖truncatedProfile u N K‖^2=‖finiteProfile u (min N K)‖^2 := by
    rw [truncatedProfile,finiteProfile_norm_sq,finiteProfile_norm_sq]
    simp_rw [hterm]
    rw [←Finset.sum_filter]
    have he : (Finset.Ioc 0 K).filter (fun k => k≤N)=Finset.Ioc 0 (min N K) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_Ioc,le_min_iff]
      omega
    rw [he]
  nlinarith only [hs,norm_nonneg (truncatedProfile u N K),norm_nonneg (finiteProfile u (min N K))]

def levelCenters (S : Finset CellTag) (j : ℕ) : Finset (Point 2) :=
  (S.filter (fun v => v.1=j)).image Prod.snd

theorem mem_levelCenters (S : Finset CellTag) (j : ℕ) (a : Point 2) :
    a∈levelCenters S j ↔ (j,a)∈S := by
  constructor
  · intro ha
    obtain ⟨⟨l,b⟩,hb,he⟩ := Finset.mem_image.mp ha
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hb
    change l=j at hl
    change b=a at he
    subst l
    subst b
    exact hb
  · intro ha
    exact Finset.mem_image.mpr ⟨(j,a),Finset.mem_filter.mpr ⟨ha,rfl⟩,rfl⟩

theorem levelCenters_subset_net (B : Finset (Point 2)) (T j : ℕ)
    (S : Finset CellTag) (hS : S⊆hierarchyNodes B T) : levelCenters S j⊆innerNet B j := by
  intro a ha
  exact ((mem_hierarchyNodes B T j a).mp (hS ((mem_levelCenters S j a).mp ha))).2

theorem sum_levelCenters (S : Finset CellTag) (j : ℕ) (F : CellTag → ℝ) :
    (∑a∈levelCenters S j,F (j,a))=∑v∈S,if v.1=j then F v else 0 := by
  calc
    _=∑v∈S.filter (fun v => v.1=j),F (j,v.2) := by
      rw [levelCenters,Finset.sum_image]
      intro v hv w hw he
      exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) he
    _=∑v∈S.filter (fun v => v.1=j),F v := by
      apply Finset.sum_congr rfl
      intro v hv
      have he : (j,v.2)=v := Prod.ext (Finset.mem_filter.mp hv).2.symm rfl
      rw [he]
    _=_ := Finset.sum_filter _ _

theorem same_band_overlap (B : Finset (Point 2)) (T H k : ℕ)
    (S : Finset CellTag) (hS : S⊆hierarchyNodes B T)
    (U : Finset (Point 2)) (F : Point 2 → ℝ) (hF : ∀x,0≤F x)
    (hcontain : ∀v∈S,leftWordBall v.2 (H*innerRadius v.1)⊆U) :
    (∑v∈S,if InBand v.1 k then ∑x∈leftWordBall v.2 (H*innerRadius v.1),F x else 0)≤
      (overlapConstant H : ℝ)*(∑x∈U,F x) := by
  by_cases hex : ∃v∈S,InBand v.1 k
  · obtain ⟨v,hv,hband⟩ := hex
    have hiff (w : CellTag) : InBand w.1 k ↔ w.1=v.1 :=
      ⟨fun hw => band_unique hw hband,fun he => he.symm ▸ hband⟩
    simp_rw [hiff]
    rw [←sum_levelCenters S v.1 (fun w => ∑x∈leftWordBall w.2 (H*innerRadius w.1),F x)]
    apply finite_overlap_sum (Nat.succ_le_iff.mpr (innerRadius_pos v.1))
      (fun a ha b hb hab => innerNet_separated B v.1 a
        (levelCenters_subset_net B T v.1 S hS ha) b
        (levelCenters_subset_net B T v.1 S hS hb) hab) F hF
    intro a ha
    exact hcontain (v.1,a) ((mem_levelCenters S v.1 a).mp ha)
  · have hzero : ∀v∈S,¬InBand v.1 k := by simpa only [not_exists,not_and] using hex
    have he : (∑v∈S,if InBand v.1 k then ∑x∈leftWordBall v.2 (H*innerRadius v.1),F x else 0)=0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [if_neg (hzero v hv)]
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun x _ => hF x))

theorem lowerRadius_eq_div (j : ℕ) : lowerRadius j=innerRadius j/16 := by
  cases j with
  | zero => norm_num [lowerRadius_zero,innerRadius_zero]
  | succ j => simp [lowerRadius_succ,innerRadius_succ]

theorem region_node_bounds (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) :
    innerRadius v.1 ≤ innerRadius top.1 ∧ v.2∈leftWordBall top.2 (5*innerRadius top.1) := by
  have hnode := (Finset.mem_filter.mp hv).1
  have hn := ((mem_hierarchyNodes B T v.1 v.2).mp hnode).2
  have hb := (nodeLabel_bounds B T Continue v hnode).1
  rw [(Finset.mem_filter.mp hv).2] at hb
  have hc := innerCluster_center B v.1 (⟨v.2,hn⟩ : InnerVertex B v.1)
  exact ⟨innerRadius_monotone hb,innerCluster_outer B top.1 top.2
    (region_cell_subset_root B T Continue top v hv hc)⟩

theorem region_neighborhood_containment (B : Finset (Point 2)) (T H : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) :
    leftWordBall v.2 (H*innerRadius v.1)⊆leftWordBall top.2 ((H+5)*innerRadius top.1) := by
  obtain ⟨hr,hc⟩ := region_node_bounds B T Continue top v hv
  intro x hx
  have hp := mul_mem_wordBall ((mem_leftWordBall top.2 v.2).mp hc) ((mem_leftWordBall v.2 x).mp hx)
  have hm := Nat.mul_le_mul_left H hr
  apply (mem_leftWordBall top.2 x).mpr
  exact wordBall_mono (by nlinarith only [hm] : 5*innerRadius top.1+H*innerRadius v.1≤(H+5)*innerRadius top.1)
    (by simpa only [mul_assoc,mul_inv_cancel_left] using hp)

def bandGraphVector (f : Point 1 → ℤ → ℤ) (H : ℕ) (v : CellTag) (K : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => if InBand v.1 (k.val+1) then
    localGraphVector f (leftWordBall v.2 (H*innerRadius v.1)) K k else 0)

theorem regional_graph_bound {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    (f : HeisenbergPoint 1 → ℝ → ℝ) (hf : FullPolygonSlope lam f)
    (B : Finset (Point 2)) (T H K : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) :
    ‖∑v∈coherentRegion B T Continue top,bandGraphVector (roundedGraph (latticeGraph f)) H v K‖≤
      (overlapConstant H : ℝ)*(12 : ℝ)^5*graphPerimeterConstant*
        (((H+5)*innerRadius top.1 : ℕ) : ℝ)^5/(1-lam) := by
  let S := coherentRegion B T Continue top
  let R := (H+5)*innerRadius top.1
  let N := (innerRadius top.1)^2
  let F := roundedGraph (latticeGraph f)
  let u : ℕ → ℝ := fun k => localGraphPerimeter F (leftWordBall top.2 R) (k : ℤ)/(k : ℝ)
  let V := truncatedProfile u N K
  have hdom : ‖∑v∈S,bandGraphVector F H v K‖≤‖(overlapConstant H : ℝ) • V‖ := by
    apply finite_ltwo_norm_mono
    · intro k
      rw [sum_vector_apply_general]
      apply Finset.sum_nonneg
      intro v _
      simp only [bandGraphVector,PiLp.toLp_apply,localGraphVector,localGraphPerimeter]
      split_ifs <;> positivity
    · intro k
      rw [sum_vector_apply_general]
      simp only [bandGraphVector,PiLp.toLp_apply,localGraphVector]
      have hS : S⊆hierarchyNodes B T := fun v hv => (Finset.mem_filter.mp hv).1
      by_cases hk : k.val+1≤N
      · have h := same_band_overlap B T H (k.val+1) S hS (leftWordBall top.2 R)
          (fun x => |epigraphIndicator F (x*central 2 ((k.val+1 : ℕ) : ℤ))-epigraphIndicator F x|)
          (fun _ => abs_nonneg _) (fun v hv => region_neighborhood_containment B T H Continue top v hv)
        have hd := div_le_div_of_nonneg_right h (Nat.cast_nonneg (k.val+1))
        have hterm (v : CellTag) :
            (if InBand v.1 (k.val+1) then localGraphPerimeter F (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ) else 0)/((k.val+1 : ℕ) : ℝ)=
              if InBand v.1 (k.val+1) then localGraphPerimeter F (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) else 0 := by split_ifs <;> simp
        change ((∑v∈S,if InBand v.1 (k.val+1) then
            localGraphPerimeter F (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ) else 0)/
              ((k.val+1 : ℕ) : ℝ))≤(overlapConstant H : ℝ)*
                localGraphPerimeter F (leftWordBall top.2 R) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) at hd
        rw [Finset.sum_div] at hd
        simp_rw [hterm] at hd
        simpa only [PiLp.smul_apply,smul_eq_mul,V,truncatedProfile,finiteProfile,
          PiLp.toLp_apply,hk,ite_true,u,mul_div_assoc] using hd
      · have hn (v : CellTag) (hv : v∈S) : ¬InBand v.1 (k.val+1) := by
          intro hb
          have hr := (region_node_bounds B T Continue top v hv).1
          have hp := Nat.pow_le_pow_left hr 2
          exact hk (hb.2.trans hp)
        have hz : (∑v∈S,if InBand v.1 (k.val+1) then localGraphPerimeter F (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ) else 0)=0 := by
          apply Finset.sum_eq_zero
          intro v hv
          rw [if_neg (hn v hv)]
        rw [hz]
        simp only [PiLp.smul_apply,smul_eq_mul,V,truncatedProfile,finiteProfile,PiLp.toLp_apply,hk,ite_false,mul_zero]
        exact le_rfl
  have hR : 1≤R := by have hp := innerRadius_pos top.1;dsimp only [R];nlinarith
  have hrR : innerRadius top.1≤R := by
    dsimp only [R]
    nlinarith only [Nat.zero_le (H*innerRadius top.1)]
  have hNR : min N K≤R^2 := (min_le_left _ _).trans (Nat.pow_le_pow_left hrR 2)
  have hb := full_graph_local_bound hlam0 hlam f hf top.2 hR hNR
  have hv : ‖V‖=‖localGraphVector F (leftWordBall top.2 R) (min N K)‖ := by
    exact truncatedProfile_norm u N K
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),hv] at hdom
  apply hdom.trans
  have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (overlapConstant H))
  calc
    _≤(overlapConstant H : ℝ)*((12 : ℝ)^5*graphPerimeterConstant*(R : ℝ)^5/(1-lam)) := hm
    _=_ := by ring

end
end RicciVerification.L1RegionalBandOverlap

#print axioms RicciVerification.L1RegionalBandOverlap.finiteProfile
#print axioms RicciVerification.L1RegionalBandOverlap.finiteProfile_norm_sq
#print axioms RicciVerification.L1RegionalBandOverlap.truncatedProfile
#print axioms RicciVerification.L1RegionalBandOverlap.truncatedProfile_norm
#print axioms RicciVerification.L1RegionalBandOverlap.levelCenters
#print axioms RicciVerification.L1RegionalBandOverlap.mem_levelCenters
#print axioms RicciVerification.L1RegionalBandOverlap.levelCenters_subset_net
#print axioms RicciVerification.L1RegionalBandOverlap.sum_levelCenters
#print axioms RicciVerification.L1RegionalBandOverlap.same_band_overlap
#print axioms RicciVerification.L1RegionalBandOverlap.lowerRadius_eq_div
#print axioms RicciVerification.L1RegionalBandOverlap.region_node_bounds
#print axioms RicciVerification.L1RegionalBandOverlap.region_neighborhood_containment
#print axioms RicciVerification.L1RegionalBandOverlap.bandGraphVector
#print axioms RicciVerification.L1RegionalBandOverlap.regional_graph_bound
