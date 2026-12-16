module

public import RicciVerification.GrushinCollarStripBounds
public import RicciVerification.GrushinCoreBounds

/-! Absolute global metric bounds for the actual wider physical core charts.
Different-child inverse estimates use exact integer-box gaps or an actual
coordinate bridge, and the forward estimate uses the canonical finite closed
cover theorem. Compactness alone never supplies a quantitative inverse. -/
@[expose] public section
noncomputable section
open Set Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem IntegerBox.actual_collar_bridge {a b : IntegerBox} (h : ¬a.Separated b)
    {x y : UnitSpace} (hx : x∈scaledIntegerBox 56 a) (hy : y∈scaledIntegerBox 56 b) :
    ∃z : UnitSpace,z∈scaledIntegerBox 56 a ∧ z∈scaledIntegerBox 56 b ∧
      dist x z ≤ 3*dist x y ∧ dist z y ≤ 3*dist x y := by
  have hc : ∀k : Fin 3,(b.lower k : ℝ)/56 ≤ (a.upper k : ℝ)/56 ∧
      (a.lower k : ℝ)/56 ≤ (b.upper k : ℝ)/56 := by
    intro k
    have hn : b.lower k ≤ a.upper k ∧ a.lower k ≤ b.upper k := by
      by_contra hn
      apply h
      exact ⟨k,by omega⟩
    have h0 : (b.lower k : ℝ) ≤ (a.upper k : ℝ) := by exact_mod_cast hn.1
    have h1 : (a.lower k : ℝ) ≤ (b.upper k : ℝ) := by exact_mod_cast hn.2
    constructor <;> linarith
  let z : UnitSpace := WithLp.toLp 2 (fun k =>
    max (max ((a.lower k : ℝ)/56) ((b.lower k : ℝ)/56)) (min (x k) (y k)))
  have hza : z∈scaledIntegerBox 56 a := by
    intro k
    change (a.lower k : ℝ)/56 ≤ max (max _ _) _ ∧ max (max _ _) _ ≤ (a.upper k : ℝ)/56
    constructor
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact max_le (max_le ((hx k).1.trans (hx k).2) (hc k).1)
        ((min_le_left _ _).trans (hx k).2)
  have hzb : z∈scaledIntegerBox 56 b := by
    intro k
    change (b.lower k : ℝ)/56 ≤ max (max _ _) _ ∧ max (max _ _) _ ≤ (b.upper k : ℝ)/56
    constructor
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact max_le (max_le (hc k).2 ((hy k).1.trans (hy k).2))
        ((min_le_right _ _).trans (hy k).2)
  have hzbetween (k : Fin 3) : z k∈Icc (min (x k) (y k)) (max (x k) (y k)) := by
    constructor
    · exact le_max_right _ _
    · exact max_le (max_le ((hx k).1.trans (le_max_left _ _))
        ((hy k).1.trans (le_max_right _ _))) (min_le_max)
  have hcoord (k : Fin 3) : |x k-z k| ≤ dist x y ∧ |z k-y k| ≤ dist x y := by
    have hb := abs_sub_bounds_of_between (hzbetween k)
    exact ⟨hb.1.trans (coordinate_abs_sub_le_dist x y k),
      hb.2.trans (coordinate_abs_sub_le_dist x y k)⟩
  refine ⟨z,hza,hzb,?_,?_⟩
  · have hh := dist_le_coordinate_abs_sum x z
    linarith [(hcoord 0).1,(hcoord 1).1,(hcoord 2).1]
  · have hh := dist_le_coordinate_abs_sum z y
    linarith [(hcoord 0).2,(hcoord 1).2,(hcoord 2).2]

/-- Strict integer separation at scale 56 gives an actual distance gap. -/
theorem IntegerBox.actual_collar_distance_gap {a b : IntegerBox} (h : a.Separated b)
    {x y : UnitSpace} (hx : x∈scaledIntegerBox 56 a) (hy : y∈scaledIntegerBox 56 b) :
    (1/56 : ℝ) ≤ dist x y := by
  obtain ⟨k,h | h⟩ := h
  · have hi : a.upper k+1 ≤ b.lower k := by omega
    have hr : (a.upper k : ℝ)+1 ≤ (b.lower k : ℝ) := by exact_mod_cast hi
    have hxy := coordinate_abs_sub_le_dist y x k
    rw [dist_comm] at hxy
    have hh := le_abs_self (y k-x k)
    linarith [(hx k).2,(hy k).1]
  · have hi : b.upper k+1 ≤ a.lower k := by omega
    have hr : (b.upper k : ℝ)+1 ≤ (a.lower k : ℝ) := by exact_mod_cast hi
    have hxy := coordinate_abs_sub_le_dist x y k
    have hh := le_abs_self (x k-y k)
    linarith [(hx k).1,(hy k).2]

namespace ClosedStripSystem
variable (s : ClosedStripSystem)

theorem inverse_collar_local_bound
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist q q' ≤ 4096*dist (s.ambientMap j q) (s.ambientMap j q'))
    (j : Fin 49) (x y : s.targetUnion)
    (hx : (x : UnitSpace)∈s.target j) (hy : (y : UnitSpace)∈s.target j) :
    dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 4096*dist x y := by
  have h := hbound j (s.gluedHomeomorph_symm_mem j x hx) (s.gluedHomeomorph_symm_mem j y hy)
  rw [s.gluedHomeomorph_symm_evaluation j x hx,s.gluedHomeomorph_symm_evaluation j y hy] at h
  exact h

private theorem collar_box_subset_target (B : Fin 49→Fin 2→IntegerBox)
    (hB : ∀j,s.target j=scaledIntegerBox 56 (B j 0)∪scaledIntegerBox 56 (B j 1))
    (j : Fin 49) (a : Fin 2) : scaledIntegerBox 56 (B j a)⊆s.target j := by
  rw [hB j]
  fin_cases a
  · exact subset_union_left
  · exact subset_union_right

/-- The actual global inverse is uniformly Lipschitz, including different-child pairs. -/
theorem inverse_collar_global_bound (B : Fin 49→Fin 2→IntegerBox)
    (hB : ∀j,s.target j=scaledIntegerBox 56 (B j 0)∪scaledIntegerBox 56 (B j 1))
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist q q' ≤ 4096*dist (s.ambientMap j q) (s.ambientMap j q'))
    (x y : s.targetUnion) :
    dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 24576*dist x y := by
  obtain ⟨i,hxi⟩ := Set.mem_iUnion.1 x.property
  obtain ⟨j,hyj⟩ := Set.mem_iUnion.1 y.property
  obtain ⟨a,hxa⟩ : ∃a : Fin 2,(x : UnitSpace)∈scaledIntegerBox 56 (B i a) := by
    rw [hB i] at hxi
    rcases hxi with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨b,hyb⟩ : ∃b : Fin 2,(y : UnitSpace)∈scaledIntegerBox 56 (B j b) := by
    rw [hB j] at hyj
    rcases hyj with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  by_cases hsep : (B i a).Separated (B j b)
  · have hg := IntegerBox.actual_collar_distance_gap hsep hxa hyb
    have hd := parameterCylinder_dist_le (s.gluedHomeomorph.symm x).property
      (s.gluedHomeomorph.symm y).property
    change dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 51 at hd
    change (1/56 : ℝ) ≤ dist x y at hg
    linarith
  · obtain ⟨z,hza,hzb,hxz,hzy⟩ := IntegerBox.actual_collar_bridge hsep hxa hyb
    have hzi := s.collar_box_subset_target B hB i a hza
    have hzj := s.collar_box_subset_target B hB j b hzb
    let z' : s.targetUnion := ⟨z,Set.mem_iUnion.2 ⟨i,hzi⟩⟩
    have hxz' := s.inverse_collar_local_bound hbound i x z' hxi hzi
    have hzy' := s.inverse_collar_local_bound hbound j z' y hzj hyj
    have ht := dist_triangle (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm z')
      (s.gluedHomeomorph.symm y)
    change dist (x : UnitSpace) (z' : UnitSpace) ≤ 3*dist x y at hxz
    change dist (z' : UnitSpace) (y : UnitSpace) ≤ 3*dist x y at hzy
    change dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm z') ≤
      4096*dist (x : UnitSpace) (z' : UnitSpace) at hxz'
    change dist (s.gluedHomeomorph.symm z') (s.gluedHomeomorph.symm y) ≤
      4096*dist (z' : UnitSpace) (y : UnitSpace) at hzy'
    linarith

theorem forward_collar_global_bound
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist (s.ambientMap j q) (s.ambientMap j q') ≤ 40*dist q q')
    (q q' : parameterCylinder) :
    dist (s.gluedHomeomorph q) (s.gluedHomeomorph q') ≤ 40*dist q q' := by
  have hf : LipschitzOnWith (40 : ℝ≥0) s.gluedAmbient parameterCylinder := by
    apply parameterCylinder_convex.lipschitzOnWith_of_finite_closed_cover parameterStrip
      parameterStrip_isClosed
    · exact parameterCylinder_cover.symm.subset
    · intro j
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [s.gluedAmbient_apply x hx.1,s.gluedAmbient_apply y hy.1,
        s.gluedMap_apply j _ hx.2,s.gluedMap_apply j _ hy.2]
      exact hbound j hx.2 hy.2
  have h := hf.dist_le_mul (q : UnitSpace) q.property (q' : UnitSpace) q'.property
  rw [s.gluedAmbient_apply _ q.property,s.gluedAmbient_apply _ q'.property] at h
  exact h

end ClosedStripSystem

theorem iCollarCore_forward_bound (q q' : parameterCylinder) :
    dist (iCollarCoreHomeomorph q) (iCollarCoreHomeomorph q') ≤ 40*dist q q' :=
  iCollarStripSystem.forward_collar_global_bound
    (fun j _ _ hq hq' => (iCollarStripMap_dist_bounds j hq hq').1) q q'

theorem lCollarCore_forward_bound (q q' : parameterCylinder) :
    dist (lCollarCoreHomeomorph q) (lCollarCoreHomeomorph q') ≤ 40*dist q q' :=
  lCollarStripSystem.forward_collar_global_bound
    (fun j _ _ hq hq' => (lCollarStripMap_dist_bounds j hq hq').1) q q'

theorem iCollarCore_inverse_bound (x y : iCollarCore) :
    dist (iCollarCoreHomeomorph.symm x) (iCollarCoreHomeomorph.symm y) ≤ 24576*dist x y :=
  iCollarStripSystem.inverse_collar_global_bound iCollarBox iCollarChild_eq_boxes
    (fun j _ _ hq hq' => (iCollarStripMap_dist_bounds j hq hq').2) x y

theorem lCollarCore_inverse_bound (x y : lCollarCore) :
    dist (lCollarCoreHomeomorph.symm x) (lCollarCoreHomeomorph.symm y) ≤ 24576*dist x y :=
  lCollarStripSystem.inverse_collar_global_bound lCollarBox lCollarChild_eq_boxes
    (fun j _ _ hq hq' => (lCollarStripMap_dist_bounds j hq hq').2) x y

/-- Genuine bilateral bound for the actual entire widened physical I core. -/
theorem iCollarCoreHomeomorph_bilipschitz (q q' : parameterCylinder) :
    dist (iCollarCoreHomeomorph q) (iCollarCoreHomeomorph q') ≤ 24576*dist q q' ∧
      dist q q' ≤ 24576*dist (iCollarCoreHomeomorph q) (iCollarCoreHomeomorph q') := by
  constructor
  · have h := iCollarCore_forward_bound q q'
    nlinarith [dist_nonneg (x:=q) (y:=q')]
  · simpa only [iCollarCoreHomeomorph.symm_apply_apply] using
      iCollarCore_inverse_bound (iCollarCoreHomeomorph q) (iCollarCoreHomeomorph q')

/-- Genuine bilateral bound for the actual entire widened physical L core. -/
theorem lCollarCoreHomeomorph_bilipschitz (q q' : parameterCylinder) :
    dist (lCollarCoreHomeomorph q) (lCollarCoreHomeomorph q') ≤ 24576*dist q q' ∧
      dist q q' ≤ 24576*dist (lCollarCoreHomeomorph q) (lCollarCoreHomeomorph q') := by
  constructor
  · have h := lCollarCore_forward_bound q q'
    nlinarith [dist_nonneg (x:=q) (y:=q')]
  · simpa only [lCollarCoreHomeomorph.symm_apply_apply] using
      lCollarCore_inverse_bound (lCollarCoreHomeomorph q) (lCollarCoreHomeomorph q')

end RicciVerification.Grushin.Wu
end
