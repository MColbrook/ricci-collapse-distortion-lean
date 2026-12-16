module

public import RicciVerification.GrushinBoxBridge

/-! Absolute global inverse bounds for the actual finite Wu core homeomorphisms.
The proof handles different child boxes using explicit distance gaps or a
coordinatewise bridge in their actual intersection. Compactness alone is
not used to infer a quantitative bound. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
namespace ClosedStripSystem
variable (s : ClosedStripSystem)

theorem gluedHomeomorph_symm_mem (j : Fin 49) (y : s.targetUnion)
    (hy : (y : UnitSpace)∈s.target j) :
    (s.gluedHomeomorph.symm y : UnitSpace)∈parameterStrip j := by
  obtain ⟨q,hq⟩ := (s.piece j).surjective ⟨y,hy⟩
  let x : parameterCylinder := ⟨q,parameterStrip_subset_cylinder j q.property⟩
  have he : s.gluedHomeomorph x=y := by
    apply Subtype.ext
    change s.gluedMap x=(y : UnitSpace)
    rw [s.gluedMap_apply j x q.property,←s.piece_eq j q]
    exact congrArg Subtype.val hq
  have he' : s.gluedHomeomorph.symm y=x := by
    rw [←he,s.gluedHomeomorph.symm_apply_apply]
  rw [he']
  exact q.property

theorem gluedHomeomorph_symm_evaluation (j : Fin 49) (y : s.targetUnion)
    (hy : (y : UnitSpace)∈s.target j) :
    s.ambientMap j (s.gluedHomeomorph.symm y)=(y : UnitSpace) := by
  rw [←s.gluedMap_apply j _ (s.gluedHomeomorph_symm_mem j y hy)]
  exact congrArg Subtype.val (s.gluedHomeomorph.apply_symm_apply y)

theorem inverse_local_bound
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist q q' ≤ 212*dist (s.ambientMap j q) (s.ambientMap j q'))
    (j : Fin 49) (x y : s.targetUnion)
    (hx : (x : UnitSpace)∈s.target j) (hy : (y : UnitSpace)∈s.target j) :
    dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 212*dist x y := by
  have h := hbound j (s.gluedHomeomorph_symm_mem j x hx) (s.gluedHomeomorph_symm_mem j y hy)
  rw [s.gluedHomeomorph_symm_evaluation j x hx,s.gluedHomeomorph_symm_evaluation j y hy] at h
  exact h

private theorem box_subset_target (B : Fin 49→Fin 2→IntegerBox)
    (hB : ∀j,s.target j=scaledIntegerBox 14 (B j 0)∪scaledIntegerBox 14 (B j 1))
    (j : Fin 49) (a : Fin 2) : scaledIntegerBox 14 (B j a)⊆s.target j := by
  rw [hB j]
  fin_cases a
  · exact subset_union_left
  · exact subset_union_right

/-- The actual global inverse is uniformly Lipschitz, including different-child pairs. -/
theorem inverse_global_bound (B : Fin 49→Fin 2→IntegerBox)
    (hB : ∀j,s.target j=scaledIntegerBox 14 (B j 0)∪scaledIntegerBox 14 (B j 1))
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist q q' ≤ 212*dist (s.ambientMap j q) (s.ambientMap j q'))
    (x y : s.targetUnion) :
    dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 1272*dist x y := by
  obtain ⟨i,hxi⟩ := Set.mem_iUnion.1 x.property
  obtain ⟨j,hyj⟩ := Set.mem_iUnion.1 y.property
  obtain ⟨a,hxa⟩ : ∃a : Fin 2,(x : UnitSpace)∈scaledIntegerBox 14 (B i a) := by
    rw [hB i] at hxi
    rcases hxi with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨b,hyb⟩ : ∃b : Fin 2,(y : UnitSpace)∈scaledIntegerBox 14 (B j b) := by
    rw [hB j] at hyj
    rcases hyj with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  by_cases hsep : (B i a).Separated (B j b)
  · have hg := IntegerBox.actual_distance_gap hsep hxa hyb
    have hd := parameterCylinder_dist_le (s.gluedHomeomorph.symm x).property
      (s.gluedHomeomorph.symm y).property
    change dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm y) ≤ 51 at hd
    change (1/14 : ℝ) ≤ dist x y at hg
    linarith
  · obtain ⟨z,hza,hzb,hxz,hzy⟩ := IntegerBox.actual_bridge hsep hxa hyb
    have hzi := s.box_subset_target B hB i a hza
    have hzj := s.box_subset_target B hB j b hzb
    let z' : s.targetUnion := ⟨z,Set.mem_iUnion.2 ⟨i,hzi⟩⟩
    have hxz' := s.inverse_local_bound hbound i x z' hxi hzi
    have hzy' := s.inverse_local_bound hbound j z' y hzj hyj
    have ht := dist_triangle (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm z')
      (s.gluedHomeomorph.symm y)
    change dist (x : UnitSpace) (z' : UnitSpace) ≤ 3*dist x y at hxz
    change dist (z' : UnitSpace) (y : UnitSpace) ≤ 3*dist x y at hzy
    change dist (s.gluedHomeomorph.symm x) (s.gluedHomeomorph.symm z') ≤
      212*dist (x : UnitSpace) (z' : UnitSpace) at hxz'
    change dist (s.gluedHomeomorph.symm z') (s.gluedHomeomorph.symm y) ≤
      212*dist (z' : UnitSpace) (y : UnitSpace) at hzy'
    linarith

end ClosedStripSystem

theorem iCore_inverse_bound (x y : iClosedStripSystem.targetUnion) :
    dist (iClosedStripSystem.gluedHomeomorph.symm x) (iClosedStripSystem.gluedHomeomorph.symm y) ≤
      1272*dist x y := by
  exact iClosedStripSystem.inverse_global_bound iChildBox iChildBlock_eq_boxes
    (fun j _ _ hq hq' => (iStripMap_dist_bounds j hq hq').2) x y

theorem lCore_inverse_bound (x y : lClosedStripSystem.targetUnion) :
    dist (lClosedStripSystem.gluedHomeomorph.symm x) (lClosedStripSystem.gluedHomeomorph.symm y) ≤
      1272*dist x y := by
  exact lClosedStripSystem.inverse_global_bound lChildBox lChildBlock_eq_boxes
    (fun j _ _ hq hq' => (lStripMap_dist_bounds j hq hq').2) x y

end RicciVerification.Grushin.Wu
end
