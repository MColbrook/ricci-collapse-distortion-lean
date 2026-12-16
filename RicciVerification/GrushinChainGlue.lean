module

public import RicciVerification.GrushinCylinder
public import RicciVerification.GrushinFiniteGlue

/-! A proved finite-chain gluing theorem for actual closed-strip homeomorphisms.
Every compatibility, separation and exit-face condition is a hypothesis of
this general tool; the concrete source systems are instantiated separately. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

structure ClosedStripSystem where
  target : Fin 49→Set UnitSpace
  piece : ∀j,parameterStrip j≃ₜtarget j
  ambientMap : Fin 49→UnitSpace→UnitSpace
  piece_eq : ∀j (q : parameterStrip j),(piece j q : UnitSpace)=ambientMap j q
  continuous_map : ∀j,Continuous (ambientMap j)
  seam : ∀(k : Fin 48)(q : UnitSpace),q 2=(k.val : ℝ)+1 →
    ambientMap k.castSucc q=ambientMap k.succ q
  separated : ∀i j : Fin 49,i.val+1<j.val → Disjoint (target i) (target j)
  exit : ∀(k : Fin 48){q : UnitSpace},q∈parameterStrip k.castSucc →
    ambientMap k.castSucc q∈target k.succ → q 2=(k.val : ℝ)+1

namespace ClosedStripSystem
variable (s : ClosedStripSystem)

theorem ambient_mem (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    s.ambientMap j q∈s.target j := by
  rw [←s.piece_eq j ⟨q,hq⟩]
  exact (s.piece j ⟨q,hq⟩).property

theorem consecutive_seam {i j : Fin 49} (hji : j.val=i.val+1) (q : UnitSpace)
    (ht : q 2=(i.val : ℝ)+1) : s.ambientMap i q=s.ambientMap j q := by
  have hi : i.val<48 := by omega
  let k : Fin 48 := ⟨i.val,hi⟩
  have hki : k.castSucc=i := Fin.ext rfl
  have hkj : k.succ=j := Fin.ext (by dsimp [k]; omega)
  have h := s.seam k q ht
  simpa only [hki,hkj] using h

theorem consecutive_exit {i j : Fin 49} (hji : j.val=i.val+1) {q : UnitSpace}
    (hq : q∈parameterStrip i) (hy : s.ambientMap i q∈s.target j) :
    q 2=(i.val : ℝ)+1 := by
  have hi : i.val<48 := by omega
  let k : Fin 48 := ⟨i.val,hi⟩
  have hki : k.castSucc=i := Fin.ext rfl
  have hkj : k.succ=j := Fin.ext (by dsimp [k]; omega)
  have h := s.exit k (by simpa only [hki] using hq) (by simpa only [hki,hkj] using hy)
  exact h

/-- The actual maps agree on every overlap in the finite closed source cover. -/
theorem compatible (i j : Fin 49) {q : UnitSpace}
    (hi : q∈parameterStrip i) (hj : q∈parameterStrip j) :
    s.ambientMap i q=s.ambientMap j q := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · obtain ⟨hji,ht⟩ := parameterStrip_overlap h hi hj
    exact s.consecutive_seam hji q ht
  · have hij : i=j := Fin.ext h
    subst j
    rfl
  · obtain ⟨hij,ht⟩ := parameterStrip_overlap h hj hi
    exact (s.consecutive_seam hij q ht).symm

private theorem joint_injective_ordered {i j : Fin 49} (hij : i.val≤j.val)
    {q q' : UnitSpace} (hq : q∈parameterStrip i) (hq' : q'∈parameterStrip j)
    (he : s.ambientMap i q=s.ambientMap j q') : q=q' := by
  by_cases hsame : i=j
  · subst j
    have hv : (s.piece i ⟨q,hq⟩ : UnitSpace)=(s.piece i ⟨q',hq'⟩ : UnitSpace) := by
      simpa only [s.piece_eq] using he
    exact congrArg Subtype.val ((s.piece i).injective (Subtype.ext hv))
  · have hlt : i.val<j.val := by
      by_contra hn
      have heq : i.val=j.val := by omega
      exact hsame (Fin.ext heq)
    have hy : s.ambientMap i q∈s.target j := by rw [he]; exact s.ambient_mem j hq'
    by_cases hgap : i.val+1<j.val
    · exact (Set.disjoint_left.1 (s.separated i j hgap) (s.ambient_mem i hq) hy).elim
    · have hji : j.val=i.val+1 := by omega
      have ht := s.consecutive_exit hji hq hy
      have hqj : q∈parameterStrip j := by
        refine ⟨hq.1,hq.2.1,?_,?_⟩ <;>
          rw [hji,Nat.cast_add,Nat.cast_one] <;> linarith
      have hs := s.compatible i j hq hqj
      have hv : (s.piece j ⟨q,hqj⟩ : UnitSpace)=(s.piece j ⟨q',hq'⟩ : UnitSpace) := by
        rw [s.piece_eq,s.piece_eq]
        exact hs.symm.trans he
      exact congrArg Subtype.val ((s.piece j).injective (Subtype.ext hv))

theorem joint_injective {i j : Fin 49} {q q' : UnitSpace}
    (hq : q∈parameterStrip i) (hq' : q'∈parameterStrip j)
    (he : s.ambientMap i q=s.ambientMap j q') : q=q' := by
  rcases le_total i.val j.val with h | h
  · exact s.joint_injective_ordered h hq hq' he
  · exact (s.joint_injective_ordered h hq' hq he.symm).symm

def cylinderPiece (_s : ClosedStripSystem) (j : Fin 49) : Set parameterCylinder :=
  {q | (q : UnitSpace)∈parameterStrip j}

def forwardPiece (j : Fin 49) : C(s.cylinderPiece j,UnitSpace) :=
  ⟨fun q => s.ambientMap j q.1.1,
    (s.continuous_map j).comp (continuous_subtype_val.comp continuous_subtype_val)⟩

theorem cylinderPiece_cover : (⋃j : Fin 49,s.cylinderPiece j)=Set.univ := by
  ext q
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  have hq : (q : UnitSpace)∈⋃j : Fin 49,parameterStrip j :=
    (Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hq
  exact ⟨j,hj⟩

theorem cylinderPiece_isClosed (j : Fin 49) : IsClosed (s.cylinderPiece j) :=
  (parameterStrip_isClosed j).preimage continuous_subtype_val

theorem forwardPiece_compatible :
    ∀i j q (hi : q∈s.cylinderPiece i) (hj : q∈s.cylinderPiece j),
      s.forwardPiece i ⟨q,hi⟩=s.forwardPiece j ⟨q,hj⟩ := by
  intro i j q hi hj
  exact s.compatible i j hi hj

/-- The genuine continuous closed glue; its value on each strip is explicit. -/
def gluedMap : C(parameterCylinder,UnitSpace) :=
  finiteClosedGlue s.cylinderPiece s.forwardPiece s.forwardPiece_compatible
    s.cylinderPiece_cover s.cylinderPiece_isClosed

theorem gluedMap_apply (j : Fin 49) (q : parameterCylinder) (hq : (q : UnitSpace)∈parameterStrip j) :
    s.gluedMap q=s.ambientMap j q :=
  finiteClosedGlue_apply s.cylinderPiece s.forwardPiece s.forwardPiece_compatible
    s.cylinderPiece_cover s.cylinderPiece_isClosed j q hq

def targetUnion : Set UnitSpace := ⋃j : Fin 49,s.target j

theorem gluedMap_mem (q : parameterCylinder) : s.gluedMap q∈s.targetUnion := by
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 s.cylinderPiece_cover q
  rw [s.gluedMap_apply j q hj]
  exact Set.mem_iUnion.2 ⟨j,s.ambient_mem j hj⟩

def gluedTargetMap : C(parameterCylinder,s.targetUnion) :=
  ⟨fun q => ⟨s.gluedMap q,s.gluedMap_mem q⟩,s.gluedMap.continuous.subtype_mk _⟩

theorem gluedTargetMap_bijective : Function.Bijective s.gluedTargetMap := by
  constructor
  · intro q q' he
    obtain ⟨i,hi⟩ := Set.iUnion_eq_univ_iff.1 s.cylinderPiece_cover q
    obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 s.cylinderPiece_cover q'
    have hv := congrArg Subtype.val he
    change s.gluedMap q=s.gluedMap q' at hv
    rw [s.gluedMap_apply i q hi,s.gluedMap_apply j q' hj] at hv
    exact Subtype.ext (s.joint_injective hi hj hv)
  · intro y
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 y.property
    obtain ⟨q,hq⟩ := (s.piece j).surjective ⟨y,hj⟩
    let x : parameterCylinder := ⟨q,parameterStrip_subset_cylinder j q.property⟩
    refine ⟨x,Subtype.ext ?_⟩
    change s.gluedMap x=(y : UnitSpace)
    rw [s.gluedMap_apply j x q.property,←s.piece_eq j q]
    exact congrArg Subtype.val hq

/-- An actual homeomorphism of the whole cylinder with the entire child union. -/
def gluedHomeomorph : parameterCylinder≃ₜs.targetUnion := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  exact IsHomeomorph.homeomorph s.gluedTargetMap
    (isHomeomorph_iff_continuous_bijective.mpr ⟨s.gluedTargetMap.continuous,s.gluedTargetMap_bijective⟩)

end ClosedStripSystem
end RicciVerification.Grushin.Wu
end
