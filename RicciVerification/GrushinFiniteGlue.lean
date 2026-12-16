module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Genuine finite closed-cover gluing for explicit source core maps.
The map is constructed by Set.liftCover and canonical locally finite pasting.
If the actual piece homeomorphisms and inverse pieces agree on overlaps,
their constructed finite glues are mutual inverses. This is a general
proved tool; the source child-strip seam data must still be instantiated. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

section ClosedGlue
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
  (S : ι→Set X) (φ : ∀i,C(S i,Y))
  (hφ : ∀i j x (hxi : x∈S i) (hxj : x∈S j),φ i ⟨x,hxi⟩=φ j ⟨x,hxj⟩)
  (hS : ⋃i,S i=univ) (hclosed : ∀i,IsClosed (S i))

/-- The actual continuous map pasted from finitely many closed source pieces. -/
def finiteClosedGlue : C(X,Y) where
  toFun := Set.liftCover S (fun i => φ i) hφ hS
  continuous_toFun := by
    apply (locallyFinite_of_finite S).continuous hS hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (S i).domRestrict (Set.liftCover S (fun i => φ i) hφ hS)=(φ i : S i→Y) := by
      funext x
      exact Set.liftCover_coe x
    rw [heq]
    exact (φ i).continuous

theorem finiteClosedGlue_apply (i : ι) (x : X) (hx : x∈S i) :
    finiteClosedGlue S φ hφ hS hclosed x=φ i ⟨x,hx⟩ := by
  exact Set.liftCover_of_mem (S:=S) (f:=fun i => φ i) (hf:=hφ) (hS:=hS) hx

end ClosedGlue

section HomeomorphGlue
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
  (S : ι→Set X) (T : ι→Set Y) (φ : ∀i,S i≃ₜT i)
  (hφ : ∀i j x (hxi : x∈S i) (hxj : x∈S j),
    (φ i ⟨x,hxi⟩ : Y)=(φ j ⟨x,hxj⟩ : Y))
  (hψ : ∀i j y (hyi : y∈T i) (hyj : y∈T j),
    ((φ i).symm ⟨y,hyi⟩ : X)=((φ j).symm ⟨y,hyj⟩ : X))
  (hS : ⋃i,S i=univ) (hT : ⋃i,T i=univ)
  (hclosedS : ∀i,IsClosed (S i)) (hclosedT : ∀i,IsClosed (T i))

abbrev closedGlueForwardPiece (i : ι) : C(S i,Y) :=
  ⟨fun x => (φ i x : Y),continuous_subtypeVal.comp (φ i).continuous⟩

abbrev closedGlueInversePiece (i : ι) : C(T i,X) :=
  ⟨fun y => ((φ i).symm y : X),continuous_subtypeVal.comp (φ i).symm.continuous⟩

/-- Actual mutually inverse finite closed glues of compatible piece homeomorphisms. -/
def finiteClosedGlueHomeomorph : X≃ₜY where
  toFun := finiteClosedGlue S (closedGlueForwardPiece S T φ) hφ hS hclosedS
  invFun := finiteClosedGlue T (closedGlueInversePiece S T φ) hψ hT hclosedT
  left_inv x := by
    obtain ⟨i,hxi⟩ := Set.iUnion_eq_univ_iff.1 hS x
    rw [finiteClosedGlue_apply S (closedGlueForwardPiece S T φ) hφ hS hclosedS i x hxi]
    change (finiteClosedGlue T (closedGlueInversePiece S T φ) hψ hT hclosedT)
      (φ i ⟨x,hxi⟩ : Y)=x
    have hyi : (φ i ⟨x,hxi⟩ : Y)∈T i := (φ i ⟨x,hxi⟩).property
    rw [finiteClosedGlue_apply T (closedGlueInversePiece S T φ) hψ hT hclosedT i _ hyi]
    exact congrArg Subtype.val ((φ i).symm_apply_apply ⟨x,hxi⟩)
  right_inv y := by
    obtain ⟨i,hyi⟩ := Set.iUnion_eq_univ_iff.1 hT y
    rw [finiteClosedGlue_apply T (closedGlueInversePiece S T φ) hψ hT hclosedT i y hyi]
    change (finiteClosedGlue S (closedGlueForwardPiece S T φ) hφ hS hclosedS)
      ((φ i).symm ⟨y,hyi⟩ : X)=y
    have hxi : ((φ i).symm ⟨y,hyi⟩ : X)∈S i := ((φ i).symm ⟨y,hyi⟩).property
    rw [finiteClosedGlue_apply S (closedGlueForwardPiece S T φ) hφ hS hclosedS i _ hxi]
    exact congrArg Subtype.val ((φ i).apply_symm_apply ⟨y,hyi⟩)
  continuous_toFun := (finiteClosedGlue S (closedGlueForwardPiece S T φ) hφ hS hclosedS).continuous
  continuous_invFun := (finiteClosedGlue T (closedGlueInversePiece S T φ) hψ hT hclosedT).continuous

end HomeomorphGlue
end RicciVerification.Grushin.Wu
end
