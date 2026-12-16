module

public import RicciVerification.L1LatticeAxisSymmetries
public import RicciVerification.L1CutTranslation
public import RicciVerification.L1CutRegularScales
public import Mathlib.Data.Finset.Image

/-! Actual integral-axis transport of finite-cut regularity.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new source-only leaf. Earlier NY/CK, symmetric-coordinate, planar, axis,
polygon/cone and regularity strategy participation is disclosed. The author
authored separate real polygon and graph suppliers and is excluded from
independent review of these bodies. The initial draft was source-only.
Subsequent focused native development checks are recorded separately; no
ancestor rebuild, full axiom audit or Comparator validation is asserted.

The genuine integer quarter, inverse quarter and coordinate permutations are
the accepted maps of L1LatticeAxisSymmetries, including their central correction.
Their signed-letter value covariance and original word-ball identities are
reused. The general finite-cut lemmas below take a genuine group equivalence,
an actual signed-letter equivalence and the exact word-ball supplier. No
energy or regularity conclusion is an input. Every axis instantiation pays
these algebra/word hypotheses from the actual accepted maps.

Finite-cut membership, local inside/outside volume, the FULL indexed signed
horizontal edge sum and actual inside crossings are transported exactly.
Consequently ALL FOUR original SourceRegularThrough clauses have precisely
the SAME B and N. There is no scale loss, changed cut at each ball, extra
regularity premise or discarded signed generator.

The axis selector uses Qback then a coordinate permutation for a selected
y coordinate, retaining its POSITIVE sign in the target x coordinate.
Selection takes actual indices j,target:Fin m; all other word/energy facts
include rank zero. Only the original local volume and SourceRegularThrough
objects specialize to H5, because those actual definitions have rank two.
Empty cuts and zero natural radii, B or N are included wherever the original
definitions allow them.

Owned exact cut/word/regularity statements retain their original attribution.
The finite-volume/regularity assembly adapts source_inventory's separately
credited L1RegularCutTranslations implementation, with a genuine generator
bijection added to pay the signed energy and crossing transport.
Canonical reuse is Mathlib.Data.Finset.Image (Leonardo de Moura, Jeremy Avigad,
Minchao Wu, Mario Carneiro; Microsoft 2015, Apache 2.0), its mem_map, map_inter,
map_sdiff and card_map APIs; Mathlib.Algebra.BigOperators.Group.Finset.Defs
(Johannes Hölzl 2017, Apache 2.0), especially Equiv.sum_comp; and
Mathlib.Algebra.Group.Equiv.Defs (Johannes Hölzl, Callum Sutton, Yury Kudryashov;
2018, Apache 2.0). Original canonical notices remain in those pinned files.

This proves integral-axis regularity transport. It asserts no arbitrary real
lattice rotation, model prevalence, stopping graph, corona or NY conclusion.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1AxisRegularity
noncomputable section
open Lattice L1Perimeter L1LatticeAxisSymmetries
attribute [local instance] Classical.propDecidable

def transformCut {m : ℕ} (F : Point m ≃* Point m) (A : Finset (Point m)) :
    Finset (Point m) :=
  A.map F.toEquiv.toEmbedding

theorem mem_transformCut {m : ℕ} (F : Point m ≃* Point m)
    (A : Finset (Point m)) (p : Point m) :
    F p∈transformCut F A ↔ p∈A := by
  unfold transformCut
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q,hq,he⟩
    have hqp : q=p := F.injective he
    exact hqp ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem card_transformCut {m : ℕ} (F : Point m ≃* Point m)
    (A : Finset (Point m)) : (transformCut F A).card=A.card := by
  exact Finset.card_map _

theorem cutIndicator_transformCut {m : ℕ} (F : Point m ≃* Point m)
    (A : Finset (Point m)) (p : Point m) :
    cutIndicator (transformCut F A) (F p)=cutIndicator A p := by
  simp only [cutIndicator,mem_transformCut]

theorem cutIndicator_transformCut_symm {m : ℕ} (F : Point m ≃* Point m)
    (A : Finset (Point m)) (q : Point m) :
    cutIndicator (transformCut F A) q=cutIndicator A (F.symm q) := by
  obtain ⟨p,rfl⟩ := F.surjective q
  simpa only [F.symm_apply_apply] using cutIndicator_transformCut F A p

theorem transformCut_inverse {m : ℕ} (F : Point m ≃* Point m)
    (A : Finset (Point m)) :
    transformCut F.symm (transformCut F A)=A := by
  ext p
  have h := mem_transformCut F.symm (transformCut F A) (F p)
  simpa only [F.symm_apply_apply,mem_transformCut] using h

theorem letter_symm_value {m : ℕ} (F : Point m ≃* Point m)
    (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value) (s : Letter m) :
    (e.symm s).value=F.symm s.value := by
  apply F.injective
  simpa only [F.apply_symm_apply,e.apply_symm_apply] using (hvalue (e.symm s)).symm

theorem wordBall_symm_iff {m : ℕ} (F : Point m ≃* Point m)
    (hword : ∀(p : Point m) (R : ℕ),F p∈wordBall m R ↔ p∈wordBall m R)
    (p : Point m) (R : ℕ) :
    F.symm p∈wordBall m R ↔ p∈wordBall m R := by
  simpa only [F.apply_symm_apply] using (hword (F.symm p) R).symm

theorem leftWordBall_transformCut {m : ℕ} (F : Point m ≃* Point m)
    (hword : ∀(p : Point m) (R : ℕ),F p∈wordBall m R ↔ p∈wordBall m R)
    (a : Point m) (R : ℕ) :
    leftWordBall (F a) R=transformCut F (leftWordBall a R) := by
  ext q
  obtain ⟨p,rfl⟩ := F.surjective q
  rw [mem_transformCut F (leftWordBall a R) p,mem_leftWordBall,mem_leftWordBall]
  have he : (F a)⁻¹*F p=F (a⁻¹*p) := by
    simp only [map_mul,map_inv]
  rw [he,hword]

theorem localCutVolume_transformCut (F : Point 2 ≃* Point 2)
    (hword : ∀(p : Point 2) (R : ℕ),F p∈wordBall 2 R ↔ p∈wordBall 2 R)
    (A : Finset (Point 2)) (a : Point 2) (R : ℕ) :
    localCutVolume (transformCut F A) (F a) R=localCutVolume A a R := by
  unfold localCutVolume
  rw [leftWordBall_transformCut F hword a R]
  unfold transformCut
  rw [←Finset.map_inter,Finset.card_map]

theorem localOutsideVolume_transformCut (F : Point 2 ≃* Point 2)
    (hword : ∀(p : Point 2) (R : ℕ),F p∈wordBall 2 R ↔ p∈wordBall 2 R)
    (A : Finset (Point 2)) (a : Point 2) (R : ℕ) :
    localOutsideVolume (transformCut F A) (F a) R=localOutsideVolume A a R := by
  unfold localOutsideVolume
  rw [leftWordBall_transformCut F hword a R]
  unfold transformCut
  rw [←Finset.map_sdiff,Finset.card_map]

/-- Reindex every actual signed generator. The target is the same arbitrary
NormedAddCommGroup used by the actual energy definition; no CompleteSpace
instance is required. -/
theorem leftHorizontalEnergy_pullback {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m ≃* Point m) (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value)
    (hword : ∀(p : Point m) (R : ℕ),F p∈wordBall m R ↔ p∈wordBall m R)
    (f : Point m→E) (a : Point m) (R : ℕ) :
    leftHorizontalEnergy (fun x => f (F.symm x)) (F a) R=
      leftHorizontalEnergy f a R := by
  classical
  unfold leftHorizontalEnergy
  rw [leftWordBall_transformCut F hword a R]
  simp only [transformCut,Finset.sum_map,Equiv.toEmbedding_apply]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    (∑s : Letter m,‖f (F.symm (F x*s.value))-f (F.symm (F x))‖)=
        ∑s : Letter m,‖f (F.symm (F x*(e s).value))-f (F.symm (F x))‖ :=
      (_root_.Equiv.sum_comp e
        (fun s : Letter m => ‖f (F.symm (F x*s.value))-f (F.symm (F x))‖)).symm
    _=∑s : Letter m,‖f (x*s.value)-f x‖ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hvalue s,←F.map_mul,F.symm_apply_apply,F.symm_apply_apply]

theorem leftHorizontalEnergy_cut_transformCut {m : ℕ}
    (F : Point m ≃* Point m) (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value)
    (hword : ∀(p : Point m) (R : ℕ),F p∈wordBall m R ↔ p∈wordBall m R)
    (A : Finset (Point m)) (a : Point m) (R : ℕ) :
    leftHorizontalEnergy (cutIndicator (transformCut F A)) (F a) R=
      leftHorizontalEnergy (cutIndicator A) a R := by
  have hfun : (fun x => cutIndicator A (F.symm x))=cutIndicator (transformCut F A) := by
    funext x
    exact (cutIndicator_transformCut_symm F A x).symm
  rw [←hfun]
  exact leftHorizontalEnergy_pullback F e hvalue hword (cutIndicator A) a R

/-- The exact original right-generator crossing is preserved. -/
theorem inside_crossing_transform_iff {m : ℕ}
    (F : Point m ≃* Point m) (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value)
    (A : Finset (Point m)) (p : Point m) (s : Letter m) :
    (F p∈transformCut F A ∧ F p*(e s).value∉transformCut F A) ↔
      (p∈A ∧ p*s.value∉A) := by
  simp only [hvalue,←F.map_mul,mem_transformCut]

theorem inside_boundary_transform_iff {m : ℕ}
    (F : Point m ≃* Point m) (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value)
    (A : Finset (Point m)) (p : Point m) :
    (F p∈transformCut F A ∧ ∃s : Letter m,F p*s.value∉transformCut F A) ↔
      (p∈A ∧ ∃s : Letter m,p*s.value∉A) := by
  constructor
  · rintro ⟨hp,s,hs⟩
    have hcross : F p∈transformCut F A ∧
        F p*(e (e.symm s)).value∉transformCut F A := by
      simpa only [e.apply_symm_apply] using And.intro hp hs
    have h := (inside_crossing_transform_iff F e hvalue A p (e.symm s)).mp hcross
    exact ⟨h.1,e.symm s,h.2⟩
  · rintro ⟨hp,s,hs⟩
    have h := (inside_crossing_transform_iff F e hvalue A p s).mpr ⟨hp,hs⟩
    exact ⟨h.1,e s,h.2⟩

/-- Equality of the ACTUAL finite sets of inside crossing starts for a fixed
signed generator, not merely their cardinalities. -/
theorem inside_crossing_filter_transform {m : ℕ}
    (F : Point m ≃* Point m) (e : Letter m ≃ Letter m)
    (hvalue : ∀s : Letter m,(e s).value=F s.value)
    (A : Finset (Point m)) (s : Letter m) :
    (transformCut F A).filter (fun p => p*(e s).value∉transformCut F A)=
      transformCut F (A.filter (fun p => p*s.value∉A)) := by
  ext q
  obtain ⟨p,rfl⟩ := F.surjective q
  rw [mem_transformCut F (A.filter (fun p => p*s.value∉A)) p,
    Finset.mem_filter,Finset.mem_filter]
  exact inside_crossing_transform_iff F e hvalue A p s

/-- All four original inequalities, with the SAME coefficient and horizon. -/
theorem sourceRegularThrough_transformCut
    (F : Point 2 ≃* Point 2) (e : Letter 2 ≃ Letter 2)
    (hvalue : ∀s : Letter 2,(e s).value=F s.value)
    (hword : ∀(p : Point 2) (R : ℕ),F p∈wordBall 2 R ↔ p∈wordBall 2 R)
    (A : Finset (Point 2)) (B N : ℕ) (hreg : SourceRegularThrough A B N) :
    SourceRegularThrough (transformCut F A) B N := by
  rcases hreg with ⟨hInside,hOutside,hEnergy,hBoundary⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrN
    obtain ⟨p,rfl⟩ := F.surjective a
    have hp : p∈A := (mem_transformCut F A p).mp ha
    rw [localCutVolume_transformCut F hword]
    exact hInside p hp r hr hrN
  · intro a ha r hr hrN
    obtain ⟨p,rfl⟩ := F.surjective a
    have hp : p∉A := by
      intro hpA
      exact ha ((mem_transformCut F A p).mpr hpA)
    rw [localOutsideVolume_transformCut F hword]
    exact hOutside p hp r hr hrN
  · intro a r hr hrN
    obtain ⟨p,rfl⟩ := F.surjective a
    rw [leftHorizontalEnergy_cut_transformCut F e hvalue hword]
    exact hEnergy p r hr hrN
  · intro a s ha has r hr hrN
    obtain ⟨p,rfl⟩ := F.surjective a
    obtain ⟨t,rfl⟩ := e.surjective s
    have h := (inside_crossing_transform_iff F e hvalue A p t).mp ⟨ha,has⟩
    rw [leftHorizontalEnergy_cut_transformCut F e hvalue hword]
    exact hBoundary p t h.1 h.2 r hr hrN

theorem sourceRegularThrough_transformCut_iff
    (F : Point 2 ≃* Point 2) (e : Letter 2 ≃ Letter 2)
    (hvalue : ∀s : Letter 2,(e s).value=F s.value)
    (hword : ∀(p : Point 2) (R : ℕ),F p∈wordBall 2 R ↔ p∈wordBall 2 R)
    (A : Finset (Point 2)) (B N : ℕ) :
    SourceRegularThrough (transformCut F A) B N ↔ SourceRegularThrough A B N := by
  constructor
  · intro h
    have hh := sourceRegularThrough_transformCut F.symm e.symm
      (letter_symm_value F e hvalue) (wordBall_symm_iff F hword)
      (transformCut F A) B N h
    simpa only [transformCut_inverse] using hh
  · exact sourceRegularThrough_transformCut F e hvalue hword A B N

def quarterLetterEquiv (m : ℕ) : Letter m ≃ Letter m where
  toFun := quarterLetter
  invFun := quarterBackLetter
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

def permuteLetterEquiv {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Letter m ≃ Letter m where
  toFun := permuteLetter e
  invFun := permuteLetter e.symm
  left_inv s := by cases s <;> simp [permuteLetter]
  right_inv s := by cases s <;> simp [permuteLetter]

def quarterCut {m : ℕ} (A : Finset (Point m)) : Finset (Point m) :=
  transformCut (quarterEquiv m) A

def quarterBackCut {m : ℕ} (A : Finset (Point m)) : Finset (Point m) :=
  transformCut (quarterEquiv m).symm A

def permutedCut {m : ℕ} (e : Equiv.Perm (Fin m)) (A : Finset (Point m)) :
    Finset (Point m) :=
  transformCut (permuteEquiv e) A

theorem sourceRegularThrough_quarterCut_iff (A : Finset (Point 2)) (B N : ℕ) :
    SourceRegularThrough (quarterCut A) B N ↔ SourceRegularThrough A B N := by
  exact sourceRegularThrough_transformCut_iff (quarterEquiv 2) (quarterLetterEquiv 2)
    quarterLetter_value (fun p _R => quarter_mem_wordBall_iff p) A B N

theorem sourceRegularThrough_quarterBackCut_iff (A : Finset (Point 2)) (B N : ℕ) :
    SourceRegularThrough (quarterBackCut A) B N ↔ SourceRegularThrough A B N := by
  apply sourceRegularThrough_transformCut_iff (quarterEquiv 2).symm
    (quarterLetterEquiv 2).symm
  · exact letter_symm_value (quarterEquiv 2) (quarterLetterEquiv 2) quarterLetter_value
  · exact wordBall_symm_iff (quarterEquiv 2) (fun p _R => quarter_mem_wordBall_iff p)

theorem sourceRegularThrough_permutedCut_iff
    (e : Equiv.Perm (Fin 2)) (A : Finset (Point 2)) (B N : ℕ) :
    SourceRegularThrough (permutedCut e A) B N ↔ SourceRegularThrough A B N := by
  exact sourceRegularThrough_transformCut_iff (permuteEquiv e) (permuteLetterEquiv e)
    (permuteLetter_value e) (fun p _R => permute_mem_wordBall_iff e p) A B N

/-- A positive-sign selected-y coordinate uses Qback BEFORE the permutation. -/
def axisEquiv {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) :
    Point m ≃* Point m :=
  if side then (quarterEquiv m).symm.trans (permuteEquiv e) else permuteEquiv e

def axisLetterEquiv {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) :
    Letter m ≃ Letter m :=
  if side then (quarterLetterEquiv m).symm.trans (permuteLetterEquiv e)
  else permuteLetterEquiv e

theorem axisLetterEquiv_value {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (s : Letter m) :
    (axisLetterEquiv side e s).value=axisEquiv side e s.value := by
  cases side
  · exact permuteLetter_value e s
  · change (permuteLetter e (quarterBackLetter s)).value=
      permute e (quarterBack s.value)
    rw [permuteLetter_value,quarterBackLetter_value]

theorem axisEquiv_wordBall_iff {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p : Point m) (R : ℕ) :
    axisEquiv side e p∈wordBall m R ↔ p∈wordBall m R := by
  cases side
  · exact permute_mem_wordBall_iff e p
  · change permute e (quarterBack p)∈wordBall m R ↔ p∈wordBall m R
    rw [permute_mem_wordBall_iff]
    exact wordBall_symm_iff (quarterEquiv m) (fun p _R => quarter_mem_wordBall_iff p) p R

def axisCut {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (A : Finset (Point m)) : Finset (Point m) :=
  transformCut (axisEquiv side e) A

theorem axisEquiv_selected {m : ℕ} (side : Bool) (j target : Fin m)
    (p : Point m) :
    (axisEquiv side (Equiv.swap target j) p).x target=
      if side then p.y j else p.x j := by
  cases side
  · change p.x ((Equiv.swap target j) target)=p.x j
    rw [Equiv.swap_apply_left]
  · change p.y ((Equiv.swap target j) target)=p.y j
    rw [Equiv.swap_apply_left]

theorem axisCut_local_volumes (side : Bool) (e : Equiv.Perm (Fin 2))
    (A : Finset (Point 2)) (a : Point 2) (R : ℕ) :
    localCutVolume (axisCut side e A) (axisEquiv side e a) R=localCutVolume A a R ∧
      localOutsideVolume (axisCut side e A) (axisEquiv side e a) R=
        localOutsideVolume A a R := by
  exact ⟨localCutVolume_transformCut (axisEquiv side e) (axisEquiv_wordBall_iff side e) A a R,
    localOutsideVolume_transformCut (axisEquiv side e) (axisEquiv_wordBall_iff side e) A a R⟩

theorem axisCut_horizontal_energy {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (A : Finset (Point m)) (a : Point m) (R : ℕ) :
    leftHorizontalEnergy (cutIndicator (axisCut side e A)) (axisEquiv side e a) R=
      leftHorizontalEnergy (cutIndicator A) a R := by
  exact leftHorizontalEnergy_cut_transformCut (axisEquiv side e) (axisLetterEquiv side e)
    (axisLetterEquiv_value side e) (axisEquiv_wordBall_iff side e) A a R

theorem axisCut_inside_crossing_iff {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (A : Finset (Point m)) (p : Point m) (s : Letter m) :
    (axisEquiv side e p∈axisCut side e A ∧
      axisEquiv side e p*(axisLetterEquiv side e s).value∉axisCut side e A) ↔
        (p∈A ∧ p*s.value∉A) := by
  exact inside_crossing_transform_iff (axisEquiv side e) (axisLetterEquiv side e)
    (axisLetterEquiv_value side e) A p s

theorem sourceRegularThrough_axisCut_iff
    (side : Bool) (e : Equiv.Perm (Fin 2))
    (A : Finset (Point 2)) (B N : ℕ) :
    SourceRegularThrough (axisCut side e A) B N ↔ SourceRegularThrough A B N := by
  exact sourceRegularThrough_transformCut_iff (axisEquiv side e) (axisLetterEquiv side e)
    (axisLetterEquiv_value side e) (axisEquiv_wordBall_iff side e) A B N

theorem sourceRegularThrough_axisCut
    (side : Bool) (e : Equiv.Perm (Fin 2))
    (A : Finset (Point 2)) (B N : ℕ) (hreg : SourceRegularThrough A B N) :
    SourceRegularThrough (axisCut side e A) B N :=
  (sourceRegularThrough_axisCut_iff side e A B N).mpr hreg

end
end RicciVerification.L1AxisRegularity
end

#print axioms RicciVerification.L1AxisRegularity.transformCut
#print axioms RicciVerification.L1AxisRegularity.mem_transformCut
#print axioms RicciVerification.L1AxisRegularity.card_transformCut
#print axioms RicciVerification.L1AxisRegularity.cutIndicator_transformCut
#print axioms RicciVerification.L1AxisRegularity.cutIndicator_transformCut_symm
#print axioms RicciVerification.L1AxisRegularity.transformCut_inverse
#print axioms RicciVerification.L1AxisRegularity.letter_symm_value
#print axioms RicciVerification.L1AxisRegularity.wordBall_symm_iff
#print axioms RicciVerification.L1AxisRegularity.leftWordBall_transformCut
#print axioms RicciVerification.L1AxisRegularity.localCutVolume_transformCut
#print axioms RicciVerification.L1AxisRegularity.localOutsideVolume_transformCut
#print axioms RicciVerification.L1AxisRegularity.leftHorizontalEnergy_pullback
#print axioms RicciVerification.L1AxisRegularity.leftHorizontalEnergy_cut_transformCut
#print axioms RicciVerification.L1AxisRegularity.inside_crossing_transform_iff
#print axioms RicciVerification.L1AxisRegularity.inside_boundary_transform_iff
#print axioms RicciVerification.L1AxisRegularity.inside_crossing_filter_transform
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_transformCut
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_transformCut_iff
#print axioms RicciVerification.L1AxisRegularity.quarterLetterEquiv
#print axioms RicciVerification.L1AxisRegularity.permuteLetterEquiv
#print axioms RicciVerification.L1AxisRegularity.quarterCut
#print axioms RicciVerification.L1AxisRegularity.quarterBackCut
#print axioms RicciVerification.L1AxisRegularity.permutedCut
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_quarterCut_iff
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_quarterBackCut_iff
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_permutedCut_iff
#print axioms RicciVerification.L1AxisRegularity.axisEquiv
#print axioms RicciVerification.L1AxisRegularity.axisLetterEquiv
#print axioms RicciVerification.L1AxisRegularity.axisLetterEquiv_value
#print axioms RicciVerification.L1AxisRegularity.axisEquiv_wordBall_iff
#print axioms RicciVerification.L1AxisRegularity.axisCut
#print axioms RicciVerification.L1AxisRegularity.axisEquiv_selected
#print axioms RicciVerification.L1AxisRegularity.axisCut_local_volumes
#print axioms RicciVerification.L1AxisRegularity.axisCut_horizontal_energy
#print axioms RicciVerification.L1AxisRegularity.axisCut_inside_crossing_iff
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_axisCut_iff
#print axioms RicciVerification.L1AxisRegularity.sourceRegularThrough_axisCut
