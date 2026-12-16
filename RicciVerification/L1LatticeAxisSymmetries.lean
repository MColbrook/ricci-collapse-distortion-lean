module

public import RicciVerification.L1PlanarVerticalBands
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Actual integral axis symmetries of the source Heisenberg word metric.

Primary Codex AI implementation, excluded from independent body review.
Owned lattice group/word objects and doubled-symmetric-coordinate proofs
retain their original recorded authorship. Canonical group equivalences,
finite reindexing, signed letters, list maps and kernel ring arithmetic
retain the pinned Mathlib Apache 2.0 notices and original contributors.

The quarter turn is ACTUALLY (x,y,z)->(-y,x,z-sum x*y), with integral central
correction. It preserves the doubled symmetric height, the actual group law
and the signed-generator word balls. Arbitrary index permutations also have
actual group inverses and preserve word balls. These are integral group
symmetries, not the coordinate-only bijections used for strip counting.
No rotation of an arbitrary real plane is assumed to preserve the lattice.
The all-rank statements include rank zero. No corona/graph or NY estimate
is asserted by these algebraic suppliers.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1LatticeAxisSymmetries
noncomputable section
open Lattice L1Perimeter
attribute [local instance] Classical.propDecidable

def quarter {m : ℕ} (p : Point m) : Point m :=
  ⟨-p.y,p.x,p.z-∑j,p.x j*p.y j⟩

def quarterBack {m : ℕ} (p : Point m) : Point m :=
  ⟨p.y,-p.x,p.z-∑j,p.x j*p.y j⟩

theorem eq_of_horizontal_doubled_height {m : ℕ} (p q : Point m)
    (hx : p.x=q.x) (hy : p.y=q.y)
    (hz : doubledSymmetricZ p=doubledSymmetricZ q) : p=q := by
  apply Point.ext hx hy
  unfold doubledSymmetricZ at hz
  rw [hx,hy] at hz
  omega

theorem quarter_doubled_height {m : ℕ} (p : Point m) :
    doubledSymmetricZ (quarter p)=doubledSymmetricZ p := by
  have he : (∑j : Fin m,p.y j*p.x j)=∑j : Fin m,p.x j*p.y j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [doubledSymmetricZ,quarter,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [he]
  ring

theorem quarterBack_doubled_height {m : ℕ} (p : Point m) :
    doubledSymmetricZ (quarterBack p)=doubledSymmetricZ p := by
  have he : (∑j : Fin m,p.y j*p.x j)=∑j : Fin m,p.x j*p.y j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [doubledSymmetricZ,quarterBack,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [he]
  ring

theorem quarterBack_quarter {m : ℕ} (p : Point m) : quarterBack (quarter p)=p := by
  apply eq_of_horizontal_doubled_height
  · rfl
  · funext j
    simp only [quarterBack,quarter,Pi.neg_apply,neg_neg]
  · rw [quarterBack_doubled_height,quarter_doubled_height]

theorem quarter_quarterBack {m : ℕ} (p : Point m) : quarter (quarterBack p)=p := by
  apply eq_of_horizontal_doubled_height
  · funext j
    simp only [quarterBack,quarter,Pi.neg_apply,neg_neg]
  · rfl
  · rw [quarter_doubled_height,quarterBack_doubled_height]

theorem quarter_injective (m : ℕ) : Function.Injective (@quarter m) := by
  intro p q he
  have h := congrArg quarterBack he
  simpa only [quarterBack_quarter] using h

theorem quarter_mul {m : ℕ} (p q : Point m) : quarter (p*q)=quarter p*quarter q := by
  apply eq_of_horizontal_doubled_height
  · funext j
    change -(p.y j+q.y j)= -p.y j+ -q.y j
    ring
  · rfl
  · simp only [quarter_doubled_height,doubledSymmetricZ_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [quarter,Pi.neg_apply]
    ring

def quarterEquiv (m : ℕ) : Point m≃*Point m where
  toFun := quarter
  invFun := quarterBack
  left_inv := quarterBack_quarter
  right_inv := quarter_quarterBack
  map_mul' := quarter_mul

theorem quarterBack_mul {m : ℕ} (p q : Point m) :
    quarterBack (p*q)=quarterBack p*quarterBack q := by
  apply quarter_injective m
  rw [quarter_mul,quarter_quarterBack,quarter_quarterBack,quarter_quarterBack]

def quarterLetter {m : ℕ} : Letter m→Letter m
  | .xPos j => .yPos j
  | .xNeg j => .yNeg j
  | .yPos j => .xNeg j
  | .yNeg j => .xPos j

def quarterBackLetter {m : ℕ} : Letter m→Letter m
  | .xPos j => .yNeg j
  | .xNeg j => .yPos j
  | .yPos j => .xPos j
  | .yNeg j => .xNeg j

theorem quarterLetter_value {m : ℕ} (s : Letter m) :
    (quarterLetter s).value=quarter s.value := by
  cases s <;> ext j <;>
    simp [quarterLetter,quarter,Letter.value,Pi.single_apply] <;> split_ifs <;> simp_all

theorem quarterBackLetter_value {m : ℕ} (s : Letter m) :
    (quarterBackLetter s).value=quarterBack s.value := by
  cases s <;> ext j <;>
    simp [quarterBackLetter,quarterBack,Letter.value,Pi.single_apply] <;> split_ifs <;> simp_all

theorem evaluate_quarter {m : ℕ} (w : List (Letter m)) :
    evaluate (w.map quarterLetter)=quarter (evaluate w) := by
  induction w with
  | nil =>
    change (1 : Point m)=quarter 1
    exact (quarterEquiv m).map_one.symm
  | cons a w ih =>
    simp only [List.map_cons,evaluate_cons,ih,quarterLetter_value,quarter_mul]

theorem evaluate_quarterBack {m : ℕ} (w : List (Letter m)) :
    evaluate (w.map quarterBackLetter)=quarterBack (evaluate w) := by
  induction w with
  | nil =>
    change (1 : Point m)=quarterBack 1
    ext j <;> simp [quarterBack]
  | cons a w ih =>
    simp only [List.map_cons,evaluate_cons,ih,quarterBackLetter_value,quarterBack_mul]

theorem quarter_wordBall {m R : ℕ} {p : Point m} (hp : p∈wordBall m R) :
    quarter p∈wordBall m R := by
  obtain ⟨w,hw,rfl⟩ := hp
  exact ⟨w.map quarterLetter,by simpa only [List.length_map] using hw,evaluate_quarter w⟩

theorem quarterBack_wordBall {m R : ℕ} {p : Point m} (hp : p∈wordBall m R) :
    quarterBack p∈wordBall m R := by
  obtain ⟨w,hw,rfl⟩ := hp
  exact ⟨w.map quarterBackLetter,by simpa only [List.length_map] using hw,evaluate_quarterBack w⟩

theorem quarter_mem_wordBall_iff {m R : ℕ} (p : Point m) :
    quarter p∈wordBall m R ↔ p∈wordBall m R := by
  constructor
  · intro hp
    simpa only [quarterBack_quarter] using quarterBack_wordBall hp
  · exact quarter_wordBall

def permute {m : ℕ} (e : Equiv.Perm (Fin m)) (p : Point m) : Point m :=
  ⟨fun j => p.x (e j),fun j => p.y (e j),p.z⟩

theorem permute_mul {m : ℕ} (e : Equiv.Perm (Fin m)) (p q : Point m) :
    permute e (p*q)=permute e p*permute e q := by
  apply Point.ext
  · rfl
  · rfl
  · change p.z+q.z+(∑j,p.x j*q.y j)=p.z+q.z+(∑j,p.x (e j)*q.y (e j))
    rw [_root_.Equiv.sum_comp e (fun j => p.x j*q.y j)]

theorem permute_inverse {m : ℕ} (e : Equiv.Perm (Fin m)) (p : Point m) :
    permute e.symm (permute e p)=p := by
  apply Point.ext
  · funext j
    simp only [permute,e.apply_symm_apply]
  · funext j
    simp only [permute,e.apply_symm_apply]
  · rfl

def permuteEquiv {m : ℕ} (e : Equiv.Perm (Fin m)) : Point m≃*Point m where
  toFun := permute e
  invFun := permute e.symm
  left_inv := permute_inverse e
  right_inv p := by simpa only [Equiv.symm_symm] using permute_inverse e.symm p
  map_mul' := permute_mul e

def permuteLetter {m : ℕ} (e : Equiv.Perm (Fin m)) : Letter m→Letter m
  | .xPos j => .xPos (e.symm j)
  | .xNeg j => .xNeg (e.symm j)
  | .yPos j => .yPos (e.symm j)
  | .yNeg j => .yNeg (e.symm j)

theorem permuteLetter_value {m : ℕ} (e : Equiv.Perm (Fin m)) (s : Letter m) :
    (permuteLetter e s).value=permute e s.value := by
  cases s <;> ext j <;>
    simp [permuteLetter,permute,Letter.value,Pi.single_apply,
      e.apply_eq_iff_eq_symm_apply] <;> split_ifs <;> simp_all

theorem evaluate_permute {m : ℕ} (e : Equiv.Perm (Fin m)) (w : List (Letter m)) :
    evaluate (w.map (permuteLetter e))=permute e (evaluate w) := by
  induction w with
  | nil =>
    change (1 : Point m)=permute e 1
    exact (permuteEquiv e).map_one.symm
  | cons a w ih =>
    simp only [List.map_cons,evaluate_cons,ih,permuteLetter_value,permute_mul]

theorem permute_wordBall {m R : ℕ} (e : Equiv.Perm (Fin m)) {p : Point m}
    (hp : p∈wordBall m R) : permute e p∈wordBall m R := by
  obtain ⟨w,hw,rfl⟩ := hp
  exact ⟨w.map (permuteLetter e),by simpa only [List.length_map] using hw,evaluate_permute e w⟩

theorem permute_mem_wordBall_iff {m R : ℕ} (e : Equiv.Perm (Fin m)) (p : Point m) :
    permute e p∈wordBall m R ↔ p∈wordBall m R := by
  constructor
  · intro hp
    simpa only [permute_inverse] using permute_wordBall e.symm hp
  · exact permute_wordBall e

end
end RicciVerification.L1LatticeAxisSymmetries
end

#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBack
#print axioms RicciVerification.L1LatticeAxisSymmetries.eq_of_horizontal_doubled_height
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_doubled_height
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBack_doubled_height
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBack_quarter
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_quarterBack
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_injective
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_mul
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterEquiv
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBack_mul
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterLetter
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBackLetter
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterLetter_value
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBackLetter_value
#print axioms RicciVerification.L1LatticeAxisSymmetries.evaluate_quarter
#print axioms RicciVerification.L1LatticeAxisSymmetries.evaluate_quarterBack
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_wordBall
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarterBack_wordBall
#print axioms RicciVerification.L1LatticeAxisSymmetries.quarter_mem_wordBall_iff
#print axioms RicciVerification.L1LatticeAxisSymmetries.permute
#print axioms RicciVerification.L1LatticeAxisSymmetries.permute_mul
#print axioms RicciVerification.L1LatticeAxisSymmetries.permute_inverse
#print axioms RicciVerification.L1LatticeAxisSymmetries.permuteEquiv
#print axioms RicciVerification.L1LatticeAxisSymmetries.permuteLetter
#print axioms RicciVerification.L1LatticeAxisSymmetries.permuteLetter_value
#print axioms RicciVerification.L1LatticeAxisSymmetries.evaluate_permute
#print axioms RicciVerification.L1LatticeAxisSymmetries.permute_wordBall
#print axioms RicciVerification.L1LatticeAxisSymmetries.permute_mem_wordBall_iff
