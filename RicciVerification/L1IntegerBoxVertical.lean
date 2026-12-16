module

public import RicciVerification.L1IntegerBoxes
public import RicciVerification.HilbertVerticalUnitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine actual central boundary bounds for source coordinate boxes.
The central-one boundary is injected into two actual horizontal sheets;
finite cardinality and the already checked source central-power identity
(HilbertVertical.Z_pow) give min(t,height) control at every integer scale.
No vertical perimeter inequality or graph regularity is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

section GenericBoundary
variable {G : Type*} [Group G] [DecidableEq G]

lemma mem_right_cut_support (A : Finset G) (g x : G) :
    x ∈ ((MulOpposite.op (g⁻¹) • A) ∆ A) ↔ ¬(x*g ∈ A ↔ x ∈ A) := by
  have hmem : x ∈ MulOpposite.op (g⁻¹) • A ↔ x*g ∈ A := by
    simp only [Finset.mem_smul_finset,smul_eq_iff_eq_inv_smul,exists_eq_right]
    simp
  simp only [Finset.mem_symmDiff,hmem]
  tauto

lemma rightBoundaryCard_le_twice_card (A : Finset G) (g : G) :
    rightBoundaryCard A g ≤ 2*A.card := by
  unfold rightBoundaryCard
  calc
    _ ≤ ((MulOpposite.op g • A)∪A).card := Finset.card_le_card Finset.symmDiff_subset_union
    _ ≤ (MulOpposite.op g • A).card+A.card := Finset.card_union_le _ _
    _ = _ := by simp;omega

lemma rightBoundaryCard_pow_le (A : Finset G) (g : G) (t : ℕ) :
    rightBoundaryCard A (g^t) ≤ t*rightBoundaryCard A g := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    have hp := rightBoundaryCard_mul_le A (g^t) g
    nlinarith

end GenericBoundary

abbrev BoxBoundaryIndex (r : ℕ) :=
  (Fin 2 → Fin (2*r+1)) × ((Fin 2 → Fin (2*r+1)) × Bool)

def boxBoundaryPoint {r : ℕ} (b : BoxBoundaryIndex r) : Point 2 :=
  ⟨(fun i => ((b.1 i : ℕ) : ℤ)-r),(fun i => ((b.2.1 i : ℕ) : ℤ)-r),
    if b.2.2 then (r : ℤ)^2 else -(r : ℤ)^2-1⟩

/-- The actual central-one cut boundary lies in two literal horizontal
sheets, even at radius zero. This uses exactly z+z'+sum x_i*y'_i. -/
theorem integerBox_central_one_support {r : ℕ} (q : Point 2)
    (hq : q ∈ ((MulOpposite.op ((central 2 1)⁻¹) • integerBox 2 r) ∆ integerBox 2 r)) :
    (∀ i, |q.x i| ≤ (r : ℤ)) ∧ (∀ i, |q.y i| ≤ (r : ℤ)) ∧
      (q.z=(r : ℤ)^2 ∨ q.z=-(r : ℤ)^2-1) := by
  have hchange := (mem_right_cut_support (integerBox 2 r) (central 2 1) q).mp hq
  by_cases hx : q ∈ integerBox 2 r
  · obtain ⟨hX,hY,hZ⟩ := (mem_integerBox q).mp hx
    have hNo : q*central 2 1 ∉ integerBox 2 r := fun hh => hchange (iff_of_true hh hx)
    have hNoZ : ¬|q.z+1| ≤ (r : ℤ)^2 := by
      intro hz
      apply hNo
      apply (mem_integerBox _).mpr
      simpa only [mul_x,mul_y,mul_z,central,Pi.zero_apply,add_zero,mul_zero,Finset.sum_const_zero,zero_add] using
        (show (∀ i, |q.x i| ≤ (r : ℤ)) ∧ (∀ i, |q.y i| ≤ (r : ℤ)) ∧ |q.z+1| ≤ (r : ℤ)^2 from ⟨hX,hY,hz⟩)
    have hTop : q.z=(r : ℤ)^2 := by
      by_contra hn
      apply hNoZ
      have hb := abs_le.mp hZ
      rw [abs_le]
      constructor <;> omega
    exact ⟨hX,hY,Or.inl hTop⟩
  · have hy : q*central 2 1 ∈ integerBox 2 r := by
      by_contra hn
      exact hchange (iff_of_false hn hx)
    have hb := (mem_integerBox (q*central 2 1)).mp hy
    have hX : ∀ i, |q.x i| ≤ (r : ℤ) := by simpa [central] using hb.1
    have hY : ∀ i, |q.y i| ≤ (r : ℤ) := by simpa [central] using hb.2.1
    have hZ : |q.z+1| ≤ (r : ℤ)^2 := by simpa [central] using hb.2.2
    have hBottom : q.z=-(r : ℤ)^2-1 := by
      by_contra hn
      apply hx
      apply (mem_integerBox q).mpr
      refine ⟨hX,hY,?_⟩
      have hbz := abs_le.mp hZ
      rw [abs_le]
      constructor <;> omega
    exact ⟨hX,hY,Or.inr hBottom⟩

/-- Genuine single-central-step boundary cardinality: at most two
sheets, with exactly the actual finite horizontal coordinate range. -/
theorem integerBox_central_one_boundary_le (r : ℕ) :
    rightBoundaryCard (integerBox 2 r) (central 2 1) ≤ 2*(2*r+1)^4 := by
  classical
  let D := (MulOpposite.op ((central 2 1)⁻¹) • integerBox 2 r) ∆ integerBox 2 r
  have hSub : D ⊆ Finset.univ.image (@boxBoundaryPoint r) := by
    intro q hq
    obtain ⟨hX,hY,hZ⟩ := integerBox_central_one_support q hq
    let b : BoxBoundaryIndex r := ((fun i => signedIndex (q.x i) (hX i)),
      (fun i => signedIndex (q.y i) (hY i)),if q.z=(r : ℤ)^2 then true else false)
    apply Finset.mem_image.mpr
    refine ⟨b,Finset.mem_univ _,?_⟩
    apply Point.ext
    · funext i
      exact signedIndex_decode (q.x i) (hX i)
    · funext i
      exact signedIndex_decode (q.y i) (hY i)
    · by_cases he : q.z=(r : ℤ)^2
      · simp [boxBoundaryPoint,b,he]
      · have hb := hZ.resolve_left he
        simp only [boxBoundaryPoint,b,ite_eq_right he,Bool.false_eq_true,ite_false]
        exact hb.symm
  have hC : Fintype.card (BoxBoundaryIndex r)=2*(2*r+1)^4 := by
    simp only [BoxBoundaryIndex,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    ring
  have hD : D.card=rightBoundaryCard (integerBox 2 r) (central 2 1) :=
    rightBoundaryCard_inv (integerBox 2 r) (central 2 1)
  calc
    _ = D.card := hD.symm
    _ ≤ (Finset.univ.image (@boxBoundaryPoint r)).card := Finset.card_le_card hSub
    _ ≤ Fintype.card (BoxBoundaryIndex r) := by simpa using Finset.card_image_le (s := Finset.univ) (f := @boxBoundaryPoint r)
    _ = _ := hC

/-- Actual box vertical displacement has the true small/large-scale
profile, uniformly for every natural central power and every radius. -/
theorem integerBox_central_boundary_le (r t : ℕ) :
    rightBoundaryCard (integerBox 2 r) (central 2 (t : ℤ)) ≤
      2*(2*r+1)^4*min t (2*r^2+1) := by
  have hPow : (central 2 1)^t=central 2 (t : ℤ) := by
    change (HilbertVertical.Z 2 1)^t=HilbertVertical.Z 2 (t : ℤ)
    simpa only [mul_one] using HilbertVertical.Z_pow 2 1 t
  have hSmall : rightBoundaryCard (integerBox 2 r) (central 2 (t : ℤ)) ≤
      2*(2*r+1)^4*t := by
    rw [←hPow]
    have hb := rightBoundaryCard_pow_le (integerBox 2 r) (central 2 1) t
    have hc := Nat.mul_le_mul_left t (integerBox_central_one_boundary_le r)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hb.trans hc
  have hLarge : rightBoundaryCard (integerBox 2 r) (central 2 (t : ℤ)) ≤
      2*(2*r+1)^4*(2*r^2+1) := by
    have hb := rightBoundaryCard_le_twice_card (integerBox 2 r) (central 2 (t : ℤ))
    rw [integerBox_card] at hb
    norm_num at hb
    simpa only [Nat.mul_assoc] using hb
  rcases le_total t (2*r^2+1) with h | h
  · simpa only [Nat.min_eq_left h] using hSmall
  · simpa only [Nat.min_eq_right h] using hLarge

#print axioms integerBox_central_one_support
#print axioms integerBox_central_one_boundary_le
#print axioms integerBox_central_boundary_le

end
end RicciVerification.L1Perimeter
