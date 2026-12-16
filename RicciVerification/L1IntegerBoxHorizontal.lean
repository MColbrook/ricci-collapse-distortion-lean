module

public import RicciVerification.L1CoordinateSlabs
public import RicciVerification.L1CutTranslation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine horizontal perimeter bounds for actual source H5 coordinate
boxes. Right x-generators meet two coordinate sheets; right y-generators
also cause the ACTUAL central shear z -> z+x_j, controlled by proved end
slabs. All signed source generators and all centers are retained. No
box-perimeter or regularity hypothesis is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

@[simp] lemma right_xAxis_x (q : Point 2) (j i : Fin 2) :
    (q*xAxis j 1).x i=q.x i+(if i=j then 1 else 0) := by simp [xAxis,Pi.single_apply,eq_comm]
@[simp] lemma right_xAxis_y (q : Point 2) (j i : Fin 2) : (q*xAxis j 1).y i=q.y i := by simp [xAxis]
@[simp] lemma right_xAxis_z (q : Point 2) (j : Fin 2) : (q*xAxis j 1).z=q.z := by simp [xAxis]
@[simp] lemma right_yAxis_x (q : Point 2) (j i : Fin 2) : (q*yAxis j 1).x i=q.x i := by simp [yAxis]
@[simp] lemma right_yAxis_y (q : Point 2) (j i : Fin 2) :
    (q*yAxis j 1).y i=q.y i+(if i=j then 1 else 0) := by simp [yAxis,Pi.single_apply,eq_comm]
@[simp] lemma right_yAxis_z (q : Point 2) (j : Fin 2) : (q*yAxis j 1).z=q.z+q.x j := by
  simp [yAxis,Pi.single_apply]

lemma integer_one_step_boundary (r : ℕ) (z : ℤ)
    (hChange : ¬(|z+1| ≤ (r : ℤ) ↔ |z| ≤ (r : ℤ))) :
    z=(r : ℤ) ∨ z=-(r : ℤ)-1 := by
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  simp only [abs_le] at hChange
  omega

/-- Actual positive x-generator boundary is contained in the true two
coordinate sheets, with all remaining coordinates in their actual ranges. -/
theorem integerBox_x_boundary_support (j : Fin 2) (r : ℕ) :
    ((MulOpposite.op ((xAxis j 1)⁻¹) • integerBox 2 r) ∆ integerBox 2 r) ⊆ xBoundarySlab j r := by
  intro q hq
  have hChange := (mem_right_cut_support (integerBox 2 r) (xAxis j 1) q).mp hq
  have hSome : q ∈ integerBox 2 r ∨ q*xAxis j 1 ∈ integerBox 2 r := by
    by_cases h : q ∈ integerBox 2 r
    · exact Or.inl h
    · exact Or.inr (by by_contra hn;exact hChange (iff_of_false hn h))
  have hOther : (∀ i, i≠j → |q.x i| ≤ (r : ℤ)) ∧
      (∀ i, |q.y i| ≤ (r : ℤ)) ∧ |q.z| ≤ (r : ℤ)^2 := by
    rcases hSome with h | h
    · have hb := (mem_integerBox q).mp h
      exact ⟨fun i _ => hb.1 i,hb.2⟩
    · have hb := (mem_integerBox (q*xAxis j 1)).mp h
      refine ⟨?_,?_,?_⟩
      · intro i hij
        simpa only [right_xAxis_x,ite_eq_right hij,add_zero] using hb.1 i
      · simpa only [right_xAxis_y] using hb.2.1
      · simpa only [right_xAxis_z] using hb.2.2
  have hOriginal : q ∈ integerBox 2 r ↔ |q.x j| ≤ (r : ℤ) := by
    constructor
    · intro h;exact ((mem_integerBox q).mp h).1 j
    · intro hj
      apply (mem_integerBox q).mpr
      refine ⟨?_,hOther.2⟩
      intro i
      by_cases he : i=j
      · simpa only [he] using hj
      · exact hOther.1 i he
  have hMoved : q*xAxis j 1 ∈ integerBox 2 r ↔ |q.x j+1| ≤ (r : ℤ) := by
    constructor
    · intro h;simpa only [right_xAxis_x,ite_true] using ((mem_integerBox _).mp h).1 j
    · intro hj
      apply (mem_integerBox _).mpr
      refine ⟨?_,?_,?_⟩
      · intro i
        by_cases he : i=j
        · simpa only [right_xAxis_x,he,ite_true] using hj
        · simpa only [right_xAxis_x,ite_eq_right he,add_zero] using hOther.1 i he
      · simpa only [right_xAxis_y] using hOther.2.1
      · simpa only [right_xAxis_z] using hOther.2.2
  rw [hOriginal,hMoved] at hChange
  have hJ := integer_one_step_boundary r (q.x j) hChange
  apply (mem_coordinateProduct _ _ _ q).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases he : i=j
    · subst i
      simpa only [ite_true,boundaryInterval,Finset.mem_insert,Finset.mem_singleton] using hJ
    · simp only [ite_eq_right he,signedInterval,Finset.mem_Icc]
      exact abs_le.mp (hOther.1 i he)
  · intro i
    simpa only [signedInterval,Finset.mem_Icc] using abs_le.mp (hOther.2.1 i)
  · simpa only [signedInterval,Finset.mem_Icc,Nat.cast_pow] using abs_le.mp hOther.2.2

/-- Actual positive y-generator boundary includes the true central shear.
It is covered by the actual y-coordinate sheets plus actual central end slabs. -/
theorem integerBox_y_boundary_support (j : Fin 2) (r : ℕ) :
    ((MulOpposite.op ((yAxis j 1)⁻¹) • integerBox 2 r) ∆ integerBox 2 r) ⊆
      yBoundarySlab j r ∪ zBoundarySlabs r := by
  intro q hq
  have hChange := (mem_right_cut_support (integerBox 2 r) (yAxis j 1) q).mp hq
  have hSome : q ∈ integerBox 2 r ∨ q*yAxis j 1 ∈ integerBox 2 r := by
    by_cases h : q ∈ integerBox 2 r
    · exact Or.inl h
    · exact Or.inr (by by_contra hn;exact hChange (iff_of_false hn h))
  have hOther : (∀ i, |q.x i| ≤ (r : ℤ)) ∧ (∀ i, i≠j → |q.y i| ≤ (r : ℤ)) ∧
      q.z ∈ signedInterval (r^2+r) := by
    rcases hSome with h | h
    · have hb := (mem_integerBox q).mp h
      refine ⟨hb.1,fun i _ => hb.2.1 i,?_⟩
      have hz := abs_le.mp hb.2.2
      simp only [signedInterval,Finset.mem_Icc,Nat.cast_add,Nat.cast_pow]
      constructor <;> omega
    · have hb := (mem_integerBox (q*yAxis j 1)).mp h
      have hx : ∀ i, |q.x i| ≤ (r : ℤ) := by simpa only [right_yAxis_x] using hb.1
      refine ⟨hx,?_,?_⟩
      · intro i hij
        simpa only [right_yAxis_y,ite_eq_right hij,add_zero] using hb.2.1 i
      · have hz : |q.z+q.x j| ≤ (r : ℤ)^2 := by simpa only [right_yAxis_z] using hb.2.2
        have hxj := abs_le.mp (hx j)
        have hzz := abs_le.mp hz
        simp only [signedInterval,Finset.mem_Icc,Nat.cast_add,Nat.cast_pow]
        constructor <;> omega
  by_cases hJ : q.y j=(r : ℤ) ∨ q.y j=-(r : ℤ)-1
  · apply Finset.mem_union_left
    apply (mem_coordinateProduct _ _ _ q).mpr
    refine ⟨?_,?_,hOther.2.2⟩
    · intro i;simpa only [signedInterval,Finset.mem_Icc] using abs_le.mp (hOther.1 i)
    · intro i
      by_cases he : i=j
      · subst i
        simpa only [ite_true,boundaryInterval,Finset.mem_insert,Finset.mem_singleton] using hJ
      · simp only [ite_eq_right he,signedInterval,Finset.mem_Icc]
        exact abs_le.mp (hOther.2.1 i he)
  · have hJiff : |q.y j+1| ≤ (r : ℤ) ↔ |q.y j| ≤ (r : ℤ) := by
      by_contra hn
      exact hJ (integer_one_step_boundary r (q.y j) hn)
    have hYJ : |q.y j| ≤ (r : ℤ) := by
      rcases hSome with h | h
      · exact ((mem_integerBox q).mp h).2.1 j
      · apply hJiff.mp
        simpa only [right_yAxis_y,ite_true] using ((mem_integerBox _).mp h).2.1 j
    have hY : ∀ i, |q.y i| ≤ (r : ℤ) := by
      intro i
      by_cases he : i=j
      · simpa only [he] using hYJ
      · exact hOther.2.1 i he
    have hYmoved : ∀ i, |(q*yAxis j 1).y i| ≤ (r : ℤ) := by
      intro i
      by_cases he : i=j
      · simpa only [right_yAxis_y,he,ite_true] using hJiff.mpr hYJ
      · simpa only [right_yAxis_y,ite_eq_right he,add_zero] using hY i
    have hOriginal : q ∈ integerBox 2 r ↔ |q.z| ≤ (r : ℤ)^2 := by
      constructor
      · intro h;exact ((mem_integerBox q).mp h).2.2
      · intro hz;exact (mem_integerBox q).mpr ⟨hOther.1,hY,hz⟩
    have hMoved : q*yAxis j 1 ∈ integerBox 2 r ↔ |q.z+q.x j| ≤ (r : ℤ)^2 := by
      constructor
      · intro h;simpa only [right_yAxis_z] using ((mem_integerBox _).mp h).2.2
      · intro hz
        apply (mem_integerBox _).mpr
        refine ⟨?_,hYmoved,?_⟩
        · simpa only [right_yAxis_x] using hOther.1
        · simpa only [right_yAxis_z] using hz
    rw [hOriginal,hMoved] at hChange
    apply Finset.mem_union_right
    apply (mem_coordinateProduct _ _ _ q).mpr
    exact ⟨fun i => by simpa only [signedInterval,Finset.mem_Icc] using abs_le.mp (hOther.1 i),
      fun i => by simpa only [signedInterval,Finset.mem_Icc] using abs_le.mp (hY i),
      interval_change_mem_centralEndSlabs r q.z (q.x j) (hOther.1 j) hChange⟩

lemma integerBox_x_boundary_card_le (j : Fin 2) (r : ℕ) :
    rightBoundaryCard (integerBox 2 r) (xAxis j 1) ≤ 2*(2*r+1)^3*(2*r^2+1) := by
  have h := Finset.card_le_card (integerBox_x_boundary_support j r)
  change rightBoundaryCard (integerBox 2 r) ((xAxis j 1)⁻¹) ≤ _ at h
  rw [rightBoundaryCard_inv,xBoundarySlab_card] at h
  exact h

lemma integerBox_y_boundary_card_le (j : Fin 2) (r : ℕ) :
    rightBoundaryCard (integerBox 2 r) (yAxis j 1) ≤
      2*(2*r+1)^3*(2*r^2+2*r+1)+(2*r+1)^4*(4*r+2) := by
  have h := Finset.card_le_card (integerBox_y_boundary_support j r)
  change rightBoundaryCard (integerBox 2 r) ((yAxis j 1)⁻¹) ≤ _ at h
  rw [rightBoundaryCard_inv] at h
  have hU := Finset.card_union_le (yBoundarySlab j r) (zBoundarySlabs r)
  rw [yBoundarySlab_card] at hU
  exact h.trans (hU.trans (Nat.add_le_add_left (zBoundarySlabs_card_le r) _))

/-- Actual positive source x and y generators have fifth-power boundary
bounds, including the actual asymmetric-coordinate central shear. -/
theorem integerBox_positive_generator_boundary_le (j : Fin 2) {r : ℕ} (hr : 1 ≤ r) :
    rightBoundaryCard (integerBox 2 r) (xAxis j 1) ≤ 756*r^5 ∧
      rightBoundaryCard (integerBox 2 r) (yAxis j 1) ≤ 756*r^5 := by
  have hH : 2*r+1 ≤ 3*r := by omega
  have hZ : 2*r^2+1 ≤ 3*r^2 := by nlinarith
  have hWide : 2*r^2+2*r+1 ≤ 5*r^2 := by nlinarith
  have hSlab : 4*r+2 ≤ 6*r := by omega
  constructor
  · calc
      _ ≤ 2*(2*r+1)^3*(2*r^2+1) := integerBox_x_boundary_card_le j r
      _ ≤ 2*(3*r)^3*(3*r^2) := by gcongr
      _ = 162*r^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  · calc
      _ ≤ 2*(2*r+1)^3*(2*r^2+2*r+1)+(2*r+1)^4*(4*r+2) := integerBox_y_boundary_card_le j r
      _ ≤ 2*(3*r)^3*(5*r^2)+(3*r)^4*(6*r) := by gcongr
      _ = _ := by ring

/-- EVERY signed generator is controlled, not only positive coordinate
axes. Inverse invariance is the actual finite-boundary theorem. -/
theorem integerBox_generator_boundary_le (s : Letter 2) {r : ℕ} (hr : 1 ≤ r) :
    rightBoundaryCard (integerBox 2 r) s.value ≤ 756*r^5 := by
  cases s with
  | xPos j => exact (integerBox_positive_generator_boundary_le j hr).1
  | yPos j => exact (integerBox_positive_generator_boundary_le j hr).2
  | xNeg j =>
    change rightBoundaryCard (integerBox 2 r) (xAxis j (-1)) ≤ _
    have hInv : xAxis j (-1)=(xAxis j 1)⁻¹ := by
      apply eq_inv_iff_mul_eq_one.mpr
      rw [xAxis_add]
      norm_num
    rw [hInv,rightBoundaryCard_inv]
    exact (integerBox_positive_generator_boundary_le j hr).1
  | yNeg j =>
    change rightBoundaryCard (integerBox 2 r) (yAxis j (-1)) ≤ _
    have hInv : yAxis j (-1)=(yAxis j 1)⁻¹ := by
      apply eq_inv_iff_mul_eq_one.mpr
      rw [yAxis_add]
      norm_num
    rw [hInv,rightBoundaryCard_inv]
    exact (integerBox_positive_generator_boundary_le j hr).2

/-- Genuine horizontal perimeter of every actual source coordinate box,
with one absolute constant and the correct homogeneous radius exponent. -/
theorem integerBox_horizontal_perimeter_bound {r : ℕ} (hr : 1 ≤ r) :
    horizontalBoundaryCard (integerBox 2 r) ≤ 6048*r^5 := by
  unfold horizontalBoundaryCard
  calc
    _ ≤ ∑ _s : Letter 2, 756*r^5 := Finset.sum_le_sum fun s _ => integerBox_generator_boundary_le s hr
    _ = _ := by simp [show Fintype.card (Letter 2)=8 by decide];ring

/-- Actual horizontal box perimeter obeys the same bound at EVERY center. -/
theorem translated_integerBox_horizontal_perimeter_bound (a : Point 2) {r : ℕ} (hr : 1 ≤ r) :
    horizontalBoundaryCard (a • integerBox 2 r) ≤ 6048*r^5 := by
  rw [horizontalBoundaryCard_left_smul]
  exact integerBox_horizontal_perimeter_bound hr

#print axioms integerBox_x_boundary_support
#print axioms integerBox_y_boundary_support
#print axioms integerBox_generator_boundary_le
#print axioms integerBox_horizontal_perimeter_bound
#print axioms translated_integerBox_horizontal_perimeter_bound

end
end RicciVerification.L1Perimeter
