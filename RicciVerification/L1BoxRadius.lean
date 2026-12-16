module

public import RicciVerification.L1IntegerBoxGeometry
public import RicciVerification.L1MinimizerExteriorVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine radius-one Lipschitz behavior of source coordinate boxes,
including every signed generator and the true central shear. Actual cut
and exterior crossing charges are supported in true two-layer BOX
annuli. This is the volume-sensitive coarea supplier for real bad-scale
removal/filling, not an assumed perimeter or corona statement. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

lemma integerBox_monotone {m r t : ℕ} (hrt : r ≤ t) : integerBox m r ⊆ integerBox m t := by
  intro q hq
  obtain ⟨hx,hy,hz⟩ := (mem_integerBox q).mp hq
  have hrtZ : (r : ℤ) ≤ t := by exact_mod_cast hrt
  have hrtSq : (r : ℤ)^2 ≤ (t : ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hrt 2
  exact (mem_integerBox q).mpr ⟨fun i => (hx i).trans hrtZ,fun i => (hy i).trans hrtZ,hz.trans hrtSq⟩

/-- Actual coordinate boxes gain at most ONE radius under every actual
signed source generator, retaining the noncommutative central shear. -/
theorem integerBox_mul_letter_mem {m r : ℕ} {q : Point m} (hq : q ∈ integerBox m r)
    (s : Letter m) : q*s.value ∈ integerBox m (r+1) := by
  obtain ⟨hx,hy,hz⟩ := (mem_integerBox q).mp hq
  have hs := evaluate_coordinate_bounds [s]
  simp only [evaluate_cons,evaluate_nil,mul_one,List.length_singleton,Nat.cast_one,one_pow] at hs
  have hsZ : s.value.z=0 := by cases s <;> rfl
  have hCross : |∑ i, q.x i*s.value.y i| ≤ (r : ℤ) := by
    cases s with
    | xPos j => simp [Letter.value]
    | xNeg j => simp [Letter.value]
    | yPos j => simpa [Letter.value,Pi.single_apply] using hx j
    | yNeg j => simpa [Letter.value,Pi.single_apply] using hx j
  apply (mem_integerBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    calc
      |(q*s.value).x i| ≤ |q.x i|+|s.value.x i| := abs_add_le _ _
      _ ≤ (r : ℤ)+1 := add_le_add (hx i) (hs.1 i)
      _ = _ := by norm_cast
  · intro i
    calc
      |(q*s.value).y i| ≤ |q.y i|+|s.value.y i| := abs_add_le _ _
      _ ≤ (r : ℤ)+1 := add_le_add (hy i) (hs.2.1 i)
      _ = _ := by norm_cast
  · rw [mul_z,hsZ,add_zero]
    calc
      _ ≤ |q.z|+|∑ i, q.x i*s.value.y i| := abs_add_le _ _
      _ ≤ (r : ℤ)^2+r := add_le_add hz hCross
      _ ≤ _ := by push_cast;nlinarith [show (0 : ℤ) ≤ r by positivity]

@[simp] lemma mem_left_integerBox {m r : ℕ} (a x : Point m) :
    x ∈ a • integerBox m r ↔ a⁻¹*x ∈ integerBox m r := by
  simp only [Finset.mem_smul_finset,smul_eq_mul]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [inv_mul_cancel_left] using hq
  · intro h
    exact ⟨a⁻¹*x,h,by simp⟩

lemma left_integerBox_monotone {m r t : ℕ} (a : Point m) (hrt : r ≤ t) :
    a • integerBox m r ⊆ a • integerBox m t :=
  Finset.smul_finset_subset_smul_finset_iff.mpr (integerBox_monotone hrt)

lemma left_integerBox_mul_letter_mem {m r : ℕ} {a x : Point m}
    (hx : x ∈ a • integerBox m r) (s : Letter m) : x*s.value ∈ a • integerBox m (r+1) := by
  apply (mem_left_integerBox a _).mpr
  simpa only [mul_assoc] using integerBox_mul_letter_mem ((mem_left_integerBox a x).mp hx) s

lemma box_generator_region_change_annulus {m : ℕ} (a x : Point m) (r : ℕ) (s : Letter m)
    (hChange : ¬(x*s.value ∈ a • integerBox m (r+1) ↔ x ∈ a • integerBox m (r+1))) :
    x ∈ (a • integerBox m (r+2))\(a • integerBox m r) := by
  have hInner : x ∉ a • integerBox m r := by
    intro hx
    exact hChange (iff_of_true (left_integerBox_mul_letter_mem hx s)
      (left_integerBox_monotone a (show r ≤ r+1 by omega) hx))
  have hOuter : x ∈ a • integerBox m (r+2) := by
    by_contra hx
    have hxT : x ∉ a • integerBox m (r+1) := fun h => hx (left_integerBox_monotone a (by omega) h)
    have hyT : x*s.value ∉ a • integerBox m (r+1) := by
      intro h
      have hb := left_integerBox_mul_letter_mem h s.reverse
      apply hx
      simpa only [Letter.value_reverse,mul_inv_cancel_right,show r+1+1=r+2 by omega] using hb
    exact hChange (iff_of_false hyT hxT)
  exact Finset.mem_sdiff.mpr ⟨hOuter,hInner⟩

def boxCutVolume (A : Finset (Point 2)) (a : Point 2) (r : ℕ) : ℕ :=
  (A∩(a • integerBox 2 r)).card

def boxOutsideVolume (A : Finset (Point 2)) (a : Point 2) (r : ℕ) : ℕ :=
  ((a • integerBox 2 r)\A).card

lemma boxCutVolume_monotone (A : Finset (Point 2)) (a : Point 2) : Monotone (boxCutVolume A a) := by
  intro r t hrt
  exact Finset.card_le_card (Finset.inter_subset_inter_left (left_integerBox_monotone a hrt))

lemma boxOutsideVolume_monotone (A : Finset (Point 2)) (a : Point 2) : Monotone (boxOutsideVolume A a) := by
  intro r t hrt
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left A (left_integerBox_monotone a hrt))

/-- The actual interior crossing charge is controlled by ACTUAL cut
volume in the two-layer coordinate-box annulus. -/
theorem box_interior_cross_annulus_le (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    horizontalRegionCrossCard A (a • integerBox 2 (r+1)) ≤
      8*(boxCutVolume A a (r+2)-boxCutVolume A a r) := by
  have hEq : A∩((a • integerBox 2 (r+2))\(a • integerBox 2 r))=
      (A∩(a • integerBox 2 (r+2)))\(A∩(a • integerBox 2 r)) := by ext x;simp only [Finset.mem_inter,Finset.mem_sdiff];tauto
  have hCard : (A∩((a • integerBox 2 (r+2))\(a • integerBox 2 r))).card=
      boxCutVolume A a (r+2)-boxCutVolume A a r := by
    rw [hEq,Finset.card_sdiff_of_subset]
    · rfl
    · exact Finset.inter_subset_inter_left (left_integerBox_monotone a (by omega))
  have hOne (s : Letter 2) : (cutRegionCross A (a • integerBox 2 (r+1)) s.value).card ≤
      (A∩((a • integerBox 2 (r+2))\(a • integerBox 2 r))).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hchange⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨hxA,box_generator_region_change_annulus a x r s hchange⟩
  unfold horizontalRegionCrossCard
  calc
    _ ≤ ∑ _s : Letter 2, (A∩((a • integerBox 2 (r+2))\(a • integerBox 2 r))).card :=
      Finset.sum_le_sum fun s _ => hOne s
    _ = _ := by rw [hCard];simp [show Fintype.card (Letter 2)=8 by decide]

/-- The analogous actual exterior charge uses TRUE finite box-minus-cut
volumes; no finite ambient-complement assumption is made. -/
theorem box_exterior_cross_annulus_le (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    horizontalExteriorCrossCard A (a • integerBox 2 (r+1)) ≤
      8*(boxOutsideVolume A a (r+2)-boxOutsideVolume A a r) := by
  have hEq : ((a • integerBox 2 (r+2))\(a • integerBox 2 r))\A=
      ((a • integerBox 2 (r+2))\A)\((a • integerBox 2 r)\A) := by ext x;simp only [Finset.mem_sdiff];tauto
  have hCard : (((a • integerBox 2 (r+2))\(a • integerBox 2 r))\A).card=
      boxOutsideVolume A a (r+2)-boxOutsideVolume A a r := by
    rw [hEq,Finset.card_sdiff_of_subset]
    · rfl
    · exact Finset.sdiff_subset_sdiff_left A (left_integerBox_monotone a (by omega))
  have hOne (s : Letter 2) : (cutExteriorCross A (a • integerBox 2 (r+1)) s.value).card ≤
      (((a • integerBox 2 (r+2))\(a • integerBox 2 r))\A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hchange⟩ := (mem_cutExteriorCross A _ s.value x).mp hx
    exact Finset.mem_sdiff.mpr ⟨box_generator_region_change_annulus a x r s hchange,hxA⟩
  unfold horizontalExteriorCrossCard
  calc
    _ ≤ ∑ _s : Letter 2, (((a • integerBox 2 (r+2))\(a • integerBox 2 r))\A).card :=
      Finset.sum_le_sum fun s _ => hOne s
    _ = _ := by rw [hCard];simp [show Fintype.card (Letter 2)=8 by decide]

#print axioms integerBox_mul_letter_mem
#print axioms box_generator_region_change_annulus
#print axioms box_interior_cross_annulus_le
#print axioms box_exterior_cross_annulus_le

end
end RicciVerification.L1Perimeter
