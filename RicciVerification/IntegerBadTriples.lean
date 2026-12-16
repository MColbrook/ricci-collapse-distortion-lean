module

public import RicciVerification.IntegerMonotoneDyadic
import Mathlib.Tactic.Ring

/-! Finite alternating-triple observables for actual integer cuts. A
constructed monotone approximation controls this observable independently
of which approximating halfline was selected. The proof follows separately
identified AI combinatorial planning; the primary writes and checks the
bodies. Canonical products, unions and finite cardinalities retain pinned
Mathlib author and Apache2 attribution. No compactness or classification
theorem is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 def disagreementIn (S : Finset ℤ) (P : Set ℤ) (I : Finset ℤ) : Finset ℤ := by
  classical
  exact I.filter (fun x => ¬(x∈S ↔ x∈P))

 theorem mem_disagreementIn (S : Finset ℤ) (P : Set ℤ) (I : Finset ℤ) (x : ℤ) :
    x∈disagreementIn S P I ↔ x∈I ∧ ¬(x∈S ↔ x∈P) := by
  classical
  simp only [disagreementIn,Finset.mem_filter]

 def badTriples (S I : Finset ℤ) : Finset (ℤ×(ℤ×ℤ)) :=
    (I.product (I.product I)).filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2 ∧
      ¬(t.1∈S ↔ t.2.1∈S) ∧ (t.1∈S ↔ t.2.2∈S))

 theorem monotoneInteger_between {P : Set ℤ} (hP : IsMonotoneIntegerSet P)
    {a b c : ℤ} (hab : a<b) (hbc : b<c) (hac : a∈P ↔ c∈P) : a∈P ↔ b∈P := by
  rcases hP with rfl|rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · simp
  · simp
  · simp only [Set.mem_Iic] at *;omega
  · simp only [Set.mem_Ioi] at *;omega

 theorem badTriples_subset_error_products (S I : Finset ℤ) (P : Set ℤ)
    (hP : IsMonotoneIntegerSet P) :
    badTriples S I⊆
      (disagreementIn S P I).product (I.product I) ∪
      I.product ((disagreementIn S P I).product I) ∪
      I.product (I.product (disagreementIn S P I)) := by
  classical
  intro t ht
  obtain ⟨htI,hab,hbc,hnot,hac⟩ := Finset.mem_filter.mp ht
  obtain ⟨haI,hbcI⟩ := Finset.mem_product.mp htI
  obtain ⟨hbI,hcI⟩ := Finset.mem_product.mp hbcI
  have hcoords : t.1∈disagreementIn S P I ∨
      t.2.1∈disagreementIn S P I ∨ t.2.2∈disagreementIn S P I := by
    by_cases haD : t.1∈disagreementIn S P I
    · exact Or.inl haD
    by_cases hbD : t.2.1∈disagreementIn S P I
    · exact Or.inr (Or.inl hbD)
    have hcD : t.2.2∈disagreementIn S P I := by
      by_contra hcD
      have ha : t.1∈S ↔ t.1∈P := by
        by_contra h
        exact haD ((mem_disagreementIn S P I _).mpr ⟨haI,h⟩)
      have hb : t.2.1∈S ↔ t.2.1∈P := by
        by_contra h
        exact hbD ((mem_disagreementIn S P I _).mpr ⟨hbI,h⟩)
      have hc : t.2.2∈S ↔ t.2.2∈P := by
        by_contra h
        exact hcD ((mem_disagreementIn S P I _).mpr ⟨hcI,h⟩)
      have hmiddle := monotoneInteger_between hP hab hbc (ha.symm.trans (hac.trans hc))
      exact hnot (ha.trans (hmiddle.trans hb.symm))
    exact Or.inr (Or.inr hcD)
  simp only [Finset.mem_union]
  rcases hcoords with ha|hb|hc
  · exact Or.inl (Or.inl (Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hbI,hcI⟩⟩))
  · exact Or.inl (Or.inr (Finset.mem_product.mpr ⟨haI,Finset.mem_product.mpr ⟨hb,hcI⟩⟩))
  · exact Or.inr (Finset.mem_product.mpr ⟨haI,Finset.mem_product.mpr ⟨hbI,hc⟩⟩)

 theorem badTriples_card_le_disagreement (S I : Finset ℤ) (P : Set ℤ)
    (hP : IsMonotoneIntegerSet P) :
    (badTriples S I).card≤3*I.card^2*(disagreementIn S P I).card := by
  let D := disagreementIn S P I
  have hcard {α β : Type} (s : Finset α) (t : Finset β) :
      (s.product t).card=s.card*t.card := by
    exact Finset.card_product s t
  calc
    _ ≤ (D.product (I.product I) ∪ I.product (D.product I) ∪ I.product (I.product D)).card :=
      Finset.card_le_card (badTriples_subset_error_products S I P hP)
    _ ≤ (D.product (I.product I)).card+(I.product (D.product I)).card+
        (I.product (I.product D)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ = _ := by
      simpa only [hcard] using
        (show D.card*(I.card*I.card)+I.card*(D.card*I.card)+I.card*(I.card*D.card)=
          3*I.card^2*D.card from by ring)

 theorem badTriples_window_dyadic_bound (S : Finset ℤ) (u v : ℤ) (huv : u≤v) :
    (badTriples S (Icc u v)).card≤6*(Icc u v).card^2*
      (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),2^j*localRunCharge S (Ico u v) j) := by
  obtain ⟨P,hP,hu,hv,herror⟩ := exists_monotone_integer_dyadic_error S u v huv
  have he : (disagreementIn S P (Icc u v)).card=(windowDisagreement S P u v).card := rfl
  calc
    _ ≤ 3*(Icc u v).card^2*(disagreementIn S P (Icc u v)).card :=
      badTriples_card_le_disagreement S (Icc u v) P hP
    _ ≤ 3*(Icc u v).card^2*(2*(∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
        2^j*localRunCharge S (Ico u v) j)) := by
      rw [he]
      exact Nat.mul_le_mul_left _ herror
    _ = _ := by ring

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.disagreementIn
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_disagreementIn
#print axioms RicciVerification.L1Perimeter.IntegerRuns.badTriples
#print axioms RicciVerification.L1Perimeter.IntegerRuns.monotoneInteger_between
#print axioms RicciVerification.L1Perimeter.IntegerRuns.badTriples_subset_error_products
#print axioms RicciVerification.L1Perimeter.IntegerRuns.badTriples_card_le_disagreement
#print axioms RicciVerification.L1Perimeter.IntegerRuns.badTriples_window_dyadic_bound
