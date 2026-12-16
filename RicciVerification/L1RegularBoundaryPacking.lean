module

public import RicciVerification.L1CutRegularScales
public import RicciVerification.L1WordBallPacking
public import RicciVerification.L1WordEnergyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Actual fixed-scale boundary packing and signed phase stability from
the four already proved regularity conditions. These use disjoint energy
counting and actual phase volume, without a graph or corona premise.
Mathlib finite disjoint-union sums are reused. The implementation follows
separate GPT-6 AI proof planning, subsequently kernel-checked by the primary
agent; this module does not assert multiscale Carleson packing or NY. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped BigOperators symmDiff
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 theorem separated_local_energy_sum_le {m r R : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (S : Finset (Point m))
    (hS : ∀b∈S,b∈leftWordBall a R) (hsep : WordSeparated r S) :
    (∑ b ∈ S,leftHorizontalEnergy F b r)≤leftHorizontalEnergy F a (R+r) := by
  classical
  let e : Point m → ℝ := fun x => ∑ s : Letter m,‖F (x*s.value)-F x‖
  have he (x : Point m) : 0≤e x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : (S : Set (Point m)).PairwiseDisjoint (fun b => leftWordBall b r) := by
    intro b hb c hc hbc
    exact leftWordBall_disjoint (hsep b hb c hc hbc)
  have hsub : S.biUnion (fun b => leftWordBall b r)⊆leftWordBall a (R+r) := by
    intro x hx
    obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hx
    apply (mem_leftWordBall a x).mpr
    have h := mul_mem_wordBall ((mem_leftWordBall a b).mp (hS b hb))
      ((mem_leftWordBall b x).mp hxb)
    simpa [mul_assoc] using h
  change (∑ b ∈ S,∑ x ∈ leftWordBall b r,e x)≤∑ x ∈ leftWordBall a (R+r),e x
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => he x)

 theorem sourceRegularThrough_boundary_packing {A S : Finset (Point 2)} {B N r R : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hr : 1≤r) (hRN : R+r≤N)
    (hS : ∀b∈S,b∈leftWordBall a R) (hsep : WordSeparated r S)
    (hcross : ∀b∈S,b∈A ∧ ∃s : Letter 2,b*s.value∉A) :
    S.card*r^5≤B^10*(R+r)^5 := by
  classical
  have hrN : r≤N := by omega
  have hbig : 1≤R+r := by omega
  have hB5 : 0≤(B : ℝ)^5 := pow_nonneg (Nat.cast_nonneg B) 5
  have hlo : (S.card : ℝ)*(r : ℝ)^5≤
      (B : ℝ)^5*(∑ b ∈ S,leftHorizontalEnergy (cutIndicator A) b r) := by
    calc
      _ = ∑ _b ∈ S,(r : ℝ)^5 := by simp
      _ ≤ ∑ b ∈ S,(B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) b r := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨hbA,s,hbs⟩ := hcross b hb
        exact hreg.2.2.2 b s hbA hbs r hr hrN
      _ = _ := by rw [Finset.mul_sum]
  have hsum := separated_local_energy_sum_le (cutIndicator A) a S hS hsep
  have hup := hreg.2.2.1 a (R+r) hbig hRN
  have hfinal : (S.card : ℝ)*(r : ℝ)^5≤(B : ℝ)^10*((R+r : ℕ) : ℝ)^5 := by
    calc
      _ ≤ (B : ℝ)^5*(∑ b ∈ S,leftHorizontalEnergy (cutIndicator A) b r) := hlo
      _ ≤ (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a (R+r) :=
        mul_le_mul_of_nonneg_left hsum hB5
      _ ≤ (B : ℝ)^5*((B : ℝ)^5*((R+r : ℕ) : ℝ)^5) :=
        mul_le_mul_of_nonneg_left hup hB5
      _ = _ := by ring
  exact_mod_cast hfinal

 theorem sourceRegularThrough_phase_stability {A D : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hr : 1≤r) (hrN : r≤N)
    (P : Point 2 → Prop) (hstable : ∀x∈leftWordBall a r,P x ↔ P a)
    (hbad : ∀x∈leftWordBall a r,¬((x∈A) ↔ P x) → x∈D)
    (hsmall : B^6*D.card<r^6) : a∈A ↔ P a := by
  classical
  by_cases ha : a∈A
  · by_cases hp : P a
    · exact iff_of_true ha hp
    · have hsub : A∩leftWordBall a r⊆D := by
        intro x hx
        obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
        apply hbad x hxB
        intro hiff
        exact hp ((hstable x hxB).mp (hiff.mp hxA))
      have hv : localCutVolume A a r≤D.card := by
        unfold localCutVolume
        exact Finset.card_le_card hsub
      have hlo := hreg.1 a ha r hr hrN
      have hle : r^6≤B^6*D.card := hlo.trans (Nat.mul_le_mul_left (B^6) hv)
      exact False.elim ((not_lt_of_ge hle) hsmall)
  · by_cases hp : P a
    · have hsub : leftWordBall a r\A⊆D := by
        intro x hx
        obtain ⟨hxB,hxA⟩ := Finset.mem_sdiff.mp hx
        apply hbad x hxB
        intro hiff
        exact hxA (hiff.mpr ((hstable x hxB).mpr hp))
      have hv : localOutsideVolume A a r≤D.card := by
        unfold localOutsideVolume
        exact Finset.card_le_card hsub
      have hlo := hreg.2.1 a ha r hr hrN
      have hle : r^6≤B^6*D.card := hlo.trans (Nat.mul_le_mul_left (B^6) hv)
      exact False.elim ((not_lt_of_ge hle) hsmall)
    · exact iff_of_false ha hp

 theorem sourceRegularThrough_cut_phase_stability {A C : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hr : 1≤r) (hrN : r≤N)
    (hstable : ∀x∈leftWordBall a r,x∈C ↔ a∈C)
    (hsmall : B^6*((A∆C)∩leftWordBall a r).card<r^6) : a∈A ↔ a∈C := by
  classical
  apply sourceRegularThrough_phase_stability hreg a hr hrN (fun x => x∈C) hstable _ hsmall
  intro x hx hdiff
  apply Finset.mem_inter.mpr
  refine ⟨?_,hx⟩
  simp only [Finset.mem_symmDiff]
  tauto

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.separated_local_energy_sum_le
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_boundary_packing
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_phase_stability
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_cut_phase_stability
