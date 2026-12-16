module

public import RicciVerification.L1SourceRunEnergy
public import RicciVerification.LatticeBalancedWordBounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local long-step crossings and run endpoints are controlled by actual
horizontal energy on the enlarged word ball R+L. Actual words supply the
paths. This follows separately identified AI API planning; the primary
writes and checks these bodies. Canonical sums and owned Poincare/word
suppliers retain their original Mathlib/TauCeti Apache2 attribution.
These are discrete estimates, not continuum halfspace classification. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 theorem left_translated_word_sum_norm_le {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (w : List (Letter m)) (R : ℕ) :
    (∑x∈leftWordBall a R,‖F (x*evaluate w)-F x‖)≤
      (w.length : ℝ)*leftHorizontalEnergy F a (R+w.length) := by
  have h := translated_word_sum_norm_le (fun x => F (a*x)) w R
  rw [←leftHorizontalEnergy_eq] at h
  simpa only [leftWordBall,Finset.sum_map,Equiv.toEmbedding_apply,Equiv.coe_mulLeft,mul_assoc] using h

 theorem left_wordBall_sum_norm_le {m L : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (R : ℕ) {g : Point m} (hg : g∈wordBall m L) :
    (∑x∈leftWordBall a R,‖F (x*g)-F x‖)≤(L : ℝ)*leftHorizontalEnergy F a (R+L) := by
  obtain ⟨w,hw,rfl⟩ := hg
  have hE : leftHorizontalEnergy F a (R+w.length)≤leftHorizontalEnergy F a (R+L) := by
    rw [leftHorizontalEnergy_eq,leftHorizontalEnergy_eq]
    exact wordHorizontalEnergy_mono _ (by omega)
  have hn : 0≤leftHorizontalEnergy F a (R+L) := by
    rw [leftHorizontalEnergy_eq]
    exact wordHorizontalEnergy_nonneg _ _
  have hlen : (w.length : ℝ)≤(L : ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (w.length : ℝ)*leftHorizontalEnergy F a (R+w.length) :=
      left_translated_word_sum_norm_le F a w R
    _ ≤ (w.length : ℝ)*leftHorizontalEnergy F a (R+L) :=
      mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen hn

 theorem local_orbit_crossings_energy_le {m L : ℕ} (A : Finset (Point m))
    (a : Point m) (R : ℕ) {g : Point m} (hg : g∈wordBall m L) :
    (((orbitCrossings A g)∩leftWordBall a R).card : ℝ)≤
      (L : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+L) := by
  rw [source_crossing_card_eq_energy]
  exact left_wordBall_sum_norm_le (cutIndicator A) a R hg

 theorem local_source_run_word_energy_budget {m L : ℕ} (A : Finset (Point m))
    (a g : Point m) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall m L)
    (R : ℕ) (J : Finset ℕ) :
    ((∑j∈J,localSourceRunCharge A g hg (leftWordBall a R) j) : ℝ)≤
      (L : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+L) := by
  have h : ((∑j∈J,localSourceRunCharge A g hg (leftWordBall a R) j) : ℝ)≤
      (((orbitCrossings A g)∩leftWordBall a R).card : ℝ) := by
    exact_mod_cast local_source_run_endpoint_budget A g hg (leftWordBall a R) J
  exact h.trans (local_orbit_crossings_energy_le A a R hword)

 theorem local_finite_direction_endpoint_budget {I : Type*} [DecidableEq I] {m L : ℕ}
    (A : Finset (Point m)) (a : Point m) (R : ℕ) (D : Finset I) (g : I → Point m)
    (hg : ∀i,(g i).x≠0 ∨ (g i).y≠0) (hword : ∀i∈D,g i∈wordBall m L)
    (J : I → Finset ℕ) (w : I → ℝ) (hw : ∀i∈D,0≤w i)
    (hcost : (∑i∈D,w i*(L : ℝ))≤1) :
    (∑i∈D,w i*((∑j∈J i,localSourceRunCharge A (g i) (hg i) (leftWordBall a R) j) : ℝ))≤
      leftHorizontalEnergy (cutIndicator A) a (R+L) := by
  have hn : 0≤leftHorizontalEnergy (cutIndicator A) a (R+L) := by
    rw [leftHorizontalEnergy_eq]
    exact wordHorizontalEnergy_nonneg _ _
  calc
    _ ≤ ∑i∈D,w i*((L : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+L)) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (local_source_run_word_energy_budget A a (g i) (hg i) (hword i hi) R (J i)) (hw i hi))
    _ = (∑i∈D,w i*(L : ℝ))*leftHorizontalEnergy (cutIndicator A) a (R+L) := by
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ 1*leftHorizontalEnergy (cutIndicator A) a (R+L) := mul_le_mul_of_nonneg_right hcost hn
    _ = _ := one_mul _

 theorem regular_balanced_run_endpoint_budget {A : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (R : ℕ)
    (u v : Fin 2 → ℤ) (huv : u≠0 ∨ v≠0) (hr : 1≤r)
    (hu : ∀j,(u j).natAbs≤r) (hv : ∀j,(v j).natAbs≤r)
    (hN : R+26*r≤N) (J : Finset ℕ) :
    ((∑j∈J,localSourceRunCharge A (balancedStep u v)
      (balancedStep_projection_nonzero u v huv) (leftWordBall a R) j) : ℝ)≤
      ((26*r : ℕ) : ℝ)*((B : ℝ)^5*((R+26*r : ℕ) : ℝ)^5) := by
  have h := local_source_run_word_energy_budget A a (balancedStep u v)
    (balancedStep_projection_nonzero u v huv) (balancedStep_mem_wordBall u v hr hu hv) R J
  exact h.trans (mul_le_mul_of_nonneg_left
    (hreg.2.2.1 a (R+26*r) (by omega) hN) (Nat.cast_nonneg _))

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.left_translated_word_sum_norm_le
#print axioms RicciVerification.L1Perimeter.left_wordBall_sum_norm_le
#print axioms RicciVerification.L1Perimeter.local_orbit_crossings_energy_le
#print axioms RicciVerification.L1Perimeter.local_source_run_word_energy_budget
#print axioms RicciVerification.L1Perimeter.local_finite_direction_endpoint_budget
#print axioms RicciVerification.L1Perimeter.regular_balanced_run_endpoint_budget
