module

public import RicciVerification.L1RegularBoxUniform
public import RicciVerification.L1MinProfile
import Mathlib.Tactic.FieldSimp

/-! Unconditional critical-scale reduction for actual finite H5 cuts.
The inverse-square tail reuses Mathlib.Analysis.PSeries.sum_Ioo_inv_sq_le
at the pinned version, with its original Mathlib author credits. Actual
box cardinality and the paid regular-box chain are reused. The missing
uniform local-profile/corona bound at truncation r^2 is not assumed or
asserted; every actual critical-scale local profile remains explicit. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Finset
open scoped Pointwise BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 theorem rightLocalCutPerimeter_le_card {G : Type*} [Group G] [DecidableEq G]
    (A T : Finset G) (g : G) : rightLocalCutPerimeter A T g≤(T.card : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ T,(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hxA : x∈A <;> by_cases hyA : x*g∈A <;>
        norm_num [cutIndicator,hxA,hyA]
    _ = _ := by simp

 theorem localCutVerticalVector_norm_mono {m : ℕ} (A T : Finset (Point m))
    {K N : ℕ} (hKN : K≤N) : ‖localCutVerticalVector A T K‖≤‖localCutVerticalVector A T N‖ := by
  have hsub : Ioc 0 K⊆Ioc 0 N := by
    intro k hk
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hKN⟩
  have hsq : ‖localCutVerticalVector A T K‖^2≤‖localCutVerticalVector A T N‖^2 := by
    rw [localCutVerticalVector_norm_sq,localCutVerticalVector_norm_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith only [hsq,norm_nonneg (localCutVerticalVector A T K),
    norm_nonneg (localCutVerticalVector A T N)]

 theorem localCutVerticalVector_box_tail_sq (A : Finset (Point 2)) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (K : ℕ) :
    (∑ k ∈ Ioc (r^2) K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/(k : ℝ)^2)≤
        118098*(r : ℝ)^10 := by
  have hcard : ((a • integerBox 2 r).card : ℝ)≤243*(r : ℝ)^6 := by
    simpa only [Finset.card_smul_finset,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      (show ((integerBox 2 r).card : ℝ)≤(243*r^6 : ℕ) by exact_mod_cast (integerBox_card_growth hr).2)
  have hset : Ioc (r^2) K=Ioo (r^2) (K+1) := by ext k;simp only [mem_Ioc,mem_Ioo];omega
  have htail : (∑ k ∈ Ioc (r^2) K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/(k : ℝ)^2)≤
        (243*(r : ℝ)^6)^2*(2/((r^2 : ℕ)+1 : ℝ)) := by
    calc
      _ ≤ (243*(r : ℝ)^6)^2*∑ k ∈ Ioc (r^2) K,((k : ℝ)^2)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hb := (rightLocalCutPerimeter_le_card A (a • integerBox 2 r) (central 2 (k : ℤ))).trans hcard
        have h0 := rightLocalCutPerimeter_nonneg A (a • integerBox 2 r) (central 2 (k : ℤ))
        have hs : (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2≤
            (243*(r : ℝ)^6)^2 := by nlinarith only [hb,h0]
        exact div_le_div_of_nonneg_right hs (sq_nonneg _) |>.trans_eq (by rw [div_eq_mul_inv])
      _ ≤ _ := by
        rw [hset]
        exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le (r^2) (K+1)) (sq_nonneg _)
  refine htail.trans ?_
  have hden : (0 : ℝ)<((r^2 : ℕ) : ℝ)+1 := by positivity
  calc
    _ = ((243*(r : ℝ)^6)^2*2)/(((r^2 : ℕ) : ℝ)+1) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hden).mpr
      push_cast
      nlinarith only [show (0 : ℝ)≤(r : ℝ)^10 by positivity]

 theorem localCutVerticalVector_box_truncation (A : Finset (Point 2)) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (K : ℕ) :
    ‖localCutVerticalVector A (a • integerBox 2 r) K‖≤
      ‖localCutVerticalVector A (a • integerBox 2 r) (r^2)‖+486*(r : ℝ)^5 := by
  by_cases hK : K≤r^2
  · exact (localCutVerticalVector_norm_mono A _ hK).trans (le_add_of_nonneg_right (by positivity))
  · have hrK : r^2≤K := Nat.le_of_lt (lt_of_not_ge hK)
    let f (k : ℕ) : ℝ := (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/(k : ℝ)^2
    have hset : Ioc 0 K=Ioc 0 (r^2)∪Ioc (r^2) K := by
      ext k
      simp only [mem_Ioc,mem_union]
      omega
    have hdis : Disjoint (Ioc 0 (r^2)) (Ioc (r^2) K) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      have h1 := (mem_Ioc.mp hk).2
      have h2 := (mem_Ioc.mp hk').1
      omega
    have hsplit : ‖localCutVerticalVector A (a • integerBox 2 r) K‖^2=
        ‖localCutVerticalVector A (a • integerBox 2 r) (r^2)‖^2+∑ k ∈ Ioc (r^2) K,f k := by
      rw [localCutVerticalVector_norm_sq,localCutVerticalVector_norm_sq]
      change (∑ k ∈ Ioc 0 K,f k)=(∑ k ∈ Ioc 0 (r^2),f k)+∑ k ∈ Ioc (r^2) K,f k
      rw [hset,Finset.sum_union hdis]
    have hb := localCutVerticalVector_box_tail_sq A a hr K
    change (∑ k ∈ Ioc (r^2) K,f k)≤118098*(r : ℝ)^10 at hb
    have hn := norm_nonneg (localCutVerticalVector A (a • integerBox 2 r) (r^2))
    have he : (r : ℝ)^10=((r : ℝ)^5)^2 := by ring
    rw [he] at hb
    nlinarith only [hsplit,hb,hn,norm_nonneg (localCutVerticalVector A (a • integerBox 2 r) K),
      show (0 : ℝ)≤(r : ℝ)^5 by positivity]

 def regularBoxCriticalSum (steps : List RegularBoxLabel) : ℝ :=
    (steps.map (fun q => ‖localCutVerticalVector q.1 (q.2.1 • integerBox 2 q.2.2) (q.2.2^2)‖)).sum

 theorem regularBoxLocalSum_le_critical (steps : List RegularBoxLabel)
    (hr : ∀q∈steps,1≤q.2.2) (K : ℕ) :
    regularBoxLocalSum steps K≤regularBoxCriticalSum steps+486*(regularBoxCost steps : ℝ) := by
  induction steps with
  | nil => simp [regularBoxLocalSum,regularBoxCriticalSum,regularBoxCost]
  | cons q steps ih =>
    have hq := hr q (List.mem_cons_self)
    have ht : ∀t∈steps,1≤t.2.2 := fun t ht => hr t (List.mem_cons_of_mem q ht)
    have htail := ih ht
    have hb := localCutVerticalVector_box_truncation q.1 q.2.1 hq K
    simp only [regularBoxLocalSum,regularBoxCriticalSum,regularBoxCost,List.map_cons,List.sum_cons] at *
    push_cast at htail ⊢
    linarith only [htail,hb]

/-- A single actual critical truncation per box suffices in the unconditional
finite reduction. All costs, cuts and regularity conditions remain actual;
no local corona estimate is supplied as a premise. -/
 theorem source_uniform_critical_box_reduction :
    ∃(D C : ℕ),∀A : Finset (Point 2),∃steps : List RegularBoxLabel,
      steps.length≤horizontalBoundaryCard A ∧ regularBoxCost steps≤C*horizontalBoundaryCard A ∧
      (∀q∈steps,1≤q.2.2 ∧ SourceRegularThrough q.1 D (14*q.2.2)) ∧
      ∀K : ℕ,‖cutVerticalVector A K‖≤regularBoxCriticalSum steps+
        972*((C*horizontalBoundaryCard A : ℕ) : ℝ) := by
  obtain ⟨D,C,h⟩ := source_uniform_regular_box_reduction
  refine ⟨D,C,?_⟩
  intro A
  obtain ⟨steps,hlen,hcost,hreg,hprofile⟩ := h A
  refine ⟨steps,hlen,hcost,hreg,?_⟩
  intro K
  have hb := regularBoxLocalSum_le_critical steps (fun q hq => (hreg q hq).1) K
  have hc : (regularBoxCost steps : ℝ)≤((C*horizontalBoundaryCard A : ℕ) : ℝ) := by exact_mod_cast hcost
  have hpaid := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ)≤486)
  linarith only [hprofile K,hb,hpaid]

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.rightLocalCutPerimeter_le_card
#print axioms RicciVerification.L1Perimeter.localCutVerticalVector_norm_mono
#print axioms RicciVerification.L1Perimeter.localCutVerticalVector_box_tail_sq
#print axioms RicciVerification.L1Perimeter.localCutVerticalVector_box_truncation
#print axioms RicciVerification.L1Perimeter.regularBoxCriticalSum
#print axioms RicciVerification.L1Perimeter.regularBoxLocalSum_le_critical
#print axioms RicciVerification.L1Perimeter.source_uniform_critical_box_reduction
