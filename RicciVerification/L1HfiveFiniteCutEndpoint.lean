module

public import RicciVerification.L1RegularBoxCritical
public import RicciVerification.L1CoronaScaleTransfer
public import RicciVerification.L1UniformMacroProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual H5 finite-cut assembly from the original critical-box estimate.

Author: mathematical_review Codex AI. This implements a separately credited
unexecuted AI draft, with primary elaboration fixes as recorded. The author
participated in the upstream corona, compactness, sampling and parameter
strategy and authored some imported suppliers. Those contributions are not
independent implementation reviews. Root's actual profile assembly, Source's
original regular-box reduction and scale transfer, and canonical finite sums,
casts and nonnegative-series proofs retain their separate attribution.

The conditional reduction isolates the analytic input explicitly as
CriticalBoxBound. It retains SourceRegularThrough on the ORIGINAL global
cut through 14*r. The finite descent theorem constructs its intermediate
cuts and charges their actual fifth powers; no family or descent estimate
is assumed. Every finite truncation is then bounded by one constant times
the literal horizontal boundary cardinality. Summability is proved before
the infinite-sum inequality, so the tsum convention cannot make it vacuous.

The final two theorems instantiate that input by the ACTUAL proved uniform
macro-profile/scale-transfer supplier. They have no critical-box, corona,
model-selection, stopping-budget or NY inequality premise. Scalar/Bochner/
localization transfers and source distortion consequences remain separate.
No public Challenge/Solution target is changed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped BigOperators Pointwise
namespace RicciVerification.L1HfiveFiniteCutEndpoint
noncomputable section
open Lattice L1Perimeter L1CoronaScaleTransfer
attribute [local instance] Classical.propDecidable

/-- The original fourteen-radius input; constants precede every global cut. -/
def CriticalBoxBound (D : ℕ) (L : ℝ) : Prop :=
  ∀ (A : Finset (Point 2)) (a : Point 2) (r : ℕ), 1≤r →
    SourceRegularThrough A D (14*r) →
      ‖localCutVerticalVector A (a • integerBox 2 (2*r)) (r^2)‖≤L*(r : ℝ)^5

theorem integerBox_subset_double (m r : ℕ) :
    integerBox m r⊆integerBox m (2*r) := by
  intro x hx
  obtain ⟨hx,hy,hz⟩ := (mem_integerBox x).mp hx
  apply (mem_integerBox x).mpr
  have hr : (r : ℤ)≤(2*r : ℕ) := by omega
  have hsq : (r : ℤ)^2≤((2*r : ℕ) : ℤ)^2 := by
    simpa only [pow_two] using (mul_self_le_mul_self (by positivity : (0 : ℤ)≤(r : ℤ)) hr)
  exact ⟨fun i => (hx i).trans hr,fun i => (hy i).trans hr,hz.trans hsq⟩

theorem critical_box_bound_on_step {D : ℕ} {L : ℝ}
    (hcritical : CriticalBoxBound D L)
    (A : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (hr : 1≤r) (hreg : SourceRegularThrough A D (14*r)) :
    ‖localCutVerticalVector A (a • integerBox 2 r) (r^2)‖≤L*(r : ℝ)^5 := by
  have hsub : a • integerBox 2 r⊆a • integerBox 2 (2*r) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
    exact Finset.mem_smul_finset.mpr ⟨y,integerBox_subset_double 2 r hy,rfl⟩
  exact (local_profile_region_mono A _ _ hsub (r^2)).trans
    (hcritical A a r hr hreg)

theorem regularBoxCriticalSum_le_cost {D : ℕ} {L : ℝ}
    (hcritical : CriticalBoxBound D L) (steps : List RegularBoxLabel)
    (hreg : ∀q∈steps,1≤q.2.2 ∧ SourceRegularThrough q.1 D (14*q.2.2)) :
    regularBoxCriticalSum steps≤L*(regularBoxCost steps : ℝ) := by
  induction steps with
  | nil => simp only [regularBoxCriticalSum,regularBoxCost,List.map_nil,List.sum_nil,
      Nat.cast_zero,mul_zero,le_refl]
  | cons q steps ih =>
    have hq := hreg q List.mem_cons_self
    have ht : ∀t∈steps,1≤t.2.2 ∧ SourceRegularThrough t.1 D (14*t.2.2) :=
      fun t ht => hreg t (List.mem_cons_of_mem q ht)
    have hs := critical_box_bound_on_step hcritical q.1 q.2.1 q.2.2 hq.1 hq.2
    have hi := ih ht
    simp only [regularBoxCriticalSum,regularBoxCost,List.map_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_pow] at hi ⊢
    linarith only [hs,hi]

def finiteCutConstant (C : ℕ) (L : ℝ) : ℝ := (L+972)*(C : ℝ)

theorem finiteCutConstant_nonneg (C : ℕ) {L : ℝ} (hL : 0≤L) :
    0≤finiteCutConstant C L := by
  unfold finiteCutConstant
  positivity

/-- The reduction chooses its regularity and charge constants BEFORE L.
Its actual steps are constructed afresh from each cut, with no supplied
decomposition or profile-control hypothesis. -/
theorem exists_finite_cut_reduction :
    ∃ (D C : ℕ),∀L : ℝ,0≤L → CriticalBoxBound D L →
      ∀ (A : Finset (Point 2)) (K : ℕ),
        ‖cutVerticalVector A K‖≤finiteCutConstant C L*(horizontalBoundaryCard A : ℝ) := by
  obtain ⟨D,C,hreduce⟩ := source_uniform_critical_box_reduction
  refine ⟨D,C,?_⟩
  intro L hL hcritical A K
  obtain ⟨steps,_,hcost,hreg,hprofile⟩ := hreduce A
  have hlocal := regularBoxCriticalSum_le_cost hcritical steps hreg
  have hcostR : (regularBoxCost steps : ℝ)≤
      ((C*horizontalBoundaryCard A : ℕ) : ℝ) := by exact_mod_cast hcost
  have hpaid := mul_le_mul_of_nonneg_left hcostR hL
  have hmain := hprofile K
  calc
    _≤L*((C*horizontalBoundaryCard A : ℕ) : ℝ)+
        972*((C*horizontalBoundaryCard A : ℕ) : ℝ) := by
      linarith only [hmain,hlocal,hpaid]
    _=_ := by unfold finiteCutConstant;push_cast;ring

/-- One positive constant bounds ALL actual finite cuts and truncations.
The sole analytic premise remains the explicit family of critical-box
bounds, to be instantiated by the constructed corona profile theorem. -/
theorem critical_boxes_imply_finite_cut_endpoint
    (hcritical : ∀D : ℕ,∃L : ℝ,0≤L ∧ CriticalBoxBound D L) :
    ∃C : ℝ,0<C ∧ ∀ (A : Finset (Point 2)) (K : ℕ),
      ‖cutVerticalVector A K‖≤C*(horizontalBoundaryCard A : ℝ) := by
  obtain ⟨D,C,hreduce⟩ := exists_finite_cut_reduction
  obtain ⟨L,hL,hbox⟩ := hcritical D
  refine ⟨1+finiteCutConstant C L,by
    have h := finiteCutConstant_nonneg C hL
    linarith,?_⟩
  intro A K
  exact (hreduce L hL hbox A K).trans
    (mul_le_mul_of_nonneg_right (by linarith : finiteCutConstant C L≤1+finiteCutConstant C L)
      (Nat.cast_nonneg _))

def finiteCutVerticalTerm (A : Finset (Point 2)) (k : ℕ) : ℝ :=
  (rightBoundaryCard A (central 2 (k : ℤ)) : ℝ)^2/(k : ℝ)^2

theorem finiteCutVerticalTerm_nonneg (A : Finset (Point 2)) (k : ℕ) :
    0≤finiteCutVerticalTerm A k := div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sum_range_finiteCutVerticalTerm (A : Finset (Point 2)) (K : ℕ) :
    (∑k∈Finset.range K,finiteCutVerticalTerm A (k+1))=‖cutVerticalVector A K‖^2 := by
  rw [cutVerticalVector_norm_sq]
  change (∑k∈Finset.range K,finiteCutVerticalTerm A (k+1))=
    ∑k∈Finset.Ioc 0 K,finiteCutVerticalTerm A k
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

theorem finite_cut_endpoint_implies_infinite_series
    {C : ℝ} (hC : 0≤C)
    (hfinite : ∀ (A : Finset (Point 2)) (K : ℕ),
      ‖cutVerticalVector A K‖≤C*(horizontalBoundaryCard A : ℝ))
    (A : Finset (Point 2)) :
    Summable (fun k : ℕ => finiteCutVerticalTerm A (k+1)) ∧
      (∑'k : ℕ,finiteCutVerticalTerm A (k+1))≤
        C^2*(horizontalBoundaryCard A : ℝ)^2 := by
  have hpartial (K : ℕ) :
      (∑k∈Finset.range K,finiteCutVerticalTerm A (k+1))≤
        C^2*(horizontalBoundaryCard A : ℝ)^2 := by
    rw [sum_range_finiteCutVerticalTerm]
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Nat.cast_nonneg _))).mpr
      (hfinite A K)
    exact hs.trans_eq (by ring)
  constructor
  · exact summable_of_sum_range_le
      (fun k => finiteCutVerticalTerm_nonneg A (k+1)) hpartial
  · exact Real.tsum_le_of_sum_range_le
      (fun k => finiteCutVerticalTerm_nonneg A (k+1)) hpartial

/-- Infinite actual H5 finite-cut inequality, including an explicit
summability conclusion. No convention about divergent tsum is used. -/
theorem critical_boxes_imply_finite_cut_series
    (hcritical : ∀D : ℕ,∃L : ℝ,0≤L ∧ CriticalBoxBound D L) :
    ∃C : ℝ,0<C ∧ ∀A : Finset (Point 2),
      Summable (fun k : ℕ => finiteCutVerticalTerm A (k+1)) ∧
        (∑'k : ℕ,finiteCutVerticalTerm A (k+1))≤
          C^2*(horizontalBoundaryCard A : ℝ)^2 := by
  obtain ⟨C,hC,hfinite⟩ := critical_boxes_imply_finite_cut_endpoint hcritical
  exact ⟨C,hC,finite_cut_endpoint_implies_infinite_series hC.le hfinite⟩

/-- Unconditional actual H5 finite-cut endpoint: the constructed uniform
corona profile discharges the original critical-box premise internally.
One positive constant precedes ALL global finite cuts and truncations. -/
theorem source_finite_cut_endpoint :
    ∃C : ℝ,0<C ∧ ∀ (A : Finset (Point 2)) (K : ℕ),
      ‖cutVerticalVector A K‖≤C*(horizontalBoundaryCard A : ℝ) := by
  apply critical_boxes_imply_finite_cut_endpoint
  intro D
  exact L1UniformMacroProfile.exists_uniform_critical_box_bound D

/-- Unconditional infinite finite-cut vertical-perimeter inequality with
explicit summability and the literal whole-group horizontal boundary. -/
theorem source_finite_cut_series :
    ∃C : ℝ,0<C ∧ ∀A : Finset (Point 2),
      Summable (fun k : ℕ => finiteCutVerticalTerm A (k+1)) ∧
        (∑'k : ℕ,finiteCutVerticalTerm A (k+1))≤
          C^2*(horizontalBoundaryCard A : ℝ)^2 := by
  obtain ⟨C,hC,hfinite⟩ := source_finite_cut_endpoint
  exact ⟨C,hC,finite_cut_endpoint_implies_infinite_series hC.le hfinite⟩

end
end RicciVerification.L1HfiveFiniteCutEndpoint

#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.CriticalBoxBound
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.integerBox_subset_double
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.critical_box_bound_on_step
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.regularBoxCriticalSum_le_cost
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.finiteCutConstant
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.finiteCutConstant_nonneg
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.exists_finite_cut_reduction
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.critical_boxes_imply_finite_cut_endpoint
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.finiteCutVerticalTerm
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.finiteCutVerticalTerm_nonneg
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.sum_range_finiteCutVerticalTerm
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.finite_cut_endpoint_implies_infinite_series
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.critical_boxes_imply_finite_cut_series
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.source_finite_cut_endpoint
#print axioms RicciVerification.L1HfiveFiniteCutEndpoint.source_finite_cut_series
