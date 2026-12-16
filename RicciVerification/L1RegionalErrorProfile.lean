module

public import RicciVerification.L1RegionalBandOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual regional disagreement incidence and its paid stopping-radius tail.
Author: primary Codex AI. Reuses the separately credited actual cut/graph
endpoint comparison, unique bands, net overlap, stopping-distance cutoff,
word-ball cardinality and inverse-square tail suppliers. Pinned canonical
finite sums, filters, norm order and kernel algebra retain Apache2 notices.
The error vector counts ACTUAL start/end incidences with an actual finite
word ball. Bounded same-band overlap and the proved stopping-distance cutoff
pay its norm by a fifth-power radius cost. The final comparison is explicitly
conditional on the displayed actual disagreement covers; deriving those from
regional model/graph tracking and paying all region tops remain separate.
No desired corona or NY inequality is assumed or claimed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1RegionalErrorProfile
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1ScaleBandBoundaryCover L1BandProfileBounds L1WordBallOverlap
open L1HierarchyProfileCover L1LocalTranslatedGraphProfile L1GraphErrorIncidence
open L1RegionalBandOverlap L1WhitneyErrorTail L1CommonRegionCellGeometry
open L1GraphPhaseLocalization
attribute [local instance] Classical.propDecidable

theorem errorIncidence_as_sum (T U : Finset (Point 2)) (g : Point 2) :
    errorIncidence T U g=∑x∈T,((if x∈U then (1 : ℝ) else 0)+
      (if x*g∈U then (1 : ℝ) else 0)) := by
  simp only [errorIncidence,Finset.sum_add_distrib]

def maskedIncidence (nodes : Finset CellTag) (H : ℕ) (U : Finset (Point 2)) (k : ℕ) : ℝ :=
  ∑v∈nodes,if InBand v.1 k then
    errorIncidence (leftWordBall v.2 (H*innerRadius v.1)) U (central 2 (k : ℤ)) else 0

theorem maskedIncidence_nonneg (nodes : Finset CellTag) (H : ℕ)
    (U : Finset (Point 2)) (k : ℕ) : 0≤maskedIncidence nodes H U k := by
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact errorIncidence_nonneg _ _ _
  · exact le_rfl

theorem maskedIncidence_bound (B : Finset (Point 2)) (T H k : ℕ)
    (nodes : Finset CellTag) (hnodes : nodes⊆hierarchyNodes B T) (U : Finset (Point 2)) :
    maskedIncidence nodes H U k≤(overlapConstant H : ℝ)*(2*(U.card : ℝ)) := by
  let V := nodes.biUnion (fun v => leftWordBall v.2 (H*innerRadius v.1))
  let F : Point 2 → ℝ := fun x => (if x∈U then 1 else 0)+
    (if x*central 2 (k : ℤ)∈U then 1 else 0)
  have hF (x : Point 2) : 0≤F x := by dsimp only [F];split_ifs <;> norm_num
  have hcontain (v : CellTag) (hv : v∈nodes) : leftWordBall v.2 (H*innerRadius v.1)⊆V :=
    fun x hx => Finset.mem_biUnion.mpr ⟨v,hv,hx⟩
  calc
    _=(∑v∈nodes,if InBand v.1 k then ∑x∈leftWordBall v.2 (H*innerRadius v.1),F x else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      split_ifs
      · exact errorIncidence_as_sum _ _ _
      · rfl
    _≤(overlapConstant H : ℝ)*(∑x∈V,F x) := same_band_overlap B T H k nodes hnodes V F hF hcontain
    _=(overlapConstant H : ℝ)*errorIncidence V U (central 2 (k : ℤ)) := by
      rw [errorIncidence_as_sum]
    _≤_ := mul_le_mul_of_nonneg_left (errorIncidence_volume V U _) (Nat.cast_nonneg _)

theorem maskedIncidence_zero (nodes : Finset CellTag) (H E kappa k : ℕ) (q : Point 2)
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa)
    (hrad : 1≤radiusKappa kappa nodes q)
    (hk : k<(radiusKappa kappa nodes q+1)^2) :
    maskedIncidence nodes H (leftWordBall q (E*(radiusKappa kappa nodes q+1))) k=0 := by
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hb : InBand v.1 k
  · rw [if_pos hb]
    apply errorIncidence_zero
    intro x hx
    have hband : (innerRadius v.1/16)^2<k := by rw [←lowerRadius_eq_div];exact hb.1
    constructor
    · intro hbad
      exact (not_le_of_gt hk) (error_intersection_forces_cutoff nodes v hv x q H E kappa k
        hkappa hrad hband hx (Or.inl hbad))
    · intro hbad
      exact (not_le_of_gt hk) (error_intersection_forces_cutoff nodes v hv x q H E kappa k
        hkappa hrad hband hx (Or.inr hbad))
  · rw [if_neg hb]

def regionalErrorVector (nodes : Finset CellTag) (H E kappa : ℕ) (q : Point 2)
    (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  finiteProfile (fun k => maskedIncidence nodes H
    (leftWordBall q (E*(radiusKappa kappa nodes q+1))) k/(k : ℝ)) K

theorem regionalErrorVector_nonneg (nodes : Finset CellTag) (H E kappa : ℕ)
    (q : Point 2) (K : ℕ) (k : Fin K) : 0≤regionalErrorVector nodes H E kappa q K k := by
  exact div_nonneg (maskedIncidence_nonneg _ _ _ _) (Nat.cast_nonneg _)

theorem regionalErrorVector_bound (B : Finset (Point 2)) (T H E kappa : ℕ)
    (nodes : Finset CellTag) (hnodes : nodes⊆hierarchyNodes B T)
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa) (hE : 1≤E)
    (q : Point 2) (hrad : 1≤radiusKappa kappa nodes q) (K : ℕ) :
    ‖regionalErrorVector nodes H E kappa q K‖≤
      (overlapConstant H : ℝ)*972*(E : ℝ)^6*((radiusKappa kappa nodes q+1 : ℕ) : ℝ)^5 := by
  let r := radiusKappa kappa nodes q+1
  let U := leftWordBall q (E*r)
  have hr : 1≤r := by dsimp only [r];omega
  have hsq : 1≤r^2 := by nlinarith only [hr]
  have hdom : ‖regionalErrorVector nodes H E kappa q K‖≤
      ‖(overlapConstant H : ℝ) • tailVector (2*(wordBallCard 2 (E*r) : ℝ)) (r^2-1) K‖ := by
    apply finite_ltwo_norm_mono _ _ (regionalErrorVector_nonneg nodes H E kappa q K)
    intro k
    by_cases ht : r^2-1<k.val+1
    · have hb := maskedIncidence_bound B T H (k.val+1) nodes hnodes U
      have hd := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (k.val+1))
      simpa only [U,leftWordBall_card,regionalErrorVector,finiteProfile,PiLp.toLp_apply,
        PiLp.smul_apply,smul_eq_mul,tailVector,ht,ite_true,mul_div_assoc] using hd
    · have hk : k.val+1<r^2 := by omega
      have hz := maskedIncidence_zero nodes H E kappa (k.val+1) q hkappa hrad hk
      simp only [regionalErrorVector,finiteProfile,PiLp.toLp_apply,hz,zero_div,
        PiLp.smul_apply,smul_eq_mul,tailVector,ht,ite_false,mul_zero]
      exact le_rfl
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hdom
  have htail := ball_error_tail E r K hE hr
  exact hdom.trans ((mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (overlapConstant H))).trans_eq (by ring))

theorem finite_vector_sum_apply {I : Type*} [DecidableEq I] (S : Finset I)
    (K : ℕ) (F : I → EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    (∑i∈S,F i) k=∑i∈S,F i k := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,PiLp.zero_apply]
  | @insert i S hi ih => simp only [Finset.sum_insert hi,PiLp.add_apply,ih]

theorem sum_regionalErrorVector_bound (B : Finset (Point 2)) (T H E kappa : ℕ)
    (nodes : Finset CellTag) (hnodes : nodes⊆hierarchyNodes B T)
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa) (hE : 1≤E)
    (Q : Finset (Point 2)) (hrad : ∀q∈Q,1≤radiusKappa kappa nodes q) (K : ℕ) :
    ‖∑q∈Q,regionalErrorVector nodes H E kappa q K‖≤
      (overlapConstant H : ℝ)*972*(E : ℝ)^6*
        (∑q∈Q,((radiusKappa kappa nodes q+1 : ℕ) : ℝ)^5) := by
  calc
    _≤∑q∈Q,‖regionalErrorVector nodes H E kappa q K‖ := norm_sum_le _ _
    _≤∑q∈Q,((overlapConstant H : ℝ)*972*(E : ℝ)^6*
        ((radiusKappa kappa nodes q+1 : ℕ) : ℝ)^5) :=
      Finset.sum_le_sum (fun q hq => regionalErrorVector_bound B T H E kappa nodes hnodes hkappa hE q (hrad q hq) K)
    _=_ := by rw [Finset.mul_sum]

def phaseIndicator (P : Point 2 → Prop) (x : Point 2) : ℝ := if P x then 1 else 0

def phasePerimeter (P : Point 2 → Prop) (U : Finset (Point 2)) (k : ℤ) : ℝ :=
  ∑x∈U,|phaseIndicator P (x*central 2 k)-phaseIndicator P x|

def bandPhaseVector (P : Point 2 → Prop) (H : ℕ) (v : CellTag) (K : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => if InBand v.1 (k.val+1) then
    phasePerimeter P (leftWordBall v.2 (H*innerRadius v.1)) ((k.val+1 : ℕ) : ℤ)/
      ((k.val+1 : ℕ) : ℝ) else 0)

theorem cut_phase_point_comparison (A : Finset (Point 2)) (P : Point 2 → Prop) (x y : Point 2) :
    |cutIndicator A y-cutIndicator A x|≤|phaseIndicator P y-phaseIndicator P x|+
      (if x∈A ↔ P x then (0 : ℝ) else 1)+(if y∈A ↔ P y then (0 : ℝ) else 1) := by
  by_cases hxA : x∈A <;> by_cases hyA : y∈A <;> by_cases hxP : P x <;> by_cases hyP : P y <;>
    norm_num [cutIndicator,phaseIndicator,hxA,hyA,hxP,hyP]

theorem disagreementIndicator_bound (A : Finset (Point 2)) (P : Point 2 → Prop)
    (Q : Finset (Point 2)) (U : Point 2 → Finset (Point 2)) (x : Point 2)
    (hcover : ¬(x∈A ↔ P x) →∃q∈Q,x∈U q) :
    (if x∈A ↔ P x then (0 : ℝ) else 1)≤∑q∈Q,if x∈U q then (1 : ℝ) else 0 := by
  by_cases hg : x∈A ↔ P x
  · rw [if_pos hg]
    positivity
  · obtain ⟨q,hq,hxq⟩ := hcover hg
    have h := Finset.single_le_sum (f:=fun p => if x∈U p then (1 : ℝ) else 0)
      (fun p _ => by split_ifs <;> norm_num) hq
    simpa only [if_neg hg,if_pos hxq] using h

theorem local_cut_phase_error_cover (A T : Finset (Point 2)) (P : Point 2 → Prop)
    (k : ℤ) (Q : Finset (Point 2)) (U : Point 2 → Finset (Point 2))
    (hstart : ∀x∈T,¬(x∈A ↔ P x) →∃q∈Q,x∈U q)
    (hend : ∀x∈T,¬(x*central 2 k∈A ↔ P (x*central 2 k)) →∃q∈Q,x*central 2 k∈U q) :
    rightLocalCutPerimeter A T (central 2 k)≤
      phasePerimeter P T k+∑q∈Q,errorIncidence T (U q) (central 2 k) := by
  calc
    _≤∑x∈T,(|phaseIndicator P (x*central 2 k)-phaseIndicator P x|+
        (∑q∈Q,if x∈U q then (1 : ℝ) else 0)+(∑q∈Q,if x*central 2 k∈U q then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro x hx
      exact (cut_phase_point_comparison A P x (x*central 2 k)).trans
        (add_le_add (add_le_add le_rfl (disagreementIndicator_bound A P Q U x (hstart x hx)))
          (disagreementIndicator_bound A P Q U (x*central 2 k) (hend x hx)))
    _=_ := by
      simp only [phasePerimeter,errorIncidence,Finset.sum_add_distrib]
      have h0 : (∑x∈T,∑q∈Q,if x∈U q then (1 : ℝ) else 0)=
          ∑q∈Q,∑x∈T,if x∈U q then (1 : ℝ) else 0 := Finset.sum_comm
      have h1 : (∑x∈T,∑q∈Q,if x*central 2 k∈U q then (1 : ℝ) else 0)=
          ∑q∈Q,∑x∈T,if x*central 2 k∈U q then (1 : ℝ) else 0 := Finset.sum_comm
      rw [h0,h1]
      ring

/-- P may be the actual graph phase in a selected integer-axis frame; the
hierarchy and the stopping field stay in their ORIGINAL coordinates. -/
theorem actual_cut_regional_phase_comparison
    (A B : Finset (Point 2)) (T H E kappa K : ℕ)
    (nodes : Finset CellTag) (hnodes : nodes⊆hierarchyNodes B T)
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa) (hE : 1≤E)
    (P : Point 2 → Prop) (Q : Finset (Point 2))
    (hrad : ∀q∈Q,1≤radiusKappa kappa nodes q)
    (hstart : ∀v∈nodes,∀k : ℕ,InBand v.1 k →∀x∈leftWordBall v.2 (H*innerRadius v.1),
      ¬(x∈A ↔ P x) →∃q∈Q,x∈leftWordBall q (E*(radiusKappa kappa nodes q+1)))
    (hend : ∀v∈nodes,∀k : ℕ,InBand v.1 k →∀x∈leftWordBall v.2 (H*innerRadius v.1),
      ¬(x*central 2 (k : ℤ)∈A ↔ P (x*central 2 (k : ℤ))) →
        ∃q∈Q,x*central 2 (k : ℤ)∈leftWordBall q (E*(radiusKappa kappa nodes q+1))) :
    ‖∑v∈nodes,bandVector A H v K‖≤‖∑v∈nodes,bandPhaseVector P H v K‖+
      (overlapConstant H : ℝ)*972*(E : ℝ)^6*
        (∑q∈Q,((radiusKappa kappa nodes q+1 : ℕ) : ℝ)^5) := by
  let G := ∑v∈nodes,bandPhaseVector P H v K
  let V := ∑q∈Q,regionalErrorVector nodes H E kappa q K
  have hdom : ‖∑v∈nodes,bandVector A H v K‖≤‖G+V‖ := by
    apply finite_ltwo_norm_mono
    · intro k
      rw [sum_vector_apply_general]
      exact Finset.sum_nonneg (fun v _ => bandVector_nonneg A H v K k)
    · intro k
      rw [sum_vector_apply_general]
      have hv (v : CellTag) (hvn : v∈nodes) : bandVector A H v K k≤
          bandPhaseVector P H v K k+∑q∈Q,if InBand v.1 (k.val+1) then
            errorIncidence (leftWordBall v.2 (H*innerRadius v.1))
              (leftWordBall q (E*(radiusKappa kappa nodes q+1)))
                (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ) else 0 := by
        by_cases hb : InBand v.1 (k.val+1)
        · have hp := local_cut_phase_error_cover A (leftWordBall v.2 (H*innerRadius v.1))
            P ((k.val+1 : ℕ) : ℤ) Q
            (fun q => leftWordBall q (E*(radiusKappa kappa nodes q+1)))
            (hstart v hvn (k.val+1) hb) (hend v hvn (k.val+1) hb)
          have hd := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (k.val+1))
          simpa only [bandVector,bandPhaseVector,PiLp.toLp_apply,hb,ite_true,
            localCutVerticalVector,add_div,Finset.sum_div] using hd
        · simp only [bandVector,bandPhaseVector,PiLp.toLp_apply,hb,ite_false,Finset.sum_const_zero,add_zero]
          exact le_rfl
      calc
        _≤∑v∈nodes,(bandPhaseVector P H v K k+∑q∈Q,if InBand v.1 (k.val+1) then
            errorIncidence (leftWordBall v.2 (H*innerRadius v.1))
              (leftWordBall q (E*(radiusKappa kappa nodes q+1)))
                (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ) else 0) := Finset.sum_le_sum hv
        _=(G+V) k := by
          simp only [G,V,PiLp.add_apply,finite_vector_sum_apply,regionalErrorVector,
            finiteProfile,PiLp.toLp_apply,maskedIncidence,Finset.sum_add_distrib,Finset.sum_div]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro v _
          split_ifs <;> simp
  calc
    _≤‖G+V‖ := hdom
    _≤‖G‖+‖V‖ := norm_add_le _ _
    _≤‖G‖+(overlapConstant H : ℝ)*972*(E : ℝ)^6*
        (∑q∈Q,((radiusKappa kappa nodes q+1 : ℕ) : ℝ)^5) :=
      add_le_add le_rfl (sum_regionalErrorVector_bound B T H E kappa nodes hnodes hkappa hE Q hrad K)

end
end RicciVerification.L1RegionalErrorProfile

#print axioms RicciVerification.L1RegionalErrorProfile.errorIncidence_as_sum
#print axioms RicciVerification.L1RegionalErrorProfile.maskedIncidence
#print axioms RicciVerification.L1RegionalErrorProfile.maskedIncidence_nonneg
#print axioms RicciVerification.L1RegionalErrorProfile.maskedIncidence_bound
#print axioms RicciVerification.L1RegionalErrorProfile.maskedIncidence_zero
#print axioms RicciVerification.L1RegionalErrorProfile.regionalErrorVector
#print axioms RicciVerification.L1RegionalErrorProfile.regionalErrorVector_nonneg
#print axioms RicciVerification.L1RegionalErrorProfile.regionalErrorVector_bound
#print axioms RicciVerification.L1RegionalErrorProfile.finite_vector_sum_apply
#print axioms RicciVerification.L1RegionalErrorProfile.sum_regionalErrorVector_bound
#print axioms RicciVerification.L1RegionalErrorProfile.phaseIndicator
#print axioms RicciVerification.L1RegionalErrorProfile.phasePerimeter
#print axioms RicciVerification.L1RegionalErrorProfile.bandPhaseVector
#print axioms RicciVerification.L1RegionalErrorProfile.cut_phase_point_comparison
#print axioms RicciVerification.L1RegionalErrorProfile.disagreementIndicator_bound
#print axioms RicciVerification.L1RegionalErrorProfile.local_cut_phase_error_cover
#print axioms RicciVerification.L1RegionalErrorProfile.actual_cut_regional_phase_comparison
