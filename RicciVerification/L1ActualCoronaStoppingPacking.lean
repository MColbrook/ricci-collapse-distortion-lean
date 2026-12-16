module

public import RicciVerification.L1CoherentAngularPacking
public import RicciVerification.L1AdjacentVerticalModelCoherence
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! Constructed actual corona stopping and its complete-family mass budget.

Author: lean_reuse_review Codex AI. This ONE new leaf was expressly assigned
to its author. The author wrote the imported angular charging and palette
suppliers and participated in the NY/CK incidence, model and stopping strategy;
these authored bodies and that planning are excluded from independent review.
Primary's actual stopping hierarchy, Source's actual ancestor chains, and
mathematical_review's actual vertical prevalence and adjacent-model proofs are
reused unchanged, with their separate recorded attribution.

The decision at a parent is literal: the parent is eligible, EVERY actual
child is eligible, and EVERY child's four actual normalized coefficients stay
within the displayed tolerance of the parent's current region top. Therefore
one rejection starts a complete sibling family. The proof charges all siblings,
rather than counting only the triggering child. Their number is DERIVED from
actual separated-net packing at radius 64 times the child radius.

Eligibility is the actual existence of a normalized vertical approximation
above a fixed microscopic cutoff. Models are the actual chosen models.
Adjacent coefficient coherence, pivot margin and ratio separation are derived
from actual error bounds. The angular charge uses the already proved OWNED
global source endpoints; no stop cost, run witness or packing conclusion is a
premise. Bad nodes, microscopic levels, and the finite top level are retained.
Original model windows and all source horizons stay explicit.

Canonical finite filters/images, cardinality, double sums, powers, choice and
proof-producing arithmetic retain pinned Mathlib Apache-2.0 notices and the
original contributors, including Johannes Hoelzl, Mario Carneiro, Jeremy
Avigad, Floris van Doorn, Sebastien Gouezel, Yael Dillies and Yury Kudryashov.
The finite mechanism is the actual-source version of Naor--Young 2018,
section 9.5, Lemmas 78--79. This is a stopping-mass leaf, not the final NY
profile/localization theorem or a claim of a full paper verification.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option profiler true
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1ActualCoronaStoppingPacking
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentRegionAncestors L1CoherentAngularPacking
open L1AngularRunCharge L1AngularDirectionPalette L1MacroscopicChargePacking
open HeisenbergWideModelFamily L1VerticalModelPrevalence
open L1AdjacentVerticalModelCoherence L1ActualTiltedPlaneCarleson
open L1NestedMarkedPacking L1BoundaryNetMass L1FiniteTestPacking
attribute [local instance] Classical.propDecidable

def coronaContinue (F : Finset (Point 2)) (eligible : CellTag → Prop)
    (coefficient : CellTag → Fin 4 → ℝ) (eta : ℝ)
    (j : ℕ) (p : Point 2) (top : CellTag) : Prop :=
  eligible (j+1,p) ∧
    (∀q∈innerChildren F j p,eligible (j,q)) ∧
    ∀q∈innerChildren F j p,∀i,|coefficient (j,q) i-coefficient top i|≤ eta

def radiusWeight (v : CellTag) : ℝ := (innerRadius v.1 : ℝ)^5

def rootNodes (F : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop)
    (parent : Point 2) (R : ℕ) : Finset CellTag :=
  (hierarchyNodes F T).filter
    (fun v => nodeLabel F T Continue v=v ∧ v.2∈leftWordBall parent R)

def badNodes (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) : Finset CellTag :=
  (hierarchyNodes F T).filter (fun v => ¬eligible v)

theorem child_mem_parent (F : Finset (Point 2)) (j : ℕ) (p : Point 2)
    (hp : p∈innerNet F j) : p∈innerChildren F j (parentPoint F j p) := by
  exact (mem_innerChildren F j _ p).mpr ⟨hp,(parentPoint_eq F j p hp).symm⟩

theorem child_parent_eq (F : Finset (Point 2)) (j : ℕ) (p q : Point 2)
    (hq : q∈innerChildren F j p) : parentPoint F j q=p := by
  obtain ⟨hqN,hqP⟩ := (mem_innerChildren F j p q).mp hq
  exact (parentPoint_eq F j q hqN).trans hqP

theorem stoppingLabel_eligible (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (d : ℕ) (hd : d≤ T) (p : Point 2)
    (hp : p∈innerNet F (T-d)) (he : eligible (T-d,p)) :
    eligible (stoppingLabel F T (coronaContinue F eligible coefficient eta) d p) := by
  induction d generalizing p with
  | zero => simpa only [stoppingLabel,Nat.sub_zero] using he
  | succ d ih =>
      let j := T-(d+1)
      let q := parentPoint F j p
      have hj : j+1=T-d := by dsimp only [j];omega
      have hq : q∈innerNet F (T-d) := by
        rw [←hj]
        exact parentPoint_mem F j p hp
      by_cases hc : coronaContinue F eligible coefficient eta j q
          (stoppingLabel F T (coronaContinue F eligible coefficient eta) d q)
      · have hparent : eligible (T-d,q) := by
          rw [←hj]
          exact hc.1
        have htop := ih (by omega) q hq hparent
        simpa only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint F j p=q from rfl,hc,ite_true] using htop
      · simpa only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint F j p=q from rfl,hc,ite_false] using he

theorem stoppingLabel_close (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (heta : 0≤ eta) (d : ℕ) (hd : d≤ T) (p : Point 2)
    (hp : p∈innerNet F (T-d)) :
    ∀i,|coefficient (T-d,p) i-
      coefficient (stoppingLabel F T (coronaContinue F eligible coefficient eta) d p) i|≤ eta := by
  cases d with
  | zero => simpa only [stoppingLabel,Nat.sub_zero,sub_self,abs_zero] using fun _ : Fin 4 => heta
  | succ d =>
      let j := T-(d+1)
      let q := parentPoint F j p
      by_cases hc : coronaContinue F eligible coefficient eta j q
          (stoppingLabel F T (coronaContinue F eligible coefficient eta) d q)
      · have hchild := child_mem_parent F j p hp
        simpa only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint F j p=q from rfl,hc,ite_true] using hc.2.2 p hchild
      · simpa only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint F j p=q from rfl,hc,ite_false,sub_self,abs_zero]
          using fun _ : Fin 4 => heta

theorem nodeLabel_eligible (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (v : CellTag) (hv : v∈hierarchyNodes F T) (he : eligible v) :
    eligible (nodeLabel F T (coronaContinue F eligible coefficient eta) v) := by
  have h := (mem_hierarchyNodes F T v.1 v.2).mp hv
  have hp : v.2∈innerNet F (T-(T-v.1)) := by
    rw [Nat.sub_sub_self h.1]
    exact h.2
  have he' : eligible (T-(T-v.1),v.2) := by
    rwa [Nat.sub_sub_self h.1]
  exact stoppingLabel_eligible F T eligible coefficient eta (T-v.1)
    (Nat.sub_le _ _) v.2 hp he'

theorem nodeLabel_close (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (heta : 0≤ eta) (v : CellTag) (hv : v∈hierarchyNodes F T) :
    ∀i,|coefficient v i-
      coefficient (nodeLabel F T (coronaContinue F eligible coefficient eta) v) i|≤ eta := by
  have h := (mem_hierarchyNodes F T v.1 v.2).mp hv
  have hp : v.2∈innerNet F (T-(T-v.1)) := by
    rw [Nat.sub_sub_self h.1]
    exact h.2
  have hb := stoppingLabel_close F T eligible coefficient eta heta (T-v.1)
    (Nat.sub_le _ _) v.2 hp
  simpa only [Nat.sub_sub_self h.1,nodeLabel,Prod.eta] using hb

theorem newRoot_rejects (F : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag)
    (hv : v∈newRootStops F T Continue) :
    ¬Continue v.1 (parentPoint F v.1 v.2) (oldTop F T Continue v) := by
  obtain ⟨hvN,hvT,hself⟩ := (mem_newRootStops F T Continue v).mp hv
  have hp := ((mem_hierarchyNodes F T v.1 v.2).mp hvN).2
  let d := T-(v.1+1)
  have hd : d+1≤ T := by dsimp only [d];omega
  have hj : T-(d+1)=v.1 := by dsimp only [d];omega
  have he : d+1=T-v.1 := by dsimp only [d];omega
  have h := (new_root_iff_stopped F T Continue d hd v.2 (by rwa [hj])).mp
    (by rw [hj,he];exact hself)
  have heparent : T-(v.1+1)=d := rfl
  simpa only [hj,oldTop,parentNode,nodeLabel,Prod.fst,Prod.snd,heparent] using h

theorem innerChildren_card (F : Finset (Point 2)) (j : ℕ) (p : Point 2) :
    (innerChildren F j p).card≤ chargeOverlapConstant 64 := by
  let S := innerChildren F j p
  have hsep : WordSeparated (innerRadius j) S := by
    intro a ha b hb hab
    exact innerNet_separated F j a (Finset.mem_filter.mp ha).1
      b (Finset.mem_filter.mp hb).1 hab
  have hball : S.filter (fun a => p∈leftWordBall a (64*innerRadius j))=S := by
    apply Finset.filter_eq_self.mpr
    intro a ha
    apply (leftWordBall_mem_comm p a).mpr
    have h := innerChildren_located F j p a ha
    simpa only [innerRadius_succ,show 4*(16*innerRadius j)=64*innerRadius j by ring] using h
  have h := separated_ball_overlap_card 64 (Nat.succ_le_iff.mpr (innerRadius_pos j)) S hsep p
  rwa [hball] at h

theorem parent_fiber_card (F : Finset (Point 2)) (T : ℕ)
    (S : Finset CellTag) (hS : S⊆hierarchyNodes F T) (w : CellTag) :
    (S.filter (fun v => parentNode F v=w)).card≤ chargeOverlapConstant 64 := by
  let U := S.filter (fun v => parentNode F v=w)
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    have he := (Finset.mem_filter.mp hv).2
    have hlevel : ∀u∈U,u.1=v.1 := by
      intro u hu
      have h := congrArg Prod.fst ((Finset.mem_filter.mp hu).2.trans he.symm)
      change u.1+1=v.1+1 at h
      omega
    have hmap : Set.MapsTo Prod.snd (U : Set CellTag) (innerChildren F v.1 w.2) := by
      intro u hu
      have hun := ((mem_hierarchyNodes F T u.1 u.2).mp (hS (Finset.mem_filter.mp hu).1)).2
      have hup : parentPoint F u.1 u.2=w.2 :=
        congrArg Prod.snd (Finset.mem_filter.mp hu).2
      rw [hlevel u hu] at hun hup
      exact (mem_innerChildren F v.1 w.2 u.2).mpr
        ⟨hun,(parentPoint_eq F v.1 u.2 hun).symm.trans hup⟩
    have hinj : Set.InjOn Prod.snd (U : Set CellTag) := by
      intro a ha b hb hab
      exact Prod.ext ((hlevel a ha).trans (hlevel b hb).symm) hab
    exact (Finset.card_le_card_of_injOn Prod.snd hmap hinj).trans (innerChildren_card F v.1 w.2)
  · change U.card≤chargeOverlapConstant 64
    rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp

def chosenModel (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (v : CellTag) : AffineModel :=
  verticalModelAt W epsilon A v.2 (innerRadius v.1)

def chosenCoefficients (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (v : CellTag) : Fin 4 → ℝ :=
  coefficientVector (chosenModel W epsilon A v).alpha (chosenModel W epsilon A v).beta

def chosenVertical (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (v : CellTag) : VerticalModel :=
  (chosenCoefficients W epsilon A v,(chosenModel W epsilon A v).d)

def eligibleNode (W cutoff : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (v : CellTag) : Prop :=
  cutoff≤ innerRadius v.1 ∧
    ExistsNormalizedVerticalApprox W epsilon A v.2 (innerRadius v.1)

def actualContinue (F A : Finset (Point 2)) (W cutoff : ℕ) (epsilon eta : ℝ) :
    ℕ → Point 2 → CellTag → Prop :=
  coronaContinue F (eligibleNode W cutoff epsilon A)
    (chosenCoefficients W epsilon A) (eta/4096)

theorem chosen_normalized (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (v : CellTag) :
    NormalizedVertical (chosenModel W epsilon A v) :=
  verticalModelAt_normalized W epsilon A v.2 (innerRadius v.1)

theorem chosen_mass (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (v : CellTag) :
    (∑i,|chosenCoefficients W epsilon A v i|)=1 :=
  normalizedVertical_vector_mass _ (chosen_normalized W epsilon A v)

theorem chosen_axes (W : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (v : CellTag) :
    modelAlpha (chosenVertical W epsilon A v)=(chosenModel W epsilon A v).alpha ∧
    modelBeta (chosenVertical W epsilon A v)=(chosenModel W epsilon A v).beta := by
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem chosen_error {W cutoff : ℕ} {epsilon : ℝ} {A : Finset (Point 2)}
    {v : CellTag} (he : eligibleNode W cutoff epsilon A v) :
    modelError W A v.2 (innerRadius v.1) (chosenModel W epsilon A v)<
      epsilon*(innerRadius v.1 : ℝ)^6 :=
  verticalModelAt_error he.2

theorem radius_le_phase_factor {d r : ℕ} (hd : 1≤ d) (hr : 4096*d≤ r) :
    r≤4096*d*anglePhase d r := by
  have h := angle_scale_bounds hd hr (le_refl (16*r))
  have hq : angleTime d r≤32*anglePhase d r := by
    dsimp only [anglePhase]
    omega
  have hm := Nat.mul_le_mul_left (128*d) hq
  nlinarith only [h.2.2.2.2.2.1,hm]

theorem phase_error_small {C d r W cutoff : ℕ} {epsilon : ℝ}
    {A : Finset (Point 2)} {v : CellTag}
    (hd : 1≤ d) (hr : 4096*d≤ r) (hv : innerRadius v.1=r)
    (hepsilon : 0< epsilon)
    (hsmall : (C : ℝ)^6*epsilon*((4096*d : ℕ) : ℝ)^6<1)
    (he : eligibleNode W cutoff epsilon A v) :
    C^6*(affineDisagreement A (modelRegion W v.2 r)
      (modelAlpha (chosenVertical W epsilon A v))
      (modelBeta (chosenVertical W epsilon A v)) 0
      (chosenVertical W epsilon A v).2).card < (anglePhase d r)^6 := by
  have herr := chosen_error he
  rw [hv,modelError_eq_affineDisagreement] at herr
  have hg := (chosen_normalized W epsilon A v).1
  have ha := (chosen_axes W epsilon A v).1
  have hb := (chosen_axes W epsilon A v).2
  have hrphase : (r : ℝ)≤((4096*d : ℕ) : ℝ)*(anglePhase d r : ℝ) := by
    exact_mod_cast radius_le_phase_factor hd hr
  have hpow : (r : ℝ)^6≤(((4096*d : ℕ) : ℝ)*(anglePhase d r : ℝ))^6 :=
    pow_le_pow_left₀ (by positivity) hrphase 6
  have hp := (angle_scale_bounds hd hr (le_refl (16*r))).2.2.2.1
  have hphase : 0<(anglePhase d r : ℝ)^6 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left herr.le (by positivity : (0 : ℝ)≤(C : ℝ)^6)
  have hbound := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ)≤(C : ℝ)^6*epsilon)
  have hstrict := mul_lt_mul_of_pos_right hsmall hphase
  have hreal :
      (C : ℝ)^6*((affineDisagreement A (modelRegion W v.2 r)
        (chosenModel W epsilon A v).alpha (chosenModel W epsilon A v).beta 0
        (chosenModel W epsilon A v).d).card : ℝ)<(anglePhase d r : ℝ)^6 := by
    rw [hg] at hscaled
    nlinarith only [hscaled,hbound,hstrict]
  rw [ha,hb]
  exact_mod_cast hreal

theorem phase_domain_radii {d r R : ℕ} (hd : 1≤ d)
    (hr : 4096*d≤ r) (hR : r≤ R) :
    14*angleSeed d r+2*angleTime d r*d+anglePhase d r+1≤ r+1 ∧
    14*angleSeed d r+angleTime d R*d+anglePhase d R+1≤ R+1 := by
  have hq : 64*d*angleTime d r≤ r := by
    simpa only [angleTime,Nat.mul_comm] using Nat.div_mul_le_self r (64*d)
  have hQ : 64*d*angleTime d R≤ R := by
    simpa only [angleTime,Nat.mul_comm] using Nat.div_mul_le_self R (64*d)
  have he : angleSeed d r≤ angleTime d r := Nat.div_le_self _ _
  have hs : anglePhase d r≤ angleTime d r := Nat.div_le_self _ _
  have hS : anglePhase d R≤ angleTime d R := Nat.div_le_self _ _
  have hqr : angleTime d r≤ angleTime d R := Nat.div_le_div_right hR
  have hqd : angleTime d r≤ angleTime d r*d := Nat.le_mul_of_pos_right _ (by omega)
  have hQd : angleTime d R≤ angleTime d R*d := Nat.le_mul_of_pos_right _ (by omega)
  constructor <;> nlinarith only [hq,hQ,he,hs,hS,hqr,hqd,hQd]

theorem large_ball_subset_modelRegion {W r : ℕ} (hW : 7≤ W) (hr : 1≤ r)
    (a : Point 2) : leftWordBall a (6*r+1)⊆modelRegion W a r := by
  intro x hx
  have hbox := (source_integer_box_geometry a (by omega : 1≤6*r+1)).1 hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hbox
  apply Finset.mem_smul_finset.mpr
  exact ⟨y,integerBox_monotone (show 6*r+1≤ W*r by nlinarith) hy,rfl⟩

theorem child_newRoot_of_rejection (F : Finset (Point 2)) (T j : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (p q : Point 2)
    (hj : j< T) (hq : q∈innerChildren F j p)
    (hstop : ¬Continue j p (nodeLabel F T Continue (j+1,p))) :
    (j,q)∈newRootStops F T Continue := by
  obtain ⟨hqN,hqP⟩ := (mem_innerChildren F j p q).mp hq
  have hparent : parentPoint F j q=p := (parentPoint_eq F j q hqN).trans hqP
  let d := T-(j+1)
  have hd : d+1≤ T := by dsimp only [d];omega
  have he : T-(d+1)=j := by dsimp only [d];omega
  have hdepth : d+1=T-j := by dsimp only [d];omega
  have hnot : ¬Continue (T-(d+1)) (parentPoint F (T-(d+1)) q)
      (stoppingLabel F T Continue d (parentPoint F (T-(d+1)) q)) := by
    simpa only [he,hparent,nodeLabel,Prod.fst,Prod.snd,show T-(j+1)=d from rfl] using hstop
  have hself := (new_root_iff_stopped F T Continue d hd q (by rwa [he])).mpr hnot
  apply (mem_newRootStops F T Continue (j,q)).mpr
  refine ⟨(mem_hierarchyNodes F T j q).mpr ⟨by omega,hqN⟩,hj,?_⟩
  simpa only [nodeLabel,Prod.fst,Prod.snd,←hdepth,he] using hself

/-- The literal conclusion of the accepted adjacent-model supplier. -/
def AdjacentControl (W C r0 : ℕ) (tau : ℝ) : Prop :=
  ∀(A : Finset (Point 2))(N r R : ℕ)(a b : Point 2)(step : Letter 2)
    (parent child : AffineModel),
    SourceRegularThrough A C N → r0≤ r → r≤ N → R=16*r →
    b∈leftWordBall a (5*R) → b∈A → b*step.value∉A →
    NormalizedVertical parent → NormalizedVertical child →
    modelError W A a R parent≤ tau*(R : ℝ)^6 →
    modelError W A b r child≤ tau*(r : ℝ)^6 →
    ∀i,|coefficientVector parent.alpha parent.beta i-
      coefficientVector child.alpha child.beta i|≤1/65536

theorem exists_adjacent_controls :
    ∃K : ℕ,1≤ K ∧ ∀C : ℕ,∃r0 : ℕ,∃tau : ℝ,
      1≤ r0 ∧ 0< tau ∧ ∀W : ℕ,5+14*(K+4)≤ W → AdjacentControl W C r0 tau := by
  obtain ⟨K,hK,h⟩ := exists_adjacent_component_threshold
  exact ⟨K,hK,h⟩

theorem sibling_near_critical (F : Finset (Point 2)) (T j : ℕ)
    (p v u parent : Point 2) (R : ℕ) (hj : j< T)
    (hv : v∈innerChildren F j p) (hu : u∈innerChildren F j p)
    (hcenter : v∈leftWordBall parent (32*R)) (hT : innerRadius T≤ R) :
    u∈leftWordBall parent (40*R) := by
  have hrad : innerRadius (j+1)≤ R :=
    (L1CoherentAngularPacking.innerRadius_monotone (by omega)).trans hT
  have hvp := innerChildren_located F j p v hv
  have hup := innerChildren_located F j p u hu
  have hpv := (leftWordBall_mem_comm p v).mpr hvp
  have huv : u∈leftWordBall v (4*innerRadius (j+1)+4*innerRadius (j+1)) :=
    leftWordBall_subset_of_center_mem hpv hup
  exact L1AngularRunCharge.leftBall_mono parent (by omega)
    (leftWordBall_subset_of_center_mem hcenter huv)

theorem trigger_is_angular
    (A F : Finset (Point 2)) (C N T W cutoff M r0 : ℕ)
    (epsilon eta tau : ℝ) (parent : Point 2) (R : ℕ)
    (hM : 1≤ M) (heta : 0< eta) (heta1 : eta≤1)
    (hepsilon : 0< epsilon) (htau : epsilon≤ tau)
    (hW : 7≤ W) (hcut : r0≤ cutoff) (hmacro : 4096*(156*M)≤ cutoff)
    (hsmall : (C : ℝ)^6*epsilon*((4096*(156*M) : ℕ) : ℝ)^6<1)
    (hreg : SourceRegularThrough A C N) (hRN : R≤ N) (hT : innerRadius T≤ R)
    (hadj : AdjacentControl W C r0 tau)
    (hboundary : ∀a∈F,a∈A ∧ ∃s : Letter 2,a*s.value∉A)
    (v : CellTag) (hv : v∈newRootStops F T (actualContinue F A W cutoff epsilon eta))
    (hcenter : v.2∈leftWordBall parent (32*R))
    (hparent : eligibleNode W cutoff epsilon A (parentNode F v))
    (hchildren : ∀q∈innerChildren F v.1 (parentPoint F v.1 v.2),
      eligibleNode W cutoff epsilon A (v.1,q))
    (u : Point 2) (hu : u∈innerChildren F v.1 (parentPoint F v.1 v.2))
    (hstop : ∃i,eta/4096< |chosenCoefficients W epsilon A (v.1,u) i-
      chosenCoefficients W epsilon A (oldTop F T (actualContinue F A W cutoff epsilon eta) v) i|) :
    (v.1,u)∈angularStops A F T (actualContinue F A W cutoff epsilon eta) M C N
      (eta/16384) (chosenVertical W epsilon A)
      (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R := by
  let Continue := actualContinue F A W cutoff epsilon eta
  let p := parentPoint F v.1 v.2
  let w : CellTag := (v.1,u)
  let t := oldTop F T Continue v
  have hvN := (mem_newRootStops F T Continue v).mp hv
  have hvnet := ((mem_hierarchyNodes F T v.1 v.2).mp hvN.1).2
  have hparentN : parentNode F v∈hierarchyNodes F T :=
    (mem_hierarchyNodes F T _ _).mpr ⟨by omega,parentPoint_mem F v.1 v.2 hvnet⟩
  have hnot := newRoot_rejects F T Continue v hv
  have hwnew : w∈newRootStops F T Continue :=
    child_newRoot_of_rejection F T v.1 Continue p u hvN.2.1 hu hnot
  have hwp : parentPoint F v.1 u=p := child_parent_eq F v.1 p u hu
  have hparEq : parentNode F w=parentNode F v := Prod.ext rfl hwp
  have htopEq : oldTop F T Continue w=t := congrArg (nodeLabel F T Continue) hparEq
  have hew : eligibleNode W cutoff epsilon A w := hchildren u hu
  have het : eligibleNode W cutoff epsilon A t :=
    nodeLabel_eligible F T (eligibleNode W cutoff epsilon A)
      (chosenCoefficients W epsilon A) (eta/4096) (parentNode F v) hparentN hparent
  have hwN := (mem_newRootStops F T Continue w).mp hwnew
  have hwnet := ((mem_hierarchyNodes F T w.1 w.2).mp hwN.1).2
  have hwF : u∈F := innerNet_subset F v.1 hwnet
  obtain ⟨huA,step,huout⟩ := hboundary u hwF
  have hrN : innerRadius v.1≤ N :=
    ((L1CoherentAngularPacking.innerRadius_monotone (by omega)).trans hT).trans hRN
  have hnear : u∈leftWordBall p (5*innerRadius (v.1+1)) :=
    L1AngularRunCharge.leftBall_mono p (by omega) (innerChildren_located F v.1 p u hu)
  have heParent := chosen_error hparent
  have heChild := chosen_error hew
  have hPE : modelError W A p (innerRadius (v.1+1))
      (chosenModel W epsilon A (parentNode F v))≤ tau*(innerRadius (v.1+1) : ℝ)^6 :=
    heParent.le.trans (mul_le_mul_of_nonneg_right htau (by positivity))
  have hCE : modelError W A u (innerRadius v.1)
      (chosenModel W epsilon A w)≤ tau*(innerRadius v.1 : ℝ)^6 :=
    heChild.le.trans (mul_le_mul_of_nonneg_right htau (by positivity))
  have had := hadj A N (innerRadius v.1) (innerRadius (v.1+1)) p u step
    (chosenModel W epsilon A (parentNode F v)) (chosenModel W epsilon A w)
    hreg (hcut.trans hew.1) hrN (innerRadius_succ v.1) hnear huA huout
    (chosen_normalized W epsilon A _) (chosen_normalized W epsilon A _) hPE hCE
  have hpclose := nodeLabel_close F T (eligibleNode W cutoff epsilon A)
    (chosenCoefficients W epsilon A) (eta/4096) (by positivity) (parentNode F v) hparentN
  have hpbound : ∀i,|chosenCoefficients W epsilon A (parentNode F v) i-
      chosenCoefficients W epsilon A t i|≤1/4096 := by
    intro i
    exact (hpclose i).trans (by linarith only [heta1])
  have hcbound : ∀i,|chosenCoefficients W epsilon A w i-
      chosenCoefficients W epsilon A (parentNode F v) i|≤1/65536 := by
    intro i
    simpa only [chosenCoefficients,abs_sub_comm] using had i
  have hmargin := trigger_component_margin
    (chosenCoefficients W epsilon A t) (chosenCoefficients W epsilon A (parentNode F v))
    (chosenCoefficients W epsilon A w) hpbound hcbound
  let k := modelPivot (chosenVertical W epsilon A t)
  have hk : (1/4 : ℝ)≤|chosenCoefficients W epsilon A t k| := by
    change (1/4 : ℝ)≤|(chosenVertical W epsilon A t).1 (modelPivot (chosenVertical W epsilon A t))|
    exact modelPivot_dominant (chosenVertical W epsilon A t) (chosen_mass W epsilon A t)
  obtain ⟨i,_hik,hgap⟩ := ratio_gap_of_component_stop (eta/4096) (by positivity)
    (chosenCoefficients W epsilon A t) (chosenCoefficients W epsilon A w)
    (chosen_mass W epsilon A t) (chosen_mass W epsilon A w) k hk (hmargin k) hstop
  have hgap' : eta/16384≤
      |chosenCoefficients W epsilon A w i/chosenCoefficients W epsilon A w k-
        chosenCoefficients W epsilon A t i/chosenCoefficients W epsilon A t k| := by
    convert hgap using 1 <;> ring
  have htr := oldTop_valid F T Continue v hv
  have hrTop : innerRadius v.1≤ innerRadius t.1 :=
    L1CoherentAngularPacking.innerRadius_monotone (by dsimp only [t];omega)
  have hTopN : innerRadius t.1≤ N :=
    ((L1CoherentAngularPacking.innerRadius_monotone htr.2.1).trans hT).trans hRN
  have hr : 4096*(156*M)≤ innerRadius v.1 := hmacro.trans hew.1
  have hRT : 4096*(156*M)≤ innerRadius t.1 := hr.trans hrTop
  have hrad := phase_domain_radii (show 1≤156*M by omega) hr hrTop
  have hnearTop : u∈leftWordBall t.2 (5*innerRadius t.1) := by
    have hcu := innerCluster_center F v.1 ⟨u,hwnet⟩
    have hcp := cluster_parentPoint F v.1 u hwnet hcu
    rw [hwp] at hcp
    exact innerCluster_outer F t.1 t.2
      (region_cell_subset_root F T Continue t (parentNode F v) htr.2.2 hcp)
  have hdc : leftWordBall u
      (14*angleSeed (156*M) (innerRadius v.1)+
        2*angleTime (156*M) (innerRadius v.1)*(156*M)+anglePhase (156*M) (innerRadius v.1)+1)⊆
      modelRegion W u (innerRadius v.1) :=
    (L1AngularRunCharge.leftBall_mono u hrad.1).trans
      (leftWordBall_subset_modelRegion (by omega) (Nat.succ_le_iff.mpr (innerRadius_pos _)) u)
  have hdr : leftWordBall u
      (14*angleSeed (156*M) (innerRadius v.1)+
        angleTime (156*M) (innerRadius t.1)*(156*M)+anglePhase (156*M) (innerRadius t.1)+1)⊆
      modelRegion W t.2 (innerRadius t.1) := by
    intro x hx
    have hx' := leftWordBall_subset_of_center_mem hnearTop
      (L1AngularRunCharge.leftBall_mono u hrad.2 hx)
    exact large_ball_subset_modelRegion hW (Nat.succ_le_iff.mpr (innerRadius_pos _)) t.2
      (L1AngularRunCharge.leftBall_mono t.2 (by omega) hx')
  have hdata : AngularModelData A C N (156*M) (eta/16384)
      (chosenVertical W epsilon A) (fun s => modelRegion W s.2 (innerRadius s.1)) w t := by
    refine ⟨chosen_mass W epsilon A w,chosen_mass W epsilon A t,hmargin k,
      ⟨i,hgap'⟩,hr,?_,?_,hdc,hdr,?_,?_⟩
    · exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hrN)
    · exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hTopN)
    · exact phase_error_small (show 1≤156*M by omega) hr rfl hepsilon hsmall hew
    · exact phase_error_small (show 1≤156*M by omega) hRT rfl hepsilon hsmall het
  apply Finset.mem_filter.mpr
  refine ⟨hwnew,?_,?_,?_⟩
  · exact sibling_near_critical F T v.1 p v.2 u parent R hvN.2.1
      (child_mem_parent F v.1 v.2 hvnet) hu hcenter hT
  · exact (L1CoherentAngularPacking.innerRadius_monotone (by omega)).trans hT
  · change AngularModelData A C N (156*M) (eta/16384)
      (chosenVertical W epsilon A) (fun s => modelRegion W s.2 (innerRadius s.1)) w
      (oldTop F T Continue w)
    exact htopEq.symm ▸ hdata

theorem weight_nonneg (v : CellTag) : 0≤ radiusWeight v := by
  unfold radiusWeight
  positivity

theorem weight_parent (F : Finset (Point 2)) (v : CellTag) :
    radiusWeight v≤ radiusWeight (parentNode F v) := by
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast L1CoherentAngularPacking.innerRadius_monotone (Nat.le_succ v.1)

theorem parent_incidence_bound (F : Finset (Point 2)) (T : ℕ)
    (S U : Finset CellTag) (hS : S⊆hierarchyNodes F T) :
    (∑v∈S,∑u∈U,if parentNode F v=u then radiusWeight u else 0)≤
      (chargeOverlapConstant 64 : ℝ)*(∑u∈U,radiusWeight u) := by
  calc
    _=∑u∈U,((S.filter (fun v => parentNode F v=u)).card : ℝ)*radiusWeight u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _hu
      rw [←Finset.sum_filter]
      simp
    _≤∑u∈U,(chargeOverlapConstant 64 : ℝ)*radiusWeight u := by
      apply Finset.sum_le_sum
      intro u _hu
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast parent_fiber_card F T S hS u) (weight_nonneg u)
    _=_ := (Finset.mul_sum _ _ _).symm

theorem sibling_incidence_bound (F : Finset (Point 2)) (T : ℕ)
    (S U : Finset CellTag) (hS : S⊆hierarchyNodes F T) :
    (∑v∈S,∑u∈U,if parentNode F v=parentNode F u then radiusWeight u else 0)≤
      (chargeOverlapConstant 64 : ℝ)*(∑u∈U,radiusWeight u) := by
  calc
    _=∑u∈U,((S.filter (fun v => parentNode F v=parentNode F u)).card : ℝ)*radiusWeight u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _hu
      rw [←Finset.sum_filter]
      simp
    _≤∑u∈U,(chargeOverlapConstant 64 : ℝ)*radiusWeight u := by
      apply Finset.sum_le_sum
      intro u _hu
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast parent_fiber_card F T S hS (parentNode F u)) (weight_nonneg u)
    _=_ := (Finset.mul_sum _ _ _).symm

theorem hierarchy_mass_eq_levels (F : Finset (Point 2)) (T : ℕ)
    (mark : ℕ → Point 2 → Prop) :
    (∑v∈hierarchyNodes F T,if mark v.1 v.2 then radiusWeight v else 0)=
      ∑j∈Finset.range (T+1),levelMass F mark j := by
  unfold hierarchyNodes
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _hj
    rw [Finset.sum_image]
    · rfl
    · intro a _ha b _hb hab
      exact congrArg Prod.snd hab
  · intro i _hi j _hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨a,_ha,ha⟩ := Finset.mem_image.mp hvi
    obtain ⟨b,_hb,hb⟩ := Finset.mem_image.mp hvj
    exact hij (congrArg Prod.fst (ha.trans hb.symm))

theorem bad_mass_eq_levels (F A : Finset (Point 2)) (T W cutoff : ℕ) (epsilon : ℝ) :
    (∑v∈badNodes F T (eligibleNode W cutoff epsilon A),radiusWeight v)=
      ∑j∈Finset.range (T+1),
        levelMass F (fun j a => ¬eligibleNode W cutoff epsilon A (j,a)) j := by
  refine Eq.trans ?_ (hierarchy_mass_eq_levels F T
    (fun j a => ¬eligibleNode W cutoff epsilon A (j,a)))
  rw [badNodes,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _hv
  have heq : (v.1,v.2)=v := Prod.eta v
  by_cases he : eligibleNode W cutoff epsilon A v <;>
    simp only [heq,he,not_true_eq_false,not_false_eq_true,ite_true,ite_false]

theorem innerRadius_above_level (j : ℕ) : j< innerRadius j := by
  induction j with
  | zero => norm_num [innerRadius]
  | succ j ih =>
      rw [innerRadius_succ]
      nlinarith only [ih,innerRadius_pos j]

theorem bad_mass_bound
    (A : Finset (Point 2)) (C N T W cutoff cutoffBase : ℕ)
    (epsilon : ℝ) (parent : Point 2) (R : ℕ)
    (hreg : SourceRegularThrough A C N) (hcut : cutoffBase≤ cutoff)
    (hT : innerRadius T≤ R) (hN : 101*R≤ N) :
    (∑v∈badNodes (actualBoundaryStarts A parent (100*R)) T
      (eligibleNode W cutoff epsilon A),radiusWeight v)≤
      (∑j∈Finset.range (T+1),levelMass (actualBoundaryStarts A parent (100*R))
        (verticalFailureMark W epsilon cutoffBase A) j)+
      (cutoff : ℝ)*(C : ℝ)^10*((101*R : ℕ) : ℝ)^5 := by
  let F := actualBoundaryStarts A parent (100*R)
  let failure := verticalFailureMark W epsilon cutoffBase A
  let bound : ℝ := (C : ℝ)^10*((101*R : ℕ) : ℝ)^5
  have hlev (j : ℕ) (hj : j≤ T) :
      levelMass F (fun _ _ => True) j≤ bound := by
    have hrad := (L1CoherentAngularPacking.innerRadius_monotone hj).trans hT
    have h := actual_level_mass_bound hreg parent (100*R) R j
      (fun _ _ => True) hrad (by omega)
    simpa only [show 100*R+R=101*R by ring] using h
  have hpoint (j : ℕ) (a : Point 2) :
      nodeWeight (fun j a => ¬eligibleNode W cutoff epsilon A (j,a)) j a≤
        nodeWeight failure j a+
          (if innerRadius j< cutoff then nodeWeight (fun _ _ => True) j a else 0) := by
    by_cases hm : eligibleNode W cutoff epsilon A (j,a)
    · simp only [nodeWeight,hm,not_true_eq_false,ite_false]
      positivity
    · by_cases hr : innerRadius j< cutoff
      · simp only [nodeWeight,hm,not_false_eq_true,hr,ite_true]
        exact le_add_of_nonneg_left (nodeWeight_nonneg failure j a)
      · have hf : failure j a := by
          refine ⟨hcut.trans (by omega),?_⟩
          intro hex
          exact hm ⟨by change cutoff≤ innerRadius j;omega,hex⟩
        simp only [nodeWeight,hm,not_false_eq_true,hf,hr,ite_true,ite_false,add_zero]
        exact le_rfl
  have hsum (j : ℕ) :
      levelMass F (fun j a => ¬eligibleNode W cutoff epsilon A (j,a)) j≤
        levelMass F failure j+
          (if innerRadius j< cutoff then levelMass F (fun _ _ => True) j else 0) := by
    have h := Finset.sum_le_sum (fun a (_ha : a∈innerNet F j) => hpoint j a)
    simpa only [levelMass,Finset.sum_add_distrib,Finset.sum_ite_irrel,
      Finset.sum_const_zero] using h
  have hmicro :
      (∑j∈Finset.range (T+1),if innerRadius j< cutoff
        then levelMass F (fun _ _ => True) j else 0)≤(cutoff : ℝ)*bound := by
    calc
      _=∑j∈(Finset.range (T+1)).filter (fun j => innerRadius j< cutoff),
          levelMass F (fun _ _ => True) j := (Finset.sum_filter _ _).symm
      _≤∑j∈(Finset.range (T+1)).filter (fun j => innerRadius j< cutoff),bound := by
        exact Finset.sum_le_sum (fun j hj =>
          hlev j (by have h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1;omega))
      _≤(cutoff : ℝ)*bound := by
        have hc : ((Finset.range (T+1)).filter (fun j => innerRadius j< cutoff)).card≤ cutoff := by
          apply (Finset.card_le_card (show
            (Finset.range (T+1)).filter (fun j => innerRadius j< cutoff)⊆Finset.range cutoff from ?_)).trans
            (by simp)
          intro j hj
          exact Finset.mem_range.mpr ((innerRadius_above_level j).trans (Finset.mem_filter.mp hj).2)
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [bad_mass_eq_levels]
  have h := Finset.sum_le_sum (fun j (_hj : j∈Finset.range (T+1)) => hsum j)
  rw [Finset.sum_add_distrib] at h
  simpa only [bound,mul_assoc] using h.trans (add_le_add le_rfl hmicro)

theorem newRoot_mass_bound
    (A F : Finset (Point 2)) (C N T W cutoff M r0 : ℕ)
    (epsilon eta tau : ℝ) (parent : Point 2) (R : ℕ)
    (hM : 1≤ M) (heta : 0< eta) (heta1 : eta≤1)
    (hepsilon : 0< epsilon) (htau : epsilon≤ tau)
    (hW : 7≤ W) (hcut : r0≤ cutoff) (hmacro : 4096*(156*M)≤ cutoff)
    (hsmall : (C : ℝ)^6*epsilon*((4096*(156*M) : ℕ) : ℝ)^6<1)
    (hreg : SourceRegularThrough A C N) (hRN : R≤ N) (hT : innerRadius T≤ R)
    (hadj : AdjacentControl W C r0 tau)
    (hboundary : ∀a∈F,a∈A ∧ ∃s : Letter 2,a*s.value∉A) :
    (∑v∈(newRootStops F T (actualContinue F A W cutoff epsilon eta)).filter
        (fun v => v.2∈leftWordBall parent (32*R)),radiusWeight v)≤
      (chargeOverlapConstant 64 : ℝ)*
        (2*(∑v∈badNodes F T (eligibleNode W cutoff epsilon A),radiusWeight v)+
          ∑v∈angularStops A F T (actualContinue F A W cutoff epsilon eta) M C N
            (eta/16384) (chosenVertical W epsilon A)
            (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R,radiusWeight v) := by
  let Continue := actualContinue F A W cutoff epsilon eta
  let eligible := eligibleNode W cutoff epsilon A
  let S := (newRootStops F T Continue).filter (fun v => v.2∈leftWordBall parent (32*R))
  let BS := badNodes F T eligible
  let AS := angularStops A F T Continue M C N (eta/16384)
    (chosenVertical W epsilon A) (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R
  have hS : S⊆hierarchyNodes F T := by
    intro v hv
    exact ((mem_newRootStops F T Continue v).mp (Finset.mem_filter.mp hv).1).1
  have hpoint (v : CellTag) (hv : v∈S) :
      radiusWeight v≤
        (∑u∈BS,if parentNode F v=u then radiusWeight u else 0)+
        (∑u∈BS,if parentNode F v=parentNode F u then radiusWeight u else 0)+
        (∑u∈AS,if parentNode F v=parentNode F u then radiusWeight u else 0) := by
    obtain ⟨hvnew,hcenter⟩ := Finset.mem_filter.mp hv
    have hvN := (mem_newRootStops F T Continue v).mp hvnew
    have hvnet := ((mem_hierarchyNodes F T v.1 v.2).mp hvN.1).2
    have hpN : parentNode F v∈hierarchyNodes F T :=
      (mem_hierarchyNodes F T _ _).mpr
        ⟨by omega,parentPoint_mem F v.1 v.2 hvnet⟩
    have hn := newRoot_rejects F T Continue v hvnew
    have hz1 : 0≤∑u∈BS,if parentNode F v=u then radiusWeight u else 0 :=
      Finset.sum_nonneg (fun u _ => ite_nonneg (weight_nonneg u) le_rfl)
    have hz2 : 0≤∑u∈BS,if parentNode F v=parentNode F u then radiusWeight u else 0 :=
      Finset.sum_nonneg (fun u _ => ite_nonneg (weight_nonneg u) le_rfl)
    have hz3 : 0≤∑u∈AS,if parentNode F v=parentNode F u then radiusWeight u else 0 :=
      Finset.sum_nonneg (fun u _ => ite_nonneg (weight_nonneg u) le_rfl)
    by_cases hp : eligible (parentNode F v)
    · by_cases hc : ∀q∈innerChildren F v.1 (parentPoint F v.1 v.2),eligible (v.1,q)
      · have hang : ¬∀q∈innerChildren F v.1 (parentPoint F v.1 v.2),∀i,
            |chosenCoefficients W epsilon A (v.1,q) i-
              chosenCoefficients W epsilon A (oldTop F T Continue v) i|≤ eta/4096 := by
          intro hall
          exact hn ⟨hp,hc,hall⟩
        push_neg at hang
        obtain ⟨u,hu,i,hi⟩ := hang
        have huA : (v.1,u)∈AS :=
          trigger_is_angular A F C N T W cutoff M r0 epsilon eta tau parent R hM heta heta1
            hepsilon htau hW hcut hmacro hsmall hreg hRN hT hadj hboundary v hvnew hcenter
            hp hc u hu ⟨i,hi⟩
        have hpar : parentNode F (v.1,u)=parentNode F v :=
          Prod.ext rfl (child_parent_eq F v.1 _ u hu)
        have hs := Finset.single_le_sum
          (f := fun q => if parentNode F v=parentNode F q then radiusWeight q else (0 : ℝ))
          (fun q (_hq : q∈AS) => ite_nonneg (weight_nonneg q) (show (0 : ℝ)≤0 from le_rfl)) huA
        have hs' : radiusWeight v≤
            ∑u∈AS,if parentNode F v=parentNode F u then radiusWeight u else 0 := by
          simpa only [if_pos hpar.symm,radiusWeight,Prod.fst] using hs
        linarith only [hs',hz1,hz2]
      · push_neg at hc
        obtain ⟨u,hu,hbad⟩ := hc
        obtain ⟨huN,_huP⟩ := (mem_innerChildren F v.1 _ u).mp hu
        have huB : (v.1,u)∈BS :=
          Finset.mem_filter.mpr ⟨(mem_hierarchyNodes F T _ _).mpr ⟨by omega,huN⟩,hbad⟩
        have hpar : parentNode F (v.1,u)=parentNode F v :=
          Prod.ext rfl (child_parent_eq F v.1 _ u hu)
        have hs := Finset.single_le_sum
          (f := fun q => if parentNode F v=parentNode F q then radiusWeight q else (0 : ℝ))
          (fun q (_hq : q∈BS) => ite_nonneg (weight_nonneg q) (show (0 : ℝ)≤0 from le_rfl)) huB
        have hs' : radiusWeight v≤
            ∑u∈BS,if parentNode F v=parentNode F u then radiusWeight u else 0 := by
          simpa only [if_pos hpar.symm,radiusWeight,Prod.fst] using hs
        linarith only [hs',hz1,hz3]
    · have hpB : parentNode F v∈BS := Finset.mem_filter.mpr ⟨hpN,hp⟩
      have hs := Finset.single_le_sum
        (f := fun q => if parentNode F v=q then radiusWeight q else (0 : ℝ))
        (fun q (_hq : q∈BS) => ite_nonneg (weight_nonneg q) (show (0 : ℝ)≤0 from le_rfl)) hpB
      have hs' : radiusWeight (parentNode F v)≤
          ∑u∈BS,if parentNode F v=u then radiusWeight u else 0 := by
        simpa only [ite_true] using hs
      have hw := weight_parent F v
      linarith only [hs',hw,hz2,hz3]
  have hs := Finset.sum_le_sum (fun v hv => hpoint v hv)
  simp only [Finset.sum_add_distrib] at hs
  have h1 := parent_incidence_bound F T S BS hS
  have h2 := sibling_incidence_bound F T S BS hS
  have h3 := sibling_incidence_bound F T S AS hS
  calc
    _≤_ := hs
    _≤(chargeOverlapConstant 64 : ℝ)*(∑u∈BS,radiusWeight u)+
        (chargeOverlapConstant 64 : ℝ)*(∑u∈BS,radiusWeight u)+
        (chargeOverlapConstant 64 : ℝ)*(∑u∈AS,radiusWeight u) :=
      add_le_add (add_le_add h1 h2) h3
    _=_ := by ring

theorem root_mass_split (F : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (parent : Point 2) (R : ℕ) :
    (∑v∈rootNodes F T Continue parent R,radiusWeight v)≤
      (∑v∈(newRootStops F T Continue).filter (fun v => v.2∈leftWordBall parent R),radiusWeight v)+
      levelMass F (fun _ _ => True) T := by
  let S := (newRootStops F T Continue).filter (fun v => v.2∈leftWordBall parent R)
  let U := (innerNet F T).image (fun p => (T,p))
  have hsub : rootNodes F T Continue parent R⊆S∪U := by
    intro v hv
    obtain ⟨hvn,hself,hball⟩ := Finset.mem_filter.mp hv
    have hlev := (mem_hierarchyNodes F T v.1 v.2).mp hvn
    by_cases hj : v.1< T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(mem_newRootStops F T Continue v).mpr ⟨hvn,hj,hself⟩,hball⟩)
    · have he : v.1=T := by omega
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨v.2,by rw [←he];exact hlev.2,Prod.ext he.symm rfl⟩
  have hdis : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    have hlt := ((mem_newRootStops F T Continue v).mp (Finset.mem_filter.mp hv).1).2.1
    obtain ⟨p,_hp,he⟩ := Finset.mem_image.mp hu
    have hf := congrArg Prod.fst he
    omega
  have htop : (∑v∈U,radiusWeight v)=levelMass F (fun _ _ => True) T := by
    rw [Finset.sum_image]
    · simp only [radiusWeight,levelMass,nodeWeight,ite_true,Prod.fst]
    · intro a _ha b _hb hab
      exact congrArg Prod.snd hab
  calc
    _≤∑v∈S∪U,radiusWeight v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => weight_nonneg v)
    _=(∑v∈S,radiusWeight v)+(∑v∈U,radiusWeight v) := Finset.sum_union hdis
    _=_ := by rw [htop]

def angularPackingConstant (C M : ℕ) : ℝ :=
  (angularCost (156*M) : ℝ)*2*((directionPalette M).card : ℝ)*
    ((156*M : ℕ) : ℝ)*(C : ℝ)^5

theorem enlarged_angular_mass_bound
    (A : Finset (Point 2)) (C N T W cutoff M : ℕ)
    (epsilon eta : ℝ) (parent : Point 2) (R : ℕ)
    (hM : 1≤ M) (heta : 0< eta) (hscale : 16≤(M : ℝ)*(eta/16384))
    (hreg : SourceRegularThrough A C N) (hN : 41*R+156*M≤ N) :
    (∑v∈angularStops A (actualBoundaryStarts A parent (100*R)) T
      (actualContinue (actualBoundaryStarts A parent (100*R)) A W cutoff epsilon eta)
      M C N (eta/16384) (chosenVertical W epsilon A)
      (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R,radiusWeight v)≤
      angularPackingConstant C M*((41*R+156*M : ℕ) : ℝ)^5 := by
  let F := actualBoundaryStarts A parent (100*R)
  let Continue := actualContinue F A W cutoff epsilon eta
  have hb : ∀a∈F,a∈A ∧ ∃s : Letter 2,a*s.value∉A := by
    intro a ha
    have h := (mem_actualBoundaryStarts_iff A parent a (100*R)).mp ha
    exact ⟨h.1,h.2.2⟩
  have hcover : ∀v∈angularStops A F T Continue M C N (eta/16384)
      (chosenVertical W epsilon A) (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R,
      ∀z∈leftWordBall v.2 (innerRadius v.1/8),
        z∈A → (∃s : Letter 2,z*s.value∉A) → z∈F := by
    intro v hv z hz hzA hout
    obtain ⟨_hv,hcenter,hrad,_hdata⟩ := Finset.mem_filter.mp hv
    have hzR := L1AngularRunCharge.leftBall_mono v.2
      ((Nat.div_le_self _ _).trans hrad) hz
    have hbig := leftWordBall_subset_of_center_mem hcenter hzR
    exact (mem_actualBoundaryStarts_iff A parent z (100*R)).mpr
      ⟨hzA,L1AngularRunCharge.leftBall_mono parent (by omega) hbig,hout⟩
  have h := angular_stops_energy_bound A F T Continue M C N hM (eta/16384)
    (by positivity) hscale (chosenVertical W epsilon A)
    (fun t => modelRegion W t.2 (innerRadius t.1)) parent (40*R) R hreg hb hcover
  have he := hreg.2.2.1 parent (40*R+R+156*M) (by omega)
    (by omega : 40*R+R+156*M≤ N)
  have hm := mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ)≤(angularCost (156*M) : ℝ)*2*
      ((directionPalette M).card : ℝ)*((156*M : ℕ) : ℝ))
  exact h.trans (by simpa only [radiusWeight,angularPackingConstant,
    show 40*R+R+156*M=41*R+156*M by ring,mul_assoc] using hm)

theorem actual_top_mass_bound
    (A : Finset (Point 2)) (C N T W cutoff M r0 : ℕ)
    (epsilon eta tau : ℝ) (parent : Point 2) (R : ℕ)
    (hM : 1≤ M) (heta : 0< eta) (heta1 : eta≤1)
    (hscale : 16≤(M : ℝ)*(eta/16384))
    (hepsilon : 0< epsilon) (htau : epsilon≤ tau)
    (hW : 7≤ W) (hcut : r0≤ cutoff) (hmacro : 4096*(156*M)≤ cutoff)
    (hsmall : (C : ℝ)^6*epsilon*((4096*(156*M) : ℕ) : ℝ)^6<1)
    (hreg : SourceRegularThrough A C N) (hT : innerRadius T≤ R)
    (hN : 101*R≤ N) (hEnergy : 41*R+156*M≤ N)
    (hadj : AdjacentControl W C r0 tau) :
    (∑v∈rootNodes (actualBoundaryStarts A parent (100*R)) T
      (actualContinue (actualBoundaryStarts A parent (100*R)) A W cutoff epsilon eta) parent (32*R),
      radiusWeight v)≤
      (C : ℝ)^10*((101*R : ℕ) : ℝ)^5+
      (chargeOverlapConstant 64 : ℝ)*
        (2*((∑j∈Finset.range (T+1),
          levelMass (actualBoundaryStarts A parent (100*R))
            (verticalFailureMark W epsilon cutoff A) j)+
          (cutoff : ℝ)*(C : ℝ)^10*((101*R : ℕ) : ℝ)^5)+
        angularPackingConstant C M*((41*R+156*M : ℕ) : ℝ)^5) := by
  let F := actualBoundaryStarts A parent (100*R)
  let Continue := actualContinue F A W cutoff epsilon eta
  have hboundary : ∀a∈F,a∈A ∧ ∃s : Letter 2,a*s.value∉A := by
    intro a ha
    have h := (mem_actualBoundaryStarts_iff A parent a (100*R)).mp ha
    exact ⟨h.1,h.2.2⟩
  have hs := root_mass_split F T Continue parent (32*R)
  have hn := newRoot_mass_bound A F C N T W cutoff M r0 epsilon eta tau parent R
    hM heta heta1 hepsilon htau hW hcut hmacro hsmall hreg (by omega) hT hadj hboundary
  have hbad := bad_mass_bound A C N T W cutoff cutoff epsilon parent R hreg le_rfl hT hN
  have hang := enlarged_angular_mass_bound A C N T W cutoff M epsilon eta parent R
    hM heta hscale hreg hEnergy
  have htop := actual_level_mass_bound hreg parent (100*R) R T (fun _ _ => True) hT
    (by omega : 100*R+R≤ N)
  have htop' : levelMass F (fun _ _ => True) T≤(C : ℝ)^10*((101*R : ℕ) : ℝ)^5 := by
    simpa only [show 100*R+R=101*R by ring] using htop
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hbad (by norm_num : (0 : ℝ)≤2)) hang)
    (Nat.cast_nonneg (chargeOverlapConstant 64))
  exact hs.trans ((add_le_add hn htop').trans (by
    rw [add_comm]
    exact add_le_add le_rfl hmul))

def stoppingPackingConstant (C M cutoff : ℕ) (failureConstant : ℝ) : ℝ :=
  1+(C : ℝ)^10*101^5+
    (chargeOverlapConstant 64 : ℝ)*
      (2*(failureConstant*100^5+(cutoff : ℝ)*(C : ℝ)^10*101^5)+
        angularPackingConstant C M*((41+156*M : ℕ) : ℝ)^5)

theorem stoppingPackingConstant_pos (C M cutoff : ℕ) (failureConstant : ℝ)
    (hf : 0≤ failureConstant) : 0< stoppingPackingConstant C M cutoff failureConstant := by
  unfold stoppingPackingConstant angularPackingConstant
  positivity

/-- The only budget input is the literal active-failure mass already proved
by vertical prevalence. The desired top-root/angle cost is a conclusion. -/
theorem actual_top_mass_packing
    (A : Finset (Point 2)) (C N T W cutoff M r0 : ℕ)
    (epsilon eta tau failureConstant : ℝ) (parent : Point 2) (R : ℕ)
    (hM : 1≤ M) (heta : 0< eta) (heta1 : eta≤1)
    (hscale : 16≤(M : ℝ)*(eta/16384))
    (hepsilon : 0< epsilon) (htau : epsilon≤ tau)
    (hW : 7≤ W) (hcut : r0≤ cutoff) (hmacro : 4096*(156*M)≤ cutoff)
    (hsmall : (C : ℝ)^6*epsilon*((4096*(156*M) : ℕ) : ℝ)^6<1)
    (hreg : SourceRegularThrough A C N) (hR : 1≤ R) (hT : innerRadius T≤ R)
    (hN : 101*R≤ N) (hEnergy : 41*R+156*M≤ N)
    (hadj : AdjacentControl W C r0 tau)
    (hfailure : (∑j∈Finset.range (T+1),
      levelMass (actualBoundaryStarts A parent (100*R))
        (verticalFailureMark W epsilon cutoff A) j)≤ failureConstant*((100*R : ℕ) : ℝ)^5) :
    (∑v∈rootNodes (actualBoundaryStarts A parent (100*R)) T
      (actualContinue (actualBoundaryStarts A parent (100*R)) A W cutoff epsilon eta) parent (32*R),
      radiusWeight v)≤ stoppingPackingConstant C M cutoff failureConstant*(R : ℝ)^5 := by
  have h := actual_top_mass_bound A C N T W cutoff M r0 epsilon eta tau parent R
    hM heta heta1 hscale hepsilon htau hW hcut hmacro hsmall hreg hT hN hEnergy hadj
  have hfactor : (41*R+156*M : ℕ)≤(41+156*M)*R := by
    have hd : 156*M≤156*M*R := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [hd]
  have hpow : ((41*R+156*M : ℕ) : ℝ)^5≤
      (((41+156*M : ℕ) : ℝ)*(R : ℝ))^5 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hfactor
  have hangle := mul_le_mul_of_nonneg_left hpow
    (by unfold angularPackingConstant;positivity : (0 : ℝ)≤ angularPackingConstant C M)
  have hRpow : 0≤(R : ℝ)^5 := by positivity
  calc
    _≤_ := h
    _≤(C : ℝ)^10*((101*R : ℕ) : ℝ)^5+
        (chargeOverlapConstant 64 : ℝ)*
          (2*(failureConstant*((100*R : ℕ) : ℝ)^5+
            (cutoff : ℝ)*(C : ℝ)^10*((101*R : ℕ) : ℝ)^5)+
            angularPackingConstant C M*(((41+156*M : ℕ) : ℝ)*(R : ℝ))^5) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfailure le_rfl) (by norm_num)) hangle
    _≤ stoppingPackingConstant C M cutoff failureConstant*(R : ℝ)^5 := by
      have hm : (stoppingPackingConstant C M cutoff failureConstant-1)*(R : ℝ)^5≤
          stoppingPackingConstant C M cutoff failureConstant*(R : ℝ)^5 :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hRpow
      convert hm using 1 <;>
        simp only [stoppingPackingConstant,Nat.cast_mul,Nat.cast_ofNat,mul_pow] <;> ring

/-- An inherited, genuinely lower node can only have an eligible region top. -/
theorem nodeLabel_self_or_eligible (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (v : CellTag) (hv : v∈hierarchyNodes F T) :
    nodeLabel F T (coronaContinue F eligible coefficient eta) v=v ∨
      eligible (nodeLabel F T (coronaContinue F eligible coefficient eta) v) := by
  have hv' := (mem_hierarchyNodes F T v.1 v.2).mp hv
  let d := T-v.1
  have hp : v.2∈innerNet F (T-d) := by
    dsimp only [d]
    rw [Nat.sub_sub_self hv'.1]
    exact hv'.2
  have he : T-d=v.1 := Nat.sub_sub_self hv'.1
  cases hd : d with
  | zero =>
      left
      change stoppingLabel F T (coronaContinue F eligible coefficient eta) d v.2=v
      rw [hd,stoppingLabel]
      exact Prod.ext (by omega) rfl
  | succ k =>
      let j := T-(k+1)
      let p := parentPoint F j v.2
      have hj : j=v.1 := by dsimp only [j];omega
      have hparentLevel : T-k=j+1 := by dsimp only [j,d] at *;omega
      have hpn : p∈innerNet F (T-k) := by
        rw [hparentLevel]
        exact parentPoint_mem F j v.2 (by rw [hj];exact hv'.2)
      by_cases hc : coronaContinue F eligible coefficient eta j p
          (stoppingLabel F T (coronaContinue F eligible coefficient eta) k p)
      · right
        have hpe : eligible (T-k,p) := by
          rw [hparentLevel]
          exact hc.1
        have hgood := stoppingLabel_eligible F T eligible coefficient eta k (by omega) p hpn hpe
        change eligible (stoppingLabel F T (coronaContinue F eligible coefficient eta) d v.2)
        simpa only [hd,stoppingLabel,show T-(k+1)=j from rfl,
          show parentPoint F j v.2=p from rfl,hc,ite_true] using hgood
      · left
        change stoppingLabel F T (coronaContinue F eligible coefficient eta) d v.2=v
        simp only [hd,stoppingLabel,show T-(k+1)=j from rfl,
          show parentPoint F j v.2=p from rfl,hc,ite_false]
        exact Prod.ext hj rfl

theorem ineligible_region_subset_singleton (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (top : CellTag) (hbad : ¬eligible top) :
    coherentRegion F T (coronaContinue F eligible coefficient eta) top⊆{top} := by
  intro v hv
  obtain ⟨hvn,hlabel⟩ := Finset.mem_filter.mp hv
  rcases nodeLabel_self_or_eligible F T eligible coefficient eta v hvn with hself | hgood
  · exact Finset.mem_singleton.mpr (hself.symm.trans hlabel)
  · exact False.elim (hbad (hlabel ▸ hgood))

theorem ineligible_region_eq_singleton (F : Finset (Point 2)) (T : ℕ)
    (eligible : CellTag → Prop) (coefficient : CellTag → Fin 4 → ℝ)
    (eta : ℝ) (top : CellTag) (hbad : ¬eligible top)
    (hroot : top∈coherentRegion F T (coronaContinue F eligible coefficient eta) top) :
    coherentRegion F T (coronaContinue F eligible coefficient eta) top={top} :=
  Finset.Subset.antisymm (ineligible_region_subset_singleton F T eligible coefficient eta top hbad)
    (Finset.singleton_subset_iff.mpr hroot)

end
end RicciVerification.L1ActualCoronaStoppingPacking
end

#print axioms RicciVerification.L1ActualCoronaStoppingPacking.coronaContinue
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.radiusWeight
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.rootNodes
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.badNodes
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.child_mem_parent
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.child_parent_eq
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.stoppingLabel_eligible
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.stoppingLabel_close
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.nodeLabel_eligible
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.nodeLabel_close
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.newRoot_rejects
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.innerChildren_card
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.parent_fiber_card
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosenModel
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosenCoefficients
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosenVertical
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.eligibleNode
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.actualContinue
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosen_normalized
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosen_mass
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosen_axes
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.chosen_error
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.radius_le_phase_factor
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.phase_error_small
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.phase_domain_radii
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.large_ball_subset_modelRegion
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.child_newRoot_of_rejection
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.AdjacentControl
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.exists_adjacent_controls
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.sibling_near_critical
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.trigger_is_angular
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.weight_nonneg
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.weight_parent
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.parent_incidence_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.sibling_incidence_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.hierarchy_mass_eq_levels
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.bad_mass_eq_levels
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.innerRadius_above_level
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.bad_mass_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.newRoot_mass_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.root_mass_split
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.angularPackingConstant
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.enlarged_angular_mass_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.actual_top_mass_bound
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.stoppingPackingConstant
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.stoppingPackingConstant_pos
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.actual_top_mass_packing
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.nodeLabel_self_or_eligible
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.ineligible_region_subset_singleton
#print axioms RicciVerification.L1ActualCoronaStoppingPacking.ineligible_region_eq_singleton
