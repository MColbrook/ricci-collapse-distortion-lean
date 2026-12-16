module

public import RicciVerification.HeisenbergHorizontalLineNoAlternation
public import RicciVerification.EssentialPhaseTransport
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Measurable relative phases and actual pointed horizontal-section flags.

Authorized exclusive unexecuted draft by the Codex AI agent source_inventory,
with earlier upstream planning/reviews and separate phase/X-chart authorship.
The author is excluded from independent complete-body reviews of this draft.
No Lean, SSH, native checks, native logs or Comparator were run by the author.
The actual root-authored horizontal-line no-alternation assembly and the
separately attributed real-line/support/transport suppliers are reused.

For a measurable family of real sections, relative essential-phase membership
is jointly measurable: use the COUNTABLE family of rational open intervals
with zero opposite-phase measure. No measurability of a support-valued map is
assumed. The full pointed predicate keeps both line no-alternation and the
actual-membership/corresponding-relative-phase alternative. It is not a
predicate about GLOBAL ambient phase interiors.

AE section no-alternation gives AE time phase agreement by the actual real-line
supplier. Measurable Fubini exchanges time and starting point; a selected time,
actual flow reanchoring, and fixed-time measure preservation then give AE
pointed flags at time zero. Actual fixed-time pullbacks give the four flags
for AE starting points and AE direction pairs. No fixed-start one-leg pullback
of an ambient null set or common exceptional set over uncountably many times
or directions is asserted. All-box zero-defect wrappers retain that premise.

The coordinate spaces are EXACTLY CoordinateSpace m and HorizontalSpace m.
All ranks, including zero, are allowed algebraically. For nonzero directions
these predicates encode the actual/relative-phase distinction in corrected
Cheeger--Kleiner v2 Definition 5.3 and its four-flag configuration. A zero
vector defines a constant section, not a geometric line. Transport to the
older H3TwoLeg.CoordinatePoint representation is NOT silently assumed.
This does not construct an open two-leg parameter region, derive global phase
coverage, prove incidence/convexity/classification, or prove the NY endpoint.

Canonical support/restriction APIs retain Jon Bannon/Jireh Loreaux and
Johannes Hoelzl/Mario Carneiro attribution. Product measurability and Fubini
retain Floris van Doorn's Apache2 attribution. Rational density, real order,
countable measurable unions, additive Haar translations and continuous flow
operations retain the pinned Mathlib/Lean original contributors' notices,
including Johannes Hoelzl, Yury Kudryashov, Mario Carneiro, Patrick Massot,
Sebastien Gouezel and the original measure/topology authors. Owned algebraic
flows and geometric phase transport retain their separate AI/primary credits.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal

namespace RicciVerification.HeisenbergPointedLineGoodFlags
noncomputable section
attribute [local instance] Classical.propDecidable
open EssentialPhase EssentialPhaseTransport
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates HeisenbergSymmetricFlow
open HeisenbergHorizontalLineNoAlternation HeisenbergDirectionDefectContinuity
open RealAENoAlternation

section MeasurableSections
variable {P : Type*} [MeasurableSpace P]

def intervalErrorMass (S : Set (P×ℝ)) (a b : ℚ) (p : P) : ℝ≥0∞ :=
  (volume : Measure ℝ) (Ioo (a : ℝ) (b : ℝ)\{t : ℝ | (p,t)∈S})

theorem measurable_intervalErrorMass (S : Set (P×ℝ)) (hS : MeasurableSet S)
    (a b : ℚ) : Measurable (intervalErrorMass S a b) := by
  let T : Set (P×ℝ) := (Prod.snd ⁻¹' Ioo (a : ℝ) (b : ℝ))\S
  have hT : MeasurableSet T := (measurableSet_Ioo.preimage measurable_snd).diff hS
  change Measurable (fun p : P => (volume : Measure ℝ) (Prod.mk p ⁻¹' T))
  exact measurable_measure_prodMk_left hT

theorem mem_phaseInterior_iff_exists_rat_interval (C : Set ℝ) (t : ℝ) :
    t∈phaseInterior (volume : Measure ℝ) C ↔
      ∃a b : ℚ,(a : ℝ)<t ∧ t<(b : ℝ) ∧
        (volume : Measure ℝ) (Ioo (a : ℝ) (b : ℝ)\C)=0 := by
  constructor
  · intro ht
    obtain ⟨U,hU,htU,hNull⟩ :=
      (mem_phaseInterior_iff_exists_open_sdiff_null (volume : Measure ℝ) C t).mp ht
    obtain ⟨l,u,htu,hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds htU)
    obtain ⟨a,hla,hat⟩ := exists_rat_btwn htu.1
    obtain ⟨b,htb,hbu⟩ := exists_rat_btwn htu.2
    refine ⟨a,b,hat,htb,measure_mono_null ?_ hNull⟩
    intro z hz
    exact ⟨hsub ⟨hla.trans hz.1.1,hz.1.2.trans hbu⟩,hz.2⟩
  · rintro ⟨a,b,hat,htb,hNull⟩
    exact PhaseOpenInclusion.open_subset_phaseInterior_of_sdiff_null
      (volume : Measure ℝ) C (Ioo (a : ℝ) (b : ℝ)) isOpen_Ioo hNull ⟨hat,htb⟩

def relativePhaseGraph (S : Set (P×ℝ)) : Set (P×ℝ) :=
  {q | q.2∈phaseInterior (volume : Measure ℝ) {t : ℝ | (q.1,t)∈S}}

theorem measurableSet_relativePhaseGraph (S : Set (P×ℝ)) (hS : MeasurableSet S) :
    MeasurableSet (relativePhaseGraph S) := by
  have he : relativePhaseGraph S=
      ⋃a : ℚ,⋃b : ℚ,
        {p : P | intervalErrorMass S a b p=0} ×ˢ Ioo (a : ℝ) (b : ℝ) := by
    ext q
    change (q.2∈phaseInterior (volume : Measure ℝ) {t : ℝ | (q.1,t)∈S}) ↔ _
    simp only [mem_iUnion,mem_prod,mem_setOf_eq,mem_Ioo]
    rw [mem_phaseInterior_iff_exists_rat_interval]
    constructor
    · rintro ⟨a,b,ha,hb,hzero⟩
      exact ⟨a,b,hzero,ha,hb⟩
    · rintro ⟨a,b,hzero,ha,hb⟩
      exact ⟨a,b,ha,hb,hzero⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  have hz : MeasurableSet {p : P | intervalErrorMass S a b p=0} :=
    measurableSet_eq_fun (measurable_intervalErrorMass S hS a b) measurable_const
  exact hz.prod measurableSet_Ioo

/-- Measurability of an AE fiber predicate is proved from the opposite fiber
measure, so subsequent Fubini exchanges do not assume it. -/
theorem measurableSet_ae_fibers {Q : Type*} [MeasurableSpace Q]
    (ν : Measure Q) [SFinite ν] (S : Set (P×Q)) (hS : MeasurableSet S) :
    MeasurableSet {p : P | ∀ᵐ q ∂ν,(p,q)∈S} := by
  have he : {p : P | ∀ᵐ q ∂ν,(p,q)∈S}=
      {p : P | ν (Prod.mk p ⁻¹' Sᶜ)=0} := by
    ext p
    change (∀ᵐ q ∂ν,(p,q)∈S) ↔ _
    rw [ae_iff] <;> rfl
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hS.compl) measurable_const
end MeasurableSections

/-- The actual joint section in direction, basepoint and time. -/
def lineSection {m : ℕ} (E : Set (CoordinateSpace m)) :
    Set ((HorizontalSpace m×CoordinateSpace m)×ℝ) :=
  {q | coordinateRightFlow q.1.1 q.2 q.1.2∈E}

theorem measurableSet_lineSection {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) : MeasurableSet (lineSection E) := by
  have hp : Continuous (fun q : (HorizontalSpace m×CoordinateSpace m)×ℝ =>
      ((q.1.1,q.2),q.1.2)) := by fun_prop
  exact hE.preimage ((continuous_joint_coordinateRightFlow m).comp hp).measurable

theorem measurableSet_linePhaseGraph {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×ℝ |
      q.2∈phaseInterior (volume : Measure ℝ) (lineCut E q.1.1 q.1.2)} :=
  measurableSet_relativePhaseGraph (lineSection E) (measurableSet_lineSection E hE)

/-- Joint alternating-triple error, used to prove measurability of line monotonicity. -/
def lineAlternationErrors {m : ℕ} (E : Set (CoordinateSpace m)) :
    Set ((HorizontalSpace m×CoordinateSpace m)×TimeTriple) :=
  {q | q.2.1<q.2.2.1 ∧ q.2.2.1<q.2.2.2 ∧
    ((coordinateRightFlow q.1.1 q.2.1 q.1.2∈E ↔
        coordinateRightFlow q.1.1 q.2.2.2 q.1.2∈E) ∧
      ¬(coordinateRightFlow q.1.1 q.2.1 q.1.2∈E ↔
        coordinateRightFlow q.1.1 q.2.2.1 q.1.2∈E))}

theorem measurableSet_lineAlternationErrors {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) : MeasurableSet (lineAlternationErrors E) := by
  have h0 : MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple |
      coordinateRightFlow q.1.1 q.2.1 q.1.2∈E} := by
    have hp : Continuous (fun q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple =>
        ((q.1.1,q.2.1),q.1.2)) := by fun_prop
    exact hE.preimage ((continuous_joint_coordinateRightFlow m).comp hp).measurable
  have h1 : MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple |
      coordinateRightFlow q.1.1 q.2.2.1 q.1.2∈E} := by
    have hp : Continuous (fun q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple =>
        ((q.1.1,q.2.2.1),q.1.2)) := by fun_prop
    exact hE.preimage ((continuous_joint_coordinateRightFlow m).comp hp).measurable
  have h2 : MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple |
      coordinateRightFlow q.1.1 q.2.2.2 q.1.2∈E} := by
    have hp : Continuous (fun q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple =>
        ((q.1.1,q.2.2.2),q.1.2)) := by fun_prop
    exact hE.preimage ((continuous_joint_coordinateRightFlow m).comp hp).measurable
  have h01 : MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple |
      q.2.1<q.2.2.1} := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have h12 : MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×TimeTriple |
      q.2.2.1<q.2.2.2} := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  convert h01.inter (h12.inter
    ((h0.inter (h1.compl.inter h2)).union (h0.compl.inter (h1.inter h2.compl)))) using 1
  ext q
  simp only [lineAlternationErrors,mem_setOf_eq,mem_inter_iff,mem_union,mem_compl_iff]
  tauto

theorem lineNoAlternation_iff_measure_zero {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) :
    AENoAlternation (lineCut E v x) ↔
      (volume : Measure TimeTriple) (Prod.mk (v,x) ⁻¹' lineAlternationErrors E)=0 := by
  unfold AENoAlternation
  rw [ae_iff]
  have he : {t : TimeTriple | ¬(t.1<t.2.1 → t.2.1<t.2.2 →
      ¬((t.1∈lineCut E v x ↔ t.2.2∈lineCut E v x) ∧
        ¬(t.1∈lineCut E v x ↔ t.2.1∈lineCut E v x)))}=
      Prod.mk (v,x) ⁻¹' lineAlternationErrors E := by
    ext t
    simp only [lineCut,lineAlternationErrors,mem_setOf_eq,mem_preimage]
    tauto
  rw [he]

theorem measurableSet_lineNoAlternation {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    MeasurableSet {p : HorizontalSpace m×CoordinateSpace m |
      AENoAlternation (lineCut E p.1 p.2)} := by
  have he : {p : HorizontalSpace m×CoordinateSpace m |
        AENoAlternation (lineCut E p.1 p.2)}=
      {p : HorizontalSpace m×CoordinateSpace m |
        (volume : Measure TimeTriple) (Prod.mk p ⁻¹' lineAlternationErrors E)=0} := by
    ext p
    exact lineNoAlternation_iff_measure_zero E p.1 p.2
  rw [he]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (measurableSet_lineAlternationErrors E hE)) measurable_const

/-- The actual-membership/relative-phase alternative at a real time. -/
def phaseGoodAtTime {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) (t : ℝ) : Prop :=
  (coordinateRightFlow v t x∈E ∧
      t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)) ∨
    (coordinateRightFlow v t x∉E ∧
      t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)ᶜ)

/-- Full pointed-section predicate: no-alternation AND the actual phase branch. -/
def pointedGood {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) : Prop :=
  AENoAlternation (lineCut E v x) ∧ phaseGoodAtTime E v x 0

theorem measurableSet_phaseGoodAtTime {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    MeasurableSet {q : (HorizontalSpace m×CoordinateSpace m)×ℝ |
      phaseGoodAtTime E q.1.1 q.1.2 q.2} := by
  exact ((measurableSet_lineSection E hE).inter (measurableSet_linePhaseGraph E hE)).union
    ((measurableSet_lineSection E hE).compl.inter (measurableSet_linePhaseGraph Eᶜ hE.compl))

theorem measurableSet_pointedGood {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    MeasurableSet {p : HorizontalSpace m×CoordinateSpace m | pointedGood E p.1 p.2} := by
  have hp : Continuous (fun p : HorizontalSpace m×CoordinateSpace m => (p,(0 : ℝ))) := by
    fun_prop
  exact (measurableSet_lineNoAlternation E hE).inter
    ((measurableSet_phaseGoodAtTime E hE).preimage hp.measurable)

theorem coordinateRightFlow_zero {m : ℕ} (v : HorizontalSpace m) (x : CoordinateSpace m) :
    coordinateRightFlow v 0 x=x := by
  simp [coordinateRightFlow,pointEquiv_horizontalExp,horizontalPairing,coordinateMul]

theorem coordinateRightFlow_add {m : ℕ} (v : HorizontalSpace m) (s t : ℝ)
    (x : CoordinateSpace m) :
    coordinateRightFlow v s (coordinateRightFlow v t x)=coordinateRightFlow v (s+t) x := by
  have h := congrArg (pointEquiv m)
    (heisenbergMul_assoc ((pointEquiv m).symm x)
      (horizontalExp (t • v)) (horizontalExp (s • v)))
  have ha : coordinateMul (coordinateMul x (pointEquiv m (horizontalExp (t • v))))
      (pointEquiv m (horizontalExp (s • v)))=
      coordinateMul x (coordinateMul (pointEquiv m (horizontalExp (t • v)))
        (pointEquiv m (horizontalExp (s • v)))) := by
    simpa only [pointEquiv_mul,Equiv.apply_symm_apply] using h
  unfold coordinateRightFlow
  rw [ha,←pointEquiv_mul,horizontalExp_same_direction_mul,add_comm t s]

theorem coordinateRightFlow_measurePreserving {m : ℕ} (v : HorizontalSpace m) (t : ℝ) :
    MeasurePreserving (coordinateRightFlow v t)
      (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m)) :=
  coordinateRightTranslation_measurePreserving (pointEquiv m (horizontalExp (t • v)))

theorem lineCut_reanchor {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) (t : ℝ) :
    lineCut E v (coordinateRightFlow v t x)=
      (Homeomorph.addRight t : ℝ≃ₜℝ) ⁻¹' lineCut E v x := by
  ext s
  change (coordinateRightFlow v s (coordinateRightFlow v t x)∈E) ↔
    (coordinateRightFlow v (s+t) x∈E)
  rw [coordinateRightFlow_add]

theorem phaseInterior_preimage_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (e : X≃ₜY) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (C : Set Y) :
    phaseInterior μ (e ⁻¹' C)=e ⁻¹' phaseInterior ν C := by
  have h := phaseInterior_image e μ ν he hi (e ⁻¹' C)
  rw [Set.image_preimage_eq C e.surjective] at h
  have hback := congrArg (fun S : Set Y => e ⁻¹' S) h
  rw [Set.preimage_image_eq _ e.injective] at hback
  exact hback.symm

theorem phaseGoodAtTime_reanchor {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) (t : ℝ) :
    phaseGoodAtTime E v x t ↔ phaseGoodAtTime E v (coordinateRightFlow v t x) 0 := by
  let e : ℝ≃ₜℝ := Homeomorph.addRight t
  have he : MeasurePreserving e (volume : Measure ℝ) (volume : Measure ℝ) :=
    measurePreserving_add_right (volume : Measure ℝ) t
  have hi : MeasurePreserving e.symm (volume : Measure ℝ) (volume : Measure ℝ) := by
    change MeasurePreserving (fun s : ℝ => s+ -t) (volume : Measure ℝ) (volume : Measure ℝ)
    exact measurePreserving_add_right (volume : Measure ℝ) (-t)
  have hset : lineCut E v (coordinateRightFlow v t x)=e ⁻¹' lineCut E v x :=
    lineCut_reanchor E v x t
  have hpos : ((0 : ℝ)∈phaseInterior (volume : Measure ℝ)
      (lineCut E v (coordinateRightFlow v t x))) ↔
      t∈phaseInterior (volume : Measure ℝ) (lineCut E v x) := by
    rw [hset,phaseInterior_preimage_homeomorph e volume volume he hi]
    change (0+t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)) ↔ _
    rw [zero_add]
  have hneg : ((0 : ℝ)∈phaseInterior (volume : Measure ℝ)
      (lineCut E v (coordinateRightFlow v t x))ᶜ) ↔
      t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)ᶜ := by
    rw [hset,←Set.preimage_compl,phaseInterior_preimage_homeomorph e volume volume he hi]
    change (0+t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)ᶜ) ↔ _
    rw [zero_add]
  simp only [phaseGoodAtTime,coordinateRightFlow_zero,hpos,hneg]

theorem pointedGood_iff_actual_phase {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) :
    pointedGood E v x ↔ AENoAlternation (lineCut E v x) ∧
      ((x∈E ∧ (0 : ℝ)∈phaseInterior (volume : Measure ℝ) (lineCut E v x)) ∨
        (x∉E ∧ (0 : ℝ)∈phaseInterior (volume : Measure ℝ) (lineCut E v x)ᶜ)) := by
  simp only [pointedGood,phaseGoodAtTime,coordinateRightFlow_zero]

/-- One actual monotone real section has almost every time in its correct
actual-membership/relative-essential-phase branch. -/
theorem ae_phaseGoodAtTime_of_noAlternation {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m) (x : CoordinateSpace m)
    (hx : AENoAlternation (lineCut E v x)) :
    ∀ᵐ t : ℝ ∂volume,phaseGoodAtTime E v x t := by
  let C : Set ℝ := lineCut E v x
  have hC : MeasurableSet C := measurableSet_lineCut E hE v x
  have hpos := RealAENoAlternation.ae_eq_phaseInterior C hC hx
  have hneg := RealAENoAlternation.ae_eq_phaseInterior Cᶜ hC.compl
    (aeNoAlternation_compl hx)
  filter_upwards [hpos,hneg] with t htPos htNeg
  change (t∈C ∧ t∈phaseInterior (volume : Measure ℝ) C) ∨
    (t∉C ∧ t∈phaseInterior (volume : Measure ℝ) Cᶜ)
  by_cases ht : t∈C
  · exact Or.inl ⟨ht,htPos.mp ht⟩
  · exact Or.inr ⟨ht,htNeg.mp ht⟩

/-- Time zero is reached by measurable Fubini and fixed-flow MP. It is not
obtained by evaluating an arbitrary AE-in-time statement at zero. -/
theorem ae_phaseGoodAtTime_zero {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hmono : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      AENoAlternation (lineCut E v x)) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),phaseGoodAtTime E v x 0 := by
  have hXT : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      ∀ᵐ t : ℝ ∂volume,phaseGoodAtTime E v x t :=
    hmono.mono (fun x hx => ae_phaseGoodAtTime_of_noAlternation E hE v x hx)
  have hp : Continuous (fun q : CoordinateSpace m×ℝ => ((v,q.1),q.2)) := by fun_prop
  have hMeas : MeasurableSet {q : CoordinateSpace m×ℝ | phaseGoodAtTime E v q.1 q.2} :=
    (measurableSet_phaseGoodAtTime E hE).preimage hp.measurable
  have hTX : ∀ᵐ t : ℝ ∂volume,
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),phaseGoodAtTime E v x t :=
    (Measure.ae_ae_comm hMeas).mp hXT
  obtain ⟨t,ht⟩ := hTX.exists
  have hback := EssentialPhaseTransport.ae_comp_of_measurePreserving
    (coordinateRightFlow_measurePreserving v (-t)) ht
  filter_upwards [hback] with x hx
  have h := (phaseGoodAtTime_reanchor E v (coordinateRightFlow v (-t) x) t).mp hx
  simpa only [coordinateRightFlow_add,add_neg_cancel,coordinateRightFlow_zero] using h

theorem ae_pointedGood {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hmono : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      AENoAlternation (lineCut E v x)) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),pointedGood E v x := by
  filter_upwards [hmono,ae_phaseGoodAtTime_zero E hE v hmono] with x hx hphase
  exact ⟨hx,hphase⟩

/-- The line representative is supplied by the actual 1D classification;
it is not an additional premise of the pointed predicate. -/
theorem pointedGood_line_representative {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m) (x : CoordinateSpace m)
    (hx : pointedGood E v x) :
    lineCut E v x =ᵐ[volume] (∅ : Set ℝ) ∨
      lineCut E v x =ᵐ[volume] (univ : Set ℝ) ∨
      ∃s : ℝ,lineCut E v x =ᵐ[volume] Iio s ∨ lineCut E v x =ᵐ[volume] Ioi s :=
  ae_empty_univ_or_open_ray (lineCut E v x) (measurableSet_lineCut E hE v x) hx.1

theorem ae_pointedGood_of_zero_defects {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ) (t : TimeTriple),t.1<t.2.1 → t.2.1<t.2.2 →
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),pointedGood E v x :=
  ae_pointedGood E hE v
    (HeisenbergHorizontalLineNoAlternation.ae_lineCut_noAlternation E hE v hz)

/-- Four actual pointed-section flags along the ordered two-leg configuration.
The second flag uses the first line reanchored at its endpoint. -/
def fourGoodFlags {m : ℕ} (E : Set (CoordinateSpace m))
    (x : CoordinateSpace m) (v w : HorizontalSpace m) : Prop :=
  pointedGood E v x ∧
    pointedGood E v (coordinateRightFlow v 1 x) ∧
      pointedGood E w (coordinateRightFlow v 1 x) ∧
        pointedGood E w (coordinateRightFlow w 1 (coordinateRightFlow v 1 x))

theorem measurableSet_fourGoodFlags {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    MeasurableSet {q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) |
      fourGoodFlags E q.1 q.2.1 q.2.2} := by
  have hv : Continuous (fun q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
      q.2.1) := by fun_prop
  have hw : Continuous (fun q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
      q.2.2) := by fun_prop
  have hx : Continuous (fun q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
      q.1) := continuous_fst
  have hc : Continuous (fun _ : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
      (1 : ℝ)) := continuous_const
  have hfirst : Continuous
      (fun q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
        coordinateRightFlow q.2.1 1 q.1) :=
    (continuous_joint_coordinateRightFlow m).comp ((hv.prodMk hc).prodMk hx)
  have hlast : Continuous
      (fun q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) =>
        coordinateRightFlow q.2.2 1 (coordinateRightFlow q.2.1 1 q.1)) :=
    (continuous_joint_coordinateRightFlow m).comp ((hw.prodMk hc).prodMk hfirst)
  have hG := measurableSet_pointedGood E hE
  exact (hG.preimage (hv.prodMk hx).measurable).inter
    ((hG.preimage (hv.prodMk hfirst).measurable).inter
      ((hG.preimage (hw.prodMk hfirst).measurable).inter
        (hG.preimage (hw.prodMk hlast).measurable)))

theorem ae_fourGoodFlags_fixed {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v w : HorizontalSpace m)
    (hv : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),AENoAlternation (lineCut E v x))
    (hw : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),AENoAlternation (lineCut E w x)) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),fourGoodFlags E x v w := by
  have hv0 := ae_pointedGood E hE v hv
  have hw0 := ae_pointedGood E hE w hw
  have hv1 := EssentialPhaseTransport.ae_comp_of_measurePreserving
    (coordinateRightFlow_measurePreserving v 1) hv0
  have hw1 := EssentialPhaseTransport.ae_comp_of_measurePreserving
    (coordinateRightFlow_measurePreserving v 1) hw0
  have hw2 := EssentialPhaseTransport.ae_comp_of_measurePreserving
    ((coordinateRightFlow_measurePreserving w 1).comp (coordinateRightFlow_measurePreserving v 1)) hw0
  filter_upwards [hv0,hv1,hw1,hw2] with x h0 h1 h2 h3
  exact ⟨h0,h1,h2,h3⟩

/-- Actual measurable Fubini changes direction/basepoint order. The conclusion
is AE in configurations, never every fixed starting point. -/
theorem ae_fourGoodFlags {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E)
    (hmono : ∀ᵐ v ∂(volume : Measure (HorizontalSpace m)),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),AENoAlternation (lineCut E v x)) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      ∀ᵐ v ∂(volume : Measure (HorizontalSpace m)),
        ∀ᵐ w ∂(volume : Measure (HorizontalSpace m)),fourGoodFlags E x v w := by
  have hAll := measurableSet_fourGoodFlags E hE
  have hV : ∀ᵐ v ∂(volume : Measure (HorizontalSpace m)),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
        ∀ᵐ w ∂(volume : Measure (HorizontalSpace m)),fourGoodFlags E x v w := by
    filter_upwards [hmono] with v hv
    have hW : ∀ᵐ w ∂(volume : Measure (HorizontalSpace m)),
        ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),fourGoodFlags E x v w :=
      hmono.mono (fun w hw => ae_fourGoodFlags_fixed E hE v w hv hw)
    have hp : Continuous (fun q : HorizontalSpace m×CoordinateSpace m =>
        (q.2,(v,q.1))) := by fun_prop
    exact (Measure.ae_ae_comm (hAll.preimage hp.measurable)).mp hW
  have hp : Continuous (fun q : (HorizontalSpace m×CoordinateSpace m)×HorizontalSpace m =>
      (q.1.2,(q.1.1,q.2))) := by fun_prop
  have hFiber : MeasurableSet {q : HorizontalSpace m×CoordinateSpace m |
      ∀ᵐ w ∂(volume : Measure (HorizontalSpace m)),fourGoodFlags E q.2 q.1 w} :=
    measurableSet_ae_fibers (volume : Measure (HorizontalSpace m))
      {q : (HorizontalSpace m×CoordinateSpace m)×HorizontalSpace m |
        fourGoodFlags E q.1.2 q.1.1 q.2} (hAll.preimage hp.measurable)
  exact (Measure.ae_ae_comm hFiber).mp hV

theorem ae_joint_fourGoodFlags {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E)
    (hmono : ∀ᵐ v ∂(volume : Measure (HorizontalSpace m)),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),AENoAlternation (lineCut E v x)) :
    ∀ᵐ q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) ∂volume,
      fourGoodFlags E q.1 q.2.1 q.2.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_fourGoodFlags E hE)).mpr
  filter_upwards [ae_fourGoodFlags E hE hmono] with x hx
  have hp : Continuous (fun q : HorizontalSpace m×HorizontalSpace m => (x,q)) := by fun_prop
  exact (Measure.ae_prod_iff_ae_ae ((measurableSet_fourGoodFlags E hE).preimage hp.measurable)).mpr hx

/-- The root zero-defect supplier is actually instantiated; its all-box,
ordered-real-time premise is retained for AE directions. -/
theorem ae_joint_fourGoodFlags_of_zero_defects {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E)
    (hz : ∀ᵐ v ∂(volume : Measure (HorizontalSpace m)),
      ∀(H : ℕ) (t : TimeTriple),t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral
          (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ q : CoordinateSpace m×(HorizontalSpace m×HorizontalSpace m) ∂volume,
      fourGoodFlags E q.1 q.2.1 q.2.2 := by
  exact ae_joint_fourGoodFlags E hE
    (hz.mono (fun v hv => HeisenbergHorizontalLineNoAlternation.ae_lineCut_noAlternation E hE v hv))

end
end RicciVerification.HeisenbergPointedLineGoodFlags

#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.intervalErrorMass
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurable_intervalErrorMass
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.mem_phaseInterior_iff_exists_rat_interval
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.relativePhaseGraph
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_relativePhaseGraph
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_ae_fibers
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.lineSection
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_lineSection
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_linePhaseGraph
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.lineAlternationErrors
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_lineAlternationErrors
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.lineNoAlternation_iff_measure_zero
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_lineNoAlternation
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.phaseGoodAtTime
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.pointedGood
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_phaseGoodAtTime
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_pointedGood
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.coordinateRightFlow_zero
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.coordinateRightFlow_add
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.coordinateRightFlow_measurePreserving
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.lineCut_reanchor
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.phaseInterior_preimage_homeomorph
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.phaseGoodAtTime_reanchor
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.pointedGood_iff_actual_phase
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_phaseGoodAtTime_of_noAlternation
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_phaseGoodAtTime_zero
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_pointedGood
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.pointedGood_line_representative
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_pointedGood_of_zero_defects
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.fourGoodFlags
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.measurableSet_fourGoodFlags
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_fourGoodFlags_fixed
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_fourGoodFlags
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_joint_fourGoodFlags
#print axioms RicciVerification.HeisenbergPointedLineGoodFlags.ae_joint_fourGoodFlags_of_zero_defects
