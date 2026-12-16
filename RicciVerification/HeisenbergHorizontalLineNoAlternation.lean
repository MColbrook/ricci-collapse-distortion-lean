module

public import RicciVerification.HeisenbergDirectionDefectContinuity
public import RicciVerification.RealAENoAlternation
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Actual horizontal-line AE classification from vanishing local defects.
Primary GPT-6 assembly reuses the owned joint defect-continuity and genuine
one-dimensional AE classification suppliers. Their authorship is retained.
Canonical product-measure/Fubini APIs retain Floris van Doorn's Apache2
attribution; positive-open and AE equality APIs retain Yury Kudryashov's;
Bochner integration and restriction retain Zhouhang Zhou, Johannes Holzl,
Sebastien Gouezel and Remy Degenne. Polynomial finite-product continuity
retains the original Lean/Mathlib contributors through the explicit imports.

The zero-defect premise is explicit: for every natural coordinate box and
every ordered triple of real times the actual spatial defect integral is
zero, in one fixed real horizontal direction. Measurability of the actual
joint time/basepoint defect is proved before exchanging AE quantifiers.
Countably many boxes cover the entire ordinary coordinate space. No global
L1 hypothesis, finite total volume, pointwise-in-basepoint line statement,
common exceptional set over uncountably many directions, preexisting
Fubini property or halfspace representative is assumed. The conclusion is
AE-basepoint AE empty/full/open-ray classification of the actual line cut.
The premise is not derived from source regularity here; multidimensional
classification, phase coverage, corona construction and NY remain separate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology
namespace RicciVerification.HeisenbergHorizontalLineNoAlternation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxContainment HeisenbergSymmetricFlow
open HeisenbergBalancedFlowApproximation HeisenbergDirectionDefectContinuity
open TriangleDefectStability RealAENoAlternation

abbrev TimeTriple := ℝ×(ℝ×ℝ)

def lineCut {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (x : CoordinateSpace m) : Set ℝ :=
  {t | coordinateRightFlow v t x∈E}

theorem continuous_joint_coordinateRightFlow (m : ℕ) :
    Continuous (fun p : (HorizontalSpace m×ℝ)×CoordinateSpace m =>
      coordinateRightFlow p.1.1 p.1.2 p.2) := by
  have he : Continuous (fun p : (HorizontalSpace m×ℝ)×CoordinateSpace m =>
      pointEquiv m (horizontalExp (p.1.2 • p.1.1))) :=
    (continuous_coordinateHorizontalExp m).comp (by fun_prop)
  exact (contDiff_coordinateMul m).continuous.comp (continuous_snd.prodMk he)

theorem measurableSet_lineCut {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m) (x : CoordinateSpace m) :
    MeasurableSet (lineCut E v x) := by
  have hc : Continuous (fun t : ℝ => coordinateRightFlow v t x) :=
    (continuous_joint_coordinateRightFlow m).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  exact hE.preimage hc.measurable

theorem integrableOn_indicator_coordinateBox {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (H : ℕ) :
    IntegrableOn (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) :=
  (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top m H)).indicator hE

def lineDefect {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (t : TimeTriple) (x : CoordinateSpace m) : ℝ :=
  triangleDefect
    (E.indicator (fun _ => (1 : ℝ)) (coordinateRightFlow v t.1 x))
    (E.indicator (fun _ => (1 : ℝ)) (coordinateRightFlow v t.2.1 x))
    (E.indicator (fun _ => (1 : ℝ)) (coordinateRightFlow v t.2.2 x))

theorem measurable_joint_lineDefect {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (v : HorizontalSpace m) :
    Measurable (fun p : TimeTriple×CoordinateSpace m => lineDefect E v p.1 p.2) := by
  have hf : Measurable (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) :=
    measurable_const.indicator hE
  have h0 : Continuous (fun p : TimeTriple×CoordinateSpace m =>
      coordinateRightFlow v p.1.1 p.2) := by
    have hp : Continuous (fun p : TimeTriple×CoordinateSpace m => ((v,p.1.1),p.2)) := by
      fun_prop
    exact (continuous_joint_coordinateRightFlow m).comp hp
  have h1 : Continuous (fun p : TimeTriple×CoordinateSpace m =>
      coordinateRightFlow v p.1.2.1 p.2) := by
    have hp : Continuous (fun p : TimeTriple×CoordinateSpace m => ((v,p.1.2.1),p.2)) := by
      fun_prop
    exact (continuous_joint_coordinateRightFlow m).comp hp
  have h2 : Continuous (fun p : TimeTriple×CoordinateSpace m =>
      coordinateRightFlow v p.1.2.2 p.2) := by
    have hp : Continuous (fun p : TimeTriple×CoordinateSpace m => ((v,p.1.2.2),p.2)) := by
      fun_prop
    exact (continuous_joint_coordinateRightFlow m).comp hp
  unfold lineDefect triangleDefect
  exact (((hf.comp h0.measurable).sub (hf.comp h1.measurable)).norm.add
    ((hf.comp h1.measurable).sub (hf.comp h2.measurable)).norm).sub
      ((hf.comp h0.measurable).sub (hf.comp h2.measurable)).norm

theorem ae_lineDefect_zero_of_box_integrals_zero {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E)
    (v : HorizontalSpace m) (t : TimeTriple)
    (hz : ∀H : ℕ,horizontalDefectIntegral
      (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),lineDefect E v t x=0 := by
  have hall (H : ℕ) : ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)).restrict
      (coordinateBox m H),lineDefect E v t x=0 := by
    have hi := integrableOn_translatedTriangleDefect
      (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)))
      (integrableOn_indicator_coordinateBox E hE) H (horizontalParameters (v,t))
    exact (integral_eq_zero_iff_of_nonneg
      (fun x => triangleDefect_nonneg _ _ _) hi).mp (hz H)
  have h := (ae_restrict_iUnion_iff (μ:=(volume : Measure (CoordinateSpace m)))
    (coordinateBox m) (fun x => lineDefect E v t x=0)).mpr hall
  simpa only [iUnion_coordinateBox_eq_univ,Measure.restrict_univ] using h

theorem measurableSet_ordered_lineDefect_zero {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (v : HorizontalSpace m) :
    MeasurableSet {p : TimeTriple×CoordinateSpace m |
      p.1.1<p.1.2.1 → p.1.2.1<p.1.2.2 → lineDefect E v p.1 p.2=0} := by
  have h01 : MeasurableSet {p : TimeTriple×CoordinateSpace m | p.1.1<p.1.2.1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have h12 : MeasurableSet {p : TimeTriple×CoordinateSpace m | p.1.2.1<p.1.2.2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hz : MeasurableSet {p : TimeTriple×CoordinateSpace m | lineDefect E v p.1 p.2=0} :=
    measurableSet_eq_fun (measurable_joint_lineDefect E hE v) measurable_const
  convert h01.compl.union (h12.compl.union hz) using 1 <;>
    ext p <;> simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]

theorem ae_basepoint_ae_time_lineDefect_zero {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ) (t : TimeTriple),t.1<t.2.1 → t.2.1<t.2.2 →
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      ∀ᵐ t ∂(volume : Measure TimeTriple),
        t.1<t.2.1 → t.2.1<t.2.2 → lineDefect E v t x=0 := by
  have ht : ∀ᵐ t ∂(volume : Measure TimeTriple),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
        t.1<t.2.1 → t.2.1<t.2.2 → lineDefect E v t x=0 := by
    apply Eventually.of_forall
    intro t
    by_cases h01 : t.1<t.2.1
    · by_cases h12 : t.2.1<t.2.2
      · exact (ae_lineDefect_zero_of_box_integrals_zero E hE v t
          (fun H => hz H t h01 h12)).mono (fun _ hx _ _ => hx)
      · exact Eventually.of_forall (fun _ _ h => (h12 h).elim)
    · exact Eventually.of_forall (fun _ h _ => (h01 h).elim)
  exact (Measure.ae_ae_comm (measurableSet_ordered_lineDefect_zero E hE v)).mp ht

theorem no_alternation_of_lineDefect_zero {m : ℕ}
    (E : Set (CoordinateSpace m)) (v : HorizontalSpace m)
    (x : CoordinateSpace m) (t : TimeTriple) (hz : lineDefect E v t x=0) :
    ¬((t.1∈lineCut E v x ↔ t.2.2∈lineCut E v x) ∧
      ¬(t.1∈lineCut E v x ↔ t.2.1∈lineCut E v x)) := by
  classical
  by_cases h0 : coordinateRightFlow v t.1 x∈E <;>
    by_cases h1 : coordinateRightFlow v t.2.1 x∈E <;>
    by_cases h2 : coordinateRightFlow v t.2.2 x∈E <;>
    norm_num [lineDefect,triangleDefect,Set.indicator_apply,h0,h1,h2] at hz <;>
    simp_all [lineCut,Set.mem_setOf_eq]

theorem ae_lineCut_noAlternation {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ) (t : TimeTriple),t.1<t.2.1 → t.2.1<t.2.2 →
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),AENoAlternation (lineCut E v x) := by
  filter_upwards [ae_basepoint_ae_time_lineDefect_zero E hE v hz] with x hx
  filter_upwards [hx] with t ht
  exact fun h01 h12 => no_alternation_of_lineDefect_zero E v x t (ht h01 h12)

theorem ae_lineCut_empty_univ_or_open_ray {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ) (t : TimeTriple),t.1<t.2.1 → t.2.1<t.2.2 →
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
      lineCut E v x =ᵐ[volume] (∅ : Set ℝ) ∨
      lineCut E v x =ᵐ[volume] (univ : Set ℝ) ∨
      ∃s : ℝ,lineCut E v x =ᵐ[volume] Iio s ∨ lineCut E v x =ᵐ[volume] Ioi s := by
  filter_upwards [ae_lineCut_noAlternation E hE v hz] with x hx
  exact ae_empty_univ_or_open_ray (lineCut E v x) (measurableSet_lineCut E hE v x) hx

end
end RicciVerification.HeisenbergHorizontalLineNoAlternation

#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.TimeTriple
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.lineCut
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.continuous_joint_coordinateRightFlow
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.measurableSet_lineCut
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.integrableOn_indicator_coordinateBox
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.lineDefect
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.measurable_joint_lineDefect
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.ae_lineDefect_zero_of_box_integrals_zero
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.measurableSet_ordered_lineDefect_zero
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.ae_basepoint_ae_time_lineDefect_zero
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.no_alternation_of_lineDefect_zero
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.ae_lineCut_noAlternation
#print axioms RicciVerification.HeisenbergHorizontalLineNoAlternation.ae_lineCut_empty_univ_or_open_ray
