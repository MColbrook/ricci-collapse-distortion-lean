module

public import RicciVerification.HeisenbergVaryingMapL1
public import RicciVerification.HeisenbergTileRightActionLimits
public import RicciVerification.HeisenbergTranslatedDefectLimits
public import RicciVerification.HeisenbergBalancedFlowApproximation
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Actual local L1 and integrated-defect continuity in real translation parameters.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream actual translations, varying-map L1, balanced
flows and the NY direction-extension planning, and is excluded from
independent complete-body reviews of this implementation. The author
ran no Lean, SSH, native checks, logs or Comparator.

The real function f is assumed integrable on each owned coordinate
box only. It is not assumed globally integrable or continuous. For
every convergent sequence b_j -> b of ACTUAL right-translation
parameters, the proved parameter bound 1+m*H gives uniform map
convergence on box H. Boundedness of the entire convergent error
sequence and compactness of the fixed limiting image produce ONE
target box containing ALL images, including every initial index.

Actual right translations are globally volume preserving. These MP,
image-box and uniform-convergence facts instantiate the owned
varying-map theorem, proving local L1 convergence of f(right_bj x)
to f(right_b x). No composed L1 convergence is supplied as a premise.

All six local integrability facts for three translated samples are
obtained from the owned translation supplier. Actual triangle-defect
stability then proves sequential continuity of its box integral in the
triple of real translation parameters. Canonical sequential-space
continuity gives a genuine Continuous theorem on the finite product.

Composing with the actual pointEquiv(horizontalExp(t*v)) gives joint
continuity in the horizontal direction and all three real times.
The displayed apply formula is the actual coordinateRightFlow, with
the source nonsymmetric central correction. No ordering assumption on
the three times is needed. Every rank and H=0 are included. All norms
and topologies here are the ordinary finite-Pi/product ones, with no
CC isometry or raw HeisenbergPoint topology/measure instance.

These are continuity suppliers. They do not assert dense-direction
vanishing, zero defects, monotonicity, classification or the NY endpoint.
Actual MP and coordinate geometry retain their separately recorded
provenance. Local L1 density is reused only through the owned
varying-map theorem, preserving Heather Macbeth's original Apache2
attribution. Sequential continuity retains Jan-David Salchow's,
Patrick Massot's and Yury Kudryashov's attribution. Norm projections,
boundedness, compact images, Bochner integrals and finite-product
continuity retain the pinned Lean/Mathlib original contributors'
attribution through the explicit imports, including Johannes Holzl,
Jeremy Avigad, Robert Y. Lewis, Mario Carneiro, Yael Dillies, Zhouhang
Zhou, Sebastien Gouezel and Remy Degenne. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology

namespace RicciVerification.HeisenbergDirectionDefectContinuity
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxContainment HeisenbergTileRightActionLimits
open HeisenbergVaryingMapL1 HeisenbergLocalL1Translations
open TriangleDefectStability HeisenbergTranslatedDefectLimits
open HeisenbergSymmetricFlow HeisenbergBalancedFlowApproximation

abbrev TranslationTriple (m : ℕ) :=
  CoordinateSpace m×(CoordinateSpace m×CoordinateSpace m)

theorem coordinateRightTranslations_common_box {m : ℕ}
    (bs : ℕ→CoordinateSpace m) (b : CoordinateSpace m)
    (hb : Tendsto bs atTop (𝓝 b)) (H : ℕ) :
    ∃K : ℕ,1≤K ∧
      (∀j,MapsTo (coordinateRightTranslation (bs j))
        (coordinateBox m H) (coordinateBox m K)) ∧
      MapsTo (coordinateRightTranslation b) (coordinateBox m H) (coordinateBox m K) := by
  let D : ℕ→ℝ := fun j => (1+(m : ℝ)*(H : ℝ))*dist (bs j) b
  have hdist := tendsto_iff_dist_tendsto_zero.mp hb
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D,mul_zero] using tendsto_const_nhds.mul hdist
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto D hD).exists_norm_le
  have hDle (j : ℕ) : D j≤R := by
    have h := hR (D j) (Set.mem_range_self j)
    exact (le_abs_self (D j)).trans (by simpa only [Real.norm_eq_abs] using h)
  obtain ⟨R0,hR0⟩ :=
    ((isCompact_coordinateBox m H).image
      (contDiff_coordinateRightTranslation b).continuous).isBounded.exists_norm_le
  have hfixed (x : CoordinateSpace m) (hx : x∈coordinateBox m H) :
      ‖coordinateRightTranslation b x‖≤R0 :=
    hR0 _ ⟨x,hx,rfl⟩
  obtain ⟨K,hKlarge⟩ := exists_nat_ge (max (R+R0) (max R0 1))
  have hKreal : (1 : ℝ)≤(K : ℝ) :=
    (le_max_right R0 1).trans ((le_max_right (R+R0) (max R0 1)).trans hKlarge)
  have hK : 1≤K := by exact_mod_cast hKreal
  have hKsum : R+R0≤(K : ℝ) :=
    (le_max_left (R+R0) (max R0 1)).trans hKlarge
  have hKfixed : R0≤(K : ℝ) :=
    (le_max_left R0 1).trans ((le_max_right (R+R0) (max R0 1)).trans hKlarge)
  refine ⟨K,hK,?_,?_⟩
  · intro j x hx
    apply norm_le_mem_coordinateBox hK
    have hparam := coordinateRightTranslation_parameter_dist_le (bs j) b x hx
    have hn :
        ‖coordinateRightTranslation (bs j) x‖≤
          dist (coordinateRightTranslation (bs j) x) (coordinateRightTranslation b x)+
            ‖coordinateRightTranslation b x‖ := by
      calc
        _=‖(coordinateRightTranslation (bs j) x-coordinateRightTranslation b x)+
            coordinateRightTranslation b x‖ := by congr 1; abel
        _≤_ := by
          simpa only [dist_eq_norm] using
            (norm_add_le (coordinateRightTranslation (bs j) x-coordinateRightTranslation b x)
              (coordinateRightTranslation b x))
    exact hn.trans ((add_le_add (hparam.trans (hDle j)) (hfixed x hx)).trans hKsum)
  · intro x hx
    exact norm_le_mem_coordinateBox hK (coordinateRightTranslation b x)
      ((hfixed x hx).trans hKfixed)

theorem tendsto_localL1_right_parameter {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (bs : ℕ→CoordinateSpace m) (b : CoordinateSpace m)
    (hb : Tendsto bs atTop (𝓝 b)) :
    ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖f (coordinateRightTranslation (bs j) x)-f (coordinateRightTranslation b x)‖ ∂volume)
      atTop (𝓝 0) := by
  have hcontain : ∀H : ℕ,∃K : ℕ,
      (∀j,MapsTo (coordinateRightTranslation (bs j))
        (coordinateBox m H) (coordinateBox m K)) ∧
      MapsTo (coordinateRightTranslation b) (coordinateBox m H) (coordinateBox m K) := by
    intro H
    obtain ⟨K,_hK,hseq,hlim⟩ := coordinateRightTranslations_common_box bs b hb H
    exact ⟨K,hseq,hlim⟩
  exact tendsto_comp_locally_integrable_all_boxes
    (fun j => coordinateRightTranslation (bs j)) (coordinateRightTranslation b)
    (fun j => coordinateRightTranslation_measurePreserving (bs j))
    (coordinateRightTranslation_measurePreserving b) hcontain
    (fun H => uniform_coordinateRightTranslation_on_box bs b hb H) f hf

def translatedDefectIntegral {m : ℕ} (f : CoordinateSpace m→ℝ) (H : ℕ)
    (b : TranslationTriple m) : ℝ :=
  ∫x in coordinateBox m H,triangleDefect
    (f (coordinateRightTranslation b.1 x))
    (f (coordinateRightTranslation b.2.1 x))
    (f (coordinateRightTranslation b.2.2 x)) ∂volume

theorem integrableOn_translatedTriangleDefect {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) (b : TranslationTriple m) :
    IntegrableOn (fun x => triangleDefect
      (f (coordinateRightTranslation b.1 x))
      (f (coordinateRightTranslation b.2.1 x))
      (f (coordinateRightTranslation b.2.2 x)))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) :=
  integrable_triangleDefect (volume.restrict (coordinateBox m H)) _ _ _
    (locally_integrable_comp_right b.1 f hf H)
    (locally_integrable_comp_right b.2.1 f hf H)
    (locally_integrable_comp_right b.2.2 f hf H)

theorem translatedDefectIntegral_nonneg {m : ℕ}
    (f : CoordinateSpace m→ℝ) (H : ℕ) (b : TranslationTriple m) :
    0≤translatedDefectIntegral f H b :=
  integral_nonneg (fun x => triangleDefect_nonneg _ _ _)

theorem tendsto_translatedDefectIntegral {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) (bs : ℕ→TranslationTriple m) (b : TranslationTriple m)
    (hb : Tendsto bs atTop (𝓝 b)) :
    Tendsto (fun j => translatedDefectIntegral f H (bs j)) atTop
      (𝓝 (translatedDefectIntegral f H b)) := by
  have h0 : Tendsto (fun j => (bs j).1) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp hb
  have h1 : Tendsto (fun j => (bs j).2.1) atTop (𝓝 b.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto b).comp hb
  have h2 : Tendsto (fun j => (bs j).2.2) atTop (𝓝 b.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto b).comp hb
  exact tendsto_integral_triangleDefect
    (volume.restrict (coordinateBox m H) : Measure (CoordinateSpace m)) atTop
    (fun j x => f (coordinateRightTranslation (bs j).1 x))
    (fun j x => f (coordinateRightTranslation (bs j).2.1 x))
    (fun j x => f (coordinateRightTranslation (bs j).2.2 x))
    (fun x => f (coordinateRightTranslation b.1 x))
    (fun x => f (coordinateRightTranslation b.2.1 x))
    (fun x => f (coordinateRightTranslation b.2.2 x))
    (fun j => locally_integrable_comp_right (bs j).1 f hf H)
    (fun j => locally_integrable_comp_right (bs j).2.1 f hf H)
    (fun j => locally_integrable_comp_right (bs j).2.2 f hf H)
    (locally_integrable_comp_right b.1 f hf H)
    (locally_integrable_comp_right b.2.1 f hf H)
    (locally_integrable_comp_right b.2.2 f hf H)
    (tendsto_localL1_right_parameter f hf (fun j => (bs j).1) b.1 h0 H)
    (tendsto_localL1_right_parameter f hf (fun j => (bs j).2.1) b.2.1 h1 H)
    (tendsto_localL1_right_parameter f hf (fun j => (bs j).2.2) b.2.2 h2 H)

theorem continuous_translatedDefectIntegral {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) : Continuous (translatedDefectIntegral f H) := by
  apply continuous_iff_seqContinuous.mpr
  intro bs b hb
  exact tendsto_translatedDefectIntegral f hf H bs b hb

def horizontalParameters {m : ℕ}
    (p : HorizontalSpace m×(ℝ×(ℝ×ℝ))) : TranslationTriple m :=
  (pointEquiv m (horizontalExp (p.2.1 • p.1)),
    (pointEquiv m (horizontalExp (p.2.2.1 • p.1)),
      pointEquiv m (horizontalExp (p.2.2.2 • p.1))))

theorem continuous_horizontalParameters (m : ℕ) :
    Continuous (horizontalParameters : HorizontalSpace m×(ℝ×(ℝ×ℝ))→TranslationTriple m) := by
  have h0 : Continuous (fun p : HorizontalSpace m×(ℝ×(ℝ×ℝ)) => p.2.1 • p.1) := by
    fun_prop
  have h1 : Continuous (fun p : HorizontalSpace m×(ℝ×(ℝ×ℝ)) => p.2.2.1 • p.1) := by
    fun_prop
  have h2 : Continuous (fun p : HorizontalSpace m×(ℝ×(ℝ×ℝ)) => p.2.2.2 • p.1) := by
    fun_prop
  exact ((continuous_coordinateHorizontalExp m).comp h0).prodMk
    (((continuous_coordinateHorizontalExp m).comp h1).prodMk
      ((continuous_coordinateHorizontalExp m).comp h2))

def horizontalDefectIntegral {m : ℕ} (f : CoordinateSpace m→ℝ)
    (H : ℕ) (v : HorizontalSpace m) (t : ℝ×(ℝ×ℝ)) : ℝ :=
  translatedDefectIntegral f H (horizontalParameters (v,t))

theorem horizontalDefectIntegral_apply {m : ℕ} (f : CoordinateSpace m→ℝ)
    (H : ℕ) (v : HorizontalSpace m) (t : ℝ×(ℝ×ℝ)) :
    horizontalDefectIntegral f H v t=
      ∫x in coordinateBox m H,triangleDefect
        (f (coordinateRightFlow v t.1 x))
        (f (coordinateRightFlow v t.2.1 x))
        (f (coordinateRightFlow v t.2.2 x)) ∂volume := rfl

theorem continuous_horizontalDefectIntegral {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) :
    Continuous (fun p : HorizontalSpace m×(ℝ×(ℝ×ℝ)) =>
      horizontalDefectIntegral f H p.1 p.2) :=
  (continuous_translatedDefectIntegral f hf H).comp (continuous_horizontalParameters m)

theorem continuous_directionDefectIntegral {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) (t0 t1 t2 : ℝ) :
    Continuous (fun v : HorizontalSpace m =>
      horizontalDefectIntegral f H v (t0,(t1,t2))) :=
  (continuous_horizontalDefectIntegral f hf H).comp (continuous_id.prodMk continuous_const)

theorem continuous_timeDefectIntegral {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (H : ℕ) (v : HorizontalSpace m) :
    Continuous (fun t : ℝ×(ℝ×ℝ) => horizontalDefectIntegral f H v t) :=
  (continuous_horizontalDefectIntegral f hf H).comp (continuous_const.prodMk continuous_id)

end
end RicciVerification.HeisenbergDirectionDefectContinuity

#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.TranslationTriple
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.coordinateRightTranslations_common_box
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.tendsto_localL1_right_parameter
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.translatedDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.integrableOn_translatedTriangleDefect
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.translatedDefectIntegral_nonneg
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.tendsto_translatedDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.continuous_translatedDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.horizontalParameters
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.continuous_horizontalParameters
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.horizontalDefectIntegral_apply
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.continuous_horizontalDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.continuous_directionDefectIntegral
#print axioms RicciVerification.HeisenbergDirectionDefectContinuity.continuous_timeDefectIntegral