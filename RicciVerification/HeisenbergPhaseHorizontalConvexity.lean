module

public import RicciVerification.HeisenbergHorizontalLineNoAlternation
public import RicciVerification.HeisenbergPointedLineGoodFlags
public import RicciVerification.EssentialPhaseTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Horizontal segment closure of the ACTUAL essential phases.

Author: source_inventory AI, in an explicitly authorized author role.
The author previously planned/reviewed upstream coordinate and CK suppliers
and authored the separate real-line, phase-transport, X-chart and pointed-flag
drafts. This author is excluded from independent reviews of this new body.
No Lean, SSH, native proof checks, native logs or Comparator were run here.

For a fixed actual horizontal direction v, measurable E and vanishing
ordered-time spatial defects on EVERY coordinate box, both actual ambient
essential phases are closed under the actual flow segment from p to
coordinateRightFlow v 1 p. The endpoints s=0 and s=1 are handled separately.

The strict-interior proof constructs open null-error endpoint neighborhoods
U and W. Their inverse-flow intersection is an open neighborhood of the
intermediate point. Fixed-flow measure preservation pulls back both endpoint
null errors and the actual zero-defect AE statement. Binary endpoint values
then force the intermediate value, so this neighborhood has null difference
from E. The local support characterization gives actual essential membership.
No AE statement is evaluated at an individual fixed start point.

Complement invariance of the actual binary triangle defect is proved here,
so the second phase needs no new zero-defect or phase-coverage assumption.
The final wrapper quantifies over all actual directions only when packaging
horizontal segment convexity of both phases. It does not prove ordinary
coordinate convexity, ambient phase coverage, an open two-leg region,
multidimensional halfspace classification, a corona theorem or the NY bound.

Root's horizontal-line module supplies actual all-box-to-AE zero defects.
The separately attributed pointed-flags and phase-transport modules supply
only the actual flow algebra/MP and local null-neighborhood interfaces used
here; their broader classification/flag conclusions are not used in this
argument. The mathematical_review coordinate/flow draft credits are retained.
Canonical measure-preserving and AE/topology infrastructure retains its
pinned Mathlib Apache2 attribution, including Yury Kudryashov. NormNum/Core
retains Mario Carneiro's attribution; Ring/Basic retains Mario Carneiro's,
Aurelien Saue's and Anne Baanen's attribution. Their import shims are not
claimed to have separate leading author notices. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciVerification.HeisenbergPhaseHorizontalConvexity
noncomputable section
open EssentialPhase EssentialPhaseTransport
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes HeisenbergSymmetricFlow
open HeisenbergHorizontalLineNoAlternation HeisenbergDirectionDefectContinuity
open HeisenbergPointedLineGoodFlags TriangleDefectStability

/-- Continuity of the actual fixed-direction, fixed-time right flow. -/
theorem continuous_fixed_coordinateRightFlow {m : ℕ} (v : HorizontalSpace m) (t : ℝ) :
    Continuous (coordinateRightFlow v t) := by
  have hc : Continuous (fun x : CoordinateSpace m => ((v,t),x)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_joint_coordinateRightFlow m).comp hc

/-- Complementing a binary cut preserves its actual triangle defect. -/
theorem lineDefect_compl {m : ℕ} (E : Set (CoordinateSpace m))
    (v : HorizontalSpace m) (t : ℝ×(ℝ×ℝ)) (x : CoordinateSpace m) :
    lineDefect Eᶜ v t x=lineDefect E v t x := by
  classical
  by_cases h0 : coordinateRightFlow v t.1 x∈E <;>
    by_cases h1 : coordinateRightFlow v t.2.1 x∈E <;>
    by_cases h2 : coordinateRightFlow v t.2.2 x∈E <;>
    norm_num [lineDefect,triangleDefect,Set.indicator_apply,h0,h1,h2]

/-- The same complement identity for every actual spatial box integral. -/
theorem horizontalDefectIntegral_compl {m : ℕ} (E : Set (CoordinateSpace m))
    (H : ℕ) (v : HorizontalSpace m) (t : ℝ×(ℝ×ℝ)) :
    horizontalDefectIntegral ((Eᶜ).indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=
      horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t := by
  change (∫x in coordinateBox m H,lineDefect Eᶜ v t x ∂volume)=
    ∫x in coordinateBox m H,lineDefect E v t x ∂volume
  exact integral_congr_ae (Eventually.of_forall (fun x => lineDefect_compl E v t x))

/-- Strictly intermediate points of an actual flow segment lie in the actual
essential phase. Only the displayed fixed-direction zero defects are assumed. -/
theorem phaseInterior_flow_strict_segment {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ)(t : ℝ×(ℝ×ℝ)),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0)
    (p : CoordinateSpace m) (s : ℝ)
    (hp : p∈phaseInterior (volume : Measure (CoordinateSpace m)) E)
    (hq : coordinateRightFlow v 1 p∈phaseInterior (volume : Measure (CoordinateSpace m)) E)
    (hs0 : 0<s) (hs1 : s<1) :
    coordinateRightFlow v s p∈phaseInterior (volume : Measure (CoordinateSpace m)) E := by
  classical
  obtain ⟨U,hUo,hpU,hU⟩ :=
    (mem_phaseInterior_iff_exists_open_sdiff_null
      (volume : Measure (CoordinateSpace m)) E p).mp hp
  obtain ⟨W,hWo,hqW,hW⟩ :=
    (mem_phaseInterior_iff_exists_open_sdiff_null
      (volume : Measure (CoordinateSpace m)) E (coordinateRightFlow v 1 p)).mp hq
  let N : Set (CoordinateSpace m) :=
    {y | coordinateRightFlow v (-s) y∈U ∧ coordinateRightFlow v (1-s) y∈W}
  have hNo : IsOpen N :=
    (hUo.preimage (continuous_fixed_coordinateRightFlow v (-s))).inter
      (hWo.preimage (continuous_fixed_coordinateRightFlow v (1-s)))
  have hpoint : coordinateRightFlow v s p∈N := by
    constructor
    · simpa only [coordinateRightFlow_add,neg_add_cancel,coordinateRightFlow_zero] using hpU
    · simpa only [coordinateRightFlow_add,sub_add_cancel] using hqW
  have hUae : ∀ᵐ x : CoordinateSpace m ∂volume,x∈U→x∈E := by
    apply ae_iff.mpr
    have heq : {x : CoordinateSpace m | ¬(x∈U→x∈E)}=U\E := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_sdiff,not_imp]
    rw [heq]
    exact hU
  have hWae : ∀ᵐ x : CoordinateSpace m ∂volume,x∈W→x∈E := by
    apply ae_iff.mpr
    have heq : {x : CoordinateSpace m | ¬(x∈W→x∈E)}=W\E := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_sdiff,not_imp]
    rw [heq]
    exact hW
  have hback : ∀ᵐ y : CoordinateSpace m ∂volume,
      coordinateRightFlow v (-s) y∈U→coordinateRightFlow v (-s) y∈E :=
    ae_comp_of_measurePreserving (coordinateRightFlow_measurePreserving v (-s)) hUae
  have hfront : ∀ᵐ y : CoordinateSpace m ∂volume,
      coordinateRightFlow v (1-s) y∈W→coordinateRightFlow v (1-s) y∈E :=
    ae_comp_of_measurePreserving (coordinateRightFlow_measurePreserving v (1-s)) hWae
  have hdef0 : ∀ᵐ x : CoordinateSpace m ∂volume,lineDefect E v (0,(s,1)) x=0 :=
    ae_lineDefect_zero_of_box_integrals_zero E hE v (0,(s,1))
      (fun H => hz H (0,(s,1)) hs0 hs1)
  have hdef : ∀ᵐ y : CoordinateSpace m ∂volume,
      lineDefect E v (0,(s,1)) (coordinateRightFlow v (-s) y)=0 :=
    ae_comp_of_measurePreserving (coordinateRightFlow_measurePreserving v (-s)) hdef0
  have hNae : ∀ᵐ y : CoordinateSpace m ∂volume,y∈N→y∈E := by
    filter_upwards [hback,hfront,hdef] with y hyBack hyFront hyDef
    intro hyN
    have hb : coordinateRightFlow v (-s) y∈E := hyBack hyN.1
    have hf : coordinateRightFlow v (1-s) y∈E := hyFront hyN.2
    have hmid : coordinateRightFlow v s (coordinateRightFlow v (-s) y)=y := by
      rw [coordinateRightFlow_add,add_neg_cancel,coordinateRightFlow_zero]
    have hlast : coordinateRightFlow v 1 (coordinateRightFlow v (-s) y)=
        coordinateRightFlow v (1-s) y := by
      rw [coordinateRightFlow_add]
      congr 1 <;> ring
    have hd : triangleDefect
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) (coordinateRightFlow v (-s) y))
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) y)
        (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) (coordinateRightFlow v (1-s) y))=0 := by
      simpa only [lineDefect,coordinateRightFlow_zero,hmid,hlast] using hyDef
    by_contra hyE
    norm_num [triangleDefect,Set.indicator_apply,hb,hyE,hf] at hd
  have hNnull : (volume : Measure (CoordinateSpace m)) (N\E)=0 := by
    have hh := ae_iff.mp hNae
    have heq : {y : CoordinateSpace m | ¬(y∈N→y∈E)}=N\E := by
      ext y
      simp only [Set.mem_setOf_eq,Set.mem_sdiff,not_imp]
    rw [heq] at hh
    exact hh
  exact (mem_phaseInterior_iff_exists_open_sdiff_null
    (volume : Measure (CoordinateSpace m)) E (coordinateRightFlow v s p)).mpr
      ⟨N,hNo,hpoint,hNnull⟩

/-- The closed segment includes both original essential-phase endpoints. -/
theorem phaseInterior_flow_segment {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ)(t : ℝ×(ℝ×ℝ)),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0)
    (p : CoordinateSpace m) (s : ℝ)
    (hp : p∈phaseInterior (volume : Measure (CoordinateSpace m)) E)
    (hq : coordinateRightFlow v 1 p∈phaseInterior (volume : Measure (CoordinateSpace m)) E)
    (hs : s∈Icc (0 : ℝ) 1) :
    coordinateRightFlow v s p∈phaseInterior (volume : Measure (CoordinateSpace m)) E := by
  rcases lt_or_eq_of_le hs.1 with hs0 | hs0
  · rcases lt_or_eq_of_le hs.2 with hs1 | hs1
    · exact phaseInterior_flow_strict_segment E hE v hz p s hp hq hs0 hs1
    · simpa only [hs1] using hq
  · have hzero : s=0 := hs0.symm
    simpa only [hzero,coordinateRightFlow_zero] using hp

/-- The complementary actual phase has the same closed horizontal segments,
using the proved complement-defect identity and no phase-coverage premise. -/
theorem phaseInterior_compl_flow_segment {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) (v : HorizontalSpace m)
    (hz : ∀(H : ℕ)(t : ℝ×(ℝ×ℝ)),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0)
    (p : CoordinateSpace m) (s : ℝ)
    (hp : p∈phaseInterior (volume : Measure (CoordinateSpace m)) (Eᶜ))
    (hq : coordinateRightFlow v 1 p∈phaseInterior (volume : Measure (CoordinateSpace m)) (Eᶜ))
    (hs : s∈Icc (0 : ℝ) 1) :
    coordinateRightFlow v s p∈phaseInterior (volume : Measure (CoordinateSpace m)) (Eᶜ) := by
  apply phaseInterior_flow_segment (Eᶜ) hE.compl v ?_ p s hp hq hs
  intro H t ht01 ht12
  rw [horizontalDefectIntegral_compl E H v t]
  exact hz H t ht01 ht12

/-- Segment convexity for the actual horizontal right-flow lines.
This definition is distinct from ordinary affine-coordinate convexity. -/
def HorizontalSegmentConvex {m : ℕ} (S : Set (CoordinateSpace m)) : Prop :=
  ∀(v : HorizontalSpace m)(p : CoordinateSpace m)(s : ℝ),
    p∈S→coordinateRightFlow v 1 p∈S→s∈Icc (0 : ℝ) 1→coordinateRightFlow v s p∈S

/-- Both actual essential phases are horizontally segment convex when the
explicit ordered-time zero-box-defect hypothesis holds in every direction. -/
theorem both_phaseInteriors_horizontalSegmentConvex {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E)
    (hz : ∀(v : HorizontalSpace m)(H : ℕ)(t : ℝ×(ℝ×ℝ)),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    HorizontalSegmentConvex (phaseInterior (volume : Measure (CoordinateSpace m)) E) ∧
      HorizontalSegmentConvex (phaseInterior (volume : Measure (CoordinateSpace m)) (Eᶜ)) := by
  constructor
  · intro v p s hp hq hs
    exact phaseInterior_flow_segment E hE v (hz v) p s hp hq hs
  · intro v p s hp hq hs
    exact phaseInterior_compl_flow_segment E hE v (hz v) p s hp hq hs

end
end RicciVerification.HeisenbergPhaseHorizontalConvexity

#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.continuous_fixed_coordinateRightFlow
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.lineDefect_compl
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.horizontalDefectIntegral_compl
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.phaseInterior_flow_strict_segment
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.phaseInterior_flow_segment
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.phaseInterior_compl_flow_segment
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.HorizontalSegmentConvex
#print axioms RicciVerification.HeisenbergPhaseHorizontalConvexity.both_phaseInteriors_horizontalSegmentConvex