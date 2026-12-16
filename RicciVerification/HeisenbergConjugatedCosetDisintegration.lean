module

public import RicciVerification.HeisenbergStandardCosetDisintegration
public import RicciVerification.HeisenbergSymplecticFrame
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Zero-defect disintegration on actual symplectically conjugated H3 cosets

SPDX-License-Identifier: Apache-2.0

Author: Codex AI agent lean_reuse_review. This is one exclusively authorized NEW
unexecuted source draft. The author previously participated in source/reuse
reviews, CK contact/incidence research and the separately credited transverse,
incidence, local-band and planar-band drafts, and authored the actual given-
symplectic-lift and frame-extension modules used here. The author is excluded
from independent complete-body review and independent derivation credit for
these new bodies. No Lean, native command, SSH, native log, helper, kernel or
Comparator was executed by the author. Primary elaboration fixes/checks are
separate.

The supplied A is an ACTUAL horizontal continuous linear equivalence preserving
the owned alternatingPairing. Its actual nonsymmetric-coordinate lift is
  coordinateLift A = fromSymmetric o (A x id) o toSymmetric,
with raw central correction
  z + (horizontalPairing(A h) - horizontalPairing(h))/2.
The pointwise right-flow covariance gives an EXACT lineDefect pullback identity.
For EACH fixed direction and real ordered triple, the all-box zero premise is
first converted to an ambient AE zero statement, and only then pulled back by
the actual quasi-measure-preserving lift. Restriction to ANY coordinate box and
canonical AE integral equality gives zero defect integral there. Neither exact
volume preservation nor any assertion that a box maps into a particular box
is assumed or used.

The standard-coset theorem is applied to the actual measurable preimage cut
coordinateLift A preimage E. It constructs ONE AE set of offsets on which ALL
rank-one directions, ALL natural slice boxes and ALL real strictly ordered
time triples have zero spatial defect. Slice measurability is proved for EVERY
offset. The actual conjugated map is coordinateLift A (standardCoset a p);
actual left-coset multiplication and right-flow identities are retained.

The final existence theorem derives A from any u,v with nonzero actual pairing.
It records A(X0)=u, A(Y0)=pairing(u,v)^(-1) smul v and
A(pairing(u,v) smul Y0)=v, as well as the actual embedded-direction formula.
That ONE frame is chosen BEFORE all measurable cuts E. For each fixed frame and
cut, the offset qualification remains AE. No common AE-offset set over all
uncountably many frames/cuts, no assertion for every fixed exceptional coset,
no slice classification, phase coverage, corona theorem or Naor--Young is
assumed or asserted.

Owned source reuse retains the original AI/primary provenance in
HeisenbergStandardCosetDisintegration (source_inventory draft plus primary
elaboration fixes), HeisenbergHorizontalLineNoAlternation (primary assembly),
HeisenbergDirectionDefectContinuity and the actual coordinate/group/measure
suppliers. The three direct mathematical supplier files were read at SHA256:
* HeisenbergStandardCosetDisintegration:
  e2d3df15d308987f3a607a19da95b49568f8c46ec387ef862604384f6d5a35b2;
* HeisenbergSymplecticLift:
  ac527a27ab291587ce0c17b7a71cf69cd29080f3c4542f6372fce45f372c20ce;
* HeisenbergSymplecticFrame:
  6c1c70958b4ffbf88dc9173138cd42f4c316aa74388af1a0c0157ab1ee256b6e.
These source bindings do not claim independent native validation.

The frame theorem reuses TauCeti/LinearAlgebra/BilinearForm/SymplecticBasis.lean
at pinned TauCeti c7c4564a2d2b8569c6b0b754ab2de02515355909, retaining
Copyright (c) 2026 The Tau Ceti contributors, Authors: The Tau Ceti contributors,
Apache 2.0. Its exact hyperbolic-pair extension and the Matrix.J sign convention
are recorded and proved in HeisenbergSymplecticFrame, not assumed here.
Canonical QuasiMeasurePreserving.ae and ae_restrict_of_ae retain Johannes
Hoelzl and Mario Carneiro's 2017 Apache 2.0 notices; integral_congr_ae retains
Zhouhang Zhou, Yury Kudryashov, Sebastien Gouezel and Remy Degenne's 2019
notice. All pinned Lean/Mathlib/Tau Ceti authorship and licenses remain in their
original sources. The exact declaration-matched axiom requests below are for
the primary checker; this source-only authorship is not a transitive audit.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciVerification.HeisenbergConjugatedCosetDisintegration
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates
  HeisenbergSymmetricFlow HeisenbergCoordinateBoxes
  HeisenbergDirectionDefectContinuity HeisenbergHorizontalLineNoAlternation
  HeisenbergStandardCosetDisintegration HeisenbergSymplecticLift
  HeisenbergSymplecticFrame
attribute [local instance] Classical.propDecidable

/-- The actual preimage cut, on the SAME ordinary coordinate space. -/
def liftedCut {m : ℕ} (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (E : Set (CoordinateSpace m)) : Set (CoordinateSpace m) :=
  coordinateLift A ⁻¹' E

theorem measurableSet_liftedCut {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) :
    MeasurableSet (liftedCut A E) :=
  hE.preimage (measurable_coordinateLift A)

theorem indicator_liftedCut_flow {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace m)) (v : HorizontalSpace m)
    (t : ℝ) (p : CoordinateSpace m) :
    (liftedCut A E).indicator (fun _ : CoordinateSpace m => (1 : ℝ))
        (coordinateRightFlow v t p)=
      E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))
        (coordinateRightFlow (A v) t (coordinateLift A p)) := by
  simp only [Set.indicator_apply,liftedCut,Set.mem_preimage,coordinateLift_rightFlow A hA]

/-- Exact pointwise pullback, before any AE or integral statement. -/
theorem lineDefect_liftedCut {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace m)) (v : HorizontalSpace m)
    (t : TimeTriple) (p : CoordinateSpace m) :
    lineDefect (liftedCut A E) v t p=
      lineDefect E (A v) t (coordinateLift A p) := by
  simp only [lineDefect,indicator_liftedCut_flow A hA E]

/-- Fix v and t BEFORE pulling back an ambient null exception. No direction
subspace is evaluated in a joint-AE direction theorem. -/
theorem ae_lineDefect_liftedCut_zero {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E)
    (v : HorizontalSpace m) (t : TimeTriple)
    (hz : ∀H : ℕ,horizontalDefectIntegral
      (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H (A v) t=0) :
    ∀ᵐ p : CoordinateSpace m ∂volume,lineDefect (liftedCut A E) v t p=0 := by
  have hbase : ∀ᵐ q : CoordinateSpace m ∂volume,lineDefect E (A v) t q=0 :=
    ae_lineDefect_zero_of_box_integrals_zero E hE (A v) t hz
  have hpull : ∀ᵐ p : CoordinateSpace m ∂volume,
      lineDefect E (A v) t (coordinateLift A p)=0 :=
    (coordinateLift_quasiMeasurePreserving A).ae hbase
  filter_upwards [hpull] with p hp
  exact (lineDefect_liftedCut A hA E v t p).trans hp

/-- Global AE zero is restricted to the requested ACTUAL box; no Jacobian
normalization or box-distortion premise occurs in this argument. -/
theorem horizontalDefectIntegral_liftedCut_eq_zero {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E)
    (H : ℕ) (v : HorizontalSpace m) (t : TimeTriple)
    (hz : ∀J : ℕ,horizontalDefectIntegral
      (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) J (A v) t=0) :
    horizontalDefectIntegral
      ((liftedCut A E).indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0 := by
  have hb : ∀ᵐ p : CoordinateSpace m ∂volume.restrict (coordinateBox m H),
      lineDefect (liftedCut A E) v t p=0 :=
    ae_restrict_of_ae (ae_lineDefect_liftedCut_zero A hA E hE v t hz)
  change (∫p in coordinateBox m H,lineDefect (liftedCut A E) v t p ∂volume)=0
  calc
    _=∫_p in coordinateBox m H,(0 : ℝ) ∂volume := integral_congr_ae hb
    _=0 := by simp

theorem all_zero_defects_liftedCut {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace m)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral
          (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0) :
    ∀(v : HorizontalSpace m)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral
          ((liftedCut A E).indicator (fun _ : CoordinateSpace m => (1 : ℝ))) H v t=0 := by
  intro v H t h01 h12
  exact horizontalDefectIntegral_liftedCut_eq_zero A hA E hE H v t
    (fun J => hzero (A v) J t h01 h12)

/-- The actual fixed-frame image of the standard LEFT coset. -/
def conjugatedCoset (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (a : HorizontalSpace 1) (p : CoordinateSpace 1) : CoordinateSpace 2 :=
  coordinateLift A (standardCoset a p)

theorem measurable_conjugatedCoset
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (a : HorizontalSpace 1) :
    Measurable (conjugatedCoset A a) :=
  (measurable_coordinateLift A).comp (measurable_standardCoset a)

theorem conjugatedCoset_left_product
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (hA : PreservesAlternating A)
    (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    conjugatedCoset A a p=
      coordinateMul (conjugatedCoset A a 0) (conjugatedCoset A 0 p) := by
  unfold conjugatedCoset
  rw [standardCoset_left_product,coordinateLift_mul A hA]

theorem conjugatedCoset_injective
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (a : HorizontalSpace 1) :
    Function.Injective (conjugatedCoset A a) := by
  intro p q h
  have h0 : standardCoset a p=standardCoset a q := by
    apply (coordinateLiftHomeomorph A).injective
    exact h
  have h1 : (a,p)=(a,q) := cosetCoordinates.injective h0
  exact congrArg Prod.snd h1

theorem conjugatedCoset_flow
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (hA : PreservesAlternating A)
    (a : HorizontalSpace 1) (v : HorizontalSpace 1) (t : ℝ) (p : CoordinateSpace 1) :
    conjugatedCoset A a (coordinateRightFlow v t p)=
      coordinateRightFlow (A (embedHorizontal v)) t (conjugatedCoset A a p) := by
  unfold conjugatedCoset
  rw [standardCoset_flow,coordinateLift_rightFlow A hA]

/-- Literally the actual pulled-back slice {p | lift A (standardCoset a p) in E}. -/
def conjugatedSliceCut (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1) : Set (CoordinateSpace 1) :=
  {p | coordinateLift A (standardCoset a p)∈E}

theorem conjugatedSliceCut_eq_sliceCut
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1) :
    conjugatedSliceCut A E a=sliceCut (liftedCut A E) a := rfl

theorem measurableSet_conjugatedSliceCut
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E) (a : HorizontalSpace 1) :
    MeasurableSet (conjugatedSliceCut A E a) :=
  hE.preimage (measurable_conjugatedCoset A a)

/-- ONE AE-offset conclusion, containing ALL rank-one directions, boxes and
ordered time triples. A is fixed before this exceptional set is constructed. -/
theorem ae_conjugated_coset_all_zero_defects
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (hA : PreservesAlternating A)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral
          (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0) :
    ∀ᵐ a : HorizontalSpace 1 ∂volume,
      MeasurableSet (conjugatedSliceCut A E a) ∧
        ∀(H : ℕ)(v : HorizontalSpace 1)(t : TimeTriple),
          t.1<t.2.1 → t.2.1<t.2.2 →
            horizontalDefectIntegral
              ((conjugatedSliceCut A E a).indicator
                (fun _ : CoordinateSpace 1 => (1 : ℝ))) H v t=0 := by
  have hs := ae_standard_coset_all_zero_defects
    (liftedCut A E) (measurableSet_liftedCut A E hE)
    (all_zero_defects_liftedCut A hA E hE hzero)
  filter_upwards [hs] with a ha
  refine ⟨measurableSet_conjugatedSliceCut A E hE a,?_⟩
  intro H v t h01 h12
  simpa only [conjugatedSliceCut_eq_sliceCut] using ha.2 H v t h01 h12

/-- Check the actual embedded rank-one direction against the frame convention. -/
theorem embedHorizontal_eq_first_plane (w : HorizontalSpace 1) :
    embedHorizontal w=
      (w.1 0) • canonicalX 0+(w.2 0) • canonicalY 0 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [embedHorizontal,canonicalX,canonicalY]
  · funext i
    fin_cases i <;> simp [embedHorizontal,canonicalX,canonicalY]

theorem frame_image_embedHorizontal
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (u v : HorizontalSpace 2)
    (hX : A (canonicalX 0)=u) (hY : A (canonicalY 0)=v)
    (w : HorizontalSpace 1) :
    A (embedHorizontal w)=(w.1 0) • u+(w.2 0) • v := by
  rw [embedHorizontal_eq_first_plane,map_add,map_smul,map_smul,hX,hY]

/-- The actual normalized frame is derived BEFORE all cuts. For each fixed cut
its SAME AE-offset set works for every rank-one direction/time/box. -/
theorem exists_frame_with_coset_disintegration
    (u v : HorizontalSpace 2) (huv : alternatingPairing u v≠0) :
    ∃A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2,
      PreservesAlternating A ∧ A (canonicalX 0)=u ∧
        A (canonicalY 0)=(alternatingPairing u v)⁻¹ • v ∧
        A (alternatingPairing u v • canonicalY 0)=v ∧
        (∀w : HorizontalSpace 1,A (embedHorizontal w)=
          (w.1 0) • u+(w.2 0) • ((alternatingPairing u v)⁻¹ • v)) ∧
        ∀(E : Set (CoordinateSpace 2)),MeasurableSet E →
          (∀(d : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
            t.1<t.2.1 → t.2.1<t.2.2 →
              horizontalDefectIntegral
                (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H d t=0) →
          ∀ᵐ a : HorizontalSpace 1 ∂volume,
            MeasurableSet (conjugatedSliceCut A E a) ∧
              ∀(H : ℕ)(w : HorizontalSpace 1)(t : TimeTriple),
                t.1<t.2.1 → t.2.1<t.2.2 →
                  horizontalDefectIntegral
                    ((conjugatedSliceCut A E a).indicator
                      (fun _ : CoordinateSpace 1 => (1 : ℝ))) H w t=0 := by
  obtain ⟨A,hA,hX,hY,hOriginal⟩ := exists_symplectic_frame_of_pairing_ne_zero u v huv
  refine ⟨A,hA,hX,hY,hOriginal,?_,?_⟩
  · intro w
    exact frame_image_embedHorizontal A u ((alternatingPairing u v)⁻¹ • v) hX hY w
  · intro E hE hzero
    exact ae_conjugated_coset_all_zero_defects A hA E hE hzero

end
end RicciVerification.HeisenbergConjugatedCosetDisintegration
end

#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.liftedCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.measurableSet_liftedCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.indicator_liftedCut_flow
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.lineDefect_liftedCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.ae_lineDefect_liftedCut_zero
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.horizontalDefectIntegral_liftedCut_eq_zero
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.all_zero_defects_liftedCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedCoset
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.measurable_conjugatedCoset
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedCoset_left_product
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedCoset_injective
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedCoset_flow
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedSliceCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.conjugatedSliceCut_eq_sliceCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.measurableSet_conjugatedSliceCut
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.ae_conjugated_coset_all_zero_defects
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.embedHorizontal_eq_first_plane
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.frame_image_embedHorizontal
#print axioms RicciVerification.HeisenbergConjugatedCosetDisintegration.exists_frame_with_coset_disintegration

