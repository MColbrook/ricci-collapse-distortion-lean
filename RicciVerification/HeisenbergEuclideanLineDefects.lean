module

public import RicciVerification.H3ZeroDefectClassification
public import RicciVerification.HeisenbergConjugatedCosetDisintegration
public import RicciVerification.HeisenbergSymmetricMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary Euclidean-line no alternation for actual symmetric H5 cuts.

Author: source_inventory Codex AI, exclusively authorized to author this NEW
source-only bridge. The author participated in CK/coset research and authored
the separately credited H3 real/phase/classifier and standard-coset suppliers;
the author is excluded from independent review of these new bodies. No Lean,
SSH, native proof check, native log, kernel or Comparator was run here.

The primary Codex agent supplied the H5-to-H3-to-ordinary-line architecture.
Lean_reuse_review supplied the actual symplectic frame, raw lift, nonsingularity
and conjugated-coset disintegration. Mathematical_review/primary supplied the
actual coordinate identification, defect and group/measure interfaces.
Canonical product-Haar translations, measurable equivalences, AE/Fubini,
finite products and real polynomial APIs retain their pinned Mathlib Apache 2.0
notices and original contributors' credits in the imported sources, including
Floris van Doorn, Sebastien Gouezel, Johannes Hoelzl, Mario Carneiro,
Yury Kudryashov and the original finite-Pi/Bochner contributors.

The actual input is measurable RAW E in CoordinateSpace 2 and zero horizontal
box defects for EVERY horizontal direction, finite box and ordered real triple.
For EACH ordinary symmetric-coordinate W, a genuine symplectic frame is chosen
before AE basepoints. Nonzero horizontal W uses the explicit partner (-W.y,W.x)
and its positive actual alternating pairing; purely central W uses identity.

ONE AE set of offsets for that fixed frame has measurable H3 slices with ALL
horizontal slice defects zero. The actual H3 classifier gives an AE constant
or ordinary affine halfspace AFTER the local symmetric correction. No measurable
choice of a slice functional is needed: only the resulting measurable
fixed-direction/fixed-time defect predicate is passed through Fubini.

The actual symmetric coset coordinate is
  Psi_A(a,p)=(A(standardHorizontal(a,p.horizontal)),
              p.central-a.x0*a.y0/2).
Its covariance under p -> p+s*w is proved with the actual raw/symmetric lifts.
The offset correction is retained; raw output height is never substituted for
symmetric height. Psi is jointly measurable and has a TWO-WAY AE equivalence
proved from actual product symmetry, standard-coset MP, lift nonsingularity in
both directions and symmetric-coordinate MP. No exact volume preservation of
the general symplectic lift is assumed.

Measurability is proved BEFORE nested AE offsets/points are made product AE.
The transferred fixed-time ambient result is then made joint in real times
BEFORE commuting Fubini to obtain AE basepoint real-line no alternation.
All W, including zero and purely central W, are retained. No ambient phase
coverage/ordinary convexity, finite/global L1 assumption, exceptional fixed
coset assertion, CK classification in higher rank or NY conclusion is assumed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.HeisenbergEuclideanLineDefects
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates
  HeisenbergSymmetricMeasure HeisenbergSymplecticLift HeisenbergSymplecticFrame
  HeisenbergStandardCosetDisintegration HeisenbergConjugatedCosetDisintegration
  HeisenbergDirectionDefectContinuity HeisenbergHorizontalLineNoAlternation
  TriangleDefectStability
attribute [local instance] Classical.propDecidable

theorem coordinateVolumeHaar (m : ℕ) :
    IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (CoordinateVector m))
      (volume : Measure (CoordinateVector m))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (HorizontalSpace m))
    (volume : Measure ℝ)

def symCut {m : ℕ} (E : Set (CoordinateSpace m)) : Set (CoordinateSpace m) :=
  toSymmetric '' E

theorem symCut_eq_preimage {m : ℕ} (E : Set (CoordinateSpace m)) :
    symCut E=fromSymmetric ⁻¹' E := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change fromSymmetric (toSymmetric p)∈E
    rw [fromSymmetric_toSymmetric]
    exact hp
  · intro hq
    exact ⟨fromSymmetric q,hq,toSymmetric_fromSymmetric q⟩

theorem measurableSet_symCut {m : ℕ} (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) :
    MeasurableSet (symCut E) := by
  rw [symCut_eq_preimage]
  exact hE.preimage (contDiff_fromSymmetric m).continuous.measurable

def oldImage (S : Set (CoordinateSpace 1)) : Set H3TwoLeg.CoordinatePoint :=
  H3CoordinateIdentification.coordinateLinearEquiv '' S

theorem oldImage_eq_preimage (S : Set (CoordinateSpace 1)) :
    oldImage S=H3CoordinateIdentification.coordinateLinearEquiv.symm ⁻¹' S := by
  ext q
  constructor
  · rintro ⟨p,hp,he⟩
    change H3CoordinateIdentification.coordinateLinearEquiv.symm q∈S
    rw [←he,H3CoordinateIdentification.coordinateLinearEquiv.symm_apply_apply]
    exact hp
  · intro hq
    exact ⟨H3CoordinateIdentification.coordinateLinearEquiv.symm q,hq,
      H3CoordinateIdentification.coordinateLinearEquiv.apply_symm_apply q⟩

theorem measurableSet_oldImage (S : Set (CoordinateSpace 1)) (hS : MeasurableSet S) :
    MeasurableSet (oldImage S) := by
  rw [oldImage_eq_preimage]
  exact hS.preimage H3CoordinateIdentification.coordinateLinearEquiv.symm.continuous.measurable

theorem mem_oldImage_apply (S : Set (CoordinateSpace 1)) (p : CoordinateSpace 1) :
    H3CoordinateIdentification.coordinateLinearEquiv p∈oldImage S ↔ p∈S := by
  rw [oldImage_eq_preimage]
  change H3CoordinateIdentification.coordinateLinearEquiv.symm
    (H3CoordinateIdentification.coordinateLinearEquiv p)∈S ↔ p∈S
  rw [H3CoordinateIdentification.coordinateLinearEquiv.symm_apply_apply]

def toOldRaw (p : CoordinateSpace 1) : H3TwoLeg.CoordinatePoint :=
  H3CoordinateIdentification.coordinateLinearEquiv (fromSymmetric p)

theorem toOldRaw_measurePreserving :
    MeasurePreserving toOldRaw (volume : Measure (CoordinateSpace 1))
      (volume : Measure H3TwoLeg.CoordinatePoint) :=
  H3CoordinateIdentification.coordinateLinearEquiv_measurePreserving.comp
    (fromSymmetric_measurePreserving 1)

theorem oldSymmetric_toOldRaw (p : CoordinateSpace 1) :
    ((toOldRaw p).1,(toOldRaw p).2-(toOldRaw p).1.1*(toOldRaw p).1.2/2)=
      H3CoordinateIdentification.coordinateLinearEquiv p := by
  ext <;> simp only [toOldRaw,H3CoordinateIdentification.coordinateLinearEquiv_apply,
    fromSymmetric,horizontalPairing,Fin.sum_univ_one] <;> ring

theorem ae_symCut_of_oldImage_ae (S : Set (CoordinateSpace 1))
    (B : Set H3TwoLeg.CoordinatePoint)
    (h : oldImage S =ᵐ[(volume : Measure H3TwoLeg.CoordinatePoint)] B) :
    symCut S =ᵐ[(volume : Measure (CoordinateSpace 1))] toOldRaw ⁻¹' B := by
  have hpull := toOldRaw_measurePreserving.quasiMeasurePreserving.ae h
  filter_upwards [hpull] with p hp
  have hmem : toOldRaw p∈oldImage S ↔ p∈symCut S := by
    rw [symCut_eq_preimage]
    exact mem_oldImage_apply S (fromSymmetric p)
  exact hmem.symm.trans hp

/-- Actual H3 classifier instantiated on the actual old-coordinate image of
the slice; its output is transported to ordinary LOCAL symmetric coordinates. -/
theorem rankOne_symCut_classification (S : Set (CoordinateSpace 1)) (hS : MeasurableSet S)
    (hz : ∀(H : ℕ)(v : HorizontalSpace 1)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (S.indicator (fun _ : CoordinateSpace 1 => (1 : ℝ))) H v t=0) :
    symCut S =ᵐ[volume] (∅ : Set (CoordinateSpace 1)) ∨
      symCut S =ᵐ[volume] (univ : Set (CoordinateSpace 1)) ∨
        ∃(f : CoordinateSpace 1→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
          symCut S =ᵐ[volume] {p : CoordinateSpace 1 | c<f p} := by
  have hclass := H3ZeroDefectClassification.ae_empty_univ_or_raw_symmetric_halfspace
    (oldImage S) (measurableSet_oldImage S hS)
      (fun v H t h01 h12 => by
        simpa only [oldImage,Set.preimage_image_eq _ H3CoordinateIdentification.coordinateLinearEquiv.injective]
          using hz H v t h01 h12)
  rcases hclass with hEmpty | hFull | hHalf
  · left
    simpa only [Set.preimage_empty] using ae_symCut_of_oldImage_ae S ∅ hEmpty
  · right
    left
    simpa only [Set.preimage_univ] using ae_symCut_of_oldImage_ae S univ hFull
  · rcases hHalf with ⟨f,c,hf,h⟩
    let g : CoordinateSpace 1→L[ℝ]ℝ :=
      f.comp H3CoordinateIdentification.coordinateLinearEquiv.toContinuousLinearMap
    have hg : g≠0 := by
      intro he
      apply hf
      apply ContinuousLinearMap.ext
      intro q
      change f q=(0 : ℝ)
      have hq := congrArg (fun F : CoordinateSpace 1→L[ℝ]ℝ =>
        F (H3CoordinateIdentification.coordinateLinearEquiv.symm q)) he
      change f (H3CoordinateIdentification.coordinateLinearEquiv
        (H3CoordinateIdentification.coordinateLinearEquiv.symm q))=0 at hq
      simpa only [H3CoordinateIdentification.coordinateLinearEquiv.apply_symm_apply] using hq
    right
    right
    refine ⟨g,c,hg,?_⟩
    have hpull := ae_symCut_of_oldImage_ae S
      {q : H3TwoLeg.CoordinatePoint | c<f (q.1,q.2-q.1.1*q.1.2/2)} h
    filter_upwards [hpull] with p hp
    change (p∈symCut S ↔ c<f ((toOldRaw p).1,
      (toOldRaw p).2-(toOldRaw p).1.1*(toOldRaw p).1.2/2)) at hp
    rw [oldSymmetric_toOldRaw] at hp
    exact hp

def ordinarySection {m : ℕ} (S : Set (CoordinateSpace m)) (W q : CoordinateSpace m) : Set ℝ :=
  {s | q+s • W∈S}

def ordinaryDefect {m : ℕ} (S : Set (CoordinateSpace m)) (W : CoordinateSpace m)
    (t : TimeTriple) (q : CoordinateSpace m) : ℝ :=
  triangleDefect
    (S.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) (q+t.1 • W))
    (S.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) (q+t.2.1 • W))
    (S.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) (q+t.2.2 • W))

theorem measurableSet_ordinarySection {m : ℕ} (S : Set (CoordinateSpace m))
    (hS : MeasurableSet S) (W q : CoordinateSpace m) :
    MeasurableSet (ordinarySection S W q) :=
  hS.preimage (by fun_prop : Measurable (fun s : ℝ => q+s • W))

theorem measurable_joint_ordinaryDefect {m : ℕ} (S : Set (CoordinateSpace m))
    (hS : MeasurableSet S) (W : CoordinateSpace m) :
    Measurable (fun z : TimeTriple×CoordinateSpace m => ordinaryDefect S W z.1 z.2) := by
  have hf : Measurable (S.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) :=
    measurable_const.indicator hS
  have h0 : Continuous (fun z : TimeTriple×CoordinateSpace m => z.2+z.1.1 • W) := by fun_prop
  have h1 : Continuous (fun z : TimeTriple×CoordinateSpace m => z.2+z.1.2.1 • W) := by fun_prop
  have h2 : Continuous (fun z : TimeTriple×CoordinateSpace m => z.2+z.1.2.2 • W) := by fun_prop
  unfold ordinaryDefect triangleDefect
  exact (((hf.comp h0.measurable).sub (hf.comp h1.measurable)).norm.add
    ((hf.comp h1.measurable).sub (hf.comp h2.measurable)).norm).sub
      ((hf.comp h0.measurable).sub (hf.comp h2.measurable)).norm

theorem measurable_ordinaryDefect {m : ℕ} (S : Set (CoordinateSpace m))
    (hS : MeasurableSet S) (W : CoordinateSpace m) (t : TimeTriple) :
    Measurable (ordinaryDefect S W t) :=
  (measurable_joint_ordinaryDefect S hS W).comp (measurable_const.prodMk measurable_id)

theorem ae_ordinaryDefect_congr {m : ℕ} (S T : Set (CoordinateSpace m))
    (h : S =ᵐ[(volume : Measure (CoordinateSpace m))] T)
    (W : CoordinateSpace m) (t : TimeTriple) :
    ordinaryDefect S W t =ᵐ[volume] ordinaryDefect T W t := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) := coordinateVolumeHaar m
  have h0 := (measurePreserving_add_right (volume : Measure (CoordinateSpace m))
    (t.1 • W)).quasiMeasurePreserving.ae h
  have h1 := (measurePreserving_add_right (volume : Measure (CoordinateSpace m))
    (t.2.1 • W)).quasiMeasurePreserving.ae h
  have h2 := (measurePreserving_add_right (volume : Measure (CoordinateSpace m))
    (t.2.2 • W)).quasiMeasurePreserving.ae h
  filter_upwards [h0,h1,h2] with q hq0 hq1 hq2
  simp only [ordinaryDefect,Set.indicator_apply,hq0,hq1,hq2]

theorem ordinaryDefect_empty {m : ℕ} (W : CoordinateSpace m) (t : TimeTriple)
    (q : CoordinateSpace m) : ordinaryDefect (∅ : Set (CoordinateSpace m)) W t q=0 := by
  simp [ordinaryDefect,triangleDefect]

theorem ordinaryDefect_univ {m : ℕ} (W : CoordinateSpace m) (t : TimeTriple)
    (q : CoordinateSpace m) : ordinaryDefect (univ : Set (CoordinateSpace m)) W t q=0 := by
  simp [ordinaryDefect,triangleDefect]

theorem ordinaryDefect_halfspace {m : ℕ} (f : CoordinateSpace m→L[ℝ]ℝ) (c : ℝ)
    (W : CoordinateSpace m) (t : TimeTriple) (h01 : t.1<t.2.1) (h12 : t.2.1<t.2.2)
    (q : CoordinateSpace m) :
    ordinaryDefect {p : CoordinateSpace m | c<f p} W t q=0 := by
  rcases le_total (0 : ℝ) (f W) with hv | hv
  · have hm01 : f (q+t.1 • W)≤f (q+t.2.1 • W) := by
      simpa only [map_add,map_smul,smul_eq_mul,add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_right h01.le hv) (f q)
    have hm12 : f (q+t.2.1 • W)≤f (q+t.2.2 • W) := by
      simpa only [map_add,map_smul,smul_eq_mul,add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_right h12.le hv) (f q)
    by_cases h0 : c<f (q+t.1 • W) <;>
      by_cases h1 : c<f (q+t.2.1 • W) <;>
      by_cases h2 : c<f (q+t.2.2 • W) <;>
      norm_num only [ordinaryDefect,triangleDefect,Set.indicator_apply,Set.mem_setOf_eq,h0,h1,h2,ite_true,ite_false,Real.norm_eq_abs] <;>
      linarith only [h0,h1,h2,hm01,hm12]
  · have hm10 : f (q+t.2.1 • W)≤f (q+t.1 • W) := by
      simpa only [map_add,map_smul,smul_eq_mul,add_comm] using
        add_le_add_left (mul_le_mul_of_nonpos_right h01.le hv) (f q)
    have hm21 : f (q+t.2.2 • W)≤f (q+t.2.1 • W) := by
      simpa only [map_add,map_smul,smul_eq_mul,add_comm] using
        add_le_add_left (mul_le_mul_of_nonpos_right h12.le hv) (f q)
    by_cases h0 : c<f (q+t.1 • W) <;>
      by_cases h1 : c<f (q+t.2.1 • W) <;>
      by_cases h2 : c<f (q+t.2.2 • W) <;>
      norm_num only [ordinaryDefect,triangleDefect,Set.indicator_apply,Set.mem_setOf_eq,h0,h1,h2,ite_true,ite_false,Real.norm_eq_abs] <;>
      linarith only [h0,h1,h2,hm10,hm21]

theorem ae_rankOne_symCut_ordinaryDefect_zero
    (S : Set (CoordinateSpace 1)) (hS : MeasurableSet S)
    (hz : ∀(H : ℕ)(v : HorizontalSpace 1)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (S.indicator (fun _ : CoordinateSpace 1 => (1 : ℝ))) H v t=0)
    (W : CoordinateSpace 1) (t : TimeTriple) (h01 : t.1<t.2.1) (h12 : t.2.1<t.2.2) :
    ∀ᵐ q : CoordinateSpace 1 ∂volume,ordinaryDefect (symCut S) W t q=0 := by
  rcases rankOne_symCut_classification S hS hz with hEmpty | hFull | hHalf
  · filter_upwards [ae_ordinaryDefect_congr (symCut S) ∅ hEmpty W t] with q hq
    exact hq.trans (ordinaryDefect_empty W t q)
  · filter_upwards [ae_ordinaryDefect_congr (symCut S) univ hFull W t] with q hq
    exact hq.trans (ordinaryDefect_univ W t q)
  · obtain ⟨f,c,_hf,h⟩ := hHalf
    filter_upwards [ae_ordinaryDefect_congr (symCut S) {p : CoordinateSpace 1 | c<f p} h W t] with q hq
    exact hq.trans (ordinaryDefect_halfspace f c W t h01 h12 q)

def standardHorizontal (a h : HorizontalSpace 1) : HorizontalSpace 2 :=
  (![h.1 0,a.1 0],![h.2 0,a.2 0])

theorem standardHorizontal_affine (a h v : HorizontalSpace 1) (s : ℝ) :
    standardHorizontal a (h+s • v)=standardHorizontal a h+s • embedHorizontal v := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [standardHorizontal,embedHorizontal]
  · funext i
    fin_cases i <;> simp [standardHorizontal,embedHorizontal]

def euclideanCosetPoint (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (a : HorizontalSpace 1) (p : CoordinateSpace 1) : CoordinateSpace 2 :=
  toSymmetric (conjugatedCoset A a (fromSymmetric p))

theorem euclideanCosetPoint_formula (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    euclideanCosetPoint A a p=
      (A (standardHorizontal a p.1),p.2-a.1 0*a.2 0/2) := by
  simp only [euclideanCosetPoint,conjugatedCoset,toSymmetric_coordinateLift,
    symmetricLinearLift_apply,standardCoset_formula]
  apply Prod.ext
  · rfl
  · simp [toSymmetric,fromSymmetric,horizontalPairing,Fin.sum_univ_one,Fin.sum_univ_two] <;> ring

theorem measurable_euclideanCosetPoint (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) :
    Measurable (fun z : HorizontalSpace 1×CoordinateSpace 1 =>
      euclideanCosetPoint A z.1 z.2) := by
  have hp : Measurable (fun z : HorizontalSpace 1×CoordinateSpace 1 =>
      (z.1,fromSymmetric z.2)) :=
    measurable_fst.prodMk ((contDiff_fromSymmetric 1).continuous.measurable.comp measurable_snd)
  have hc := cosetCoordinates.measurable.comp hp
  exact (contDiff_toSymmetric 2).continuous.measurable.comp
    ((measurable_coordinateLift A).comp hc)

theorem ae_measurableEquiv_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X≃ᵐY) (mu : Measure X) (nu : Measure Y)
    (he : MeasurePreserving e mu nu) (P : Y→Prop) :
    (∀ᵐ x ∂mu,P (e x)) ↔ ∀ᵐ y ∂nu,P y := by
  constructor
  · intro h
    have hi := (MeasurePreserving.symm e he).quasiMeasurePreserving.ae h
    simpa only [e.apply_symm_apply] using hi
  · intro h
    exact he.quasiMeasurePreserving.ae h

/-- The TWO-WAY global AE equivalence is built from actual coordinate maps.
The general lift is only required to be nonsingular, not volume preserving. -/
theorem ae_euclideanCosetPoint_iff
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2) (P : CoordinateSpace 2→Prop) :
    (∀ᵐ z : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
      P (euclideanCosetPoint A z.1 z.2)) ↔ ∀ᵐ q : CoordinateSpace 2 ∂volume,P q := by
  let d : (HorizontalSpace 1×CoordinateSpace 1) ≃ᵐ
      (HorizontalSpace 1×CoordinateSpace 1) :=
    (MeasurableEquiv.refl (HorizontalSpace 1)).prodCongr
      (symmetricCoordinateMeasurableEquiv 1).symm
  have hd : MeasurePreserving d volume volume := by
    change MeasurePreserving (Prod.map id (fromSymmetric (m:=1))) volume volume
    exact (MeasurePreserving.id (volume : Measure (HorizontalSpace 1))).prod
      (fromSymmetric_measurePreserving 1)
  calc
    (∀ᵐ z : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
        P (euclideanCosetPoint A z.1 z.2)) ↔
        ∀ᵐ z : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
          P (toSymmetric (coordinateLift A (cosetCoordinates z))) :=
      ae_measurableEquiv_iff d volume volume hd
        (fun z => P (toSymmetric (coordinateLift A (cosetCoordinates z))))
    _ ↔ ∀ᵐ q : CoordinateSpace 2 ∂volume,P (toSymmetric (coordinateLift A q)) :=
      ae_measurableEquiv_iff cosetCoordinates volume volume cosetCoordinates_measurePreserving
        (fun q => P (toSymmetric (coordinateLift A q)))
    _ ↔ ∀ᵐ q : CoordinateSpace 2 ∂volume,P (toSymmetric q) :=
      ae_coordinateLift_iff A (fun q => P (toSymmetric q))
    _ ↔ ∀ᵐ q : CoordinateSpace 2 ∂volume,P q :=
      ae_measurableEquiv_iff (symmetricCoordinateMeasurableEquiv 2) volume volume
        (symmetricCoordinateMeasurableEquiv_measurePreserving 2) P

theorem euclideanCosetPoint_add
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (a : HorizontalSpace 1) (p u : CoordinateSpace 1) (W : CoordinateSpace 2)
    (hH : A (embedHorizontal u.1)=W.1) (hz : u.2=W.2) (s : ℝ) :
    euclideanCosetPoint A a (p+s • u)=euclideanCosetPoint A a p+s • W := by
  rw [euclideanCosetPoint_formula,euclideanCosetPoint_formula]
  apply Prod.ext
  · change A (standardHorizontal a (p.1+s • u.1))=
      A (standardHorizontal a p.1)+s • W.1
    rw [standardHorizontal_affine,map_add,map_smul,hH]
  · change (p.2+s*u.2)-a.1 0*a.2 0/2=
      (p.2-a.1 0*a.2 0/2)+s*W.2
    rw [hz]
    ring

theorem mem_symCut_euclideanCosetPoint
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    euclideanCosetPoint A a p∈symCut E ↔
      p∈symCut (conjugatedSliceCut A E a) := by
  simp only [symCut_eq_preimage,Set.mem_preimage,euclideanCosetPoint,conjugatedCoset,
    fromSymmetric_toSymmetric,conjugatedSliceCut,Set.mem_setOf_eq]

theorem ordinaryDefect_euclideanCosetPoint
    (A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)
    (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1)
    (p u : CoordinateSpace 1) (W : CoordinateSpace 2)
    (hH : A (embedHorizontal u.1)=W.1) (hz : u.2=W.2) (t : TimeTriple) :
    ordinaryDefect (symCut E) W t (euclideanCosetPoint A a p)=
      ordinaryDefect (symCut (conjugatedSliceCut A E a)) u t p := by
  have he (s : ℝ) :
      (symCut E).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))
          (euclideanCosetPoint A a p+s • W)=
        (symCut (conjugatedSliceCut A E a)).indicator (fun _ : CoordinateSpace 1 => (1 : ℝ))
          (p+s • u) := by
    rw [←euclideanCosetPoint_add A a p u W hH hz s]
    simp only [Set.indicator_apply,mem_symCut_euclideanCosetPoint]
  simp only [ordinaryDefect,he]

def quarterPartner (u : HorizontalSpace 2) : HorizontalSpace 2 := (-u.2,u.1)

theorem quarterPartner_pairing_formula (u : HorizontalSpace 2) :
    alternatingPairing u (quarterPartner u)=
      (u.1 0)^2+(u.1 1)^2+(u.2 0)^2+(u.2 1)^2 := by
  simp [alternatingPairing,quarterPartner,Fin.sum_univ_two] <;> ring

theorem quarterPartner_pairing_pos (u : HorizontalSpace 2) (hu : u≠0) :
    0<alternatingPairing u (quarterPartner u) := by
  by_contra hn
  have hsum : (u.1 0)^2+(u.1 1)^2+(u.2 0)^2+(u.2 1)^2≤0 := by
    rw [←quarterPartner_pairing_formula]
    exact not_lt.mp hn
  have h0 := sq_nonneg (u.1 0)
  have h1 := sq_nonneg (u.1 1)
  have h2 := sq_nonneg (u.2 0)
  have h3 := sq_nonneg (u.2 1)
  have hx0 : u.1 0=0 := sq_eq_zero_iff.mp (by nlinarith only [hsum,h0,h1,h2,h3])
  have hx1 : u.1 1=0 := sq_eq_zero_iff.mp (by nlinarith only [hsum,h0,h1,h2,h3])
  have hy0 : u.2 0=0 := sq_eq_zero_iff.mp (by nlinarith only [hsum,h0,h1,h2,h3])
  have hy1 : u.2 1=0 := sq_eq_zero_iff.mp (by nlinarith only [hsum,h0,h1,h2,h3])
  apply hu
  change u=((fun _ : Fin 2 => (0 : ℝ)),(fun _ : Fin 2 => (0 : ℝ)))
  apply Prod.ext
  · funext i
    fin_cases i
    · exact hx0
    · exact hx1
  · funext i
    fin_cases i
    · exact hy0
    · exact hy1

/-- A is derived from W alone. Purely central and zero W use the identity;
otherwise the actual positive-pairing partner yields a genuine frame. -/
theorem exists_local_direction_frame (W : CoordinateSpace 2) :
    ∃(A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2)(u : CoordinateSpace 1),
      PreservesAlternating A ∧ A (embedHorizontal u.1)=W.1 ∧ u.2=W.2 := by
  by_cases hW : W.1=0
  · refine ⟨ContinuousLinearEquiv.refl ℝ (HorizontalSpace 2),(0,W.2),?_,?_,rfl⟩
    · intro v w
      rfl
    · change embedHorizontal (0 : HorizontalSpace 1)=W.1
      rw [embedHorizontal_eq_first_plane]
      simp [hW]
  · obtain ⟨A,hA,hX,_hY,_hOriginal⟩ :=
      exists_symplectic_frame_of_pairing_ne_zero W.1 (quarterPartner W.1)
        (quarterPartner_pairing_pos W.1 hW).ne'
    let h : HorizontalSpace 1 := (fun _ => 1,fun _ => 0)
    refine ⟨A,(h,W.2),hA,?_,rfl⟩
    have he : embedHorizontal h=canonicalX 0 := by
      rw [embedHorizontal_eq_first_plane]
      simp [h]
    rw [he]
    exact hX

/-- Fixed-W and fixed-time ambient AE zero. The only use of a slice functional
is inside the proof of each AE slice predicate, never a measurable choice. -/
theorem ae_ordinaryDefect_zero
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0)
    (W : CoordinateSpace 2) (t : TimeTriple) (h01 : t.1<t.2.1) (h12 : t.2.1<t.2.2) :
    ∀ᵐ q : CoordinateSpace 2 ∂volume,ordinaryDefect (symCut E) W t q=0 := by
  obtain ⟨A,u,hA,hH,hz⟩ := exists_local_direction_frame W
  have hrows : ∀ᵐ a : HorizontalSpace 1 ∂volume,∀ᵐ p : CoordinateSpace 1 ∂volume,
      ordinaryDefect (symCut E) W t (euclideanCosetPoint A a p)=0 := by
    filter_upwards [ae_conjugated_coset_all_zero_defects A hA E hE hzero] with a ha
    have hlocal := ae_rankOne_symCut_ordinaryDefect_zero (conjugatedSliceCut A E a)
      ha.1 ha.2 u t h01 h12
    filter_upwards [hlocal] with p hp
    rw [ordinaryDefect_euclideanCosetPoint A E a p u W hH hz]
    exact hp
  have hm : MeasurableSet {z : HorizontalSpace 1×CoordinateSpace 1 |
      ordinaryDefect (symCut E) W t (euclideanCosetPoint A z.1 z.2)=0} :=
    measurableSet_eq_fun
      ((measurable_ordinaryDefect (symCut E) (measurableSet_symCut E hE) W t).comp
        (measurable_euclideanCosetPoint A)) measurable_const
  have hjoint : ∀ᵐ z : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
      ordinaryDefect (symCut E) W t (euclideanCosetPoint A z.1 z.2)=0 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr hrows
  exact (ae_euclideanCosetPoint_iff A (fun q => ordinaryDefect (symCut E) W t q=0)).mp hjoint

theorem measurableSet_ordered_ordinaryDefect_zero {m : ℕ}
    (S : Set (CoordinateSpace m)) (hS : MeasurableSet S) (W : CoordinateSpace m) :
    MeasurableSet {z : TimeTriple×CoordinateSpace m |
      z.1.1<z.1.2.1 → z.1.2.1<z.1.2.2 → ordinaryDefect S W z.1 z.2=0} := by
  have h01 : MeasurableSet {z : TimeTriple×CoordinateSpace m | z.1.1<z.1.2.1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have h12 : MeasurableSet {z : TimeTriple×CoordinateSpace m | z.1.2.1<z.1.2.2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hz : MeasurableSet {z : TimeTriple×CoordinateSpace m | ordinaryDefect S W z.1 z.2=0} :=
    measurableSet_eq_fun (measurable_joint_ordinaryDefect S hS W) measurable_const
  convert h01.compl.union (h12.compl.union hz) using 1 <;>
    ext z <;> simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]

/-- Fixed ordinary direction BEFORE AE basepoints. Joint real-time
measurability is established before the time/point Fubini commutation. -/
theorem ae_basepoint_ae_time_ordinaryDefect_zero
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0)
    (W : CoordinateSpace 2) :
    ∀ᵐ q : CoordinateSpace 2 ∂volume,∀ᵐ t : TimeTriple ∂volume,
      t.1<t.2.1 → t.2.1<t.2.2 → ordinaryDefect (symCut E) W t q=0 := by
  have htimes : ∀ᵐ t : TimeTriple ∂volume,∀ᵐ q : CoordinateSpace 2 ∂volume,
      t.1<t.2.1 → t.2.1<t.2.2 → ordinaryDefect (symCut E) W t q=0 := by
    apply Filter.Eventually.of_forall
    intro t
    by_cases h01 : t.1<t.2.1
    · by_cases h12 : t.2.1<t.2.2
      · exact (ae_ordinaryDefect_zero E hE hzero W t h01 h12).mono (fun _ hq _ _ => hq)
      · exact Filter.Eventually.of_forall (fun _ _ hh => (h12 hh).elim)
    · exact Filter.Eventually.of_forall (fun _ hh _ => (h01 hh).elim)
  exact (Measure.ae_ae_comm
    (measurableSet_ordered_ordinaryDefect_zero (symCut E) (measurableSet_symCut E hE) W)).mp htimes

theorem no_alternation_of_ordinaryDefect_zero {m : ℕ}
    (S : Set (CoordinateSpace m)) (W q : CoordinateSpace m) (t : TimeTriple)
    (hz : ordinaryDefect S W t q=0) :
    ¬((t.1∈ordinarySection S W q ↔ t.2.2∈ordinarySection S W q) ∧
      ¬(t.1∈ordinarySection S W q ↔ t.2.1∈ordinarySection S W q)) := by
  by_cases h0 : q+t.1 • W∈S <;>
    by_cases h1 : q+t.2.1 • W∈S <;>
    by_cases h2 : q+t.2.2 • W∈S <;>
    norm_num [ordinaryDefect,triangleDefect,Set.indicator_apply,h0,h1,h2] at hz <;>
    simp_all [ordinarySection,Set.mem_setOf_eq]

/-- The final supplier includes EVERY ordinary symmetric-coordinate direction,
including purely central and zero W. No phase coverage, convexity, coset
classification premise or measurable choice of slice functionals remains. -/
theorem all_euclidean_line_sections_noAlternation
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0) :
    ∀W : CoordinateSpace 2,∀ᵐ q : CoordinateSpace 2 ∂volume,
      RealAENoAlternation.AENoAlternation
        {s : ℝ | q+s • W∈toSymmetric '' E} := by
  intro W
  filter_upwards [ae_basepoint_ae_time_ordinaryDefect_zero E hE hzero W] with q hq
  filter_upwards [hq] with t ht
  exact fun h01 h12 => no_alternation_of_ordinaryDefect_zero (symCut E) W q t (ht h01 h12)

end
end RicciVerification.HeisenbergEuclideanLineDefects

#print axioms RicciVerification.HeisenbergEuclideanLineDefects.coordinateVolumeHaar
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.symCut
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.symCut_eq_preimage
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurableSet_symCut
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.oldImage
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.oldImage_eq_preimage
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurableSet_oldImage
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.mem_oldImage_apply
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.toOldRaw
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.toOldRaw_measurePreserving
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.oldSymmetric_toOldRaw
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_symCut_of_oldImage_ae
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.rankOne_symCut_classification
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinarySection
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinaryDefect
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurableSet_ordinarySection
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurable_joint_ordinaryDefect
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurable_ordinaryDefect
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_ordinaryDefect_congr
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinaryDefect_empty
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinaryDefect_univ
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinaryDefect_halfspace
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_rankOne_symCut_ordinaryDefect_zero
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.standardHorizontal
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.standardHorizontal_affine
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.euclideanCosetPoint
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.euclideanCosetPoint_formula
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurable_euclideanCosetPoint
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_measurableEquiv_iff
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_euclideanCosetPoint_iff
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.euclideanCosetPoint_add
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.mem_symCut_euclideanCosetPoint
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ordinaryDefect_euclideanCosetPoint
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.quarterPartner
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.quarterPartner_pairing_formula
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.quarterPartner_pairing_pos
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.exists_local_direction_frame
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_ordinaryDefect_zero
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.measurableSet_ordered_ordinaryDefect_zero
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.ae_basepoint_ae_time_ordinaryDefect_zero
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.no_alternation_of_ordinaryDefect_zero
#print axioms RicciVerification.HeisenbergEuclideanLineDefects.all_euclidean_line_sections_noAlternation
