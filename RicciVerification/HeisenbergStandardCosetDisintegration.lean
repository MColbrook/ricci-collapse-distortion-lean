module

public import RicciVerification.HeisenbergHorizontalLineNoAlternation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual standard-H5-to-H3 coset disintegration of all zero defects.

This is one exclusively authorized new source_inventory AI draft. The author
participated in prior source reviews and CK planning and authored separate
real/phase/pointed-flag suppliers. The author is excluded from independent
reviews of these new bodies. No Lean, native check, SSH, native log, kernel
or Comparator was run by this author. The primary-authored global pointwise
zero-defect supplier and separately credited coordinate, flow, finite-box
integrability and joint defect-continuity implementations retain their
recorded provenance.

The ACTUAL product-measure equivalence has coordinates
  (a,p) |-> ((![p.x0,a.x0],![p.y0,a.y0]),p.z).
It is built from canonical funUnique, finTwoArrow, product associators and
swaps. Its measure-preservation proof is not an asserted Jacobian. Its
fixed-a image is the standard LEFT coset of the first-coordinate H3 copy,
and the actual nonsymmetric right flow intertwines with the direction
  u |-> (![u.x0,0],![u.y0,0]).

For EACH fixed embedded direction and real time triple, the all-box ambient
zero premise first gives AE ambient-point zero. Only then is it pulled back
through the actual five-dimensional product equivalence. Joint
direction/time/offset/point measurability is proved BEFORE the Fubini
commutations. Thus no joint-AE direction theorem is restricted to a null
rank-one direction subspace.

For one full-measure set of offsets, all finite slice-box defect integrals
are AE zero in the JOINT direction/time parameter. Every measurable slice
indicator is locally integrable on the actual finite boxes. Existing joint
parameter continuity and open-set Lebesgue positivity upgrade this to ALL
slice directions and ALL strictly ordered real times, for EVERY box,
inside that SAME AE-offset conclusion. No global L1 assumption is used.

Only standard first-coordinate planes are covered. An arbitrary symplectic
plane extension, a theorem for every fixed exceptional coset, H3/H5
classification, ambient phase coverage/convexity and Naor--Young are not
asserted. A single ambient-null coset can be changed arbitrarily, so the
AE-offset qualification is essential.

Canonical finite-product and AE/Fubini APIs retain their pinned Mathlib
Apache 2.0 notices, including Johannes Hoelzl, Mario Carneiro, Floris van
Doorn and the original Pi/product-measure contributors. Finite-function
equivalences, real continuity, open-positive measures and Bochner AE
integral equality retain their original contributors' pinned notices.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option profiler true
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology
namespace RicciVerification.HeisenbergStandardCosetDisintegration
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates
  HeisenbergSymmetricFlow HeisenbergCoordinateBoxes
  HeisenbergDirectionDefectContinuity HeisenbergHorizontalLineNoAlternation
  TriangleDefectStability
attribute [local instance] Classical.propDecidable

def scalarCoordinates : CoordinateVector 1 ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

def pairCoordinates : CoordinateVector 2 ≃ᵐ (ℝ×ℝ) :=
  MeasurableEquiv.finTwoArrow

def sourceScalarCoordinates :
    (HorizontalSpace 1×CoordinateSpace 1) ≃ᵐ ((ℝ×ℝ)×((ℝ×ℝ)×ℝ)) :=
  (scalarCoordinates.prodCongr scalarCoordinates).prodCongr
    ((scalarCoordinates.prodCongr scalarCoordinates).prodCongr (MeasurableEquiv.refl ℝ))

def targetScalarCoordinates :
    CoordinateSpace 2 ≃ᵐ (((ℝ×ℝ)×(ℝ×ℝ))×ℝ) :=
  (pairCoordinates.prodCongr pairCoordinates).prodCongr (MeasurableEquiv.refl ℝ)

/-- ((x,y),(a,b)) is sent to ((x,a),(y,b)) by actual product equivalences. -/
def middleSwap : ((ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ ((ℝ×ℝ)×(ℝ×ℝ)) := by
  let e1 : ((ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ (ℝ×(ℝ×(ℝ×ℝ))) :=
    MeasurableEquiv.prodAssoc
  let e2 : (ℝ×(ℝ×(ℝ×ℝ))) ≃ᵐ (ℝ×((ℝ×ℝ)×ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ))).symm
  let e3 : (ℝ×((ℝ×ℝ)×ℝ)) ≃ᵐ (ℝ×((ℝ×ℝ)×ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ)).prodCongr
        (MeasurableEquiv.refl ℝ))
  let e4 : (ℝ×((ℝ×ℝ)×ℝ)) ≃ᵐ (ℝ×(ℝ×(ℝ×ℝ))) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc
  let e5 : (ℝ×(ℝ×(ℝ×ℝ))) ≃ᵐ ((ℝ×ℝ)×(ℝ×ℝ)) :=
    MeasurableEquiv.prodAssoc.symm
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

def reorderScalarCoordinates :
    ((ℝ×ℝ)×((ℝ×ℝ)×ℝ)) ≃ᵐ (((ℝ×ℝ)×(ℝ×ℝ))×ℝ) :=
  (MeasurableEquiv.prodAssoc :
    (((ℝ×ℝ)×(ℝ×ℝ))×ℝ) ≃ᵐ ((ℝ×ℝ)×((ℝ×ℝ)×ℝ))).symm.trans
      (((MeasurableEquiv.prodComm :
        ((ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ ((ℝ×ℝ)×(ℝ×ℝ))).trans middleSwap).prodCongr
          (MeasurableEquiv.refl ℝ))

theorem scalarCoordinates_measurePreserving :
    MeasurePreserving scalarCoordinates volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

theorem pairCoordinates_measurePreserving :
    MeasurePreserving pairCoordinates volume volume :=
  volume_preserving_finTwoArrow ℝ

theorem sourceScalarCoordinates_measurePreserving :
    MeasurePreserving sourceScalarCoordinates volume volume :=
  (scalarCoordinates_measurePreserving.prod scalarCoordinates_measurePreserving).prod
    ((scalarCoordinates_measurePreserving.prod scalarCoordinates_measurePreserving).prod
      (MeasurePreserving.id volume))

theorem targetScalarCoordinates_measurePreserving :
    MeasurePreserving targetScalarCoordinates volume volume :=
  (pairCoordinates_measurePreserving.prod pairCoordinates_measurePreserving).prod
    (MeasurePreserving.id volume)

theorem middleSwap_measurePreserving : MeasurePreserving middleSwap volume volume := by
  have h1 := volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ×ℝ)
  have h3a := volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ)
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasurePreserving.symm
      (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ))) h3a)
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ)) volume volume :=
    Measure.measurePreserving_swap
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (hswap.prod (MeasurePreserving.id (volume : Measure ℝ)))
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod h3a
  have h5 := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc :
      ((ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ (ℝ×(ℝ×(ℝ×ℝ)))) h1
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem reorderScalarCoordinates_measurePreserving :
    MeasurePreserving reorderScalarCoordinates volume volume := by
  have ha := volume_preserving_prodAssoc (α₁:=ℝ×ℝ) (β₁:=ℝ×ℝ) (γ₁:=ℝ)
  have h0 := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc :
      (((ℝ×ℝ)×(ℝ×ℝ))×ℝ) ≃ᵐ ((ℝ×ℝ)×((ℝ×ℝ)×ℝ))) ha
  have hs : MeasurePreserving
      (MeasurableEquiv.prodComm :
        ((ℝ×ℝ)×(ℝ×ℝ)) ≃ᵐ ((ℝ×ℝ)×(ℝ×ℝ))) volume volume :=
    Measure.measurePreserving_swap
  exact (middleSwap_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    ((hs.prod (MeasurePreserving.id (volume : Measure ℝ))).comp h0)

def cosetCoordinates : (HorizontalSpace 1×CoordinateSpace 1) ≃ᵐ CoordinateSpace 2 :=
  sourceScalarCoordinates.trans
    (reorderScalarCoordinates.trans targetScalarCoordinates.symm)

theorem cosetCoordinates_measurePreserving :
    MeasurePreserving cosetCoordinates volume volume :=
  (MeasurePreserving.symm targetScalarCoordinates targetScalarCoordinates_measurePreserving).comp
    (reorderScalarCoordinates_measurePreserving.comp sourceScalarCoordinates_measurePreserving)

theorem cosetCoordinates_formula (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    cosetCoordinates (a,p)=
      ((![p.1.1 0,a.1 0],![p.1.2 0,a.2 0]),p.2) := rfl

theorem cosetCoordinates_symm_formula (q : CoordinateSpace 2) :
    cosetCoordinates.symm q=
      ((fun _ : Fin 1 => q.1.1 1,fun _ : Fin 1 => q.1.2 1),
        ((fun _ : Fin 1 => q.1.1 0,fun _ : Fin 1 => q.1.2 0),q.2)) := rfl

def standardCoset (a : HorizontalSpace 1) (p : CoordinateSpace 1) : CoordinateSpace 2 :=
  cosetCoordinates (a,p)

theorem standardCoset_formula (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    standardCoset a p=((![p.1.1 0,a.1 0],![p.1.2 0,a.2 0]),p.2) :=
  cosetCoordinates_formula a p

theorem standardCoset_left_product (a : HorizontalSpace 1) (p : CoordinateSpace 1) :
    standardCoset a p=coordinateMul (standardCoset a 0) (standardCoset 0 p) := by
  simp only [standardCoset_formula]
  ext j <;> (try fin_cases j) <;>
    simp [coordinateMul,Fin.sum_univ_two] <;> ring

theorem standardEmbed_mul (p q : CoordinateSpace 1) :
    standardCoset 0 (coordinateMul p q)=
      coordinateMul (standardCoset 0 p) (standardCoset 0 q) := by
  simp only [standardCoset_formula]
  ext j <;> (try fin_cases j) <;>
    simp [coordinateMul,Fin.sum_univ_one,Fin.sum_univ_two] <;> ring

theorem standardEmbed_injective : Function.Injective (standardCoset 0) := by
  intro p q h
  have hp : ((0 : HorizontalSpace 1),p)=((0 : HorizontalSpace 1),q) :=
    cosetCoordinates.injective h
  exact congrArg Prod.snd hp

def embedHorizontal (v : HorizontalSpace 1) : HorizontalSpace 2 :=
  (![v.1 0,0],![v.2 0,0])

theorem continuous_embedHorizontal : Continuous embedHorizontal := by
  unfold embedHorizontal
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop
  · apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop

/-- The RIGHT flow stays in the actual fixed LEFT coset, with unchanged time. -/
theorem standardCoset_flow (a : HorizontalSpace 1) (v : HorizontalSpace 1)
    (t : ℝ) (p : CoordinateSpace 1) :
    standardCoset a (coordinateRightFlow v t p)=
      coordinateRightFlow (embedHorizontal v) t (standardCoset a p) := by
  simp only [coordinateRightFlow,pointEquiv_horizontalExp,standardCoset_formula]
  ext j <;> (try fin_cases j) <;>
    simp [embedHorizontal,coordinateMul,horizontalPairing,
      Fin.sum_univ_one,Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

def sliceCut (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1) :
    Set (CoordinateSpace 1) := standardCoset a ⁻¹' E

theorem measurable_standardCoset (a : HorizontalSpace 1) : Measurable (standardCoset a) :=
  cosetCoordinates.measurable.comp (measurable_const.prodMk measurable_id)

theorem measurableSet_sliceCut (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (a : HorizontalSpace 1) : MeasurableSet (sliceCut E a) :=
  hE.preimage (measurable_standardCoset a)

theorem indicator_slice_flow (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1)
    (v : HorizontalSpace 1) (t : ℝ) (p : CoordinateSpace 1) :
    (sliceCut E a).indicator (fun _ : CoordinateSpace 1 => (1 : ℝ))
        (coordinateRightFlow v t p)=
      E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))
        (coordinateRightFlow (embedHorizontal v) t (standardCoset a p)) := by
  simp only [Set.indicator_apply,sliceCut,Set.mem_preimage,standardCoset_flow]

theorem lineDefect_slice (E : Set (CoordinateSpace 2)) (a : HorizontalSpace 1)
    (v : HorizontalSpace 1) (t : TimeTriple) (p : CoordinateSpace 1) :
    lineDefect (sliceCut E a) v t p=
      lineDefect E (embedHorizontal v) t (standardCoset a p) := by
  simp only [lineDefect,indicator_slice_flow]

abbrev Parameters := HorizontalSpace 1×TimeTriple

/-- Joint measurability includes the direction; it is not a fixed-direction slice. -/
theorem measurable_all_lineDefect {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    Measurable (fun z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m =>
      lineDefect E z.1.1 z.1.2 z.2) := by
  have hf : Measurable (E.indicator (fun _ : CoordinateSpace m => (1 : ℝ))) :=
    measurable_const.indicator hE
  have hi0 : Continuous (fun z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m =>
      ((z.1.1,z.1.2.1),z.2)) := by fun_prop
  have hi1 : Continuous (fun z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m =>
      ((z.1.1,z.1.2.2.1),z.2)) := by fun_prop
  have hi2 : Continuous (fun z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m =>
      ((z.1.1,z.1.2.2.2),z.2)) := by fun_prop
  have h0 := (continuous_joint_coordinateRightFlow m).comp hi0
  have h1 := (continuous_joint_coordinateRightFlow m).comp hi1
  have h2 := (continuous_joint_coordinateRightFlow m).comp hi2
  unfold lineDefect triangleDefect
  exact (((hf.comp h0.measurable).sub (hf.comp h1.measurable)).norm.add
    ((hf.comp h1.measurable).sub (hf.comp h2.measurable)).norm).sub
      ((hf.comp h0.measurable).sub (hf.comp h2.measurable)).norm

theorem measurableSet_ordered_all_lineDefect_zero {m : ℕ}
    (E : Set (CoordinateSpace m)) (hE : MeasurableSet E) :
    MeasurableSet {z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m |
      z.1.2.1<z.1.2.2.1 → z.1.2.2.1<z.1.2.2.2 →
        lineDefect E z.1.1 z.1.2 z.2=0} := by
  have h01 : MeasurableSet {z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m |
      z.1.2.1<z.1.2.2.1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have h12 : MeasurableSet {z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m |
      z.1.2.2.1<z.1.2.2.2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hz : MeasurableSet {z : (HorizontalSpace m×TimeTriple)×CoordinateSpace m |
      lineDefect E z.1.1 z.1.2 z.2=0} :=
    measurableSet_eq_fun (measurable_all_lineDefect E hE) measurable_const
  convert h01.compl.union (h12.compl.union hz) using 1 <;>
    ext z <;> simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]

theorem measurableSet_ordered_slice_lineDefect_zero
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E) :
    MeasurableSet {z : Parameters×(HorizontalSpace 1×CoordinateSpace 1) |
      z.1.2.1<z.1.2.2.1 → z.1.2.2.1<z.1.2.2.2 →
        lineDefect (sliceCut E z.2.1) z.1.1 z.1.2 z.2.2=0} := by
  let F : Parameters×(HorizontalSpace 1×CoordinateSpace 1) →
      (HorizontalSpace 2×TimeTriple)×CoordinateSpace 2 :=
    fun z => ((embedHorizontal z.1.1,z.1.2),cosetCoordinates z.2)
  have hd : Measurable (fun z : Parameters×(HorizontalSpace 1×CoordinateSpace 1) =>
      embedHorizontal z.1.1) :=
    continuous_embedHorizontal.measurable.comp (measurable_fst.comp measurable_fst)
  have ht : Measurable (fun z : Parameters×(HorizontalSpace 1×CoordinateSpace 1) =>
      z.1.2) := measurable_snd.comp measurable_fst
  have hp : Measurable (fun z : Parameters×(HorizontalSpace 1×CoordinateSpace 1) =>
      cosetCoordinates z.2) := cosetCoordinates.measurable.comp measurable_snd
  have hF : Measurable F := (hd.prodMk ht).prodMk hp
  have heq :
      {z : Parameters×(HorizontalSpace 1×CoordinateSpace 1) |
        z.1.2.1<z.1.2.2.1 → z.1.2.2.1<z.1.2.2.2 →
          lineDefect (sliceCut E z.2.1) z.1.1 z.1.2 z.2.2=0} =
      F ⁻¹' {z : (HorizontalSpace 2×TimeTriple)×CoordinateSpace 2 |
        z.1.2.1<z.1.2.2.1 → z.1.2.2.1<z.1.2.2.2 →
          lineDefect E z.1.1 z.1.2 z.2=0} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_preimage,F,lineDefect_slice,standardCoset]
  rw [heq]
  exact (measurableSet_ordered_all_lineDefect_zero E hE).preimage hF

/-- Joint measurable Fubini gives ONE AE-offset set with AE joint parameter
and AE slice point. The embedded direction is fixed before ambient AE is used. -/
theorem ae_coset_ae_parameter_ae_point_zero
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (E.indicator
          (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0) :
    ∀ᵐ a : HorizontalSpace 1 ∂volume,∀ᵐ d : Parameters ∂volume,
      ∀ᵐ p : CoordinateSpace 1 ∂volume,
        d.2.1<d.2.2.1 → d.2.2.1<d.2.2.2 →
          lineDefect (sliceCut E a) d.1 d.2 p=0 := by
  have hall : ∀ᵐ d : Parameters ∂volume,
      ∀ᵐ q : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
        d.2.1<d.2.2.1 → d.2.2.1<d.2.2.2 →
          lineDefect (sliceCut E q.1) d.1 d.2 q.2=0 := by
    apply Filter.Eventually.of_forall
    intro d
    by_cases h01 : d.2.1<d.2.2.1
    · by_cases h12 : d.2.2.1<d.2.2.2
      · have hbase : ∀ᵐ x : CoordinateSpace 2 ∂volume,
            lineDefect E (embedHorizontal d.1) d.2 x=0 :=
          ae_lineDefect_zero_of_box_integrals_zero E hE (embedHorizontal d.1) d.2
            (fun H => hzero (embedHorizontal d.1) H d.2 h01 h12)
        have hpull : ∀ᵐ q : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
            lineDefect E (embedHorizontal d.1) d.2 (cosetCoordinates q)=0 := by
          apply ae_iff.mpr
          exact cosetCoordinates_measurePreserving.preimage_null (ae_iff.mp hbase)
        filter_upwards [hpull] with q hq
        intro _ _
        exact (lineDefect_slice E q.1 d.1 d.2 q.2).trans hq
      · exact Filter.Eventually.of_forall (fun _ _ hh => (h12 hh).elim)
    · exact Filter.Eventually.of_forall (fun _ hh _ => (h01 hh).elim)
  have hswap : ∀ᵐ q : HorizontalSpace 1×CoordinateSpace 1 ∂volume,
      ∀ᵐ d : Parameters ∂volume,
        d.2.1<d.2.2.1 → d.2.2.1<d.2.2.2 →
          lineDefect (sliceCut E q.1) d.1 d.2 q.2=0 :=
    (Measure.ae_ae_comm (measurableSet_ordered_slice_lineDefect_zero E hE)).mp hall
  have hrows := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hrows] with a ha
  have hmeas : MeasurableSet {z : CoordinateSpace 1×Parameters |
      z.2.2.1<z.2.2.2.1 → z.2.2.2.1<z.2.2.2.2 →
        lineDefect (sliceCut E a) z.2.1 z.2.2 z.1=0} :=
    (measurableSet_ordered_all_lineDefect_zero (sliceCut E a)
      (measurableSet_sliceCut E hE a)).preimage measurable_swap
  exact (Measure.ae_ae_comm hmeas).mp ha

def orderedRegion : Set Parameters :=
  {d | d.2.1<d.2.2.1 ∧ d.2.2.1<d.2.2.2}

theorem orderedRegion_isOpen : IsOpen orderedRegion := by
  have h0 : Continuous (fun d : Parameters => d.2.1) := by fun_prop
  have h1 : Continuous (fun d : Parameters => d.2.2.1) := by fun_prop
  have h2 : Continuous (fun d : Parameters => d.2.2.2) := by fun_prop
  exact (isOpen_lt h0 h1).inter (isOpen_lt h1 h2)

/-- ALL boxes, directions and sorted real triples lie INSIDE the SAME
AE-coset conclusion; measurable slices are constructed for every offset. -/
theorem ae_standard_coset_all_zero_defects
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hzero : ∀(v : HorizontalSpace 2)(H : ℕ)(t : TimeTriple),
      t.1<t.2.1 → t.2.1<t.2.2 →
        horizontalDefectIntegral (E.indicator
          (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0) :
    ∀ᵐ a : HorizontalSpace 1 ∂volume,
      MeasurableSet (sliceCut E a) ∧
        ∀(H : ℕ)(v : HorizontalSpace 1)(t : TimeTriple),
          t.1<t.2.1 → t.2.1<t.2.2 →
            horizontalDefectIntegral ((sliceCut E a).indicator
              (fun _ : CoordinateSpace 1 => (1 : ℝ))) H v t=0 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (CoordinateVector 1)) :=
    isAddHaarMeasure_volume_pi (Fin 1)
  letI : Measure.IsAddHaarMeasure (volume : Measure (HorizontalSpace 1)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector 1)) (volume : Measure (CoordinateVector 1))
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ×ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : Measure.IsAddHaarMeasure (volume : Measure TimeTriple) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ×ℝ))
  letI : Measure.IsAddHaarMeasure (volume : Measure Parameters) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace 1)) (volume : Measure TimeTriple)
  filter_upwards [ae_coset_ae_parameter_ae_point_zero E hE hzero] with a ha
  have hEa : MeasurableSet (sliceCut E a) := measurableSet_sliceCut E hE a
  refine ⟨hEa,?_⟩
  intro H v t h01 h12
  let f : CoordinateSpace 1→ℝ :=
    (sliceCut E a).indicator (fun _ : CoordinateSpace 1 => (1 : ℝ))
  let g : Parameters→ℝ := fun d => horizontalDefectIntegral f H d.1 d.2
  have hAE : ∀ᵐ d : Parameters ∂volume,
      d.2.1<d.2.2.1 → d.2.2.1<d.2.2.2 → g d=0 := by
    filter_upwards [ha] with d hd
    intro hd01 hd12
    have hp : ∀ᵐ p : CoordinateSpace 1 ∂volume,
        lineDefect (sliceCut E a) d.1 d.2 p=0 :=
      hd.mono (fun _ hh => hh hd01 hd12)
    have hb : ∀ᵐ p : CoordinateSpace 1 ∂volume.restrict (coordinateBox 1 H),
        lineDefect (sliceCut E a) d.1 d.2 p=0 := ae_restrict_of_ae hp
    change (∫p in coordinateBox 1 H,lineDefect (sliceCut E a) d.1 d.2 p ∂volume)=0
    calc
      _ = ∫_p in coordinateBox 1 H,(0 : ℝ) ∂volume := integral_congr_ae hb
      _ = 0 := by simp
  have hAEon : g =ᵐ[(volume : Measure Parameters).restrict orderedRegion]
      (fun _ : Parameters => (0 : ℝ)) := by
    apply (ae_restrict_iff' orderedRegion_isOpen.measurableSet).mpr
    filter_upwards [hAE] with d hd
    intro hdo
    exact hd hdo.1 hdo.2
  have hf : ∀K : ℕ,IntegrableOn f (coordinateBox 1 K)
      (volume : Measure (CoordinateSpace 1)) :=
    fun K => integrableOn_indicator_coordinateBox (sliceCut E a) hEa K
  have hcont : Continuous g := continuous_horizontalDefectIntegral f hf H
  have hpoint : Set.EqOn g (fun _ : Parameters => (0 : ℝ)) orderedRegion :=
    Measure.eqOn_open_of_ae_eq (μ:=(volume : Measure Parameters)) hAEon orderedRegion_isOpen
      hcont.continuousOn continuous_const.continuousOn
  change g (v,t)=0
  exact hpoint (show (v,t)∈orderedRegion from ⟨h01,h12⟩)

end
end RicciVerification.HeisenbergStandardCosetDisintegration
end

#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.scalarCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.pairCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.sourceScalarCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.targetScalarCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.middleSwap
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.reorderScalarCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.scalarCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.pairCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.sourceScalarCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.targetScalarCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.middleSwap_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.reorderScalarCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.cosetCoordinates
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.cosetCoordinates_measurePreserving
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.cosetCoordinates_formula
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.cosetCoordinates_symm_formula
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardCoset
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardCoset_formula
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardCoset_left_product
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardEmbed_mul
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardEmbed_injective
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.embedHorizontal
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.continuous_embedHorizontal
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.standardCoset_flow
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.sliceCut
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.measurable_standardCoset
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.measurableSet_sliceCut
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.indicator_slice_flow
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.lineDefect_slice
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.Parameters
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.measurable_all_lineDefect
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.measurableSet_ordered_all_lineDefect_zero
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.measurableSet_ordered_slice_lineDefect_zero
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.ae_coset_ae_parameter_ae_point_zero
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.orderedRegion
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.orderedRegion_isOpen
#print axioms RicciVerification.HeisenbergStandardCosetDisintegration.ae_standard_coset_all_zero_defects
