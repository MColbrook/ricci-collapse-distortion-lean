module

public import RicciVerification.H3HorizontalIncidenceChart
public import RicciVerification.H3CoordinateIdentification
public import RicciVerification.SubmersionNullPreimage
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual point/direction-to-line coordinates on the nonzero-X patch.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these new
bodies and is excluded from independent review. Root supplied the actual line
parameterization and strict-submersion null-preimage theorem. The earlier
H3TwoLeg, coordinate-identification, product-measure and flow suppliers retain
their separately recorded contributors and AI draft provenance.

There are FIVE ordinary real product coordinates on either side:
  (point,vector) <-> ((line,first X parameter),X speed).
The inverse uses the actual nonsymmetric horizontal line
  (t,a*t+b,c+a*t^2/2)
and the vector (speed,speed*a). The exact right-flow identity retains the
quadratic central term. All signed nonzero speeds are covered; positive speed
is used only for the stated time-order implication, not a measure-preservation
claim about time reparameterization.

The actual line-parameter map is smooth on its denominator patch. Its strict
derivative is proved surjective using a smooth right inverse through the given
point/direction pair, followed by the actual chain rule. The canonical
SubmersionNullPreimage theorem then supplies the measurable-null bad-line
pullback. The resulting statement is joint AE (and a nested AE consequence),
not a statement for every fixed starting point or every fixed vector.

These are ordinary coordinate topology/measure statements. No CC identification,
phase coverage, CK classification, or Naor--Young endpoint is asserted.
The geometry supports the corrected Cheeger--Kleiner arXiv:0907.3295v2 route.
Canonical scalar/product calculus, homeomorphisms, Haar/product measures and
Fubini retain their pinned Mathlib Apache 2.0 notices, including Sebastien
Gouezel, Yury Kudryashov, Floris van Doorn, Gabriel Ebner and Eric Wieser.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3PointDirectionLineCoordinates
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart

abbrev PointDirection := CoordinatePoint×Horizontal
abbrev LineCoordinates := (LineData×ℝ)×ℝ

def lineParameters (p : CoordinatePoint) (v : Horizontal) : LineData :=
  (v.2/v.1,(p.1.2-(v.2/v.1)*p.1.1,p.2-(v.2/v.1)*p.1.1^2/2))

def lineParameterMap (q : PointDirection) : LineData :=
  lineParameters q.1 q.2

def toLineCoordinates (q : PointDirection) : LineCoordinates :=
  ((lineParameterMap q,q.1.1.1),q.2.1)

def fromLineCoordinates (q : LineCoordinates) : PointDirection :=
  (linePoint q.1.1 q.1.2,(q.2,q.2*q.1.1.1))

def directionPatch : Set PointDirection := {q | q.2.1≠0}

def speedPatch : Set LineCoordinates := {q | q.2≠0}

def lineSection (t speed : ℝ) (l : LineData) : PointDirection :=
  (linePoint l t,(speed,speed*l.1))

def lineParameterDerivative (q : PointDirection) : PointDirection→L[ℝ]LineData :=
  fderiv ℝ lineParameterMap q

theorem linePoint_lineParameters (p : CoordinatePoint) (v : Horizontal) :
    linePoint (lineParameters p v) p.1.1=p := by
  ext <;> dsimp only [linePoint,lineParameters] <;> ring

theorem lineParameters_linePoint (l : LineData) (t speed : ℝ) (hs : speed≠0) :
    lineParameters (linePoint l t) (speed,speed*l.1)=l := by
  have ha : (speed*l.1)/speed=l.1 := by
    field_simp [hs]
  apply Prod.ext
  · exact ha
  · apply Prod.ext
    · change l.1*t+l.2.1-((speed*l.1)/speed)*t=l.2.1
      rw [ha]
      ring
    · change l.2.2+l.1*t^2/2-((speed*l.1)/speed)*t^2/2=l.2.2
      rw [ha]
      ring

theorem from_toLineCoordinates (q : PointDirection) (hq : q.2.1≠0) :
    fromLineCoordinates (toLineCoordinates q)=q := by
  apply Prod.ext
  · exact linePoint_lineParameters q.1 q.2
  · apply Prod.ext
    · rfl
    · change q.2.1*(q.2.2/q.2.1)=q.2.2
      field_simp [hq]

theorem to_fromLineCoordinates (q : LineCoordinates) (hq : q.2≠0) :
    toLineCoordinates (fromLineCoordinates q)=q := by
  rcases q with ⟨⟨l,t⟩,speed⟩
  change ((lineParameters (linePoint l t) (speed,speed*l.1),t),speed)=((l,t),speed)
  rw [lineParameters_linePoint l t speed hq]

theorem toLineCoordinates_mem (q : PointDirection) (hq : q∈directionPatch) :
    toLineCoordinates q∈speedPatch := hq

theorem fromLineCoordinates_mem (q : LineCoordinates) (hq : q∈speedPatch) :
    fromLineCoordinates q∈directionPatch := hq

theorem rightFlow_linePoint (p : CoordinatePoint) (v : Horizontal) (s : ℝ) (hv : v.1≠0) :
    H3CoordinateIdentification.rightFlow v s p=
      linePoint (lineParameters p v) (p.1.1+s*v.1) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,linePoint,lineParameters,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp [hv] <;> ring

theorem positive_speed_time_strictMono (p : CoordinatePoint) (v : Horizontal) (hv : 0<v.1) :
    StrictMono (fun s : ℝ => p.1.1+s*v.1) := by
  intro s t hst
  change p.1.1+s*v.1<p.1.1+t*v.1
  have hh := mul_lt_mul_of_pos_right hst hv
  linarith only [hh]

theorem directionPatch_isOpen : IsOpen directionPatch := by
  exact (isOpen_ne (x:=(0 : ℝ))).preimage
    (by fun_prop : Continuous (fun q : PointDirection => q.2.1))

theorem speedPatch_isOpen : IsOpen speedPatch := by
  exact (isOpen_ne (x:=(0 : ℝ))).preimage
    (by fun_prop : Continuous (fun q : LineCoordinates => q.2))

theorem contDiffAt_lineParameterMap (q : PointDirection) (hq : q.2.1≠0) :
    ContDiffAt ℝ ⊤ lineParameterMap q := by
  have hn : ContDiff ℝ ⊤ (fun z : PointDirection => z.2.2) := by fun_prop
  have hd : ContDiff ℝ ⊤ (fun z : PointDirection => z.2.1) := by fun_prop
  have ha : ContDiffAt ℝ ⊤ (fun z : PointDirection => z.2.2/z.2.1) q :=
    hn.contDiffAt.div hd.contDiffAt hq
  unfold lineParameterMap lineParameters
  fun_prop

theorem contDiffAt_toLineCoordinates (q : PointDirection) (hq : q.2.1≠0) :
    ContDiffAt ℝ ⊤ toLineCoordinates q := by
  have hl := contDiffAt_lineParameterMap q hq
  unfold toLineCoordinates
  fun_prop

theorem contDiffOn_toLineCoordinates : ContDiffOn ℝ ⊤ toLineCoordinates directionPatch := by
  intro q hq
  exact (contDiffAt_toLineCoordinates q hq).contDiffWithinAt

theorem contDiff_fromLineCoordinates : ContDiff ℝ ⊤ fromLineCoordinates := by
  unfold fromLineCoordinates linePoint
  fun_prop

def lineCoordinatesHomeomorph : directionPatch≃ₜspeedPatch where
  toFun q := ⟨toLineCoordinates q,toLineCoordinates_mem q q.property⟩
  invFun q := ⟨fromLineCoordinates q,fromLineCoordinates_mem q q.property⟩
  left_inv q := Subtype.ext (from_toLineCoordinates q q.property)
  right_inv q := Subtype.ext (to_fromLineCoordinates q q.property)
  continuous_toFun := by
    exact contDiffOn_toLineCoordinates.continuousOn.domRestrict.subtype_mk
      (fun q : directionPatch => toLineCoordinates_mem q q.property)
  continuous_invFun := by
    exact (contDiff_fromLineCoordinates.continuous.comp continuous_subtype_val).subtype_mk
      (fun q : speedPatch => fromLineCoordinates_mem q q.property)

theorem lineCoordinatesHomeomorph_apply (q : directionPatch) :
    (lineCoordinatesHomeomorph q : LineCoordinates)=toLineCoordinates q := rfl

theorem lineCoordinatesHomeomorph_symm_apply (q : speedPatch) :
    (lineCoordinatesHomeomorph.symm q : PointDirection)=fromLineCoordinates q := rfl

theorem contDiff_lineSection (t speed : ℝ) : ContDiff ℝ ⊤ (lineSection t speed) := by
  unfold lineSection linePoint
  fun_prop

theorem lineParameterMap_lineSection (t speed : ℝ) (hs : speed≠0) (l : LineData) :
    lineParameterMap (lineSection t speed l)=l :=
  lineParameters_linePoint l t speed hs

theorem lineSection_reference (q : PointDirection) (hq : q.2.1≠0) :
    lineSection q.1.1.1 q.2.1 (lineParameterMap q)=q :=
  from_toLineCoordinates q hq

theorem hasStrictFDerivAt_lineParameterMap (q : PointDirection) (hq : q.2.1≠0) :
    HasStrictFDerivAt lineParameterMap (lineParameterDerivative q) q :=
  (contDiffAt_lineParameterMap q hq).hasStrictFDerivAt_fderiv (by simp)

theorem lineParameterDerivative_range (q : PointDirection) (hq : q.2.1≠0) :
    (lineParameterDerivative q).range=⊤ := by
  let J : LineData→L[ℝ]PointDirection :=
    fderiv ℝ (lineSection q.1.1.1 q.2.1) (lineParameterMap q)
  have hj : HasStrictFDerivAt (lineSection q.1.1.1 q.2.1) J (lineParameterMap q) :=
    (contDiff_lineSection q.1.1.1 q.2.1).hasStrictFDerivAt (by simp)
  have hf : HasStrictFDerivAt lineParameterMap (lineParameterDerivative q)
      (lineSection q.1.1.1 q.2.1 (lineParameterMap q)) := by
    simpa only [lineSection_reference q hq] using hasStrictFDerivAt_lineParameterMap q hq
  have hc : HasStrictFDerivAt
      (lineParameterMap ∘ lineSection q.1.1.1 q.2.1)
      ((lineParameterDerivative q).comp J) (lineParameterMap q) :=
    hf.comp (lineParameterMap q) hj
  have he : lineParameterMap ∘ lineSection q.1.1.1 q.2.1=(id : LineData→LineData) := by
    funext l
    exact lineParameterMap_lineSection q.1.1.1 q.2.1 hq l
  rw [he] at hc
  have hh : (lineParameterDerivative q).comp J=ContinuousLinearMap.id ℝ LineData :=
    hc.hasFDerivAt.unique (hasStrictFDerivAt_id (lineParameterMap q)).hasFDerivAt
  apply LinearMap.range_eq_top.mpr
  intro l
  refine ⟨J l,?_⟩
  calc
    _ = ((lineParameterDerivative q).comp J) l := rfl
    _ = l := by rw [hh]; rfl

theorem lineParameterMap_strict_submersion (q : PointDirection) (hq : q.2.1≠0) :
    ∃ D : PointDirection→L[ℝ]LineData,
      HasStrictFDerivAt lineParameterMap D q ∧ D.range=⊤ :=
  ⟨lineParameterDerivative q,hasStrictFDerivAt_lineParameterMap q hq,
    lineParameterDerivative_range q hq⟩

theorem lineParameters_strict_submersion (p : CoordinatePoint) (v : Horizontal) (hv : v.1≠0) :
    ∃ D : PointDirection→L[ℝ]LineData,
      HasStrictFDerivAt (fun q : PointDirection => lineParameters q.1 q.2) D (p,v) ∧ D.range=⊤ :=
  lineParameterMap_strict_submersion (p,v) hv

theorem lineParameters_preimage_null (N : Set LineData) (hN : MeasurableSet N)
    (hnull : (volume : Measure LineData) N=0) :
    (volume : Measure PointDirection) (directionPatch∩lineParameterMap ⁻¹' N)=0 := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure CoordinatePoint) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure PointDirection) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure CoordinatePoint) (volume : Measure Horizontal)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  exact SubmersionNullPreimage.null_pullback_of_strict_submersion volume volume directionPatch
    (fun q hq => lineParameterMap_strict_submersion q hq) N hN hnull

theorem ae_point_direction_avoids_null (N : Set LineData) (hN : MeasurableSet N)
    (hnull : (volume : Measure LineData) N=0) :
    ∀ᵐ q : PointDirection ∂volume,q.2.1≠0 → lineParameterMap q∉N := by
  classical
  apply ae_iff.mpr
  have he : {q : PointDirection | ¬(q.2.1≠0 → lineParameterMap q∉N)}=
      directionPatch∩lineParameterMap ⁻¹' N := by
    ext q
    simp only [directionPatch,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,
      not_imp,not_not]
  rw [he]
  exact lineParameters_preimage_null N hN hnull

theorem ae_point_ae_direction_avoids_null (N : Set LineData) (hN : MeasurableSet N)
    (hnull : (volume : Measure LineData) N=0) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      v.1≠0 → lineParameters p v∉N :=
  Measure.ae_ae_of_ae_prod (ae_point_direction_avoids_null N hN hnull)

end
end RicciVerification.H3PointDirectionLineCoordinates

#print axioms RicciVerification.H3PointDirectionLineCoordinates.PointDirection
#print axioms RicciVerification.H3PointDirectionLineCoordinates.LineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameters
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameterMap
#print axioms RicciVerification.H3PointDirectionLineCoordinates.toLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.fromLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.directionPatch
#print axioms RicciVerification.H3PointDirectionLineCoordinates.speedPatch
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineSection
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameterDerivative
#print axioms RicciVerification.H3PointDirectionLineCoordinates.linePoint_lineParameters
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameters_linePoint
#print axioms RicciVerification.H3PointDirectionLineCoordinates.from_toLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.to_fromLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.toLineCoordinates_mem
#print axioms RicciVerification.H3PointDirectionLineCoordinates.fromLineCoordinates_mem
#print axioms RicciVerification.H3PointDirectionLineCoordinates.rightFlow_linePoint
#print axioms RicciVerification.H3PointDirectionLineCoordinates.positive_speed_time_strictMono
#print axioms RicciVerification.H3PointDirectionLineCoordinates.directionPatch_isOpen
#print axioms RicciVerification.H3PointDirectionLineCoordinates.speedPatch_isOpen
#print axioms RicciVerification.H3PointDirectionLineCoordinates.contDiffAt_lineParameterMap
#print axioms RicciVerification.H3PointDirectionLineCoordinates.contDiffAt_toLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.contDiffOn_toLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.contDiff_fromLineCoordinates
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineCoordinatesHomeomorph
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineCoordinatesHomeomorph_apply
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineCoordinatesHomeomorph_symm_apply
#print axioms RicciVerification.H3PointDirectionLineCoordinates.contDiff_lineSection
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameterMap_lineSection
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineSection_reference
#print axioms RicciVerification.H3PointDirectionLineCoordinates.hasStrictFDerivAt_lineParameterMap
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameterDerivative_range
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameterMap_strict_submersion
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameters_strict_submersion
#print axioms RicciVerification.H3PointDirectionLineCoordinates.lineParameters_preimage_null
#print axioms RicciVerification.H3PointDirectionLineCoordinates.ae_point_direction_avoids_null
#print axioms RicciVerification.H3PointDirectionLineCoordinates.ae_point_ae_direction_avoids_null