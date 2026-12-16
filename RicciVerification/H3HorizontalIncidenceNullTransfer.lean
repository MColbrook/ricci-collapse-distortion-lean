module

public import RicciVerification.H3HorizontalIncidenceChart
public import RicciVerification.H3TwoLegNullTransfer
public import RicciVerification.H3CoordinateIdentification
public import RicciVerification.HeisenbergPointedLineGoodFlags
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual seven-dimensional horizontal-incidence null transfer.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review author drafted
upstream H3 coordinate/null-transfer/flow suppliers and participated in
CK/NY planning, but did not author or supply the rational formulas of the
Root-authored incidence chart. The chart's separate lean_reuse_review
derivation and primary authorship are retained. The present draft author
is excluded from independent reviews of this new implementation and ran
no Lean, SSH, native checks, native logs or Comparator.

PairTime and BridgeData are actual seven-dimensional ordinary products.
Canonical product associators construct an ACTUAL Lebesgue-preserving
rebracketing. The globally polynomial chart inverse is then composed
with that rebracketing, so the canonical differentiable-null-image
result is applied ONLY to PairTime -> PairTime. No dimension-changing
null theorem, Jacobian identity or MP of the incidence inverse is assumed.
Null target sets need not be measurable.

The discriminant-zero pair set is null: the A=a coordinate is a null
hyperplane, and otherwise each fixed B has at most one exceptional C.
For every pair with nonzero discriminant the denominator has at most
one exceptional time, or no exceptional time when the slopes agree.
Thus the final quantifiers are AE LINE PAIRS, then AE t; no claim is
made for every fixed pair or its pole. Arbitrary AE target predicates
are transferred through the actual source patch and its actual inverse.

The bridge-good specialization retains the FOUR ACTUAL pointed flags:
at p along (1,a), at p along the bridge v, at p*exp(v) along v, and at
p*exp(v) along (1,A). These are actual membership plus RELATIVE line
essential phases. Its supporting fixed-direction hypothesis is
FOR EVERY direction v, AE p pointedGood. Measurable Fubini then adds
the slopes and bridge parameters. A merely joint AE(v,p) hypothesis
is NOT evaluated on the null slice v=(1,a). The final zero-box-defect
wrapper DERIVES this stronger fixed-direction hypothesis from the
owned universal-direction zero-defect supplier, after exact rank-one
coordinate identification. No normalization or phase-coverage premise
is silently inserted.

This does not prove CK Lemma 5.7, ambient phase coverage, ordinary
coordinate convexity, halfspace classification or the NY endpoint.
No intrinsic/CC topology or measure instance is installed on raw H3.
Canonical differentiable null-image results retain Sebastien Gouezel's
Apache2 attribution; product/Fubini/associator measures retain Floris
van Doorn's; measurable equivalences retain Johannes Hoelzl's/Mario
Carneiro's; null singleton interfaces retain their original pinned
contributors' notices. All owned chart, pointed-flag, flow, phase and
coordinate suppliers retain their separately recorded authorship. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3HorizontalIncidenceNullTransfer
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart
attribute [local instance] Classical.propDecidable

abbrev Seven := ℝ×(ℝ×(ℝ×(ℝ×(ℝ×(ℝ×ℝ)))))

def pairFlatten : PairTime ≃ᵐ Seven := by
  let e1 : PairTime ≃ᵐ LineData×(LineData×ℝ) := MeasurableEquiv.prodAssoc
  let e2 : LineData×(LineData×ℝ) ≃ᵐ LineData×(ℝ×(Horizontal×ℝ)) :=
    (MeasurableEquiv.refl LineData).prodCongr MeasurableEquiv.prodAssoc
  let e3 : LineData×(ℝ×(Horizontal×ℝ)) ≃ᵐ ℝ×(Horizontal×(ℝ×(Horizontal×ℝ))) :=
    MeasurableEquiv.prodAssoc
  let e4 : (ℝ×(Horizontal×(ℝ×(Horizontal×ℝ)))) ≃ᵐ
      ℝ×(ℝ×(ℝ×(ℝ×(Horizontal×ℝ)))) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc
  let e5 : (ℝ×(ℝ×(ℝ×(ℝ×(Horizontal×ℝ))))) ≃ᵐ Seven :=
    (MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc)))
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

theorem pairFlatten_measurePreserving : MeasurePreserving pairFlatten volume volume := by
  have h1 := volume_preserving_prodAssoc (α₁:=LineData) (β₁:=LineData) (γ₁:=ℝ)
  have h2 := (MeasurePreserving.id (volume : Measure LineData)).prod
    (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=Horizontal) (γ₁:=ℝ))
  have h3 := volume_preserving_prodAssoc
    (α₁:=ℝ) (β₁:=Horizontal) (γ₁:=ℝ×(Horizontal×ℝ))
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ×(Horizontal×ℝ)))
  have h5 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        ((MeasurePreserving.id (volume : Measure ℝ)).prod
          (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ)))))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

def bridgeFlatten : BridgeData ≃ᵐ Seven := by
  let e1 : BridgeData ≃ᵐ CoordinatePoint×(Horizontal×Horizontal) :=
    MeasurableEquiv.prodAssoc
  let e2 : (CoordinatePoint×(Horizontal×Horizontal)) ≃ᵐ
      Horizontal×(ℝ×(Horizontal×Horizontal)) := MeasurableEquiv.prodAssoc
  let e3 : (Horizontal×(ℝ×(Horizontal×Horizontal))) ≃ᵐ
      ℝ×(ℝ×(ℝ×(Horizontal×Horizontal))) := MeasurableEquiv.prodAssoc
  let e4 : (ℝ×(ℝ×(ℝ×(Horizontal×Horizontal)))) ≃ᵐ Seven :=
    (MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc))
  exact e1.trans (e2.trans (e3.trans e4))

theorem bridgeFlatten_measurePreserving : MeasurePreserving bridgeFlatten volume volume := by
  have h1 := volume_preserving_prodAssoc
    (α₁:=CoordinatePoint) (β₁:=Horizontal) (γ₁:=Horizontal)
  have h2 := volume_preserving_prodAssoc
    (α₁:=Horizontal) (β₁:=ℝ) (γ₁:=Horizontal×Horizontal)
  have h3 := volume_preserving_prodAssoc
    (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ×(Horizontal×Horizontal))
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=Horizontal))))
  exact h4.comp (h3.comp (h2.comp h1))

def rebracket : PairTime ≃ᵐ BridgeData :=
  pairFlatten.trans bridgeFlatten.symm

theorem rebracket_measurePreserving : MeasurePreserving rebracket volume volume :=
  (MeasurePreserving.symm bridgeFlatten bridgeFlatten_measurePreserving).comp
    pairFlatten_measurePreserving

theorem contDiff_rebracket : ContDiff ℝ ⊤ (rebracket : PairTime→BridgeData) := by
  change ContDiff ℝ ⊤ (fun u : PairTime =>
    ((((u.1.1.1,u.1.1.2.1),u.1.1.2.2),(u.1.2.1,u.1.2.2.1)),(u.1.2.2.2,u.2)))
  fun_prop

/-- The canonical null-image theorem is applied to ONE seven-dimensional space. -/
theorem inverse_image_null (N : Set BridgeData) (hN : (volume : Measure BridgeData) N=0) :
    (volume : Measure PairTime) (H3HorizontalIncidenceChart.inverse '' N)=0 := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  letI : IsAddHaarMeasure (volume : Measure (LineData×LineData)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure LineData) (volume : Measure LineData)
  letI : IsAddHaarMeasure (volume : Measure PairTime) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (LineData×LineData)) (volume : Measure ℝ)
  let B : Set PairTime := rebracket ⁻¹' N
  let f : PairTime→PairTime := fun u => H3HorizontalIncidenceChart.inverse (rebracket u)
  have hB : (volume : Measure PairTime) B=0 :=
    rebracket_measurePreserving.preimage_null hN
  have hd : DifferentiableOn ℝ f B :=
    (H3HorizontalIncidenceChart.contDiff_inverse.comp contDiff_rebracket).contDiffOn.differentiableOn
      (by simp)
  have hf : (volume : Measure PairTime) (f '' B)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (volume : Measure PairTime) hd hB
  apply measure_mono_null ?_ hf
  rintro u ⟨q,hq,hu⟩
  refine ⟨rebracket.symm q,?_,?_⟩
  · change rebracket (rebracket.symm q)∈N
    simpa only [MeasurableEquiv.apply_symm_apply] using hq
  · simpa only [f,MeasurableEquiv.apply_symm_apply] using hu

theorem ae_forward_on_patch (P : BridgeData→Prop)
    (hP : ∀ᵐ q : BridgeData ∂volume,P q) :
    ∀ᵐ u : PairTime ∂volume,u∈H3HorizontalIncidenceChart.sourcePatch→P (forward u) := by
  apply ae_iff.mpr
  apply measure_mono_null ?_ (inverse_image_null {q : BridgeData | ¬P q} (ae_iff.mp hP))
  intro u hu
  have hh : u∈H3HorizontalIncidenceChart.sourcePatch ∧ ¬P (forward u) := not_imp.mp hu
  exact ⟨forward u,hh.2,inverse_forward u hh.1⟩

/-- A=a is null; otherwise the discriminant equation has at most one C. -/
theorem ae_discriminant_ne_fixed (l : LineData) :
    ∀ᵐ k : LineData ∂volume,discriminant l k≠0 := by
  have hmeas : MeasurableSet {k : LineData | discriminant l k≠0} :=
    ((isOpen_ne (x:=(0 : ℝ))).preimage (by unfold discriminant;fun_prop)).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [(volume : Measure ℝ).ae_ne l.1] with A hA
  have hmeasBC : MeasurableSet {bc : ℝ×ℝ | discriminant l (A,bc)≠0} :=
    ((isOpen_ne (x:=(0 : ℝ))).preimage (by unfold discriminant;fun_prop)).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hmeasBC).mpr
  apply Filter.Eventually.of_forall
  intro B
  have hsub : {C : ℝ | discriminant l (A,(B,C))=0}.Subsingleton := by
    intro c1 hc1 c2 hc2
    change (B-l.2.1)^2+2*(A-l.1)*(c1-l.2.2)=0 at hc1
    change (B-l.2.1)^2+2*(A-l.1)*(c2-l.2.2)=0 at hc2
    have hp : (2*(A-l.1))*(c1-c2)=0 := by nlinarith only [hc1,hc2]
    have hn : 2*(A-l.1)≠0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hA)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)
  apply ae_iff.mpr
  simpa only [not_not] using hsub.measure_zero (volume : Measure ℝ)

theorem ae_discriminant_ne_pairs :
    ∀ᵐ pair : LineData×LineData ∂volume,discriminant pair.1 pair.2≠0 := by
  have hm : MeasurableSet {pair : LineData×LineData | discriminant pair.1 pair.2≠0} :=
    ((isOpen_ne (x:=(0 : ℝ))).preimage (by unfold discriminant;fun_prop)).measurableSet
  exact (Measure.ae_prod_iff_ae_ae hm).mpr
    (Filter.Eventually.of_forall ae_discriminant_ne_fixed)

/-- For each nondegenerate pair, the pole set is empty or a singleton. -/
theorem ae_denominator_ne_of_discriminant (l k : LineData) (hD : discriminant l k≠0) :
    ∀ᵐ t : ℝ ∂volume,denominator ((l,k),t)≠0 := by
  have hsub : {t : ℝ | denominator ((l,k),t)=0}.Subsingleton := by
    intro t ht s hs
    change (k.1-l.1)*t+(k.2.1-l.2.1)=0 at ht
    change (k.1-l.1)*s+(k.2.1-l.2.1)=0 at hs
    by_cases hA : k.1=l.1
    · have hB : k.2.1-l.2.1=0 := by
        rw [hA,sub_self,zero_mul,zero_add] at ht
        exact ht
      exact False.elim (hD (by norm_num [discriminant,hA,hB]))
    · have hp : (k.1-l.1)*(t-s)=0 := by nlinarith only [ht,hs]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hA))
  apply ae_iff.mpr
  simpa only [not_not] using hsub.measure_zero (volume : Measure ℝ)

theorem ae_sourcePatch : ∀ᵐ u : PairTime ∂volume,u∈H3HorizontalIncidenceChart.sourcePatch := by
  apply (Measure.ae_prod_iff_ae_ae H3HorizontalIncidenceChart.sourcePatch_isOpen.measurableSet).mpr
  filter_upwards [ae_discriminant_ne_pairs] with pair hD
  exact ae_denominator_ne_of_discriminant pair.1 pair.2 hD

/-- Arbitrary target AE predicates yield the correct pair-then-time scope.
No measurability premise on P or every-fixed-pair assertion is inserted. -/
theorem ae_pair_time_forward (P : BridgeData→Prop)
    (hP : ∀ᵐ q : BridgeData ∂volume,P q) :
    ∀ᵐ pair : LineData×LineData ∂volume,
      discriminant pair.1 pair.2≠0 ∧
        ∀ᵐ t : ℝ ∂volume,denominator (pair,t)≠0 ∧ P (forward (pair,t)) := by
  have hjoint : ∀ᵐ u : PairTime ∂volume,u∈H3HorizontalIncidenceChart.sourcePatch ∧ P (forward u) := by
    filter_upwards [ae_sourcePatch,ae_forward_on_patch P hP] with u hu hp
    exact ⟨hu,hp hu⟩
  have htimes := Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [ae_discriminant_ne_pairs,htimes] with pair hD ht
  exact ⟨hD,ht⟩

/-- Measurability of the ACTUAL old-coordinate pointed predicate, transported
through the checked continuous linear coordinate equivalences. -/
theorem measurableSet_old_pointedGood (E : Set CoordinatePoint) (hE : MeasurableSet E) :
    MeasurableSet {z : Horizontal×CoordinatePoint |
      H3CoordinateIdentification.pointedGood E z.1 z.2} := by
  let Eg := H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E
  have hEg : MeasurableSet Eg :=
    hE.preimage H3CoordinateIdentification.coordinateLinearEquiv.continuous.measurable
  have hg := HeisenbergPointedLineGoodFlags.measurableSet_pointedGood Eg hEg
  have hc : Continuous (fun z : Horizontal×CoordinatePoint =>
      (H3CoordinateIdentification.horizontalLinearEquiv.symm z.1,
        H3CoordinateIdentification.coordinateLinearEquiv.symm z.2)) :=
    (H3CoordinateIdentification.horizontalLinearEquiv.symm.continuous.comp continuous_fst).prodMk
      (H3CoordinateIdentification.coordinateLinearEquiv.symm.continuous.comp continuous_snd)
  have heq :
      {z : Horizontal×CoordinatePoint | H3CoordinateIdentification.pointedGood E z.1 z.2}=
        (fun z : Horizontal×CoordinatePoint =>
          (H3CoordinateIdentification.horizontalLinearEquiv.symm z.1,
            H3CoordinateIdentification.coordinateLinearEquiv.symm z.2)) ⁻¹'
          {q | HeisenbergPointedLineGoodFlags.pointedGood Eg q.1 q.2} := by
    ext z
    have h := H3CoordinateIdentification.pointedGood_identification E
      (H3CoordinateIdentification.horizontalLinearEquiv.symm z.1)
      (H3CoordinateIdentification.coordinateLinearEquiv.symm z.2)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,Set.mem_ofPred_eq,Set.mem_preimage,Eg] using h.symm
  rw [heq]
  exact hg.preimage hc.measurable

theorem oldRightFlow_measurePreserving (v : Horizontal) (t : ℝ) :
    MeasurePreserving (H3CoordinateIdentification.rightFlow v t)
      (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  have hm := H3CoordinateIdentification.coordinateLinearEquiv_measurePreserving.comp
    ((HeisenbergPointedLineGoodFlags.coordinateRightFlow_measurePreserving
      (H3CoordinateIdentification.horizontalLinearEquiv.symm v) t).comp
        H3CoordinateIdentification.coordinateLinearEquiv_symm_measurePreserving)
  simpa only [Function.comp_def,H3CoordinateIdentification.coordinateRightFlow_symm_identification]
    using hm

theorem continuous_joint_oldRightFlow :
    Continuous (fun q : (Horizontal×ℝ)×CoordinatePoint =>
      H3CoordinateIdentification.rightFlow q.1.1 q.1.2 q.2) := by
  change Continuous (fun q : (Horizontal×ℝ)×CoordinatePoint =>
    ((q.2.1.1+q.1.2*q.1.1.1,q.2.1.2+q.1.2*q.1.1.2),
      q.2.2+(q.1.2*q.1.1.1)*(q.1.2*q.1.1.2)/2+q.2.1.1*(q.1.2*q.1.1.2)))
  fun_prop

/-- The four actual flags needed for an incidence bridge, including the
two ORIGINAL line tangents. They are not flags at an auxiliary slope vector. -/
def BridgeGood (E : Set CoordinatePoint) (q : BridgeData) : Prop :=
  H3CoordinateIdentification.pointedGood E ((1 : ℝ),q.1.2.1) q.1.1 ∧
    H3CoordinateIdentification.pointedGood E q.2 q.1.1 ∧
      H3CoordinateIdentification.pointedGood E q.2
        (H3CoordinateIdentification.rightFlow q.2 1 q.1.1) ∧
        H3CoordinateIdentification.pointedGood E ((1 : ℝ),q.1.2.2)
          (H3CoordinateIdentification.rightFlow q.2 1 q.1.1)

theorem measurableSet_BridgeGood (E : Set CoordinatePoint) (hE : MeasurableSet E) :
    MeasurableSet {q : BridgeData | BridgeGood E q} := by
  have hpg := measurableSet_old_pointedGood E hE
  have hend : Continuous (fun q : BridgeData =>
      H3CoordinateIdentification.rightFlow q.2 1 q.1.1) :=
    by
      have hi : Continuous (fun q : BridgeData => ((q.2,(1 : ℝ)),q.1.1)) := by fun_prop
      exact continuous_joint_oldRightFlow.comp hi
  have h1 : Continuous (fun q : BridgeData => (((1 : ℝ),q.1.2.1),q.1.1)) := by fun_prop
  have h2 : Continuous (fun q : BridgeData => (q.2,q.1.1)) := by fun_prop
  have h3 : Continuous (fun q : BridgeData =>
      (q.2,H3CoordinateIdentification.rightFlow q.2 1 q.1.1)) :=
    continuous_snd.prodMk hend
  have ha : Continuous (fun q : BridgeData => ((1 : ℝ),q.1.2.2)) := by fun_prop
  have h4 : Continuous (fun q : BridgeData =>
      (((1 : ℝ),q.1.2.2),H3CoordinateIdentification.rightFlow q.2 1 q.1.1)) :=
    ha.prodMk hend
  exact (hpg.preimage h1.measurable).inter
    ((hpg.preimage h2.measurable).inter
      ((hpg.preimage h3.measurable).inter (hpg.preimage h4.measurable)))

def bridgeParameterOrder : BridgeData ≃ᵐ (Horizontal×Horizontal)×CoordinatePoint :=
  (MeasurableEquiv.prodAssoc : BridgeData ≃ᵐ CoordinatePoint×(Horizontal×Horizontal)).trans
    (MeasurableEquiv.prodComm : CoordinatePoint×(Horizontal×Horizontal) ≃ᵐ (Horizontal×Horizontal)×CoordinatePoint)

theorem bridgeParameterOrder_measurePreserving :
    MeasurePreserving bridgeParameterOrder volume volume := by
  have ha := volume_preserving_prodAssoc
    (α₁:=CoordinatePoint) (β₁:=Horizontal) (γ₁:=Horizontal)
  have hs : MeasurePreserving
      (MeasurableEquiv.prodComm : CoordinatePoint×(Horizontal×Horizontal) ≃ᵐ
        (Horizontal×Horizontal)×CoordinatePoint) volume volume :=
    Measure.measurePreserving_swap
  exact hs.comp ha

/-- FOR EACH actual direction, AE p is used before Fubini adds the slopes.
This does not restrict a joint AE(v,p) statement to v=(1,a). -/
theorem ae_BridgeGood_of_fixed_pointedGood (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∀ᵐ q : BridgeData ∂volume,BridgeGood E q := by
  have hc : Continuous (fun z : (Horizontal×Horizontal)×CoordinatePoint =>
      ((z.2,z.1.1),z.1.2)) := by fun_prop
  have hm : MeasurableSet {z : (Horizontal×Horizontal)×CoordinatePoint |
      BridgeGood E ((z.2,z.1.1),z.1.2)} :=
    (measurableSet_BridgeGood E hE).preimage hc.measurable
  have hjoint : ∀ᵐ z : (Horizontal×Horizontal)×CoordinatePoint ∂volume,
      BridgeGood E ((z.2,z.1.1),z.1.2) := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply Filter.Eventually.of_forall
    rintro ⟨ab,v⟩
    have h1 := hpg (1,ab.1)
    have h2 := hpg v
    have h3 := EssentialPhaseTransport.ae_comp_of_measurePreserving
      (oldRightFlow_measurePreserving v 1) h2
    have h4 := EssentialPhaseTransport.ae_comp_of_measurePreserving
      (oldRightFlow_measurePreserving v 1) (hpg (1,ab.2))
    filter_upwards [h1,h2,h3,h4] with p hp1 hp2 hp3 hp4
    exact ⟨hp1,hp2,hp3,hp4⟩
  have hb := EssentialPhaseTransport.ae_comp_of_measurePreserving
    bridgeParameterOrder_measurePreserving hjoint
  filter_upwards [hb] with q hq
  rcases q with ⟨⟨p,ab⟩,v⟩
  exact hq

/-- The strong fixed-direction premise above is derived from the actual
universal zero-box-defect hypothesis on the exact rank-one coordinate preimage. -/
theorem ae_old_pointedGood_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(t : ℝ×(ℝ×ℝ)),
      t.1<t.2.1 → t.2.1<t.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v t=0)
    (v : Horizontal) :
    ∀ᵐ p : CoordinatePoint ∂volume,H3CoordinateIdentification.pointedGood E v p := by
  let Eg := H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E
  have hEg : MeasurableSet Eg :=
    hE.preimage H3CoordinateIdentification.coordinateLinearEquiv.continuous.measurable
  have hg := HeisenbergPointedLineGoodFlags.ae_pointedGood_of_zero_defects
    Eg hEg (H3CoordinateIdentification.horizontalLinearEquiv.symm v)
    (fun H t h01 h12 => hzero
      (H3CoordinateIdentification.horizontalLinearEquiv.symm v) H t h01 h12)
  have hb := EssentialPhaseTransport.ae_comp_of_measurePreserving
    H3CoordinateIdentification.coordinateLinearEquiv_symm_measurePreserving hg
  filter_upwards [hb] with p hp
  have hi := H3CoordinateIdentification.pointedGood_identification E
    (H3CoordinateIdentification.horizontalLinearEquiv.symm v)
    (H3CoordinateIdentification.coordinateLinearEquiv.symm p)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hi.mp hp

/-- At an actual good chart parameter, the bridge's endpoint is exactly the
point on the second line, with the original nonsymmetric central term. -/
theorem rightFlow_forward_endpoint (u : PairTime) (hu : denominator u≠0) :
    H3CoordinateIdentification.rightFlow (forward u).2 1 (forward u).1.1=
      linePoint u.1.2 (secondParameter u) := by
  unfold H3CoordinateIdentification.rightFlow
  simp only [one_smul,H3TwoLeg.pointCoordinates_horizontalExp]
  exact endpoint_forward u hu

theorem ae_pair_time_BridgeGood (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∀ᵐ pair : LineData×LineData ∂volume,
      discriminant pair.1 pair.2≠0 ∧
        ∀ᵐ t : ℝ ∂volume,
          denominator (pair,t)≠0 ∧ BridgeGood E (forward (pair,t)) :=
  ae_pair_time_forward (BridgeGood E) (ae_BridgeGood_of_fixed_pointedGood E hE hpg)

/-- Genuine AE line-pair, then AE time, bridge flags from the stronger
all-directions zero-defect input. No phase-coverage or CK classification premise. -/
theorem ae_pair_time_BridgeGood_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(t : ℝ×(ℝ×ℝ)),
      t.1<t.2.1 → t.2.1<t.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v t=0) :
    ∀ᵐ pair : LineData×LineData ∂volume,
      discriminant pair.1 pair.2≠0 ∧
        ∀ᵐ t : ℝ ∂volume,
          denominator (pair,t)≠0 ∧ BridgeGood E (forward (pair,t)) :=
  ae_pair_time_BridgeGood E hE (ae_old_pointedGood_of_zero_box_defects E hE hzero)

end
end RicciVerification.H3HorizontalIncidenceNullTransfer

#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.Seven
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.pairFlatten
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.pairFlatten_measurePreserving
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.bridgeFlatten
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.bridgeFlatten_measurePreserving
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.rebracket
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.rebracket_measurePreserving
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.contDiff_rebracket
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.inverse_image_null
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_forward_on_patch
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_discriminant_ne_fixed
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_discriminant_ne_pairs
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_denominator_ne_of_discriminant
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_sourcePatch
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_pair_time_forward
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.measurableSet_old_pointedGood
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.oldRightFlow_measurePreserving
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.BridgeGood
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.measurableSet_BridgeGood
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.bridgeParameterOrder
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.bridgeParameterOrder_measurePreserving
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_BridgeGood_of_fixed_pointedGood
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_old_pointedGood_of_zero_box_defects
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.rightFlow_forward_endpoint
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_pair_time_BridgeGood
#print axioms RicciVerification.H3HorizontalIncidenceNullTransfer.ae_pair_time_BridgeGood_of_zero_box_defects
