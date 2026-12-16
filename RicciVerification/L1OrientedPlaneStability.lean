module

public import RicciVerification.EssentialBoundaryHyperplaneClassification
public import RicciVerification.EuclideanAELineClassification
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual oriented plane identification and a uniform local-L1 modulus.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The author participated
in upstream coordinate/Haar, sampling, affine and NY/CK planning and is
excluded from independent review of these bodies. No Lean, SSH, native
check, logs or Comparator were run by the draft author.

The ambient geometry here is genuine EuclideanSpace R (Fin 5), with its
canonical Haar volume. The ordinary-product CoordinateSpace 2 is connected
only through the owned genuine coordinateEuclideanEquiv CLE; that map is
not asserted isometric. Actual source coefficients are recovered by evaluating
against the five actual CLE images of source basis vectors; the source gamma
is never identified with the fifth component of an arbitrary Riesz normal.
A nonzero functional is represented by the canonical
Frechet-Riesz normal and normalized by its POSITIVE Euclidean norm.

For L>=0, unit oriented normals with thresholds in [-L,L] form an actual
compact parameter set. Their nearest boundary points lie in the closed
radius-L ball. Disagreement is observed on the OPEN radius-(L+1) ball.
This explicit slack prevents constant-on-the-observed-region ambiguities.
A boundary witness in the closed coordinate cube(H) gives level bound 5H;
the literal open outer cube(5H+1) is an actual finite-volume observation set.

Local AE agreement is first upgraded by positive Haar measure of actual
open strict-opposition sets. All local plane-boundary points then agree,
using small continuous perturbations. No AE assertion is evaluated on a
fixed line or surface. Unit normalization and orientation prove equality
of the actual parameters. Dominated convergence pays continuity of the
actual indicator-disagreement integral; compact minimization OFF the
epsilon-diagonal pays a positive uniform modulus before all plane pairs.

The final center formulas use the actual ordinary symmetric coordinate
w=z-sum(x*y)/2. For gamma!=0,
  center.x_j=-2*beta_j/gamma, center.y_j=2*alpha_j/gamma.
The actual effective coefficients are gamma*(center.y-a.y)/2 and
gamma*(a.x-center.x)/2. Characteristic-center assertions require gamma!=0; the total quotient
definition makes no geometric assertion at gamma=0. Vertical normals remain
in the compact plane family.

Owned Haar-null hyperplanes and coordinate CLE suppliers retain the
separate lean_reuse_review/source_inventory/Primary provenance. Canonical
inner-product duality, positive-open Haar facts, dominated convergence,
finite-dimensional compactness and finite product topology retain the
pinned Mathlib Apache 2.0 notices and original contributors. No imported
implementation or full transitive proof tree is independently re-certified.

This is actual coefficient stability under an explicit bounded-boundary
and observation-domain guard. It proves no Carleson prevalence of angles,
characteristic-center separation across a corona, intrinsic graph
localization, or Naor--Young critical endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1OrientedPlaneStability
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev PlaneSpace := EuclideanSpace ℝ (Fin 5)
abbrev PlaneParam := PlaneSpace×ℝ

def orientedHalfspace (p : PlaneParam) : Set PlaneSpace :=
  {x | p.2<⟪p.1,x⟫_ℝ}

def planeIndicator (p : PlaneParam) : PlaneSpace→ℝ :=
  (orientedHalfspace p).indicator (fun _ => (1 : ℝ))

def planeError (R : ℝ) (p q : PlaneParam) : ℝ :=
  ∫x in Metric.ball (0 : PlaneSpace) R,‖planeIndicator p x-planeIndicator q x‖ ∂volume

def normalizedFamily (L : ℝ) : Set PlaneParam :=
  {p | ‖p.1‖=1 ∧ |p.2|≤L}

theorem isOpen_orientedHalfspace (p : PlaneParam) : IsOpen (orientedHalfspace p) :=
  isOpen_lt continuous_const (innerSL ℝ p.1).continuous

theorem measurable_planeIndicator (p : PlaneParam) : Measurable (planeIndicator p) :=
  measurable_const.indicator (isOpen_orientedHalfspace p).measurableSet

theorem integrableOn_planeIndicator (p : PlaneParam) (R : ℝ) :
    IntegrableOn (planeIndicator p) (Metric.ball (0 : PlaneSpace) R) volume :=
  (integrableOn_const (C:=(1 : ℝ)) measure_ball_ne_top).indicator
    (isOpen_orientedHalfspace p).measurableSet

theorem planeIndicator_difference_le_one (p q : PlaneParam) (x : PlaneSpace) :
    ‖planeIndicator p x-planeIndicator q x‖≤1 := by
  simp only [planeIndicator,orientedHalfspace,Set.indicator_apply,Set.mem_setOf_eq]
  split_ifs <;> norm_num

theorem integrableOn_planeDifference (p q : PlaneParam) (R : ℝ) :
    IntegrableOn (fun x => ‖planeIndicator p x-planeIndicator q x‖)
      (Metric.ball (0 : PlaneSpace) R) volume :=
  ((integrableOn_planeIndicator p R).sub (integrableOn_planeIndicator q R)).norm

theorem planeError_nonneg (R : ℝ) (p q : PlaneParam) : 0≤planeError R p q :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem unit_inner_self {n : PlaneSpace} (hn : ‖n‖=1) : ⟪n,n⟫_ℝ=1 := by
  rw [real_inner_self_eq_norm_sq,hn]
  norm_num

/-- A continuous perturbation gives actual points of an open neighborhood. -/
theorem exists_positive_perturbation (U : Set PlaneSpace) (hU : IsOpen U)
    (x : PlaneSpace) (hx : x∈U) (v : PlaneSpace) :
    ∃t : ℝ,0<t ∧ x+t • v∈U := by
  have hc : Continuous (fun t : ℝ => x+t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hV : IsOpen ((fun t : ℝ => x+t • v) ⁻¹' U) := hU.preimage hc
  have h0 : (0 : ℝ)∈((fun t : ℝ => x+t • v) ⁻¹' U) := by
    simpa only [Set.mem_preimage,zero_smul,add_zero] using hx
  obtain ⟨epsilon,hepsilon,hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0)
  refine ⟨epsilon/2,by linarith only [hepsilon],hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith only [hepsilon])]
  linarith only [hepsilon]

/-- No point in an actual open opposition region survives local AE equality. -/
theorem no_strict_opposition (R : ℝ) (p q : PlaneParam)
    (h : planeIndicator p =ᵐ[volume.restrict (Metric.ball (0 : PlaneSpace) R)] planeIndicator q) :
    ∀x∈Metric.ball (0 : PlaneSpace) R,
      ¬(p.2<⟪p.1,x⟫_ℝ ∧ ⟪q.1,x⟫_ℝ<q.2) := by
  let U : Set PlaneSpace := Metric.ball 0 R∩
    ({x | p.2<⟪p.1,x⟫_ℝ}∩{x | ⟪q.1,x⟫_ℝ<q.2})
  have hU : IsOpen U := Metric.isOpen_ball.inter
    ((isOpen_orientedHalfspace p).inter
      (isOpen_lt (innerSL ℝ q.1).continuous continuous_const))
  have hUae : U =ᵐ[(volume : Measure PlaneSpace)] (∅ : Set PlaneSpace) := by
    filter_upwards [ae_imp_of_ae_restrict h] with x hx
    simp only [Set.mem_empty_iff_false,iff_false]
    intro hxU
    have hleft : planeIndicator p x=1 := by
      simp [planeIndicator,orientedHalfspace,hxU.2.1]
    have hright : planeIndicator q x=0 := by
      have hqneg : ⟪q.1,x⟫_ℝ<q.2 := hxU.2.2
      simp [planeIndicator,orientedHalfspace,not_lt_of_ge hqneg.le]
    have he := hx hxU.1
    rw [hleft,hright] at he
    norm_num at he
  have hempty : U=∅ := (hU.ae_eq_empty_iff_eq (μ:=(volume : Measure PlaneSpace))).mp hUae
  intro x hx hbad
  have hxU : x∈U := ⟨hx,hbad⟩
  rw [hempty] at hxU
  exact hxU

/-- Local boundary identification follows from open perturbations, not from
restricting an ambient AE assertion to a hyperplane. -/
theorem boundary_value_of_local_ae (R : ℝ) (p q : PlaneParam)
    (hn : ‖p.1‖=1)
    (h : planeIndicator p =ᵐ[volume.restrict (Metric.ball (0 : PlaneSpace) R)] planeIndicator q)
    (x : PlaneSpace) (hx : x∈Metric.ball (0 : PlaneSpace) R)
    (hboundary : ⟪p.1,x⟫_ℝ=p.2) : ⟪q.1,x⟫_ℝ=q.2 := by
  have hself := unit_inner_self hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let U : Set PlaneSpace := Metric.ball 0 R∩{y | ⟪q.1,y⟫_ℝ<q.2}
    have hU : IsOpen U := Metric.isOpen_ball.inter
      (isOpen_lt (innerSL ℝ q.1).continuous continuous_const)
    obtain ⟨t,ht,hy⟩ := exists_positive_perturbation U hU x ⟨hx,hlt⟩ p.1
    have hpos : p.2<⟪p.1,x+t • p.1⟫_ℝ := by
      rw [inner_add_right,real_inner_smul_right,hboundary,hself]
      nlinarith only [ht]
    exact no_strict_opposition R p q h _ hy.1 ⟨hpos,hy.2⟩
  · let U : Set PlaneSpace := Metric.ball 0 R∩{y | q.2<⟪q.1,y⟫_ℝ}
    have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_orientedHalfspace q)
    obtain ⟨t,ht,hy⟩ := exists_positive_perturbation U hU x ⟨hx,hgt⟩ (-p.1)
    have hneg : ⟪p.1,x+t • (-p.1)⟫_ℝ<p.2 := by
      rw [inner_add_right,real_inner_smul_right,inner_neg_right,hboundary,hself]
      nlinarith only [ht]
    exact no_strict_opposition R q p h.symm _ hy.1 ⟨hy.2,hneg⟩

/-- The INNER boundary point and the open OUTER domain are explicit. -/
theorem unit_params_eq_of_local_ae (R : ℝ) (p q : PlaneParam)
    (hn : ‖p.1‖=1) (hm : ‖q.1‖=1) (hlevel : |p.2|<R)
    (h : planeIndicator p =ᵐ[volume.restrict (Metric.ball (0 : PlaneSpace) R)] planeIndicator q) :
    p=q := by
  have hnself := unit_inner_self hn
  have hmself := unit_inner_self hm
  let x : PlaneSpace := p.2 • p.1
  have hx : x∈Metric.ball (0 : PlaneSpace) R := by
    simpa only [x,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,hn,mul_one] using hlevel
  have hnx : ⟪p.1,x⟫_ℝ=p.2 := by
    simp only [x,real_inner_smul_right,hnself,mul_one]
  have hqx : ⟪q.1,x⟫_ℝ=q.2 := boundary_value_of_local_ae R p q hn h x hx hnx
  let a : ℝ := ⟪p.1,q.1⟫_ℝ
  have hqa : ⟪q.1,p.1⟫_ℝ=a := real_inner_comm _ _
  let v : PlaneSpace := q.1-a • p.1
  have hnv : ⟪p.1,v⟫_ℝ=0 := by
    simp only [v,inner_sub_right,real_inner_smul_right,hnself]
    dsimp only [a]
    ring
  have hqv : ⟪q.1,v⟫_ℝ=1-a^2 := by
    rw [show v=q.1-a • p.1 from rfl,inner_sub_right,real_inner_smul_right,hmself,hqa]
    ring
  obtain ⟨t,ht,hy⟩ := exists_positive_perturbation (Metric.ball 0 R) Metric.isOpen_ball x hx v
  have hny : ⟪p.1,x+t • v⟫_ℝ=p.2 := by
    rw [inner_add_right,hnx,real_inner_smul_right,hnv,mul_zero,add_zero]
  have hqy := boundary_value_of_local_ae R p q hn h _ hy hny
  rw [inner_add_right,hqx,real_inner_smul_right,hqv] at hqy
  have hmul : t*(1-a^2)=0 := by linarith only [hqy]
  have hzero : 1-a^2=0 := (mul_eq_zero.mp hmul).resolve_left ht.ne'
  have hsq : a^2=1 := by linarith only [hzero]
  obtain ⟨s,hs,hz⟩ := exists_positive_perturbation (Metric.ball 0 R) Metric.isOpen_ball x hx p.1
  have hnz : p.2<⟪p.1,x+s • p.1⟫_ℝ := by
    rw [inner_add_right,hnx,real_inner_smul_right,hnself]
    nlinarith only [hs]
  have hmz : q.2≤⟪q.1,x+s • p.1⟫_ℝ :=
    le_of_not_gt (fun hlt => no_strict_opposition R p q h _ hz ⟨hnz,hlt⟩)
  rw [inner_add_right,hqx,real_inner_smul_right,hqa] at hmz
  have hprod : 0≤s*a := by linarith only [hmz]
  have ha : 0≤a := by
    by_contra hneg
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hs (lt_of_not_ge hneg))
  have ha1 : a=1 := by nlinarith only [hsq,ha]
  have hdiff : ⟪q.1-p.1,q.1-p.1⟫_ℝ=0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hmself,hnself,hqa,
      show ⟪p.1,q.1⟫_ℝ=a from rfl,ha1]
    ring
  have hnormals : q.1=p.1 := sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)
  have hlevels : q.2=p.2 := by
    have he := hqx
    dsimp only [x] at he
    rw [hnormals,real_inner_smul_right,hnself,mul_one] at he
    exact he.symm
  exact Prod.ext hnormals.symm hlevels.symm

theorem normal_level_null (n : PlaneSpace) (hn : n≠0) (c : ℝ) :
    (volume : Measure PlaneSpace) {x | ⟪n,x⟫_ℝ=c}=0 := by
  have hf : (innerSL ℝ n : PlaneSpace→L[ℝ]ℝ)≠0 := by
    intro he
    have hv := congrArg (fun f : PlaneSpace→L[ℝ]ℝ => f n) he
    change ⟪n,n⟫_ℝ=0 at hv
    exact hn (inner_self_eq_zero.mp hv)
  exact RicciVerification.EssentialBoundaryHyperplaneClassification.functionalLevel_null
    (volume : Measure PlaneSpace) (innerSL ℝ n) hf c

theorem scalar_indicator_tendsto {I : Type*} {l : Filter I}
    (f : I→ℝ) (a : ℝ) (hf : Tendsto f l (𝓝 a)) (ha : a≠0) :
    Tendsto (fun i => if 0<f i then (1 : ℝ) else 0) l
      (𝓝 (if 0<a then (1 : ℝ) else 0)) := by
  by_cases hpos : 0<a
  · have he : ∀ᶠ i in l,0<f i := hf.eventually (Ioi_mem_nhds hpos)
    have heq : (fun i => if 0<f i then (1 : ℝ) else 0)=ᶠ[l](fun _ => (1 : ℝ)) :=
      he.mono (fun i hi => if_pos hi)
    rw [if_pos hpos]
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have hneg : a<0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
    have he : ∀ᶠ i in l,f i<0 := hf.eventually (Iio_mem_nhds hneg)
    have heq : (fun i => if 0<f i then (1 : ℝ) else 0)=ᶠ[l](fun _ => (0 : ℝ)) :=
      he.mono (fun i hi => if_neg (not_lt_of_ge hi.le))
    rw [if_neg hpos]
    exact (tendsto_congr' heq).2 tendsto_const_nhds

/-- Genuine local L1 continuity, with hyperplane nullity and a finite
constant dominator both supplied, not postulated. -/
theorem continuousAt_planeError (R : ℝ) (p q : PlaneParam)
    (hp : p.1≠0) (hq : q.1≠0) :
    ContinuousAt (fun r : PlaneParam×PlaneParam => planeError R r.1 r.2) (p,q) := by
  have hlevelp : ∀ᵐ x : PlaneSpace ∂volume,⟪p.1,x⟫_ℝ≠p.2 := by
    rw [ae_iff]
    simpa only [not_not] using normal_level_null p.1 hp p.2
  have hlevelq : ∀ᵐ x : PlaneSpace ∂volume,⟪q.1,x⟫_ℝ≠q.2 := by
    rw [ae_iff]
    simpa only [not_not] using normal_level_null q.1 hq q.2
  have hpoint :
      ∀ᵐ x : PlaneSpace ∂volume.restrict (Metric.ball (0 : PlaneSpace) R),
        Tendsto (fun r : PlaneParam×PlaneParam =>
          ‖planeIndicator r.1 x-planeIndicator r.2 x‖) (𝓝 (p,q))
            (𝓝 ‖planeIndicator p x-planeIndicator q x‖) := by
    filter_upwards [ae_restrict_of_ae hlevelp,ae_restrict_of_ae hlevelq] with x hxp hxq
    have hc1 : Continuous (fun r : PlaneParam×PlaneParam => ⟪r.1.1,x⟫_ℝ-r.1.2) :=
      (continuous_fst.fst.inner continuous_const).sub continuous_fst.snd
    have hc2 : Continuous (fun r : PlaneParam×PlaneParam => ⟪r.2.1,x⟫_ℝ-r.2.2) :=
      (continuous_snd.fst.inner continuous_const).sub continuous_snd.snd
    have ht1 := scalar_indicator_tendsto _ _ (hc1.tendsto (p,q)) (sub_ne_zero.mpr hxp)
    have ht2 := scalar_indicator_tendsto _ _ (hc2.tendsto (p,q)) (sub_ne_zero.mpr hxq)
    have hi1 : Tendsto (fun r : PlaneParam×PlaneParam => planeIndicator r.1 x)
        (𝓝 (p,q)) (𝓝 (planeIndicator p x)) := by
      simpa only [planeIndicator,orientedHalfspace,Set.indicator_apply,
        Set.mem_setOf_eq,sub_pos] using ht1
    have hi2 : Tendsto (fun r : PlaneParam×PlaneParam => planeIndicator r.2 x)
        (𝓝 (p,q)) (𝓝 (planeIndicator q x)) := by
      simpa only [planeIndicator,orientedHalfspace,Set.indicator_apply,
        Set.mem_setOf_eq,sub_pos] using ht2
    exact (hi1.sub hi2).norm
  change Tendsto
    (fun r : PlaneParam×PlaneParam => ∫x in Metric.ball (0 : PlaneSpace) R,
      ‖planeIndicator r.1 x-planeIndicator r.2 x‖ ∂volume)
    (𝓝 (p,q))
    (𝓝 (∫x in Metric.ball (0 : PlaneSpace) R,‖planeIndicator p x-planeIndicator q x‖ ∂volume))
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _x : PlaneSpace => (1 : ℝ))
    (Eventually.of_forall (fun r : PlaneParam×PlaneParam =>
      (integrableOn_planeDifference r.1 r.2 R).aestronglyMeasurable))
    (Eventually.of_forall (fun r : PlaneParam×PlaneParam =>
      Eventually.of_forall (fun x => by
        simpa only [norm_norm] using planeIndicator_difference_le_one r.1 r.2 x)))
    (integrableOn_const (C:=(1 : ℝ)) measure_ball_ne_top) hpoint

theorem planeError_zero_imp_eq (R : ℝ) (p q : PlaneParam)
    (hn : ‖p.1‖=1) (hm : ‖q.1‖=1) (hlevel : |p.2|<R)
    (hzero : planeError R p q=0) : p=q := by
  have hae0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (planeIndicator p x-planeIndicator q x))
      (integrableOn_planeDifference p q R)).mp hzero
  have hae : planeIndicator p =ᵐ[volume.restrict (Metric.ball (0 : PlaneSpace) R)] planeIndicator q :=
    hae0.mono (fun x hx => sub_eq_zero.mp (norm_eq_zero.mp hx))
  exact unit_params_eq_of_local_ae R p q hn hm hlevel hae

theorem isCompact_normalizedFamily (L : ℝ) : IsCompact (normalizedFamily L) := by
  have he : normalizedFamily L=
      (Metric.sphere (0 : PlaneSpace) 1) ×ˢ (Icc (-L) L) := by
    ext p
    simp only [normalizedFamily,Set.mem_setOf_eq,Set.mem_prod,Metric.mem_sphere,
      dist_zero_right,Set.mem_Icc,←abs_le]
  rw [he]
  exact (isCompact_sphere (0 : PlaneSpace) 1).prod isCompact_Icc

/-- A positive local-L1 modulus is constructed BEFORE all oriented plane pairs. -/
theorem exists_uniform_oriented_plane_modulus (L epsilon : ℝ)
    (hL : 0≤L) (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀p∈normalizedFamily L,∀q∈normalizedFamily L,
      planeError (L+1) p q<delta → dist p q<epsilon := by
  let K : Set (PlaneParam×PlaneParam) :=
    (normalizedFamily L ×ˢ normalizedFamily L)∩{r | epsilon≤dist r.1 r.2}
  have hK : IsCompact K :=
    ((isCompact_normalizedFamily L).prod (isCompact_normalizedFamily L)).inter_right
      (isClosed_le continuous_const continuous_dist)
  have hc : ContinuousOn (fun r : PlaneParam×PlaneParam => planeError (L+1) r.1 r.2) K := by
    intro r hr
    have hnp : r.1.1≠0 := by
      intro hz
      have hnorm : ‖r.1.1‖=1 := hr.1.1.1
      simp only [hz,norm_zero] at hnorm
      norm_num at hnorm
    have hnq : r.2.1≠0 := by
      intro hz
      have hnorm : ‖r.2.1‖=1 := hr.1.2.1
      simp only [hz,norm_zero] at hnorm
      norm_num at hnorm
    exact (continuousAt_planeError (L+1) r.1 r.2 hnp hnq).continuousWithinAt
  by_cases hne : K.Nonempty
  · obtain ⟨r,hr,hmin⟩ := hK.exists_isMinOn hne hc
    have hpositive : 0<planeError (L+1) r.1 r.2 := by
      by_contra hh
      have hzero : planeError (L+1) r.1 r.2=0 :=
        le_antisymm (le_of_not_gt hh) (planeError_nonneg _ _ _)
      have heq := planeError_zero_imp_eq (L+1) r.1 r.2
        hr.1.1.1 hr.1.2.1 (by have hv := hr.1.1.2;linarith only [hv]) hzero
      have hsep : epsilon≤dist r.1 r.2 := hr.2
      rw [heq,dist_self] at hsep
      exact (not_lt_of_ge hsep) hepsilon
    refine ⟨planeError (L+1) r.1 r.2/2,by linarith only [hpositive],?_⟩
    intro p hp q hq herr
    by_contra hdist
    have hpq : (p,q)∈K := ⟨⟨hp,hq⟩,le_of_not_gt hdist⟩
    have hle : planeError (L+1) r.1 r.2≤planeError (L+1) p q := hmin hpq
    linarith only [hle,herr,hpositive]
  · refine ⟨1,by norm_num,?_⟩
    intro p hp q hq _herr
    by_contra hdist
    exact hne ⟨(p,q),⟨⟨hp,hq⟩,le_of_not_gt hdist⟩⟩

theorem exists_uniform_normal_and_level_modulus (L epsilon : ℝ)
    (hL : 0≤L) (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀p∈normalizedFamily L,∀q∈normalizedFamily L,
      planeError (L+1) p q<delta →
        dist p.1 q.1<epsilon ∧ |p.2-q.2|<epsilon := by
  obtain ⟨delta,hdelta,hmod⟩ := exists_uniform_oriented_plane_modulus L epsilon hL hepsilon
  refine ⟨delta,hdelta,?_⟩
  intro p hp q hq herr
  have h := hmod p hp q hq herr
  simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using h

/-- Any containing finite-volume observation set, including a containing
bounded box, inherits the SAME modulus; no indicator continuity is assumed. -/
theorem exists_uniform_modulus_on_larger_observation (L epsilon : ℝ)
    (hL : 0≤L) (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀(U : Set PlaneSpace),
      (volume : Measure PlaneSpace) U≠∞ → Metric.ball 0 (L+1)⊆U →
      ∀p∈normalizedFamily L,∀q∈normalizedFamily L,
        (∫x in U,‖planeIndicator p x-planeIndicator q x‖ ∂volume)<delta →
          dist p.1 q.1<epsilon ∧ |p.2-q.2|<epsilon := by
  obtain ⟨delta,hdelta,hmod⟩ := exists_uniform_normal_and_level_modulus L epsilon hL hepsilon
  refine ⟨delta,hdelta,?_⟩
  intro U hfinite hsub p hp q hq herr
  have hpU : IntegrableOn (planeIndicator p) U volume :=
    (integrableOn_const (C:=(1 : ℝ)) hfinite).indicator
      (isOpen_orientedHalfspace p).measurableSet
  have hqU : IntegrableOn (planeIndicator q) U volume :=
    (integrableOn_const (C:=(1 : ℝ)) hfinite).indicator
      (isOpen_orientedHalfspace q).measurableSet
  have hbound : planeError (L+1) p q≤
      ∫x in U,‖planeIndicator p x-planeIndicator q x‖ ∂volume :=
    setIntegral_mono_set (hpU.sub hqU).norm
      (Eventually.of_forall (fun x => norm_nonneg _))
      (Eventually.of_forall (fun x hx => hsub hx))
  exact hmod p hp q hq (hbound.trans_lt herr)


/-- Literal ordinary Euclidean-coordinate cubes; no source CC metric is used. -/
def euclideanCube (H : ℝ) : Set PlaneSpace := {x | ∀i : Fin 5,|x i|≤H}

def openEuclideanCube (H : ℝ) : Set PlaneSpace := {x | ∀i : Fin 5,|x i|<H}

theorem isClosed_euclideanCube (H : ℝ) : IsClosed (euclideanCube H) := by
  have he : euclideanCube H=(⋂i : Fin 5,{x : PlaneSpace | |x i|≤H}) := by
    ext x
    simp only [euclideanCube,Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter (fun i =>
    isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).abs continuous_const)

theorem isOpen_openEuclideanCube (H : ℝ) : IsOpen (openEuclideanCube H) := by
  have he : openEuclideanCube H=(⋂i : Fin 5,{x : PlaneSpace | |x i|<H}) := by
    ext x
    simp only [openEuclideanCube,Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).abs continuous_const)

theorem euclideanCube_norm_le (H : ℝ) (hH : 0≤H) (x : PlaneSpace)
    (hx : x∈euclideanCube H) : ‖x‖≤5*H := by
  have hterm (i : Fin 5) : (x i)^2≤H^2 := by
    have hlo := (abs_le.mp (hx i)).1
    have hhi := (abs_le.mp (hx i)).2
    have hprod := mul_nonneg (sub_nonneg.mpr hhi) (by linarith only [hlo] : 0≤H+x i)
    nlinarith only [hprod]
  have hsq : ‖x‖^2≤5*H^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_i : Fin 5,H^2 := Finset.sum_le_sum (fun i _hi => hterm i)
      _=_ := by simp
  apply (sq_le_sq₀ (norm_nonneg x) (by positivity : 0≤5*H)).mp
  nlinarith only [hsq,sq_nonneg H]

theorem euclideanCube_volume_ne_top (H : ℝ) (hH : 0≤H) :
    (volume : Measure PlaneSpace) (euclideanCube H)≠∞ := by
  have hsub : euclideanCube H⊆Metric.closedBall (0 : PlaneSpace) (5*H) := by
    intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using euclideanCube_norm_le H hH x hx
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

theorem ball_subset_euclideanCube (H : ℝ) :
    Metric.ball (0 : PlaneSpace) H⊆euclideanCube H := by
  intro x hx i
  have hbound : |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hnorm : ‖x‖<H := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  exact hbound.trans hnorm.le

theorem openEuclideanCube_volume_ne_top (H : ℝ) (hH : 0≤H) :
    (volume : Measure PlaneSpace) (openEuclideanCube H)≠∞ := by
  have hsub : openEuclideanCube H⊆euclideanCube H := fun x hx i => (hx i).le
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
    (lt_top_iff_ne_top.mpr (euclideanCube_volume_ne_top H hH)))

theorem ball_subset_openEuclideanCube (H : ℝ) :
    Metric.ball (0 : PlaneSpace) H⊆openEuclideanCube H := by
  intro x hx i
  have hbound : |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hnorm : ‖x‖<H := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  exact hbound.trans_lt hnorm

theorem unit_family_of_cube_boundary (H : ℝ) (hH : 0≤H)
    (p : PlaneParam) (hp : ‖p.1‖=1) (x : PlaneSpace)
    (hx : x∈euclideanCube H) (hboundary : ⟪p.1,x⟫_ℝ=p.2) :
    p∈normalizedFamily (5*H) := by
  refine ⟨hp,?_⟩
  calc
    _=|⟪p.1,x⟫_ℝ| := by rw [hboundary]
    _≤‖p.1‖ * ‖x‖ := abs_real_inner_le_norm p.1 x
    _=‖x‖ := by rw [hp,one_mul]
    _≤5*H := euclideanCube_norm_le H hH x hx

/-- Actual inner/outer BOX version: each boundary meets cube(H), and the
disagreement is measured on the OPEN cube(5H+1). Delta precedes both planes. -/
theorem exists_uniform_inner_outer_cube_modulus (H epsilon : ℝ)
    (hH : 0≤H) (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀p q : PlaneParam,
      ‖p.1‖=1 → ‖q.1‖=1 →
      (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
      (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
      (∫x in openEuclideanCube (5*H+1),‖planeIndicator p x-planeIndicator q x‖ ∂volume)<delta →
        dist p.1 q.1<epsilon ∧ |p.2-q.2|<epsilon := by
  obtain ⟨delta,hdelta,hmod⟩ :=
    exists_uniform_modulus_on_larger_observation (5*H) epsilon (by positivity) hepsilon
  refine ⟨delta,hdelta,?_⟩
  intro p q hp hq hbp hbq herr
  obtain ⟨x,hx,hpx⟩ := hbp
  obtain ⟨y,hy,hqy⟩ := hbq
  exact hmod (openEuclideanCube (5*H+1))
    (openEuclideanCube_volume_ne_top (5*H+1) (by positivity))
    (ball_subset_openEuclideanCube (5*H+1))
    p (unit_family_of_cube_boundary H hH p hp x hx hpx)
    q (unit_family_of_cube_boundary H hH q hq y hy hqy) herr

/-- Total definition; the unit-normal theorem uses exactly n!=0. -/
def normalizePlane (p : PlaneParam) : PlaneParam :=
  (‖p.1‖⁻¹ • p.1,p.2/‖p.1‖)

theorem normalizePlane_unit (p : PlaneParam) (hp : p.1≠0) :
    ‖(normalizePlane p).1‖=1 := by
  have hn : ‖p.1‖≠0 := norm_ne_zero_iff.mpr hp
  rw [normalizePlane,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]

theorem normalizePlane_halfspace (p : PlaneParam) (hp : p.1≠0) :
    orientedHalfspace (normalizePlane p)=orientedHalfspace p := by
  ext x
  simp only [orientedHalfspace,normalizePlane,Set.mem_setOf_eq,real_inner_smul_left]
  have hinv : 0<‖p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hp)
  rw [div_eq_mul_inv,mul_comm (‖p.1‖⁻¹) ⟪p.1,x⟫_ℝ]
  exact mul_lt_mul_iff_left₀ hinv

theorem normalizePlane_boundary (p : PlaneParam) (x : PlaneSpace)
    (hboundary : ⟪p.1,x⟫_ℝ=p.2) :
    ⟪(normalizePlane p).1,x⟫_ℝ=(normalizePlane p).2 := by
  change ⟪‖p.1‖⁻¹ • p.1,x⟫_ℝ=p.2/‖p.1‖
  rw [real_inner_smul_left,hboundary]
  ring

/-- A genuine bounded boundary witness supplies the normalized level bound. -/
theorem normalizePlane_mem_family_of_boundary (p : PlaneParam) (hp : p.1≠0)
    (L : ℝ) (x : PlaneSpace) (hboundary : ⟪p.1,x⟫_ℝ=p.2) (hx : ‖x‖≤L) :
    normalizePlane p∈normalizedFamily L := by
  have hn : 0<‖p.1‖ := norm_pos_iff.mpr hp
  have hc : |p.2|≤‖p.1‖ * L := by
    calc
      _=|⟪p.1,x⟫_ℝ| := by rw [hboundary]
      _≤‖p.1‖ * ‖x‖ := by
        exact abs_real_inner_le_norm p.1 x
      _≤‖p.1‖ * L := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  refine ⟨normalizePlane_unit p hp,?_⟩
  change |p.2/‖p.1‖|≤L
  rw [abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  nlinarith only [hc]

/-- Canonical Frechet-Riesz representation constructs the actual normal. -/
def functionalNormal (f : PlaneSpace→L[ℝ]ℝ) : PlaneSpace :=
  (InnerProductSpace.toDual ℝ PlaneSpace).symm f

theorem functionalNormal_apply (f : PlaneSpace→L[ℝ]ℝ) (x : PlaneSpace) :
    ⟪functionalNormal f,x⟫_ℝ=f x :=
  InnerProductSpace.toDual_symm_apply

theorem functionalNormal_ne_zero (f : PlaneSpace→L[ℝ]ℝ) (hf : f≠0) :
    functionalNormal f≠0 := by
  intro hz
  apply hf
  apply ContinuousLinearMap.ext
  intro x
  change f x=(0 : ℝ)
  have he := functionalNormal_apply f x
  rw [hz,inner_zero_left] at he
  exact he.symm

def euclideanFunctional
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ) :
    PlaneSpace→L[ℝ]ℝ :=
  f.comp RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm.toContinuousLinearMap

theorem euclideanFunctional_ne_zero
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (hf : f≠0) : euclideanFunctional f≠0 := by
  intro hz
  apply hf
  apply ContinuousLinearMap.ext
  intro q
  change f q=(0 : ℝ)
  have he : euclideanFunctional f
      (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q)=0 := by
    rw [hz]
    rfl
  change f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q))=0 at he
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using he

def normalizedCoordinatePlane
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (c : ℝ) : PlaneParam :=
  normalizePlane (functionalNormal (euclideanFunctional f),c)

theorem normalizedCoordinatePlane_unit
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (hf : f≠0) (c : ℝ) :
    ‖(normalizedCoordinatePlane f c).1‖=1 :=
  normalizePlane_unit _ (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf))

theorem normalizedCoordinatePlane_boundary
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (c : ℝ) (q : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2)
    (hboundary : f q=c) :
    ⟪(normalizedCoordinatePlane f c).1,
      RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q⟫_ℝ=
        (normalizedCoordinatePlane f c).2 := by
  apply normalizePlane_boundary
  rw [functionalNormal_apply]
  change f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q))=c
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hboundary

theorem normalizedCoordinatePlane_phase
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (hf : f≠0) (c : ℝ)
    (q : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2) :
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q∈
      orientedHalfspace (normalizedCoordinatePlane f c) ↔ c<f q := by
  rw [normalizedCoordinatePlane,normalizePlane_halfspace _
    (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf))]
  change c<⟪functionalNormal (euclideanFunctional f),
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q⟫_ℝ ↔ c<f q
  rw [functionalNormal_apply]
  change c<f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q)) ↔ c<f q
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem normalizedCoordinatePlane_mem_family
    (f : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2→L[ℝ]ℝ)
    (hf : f≠0) (c L : ℝ)
    (q : RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2)
    (hboundary : f q=c)
    (hq : ‖RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q‖≤L) :
    normalizedCoordinatePlane f c∈normalizedFamily L := by
  apply normalizePlane_mem_family_of_boundary _
    (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf)) L
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q) _ hq
  rw [functionalNormal_apply]
  change f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q))=c
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hboundary

open RicciVerification.HeisenbergCoordinateMeasure

def coefficientLinear (alpha beta : Fin 2→ℝ) (gamma : ℝ) :
    CoordinateSpace 2→ₗ[ℝ]ℝ where
  toFun q := (∑j : Fin 2,alpha j*q.1.1 j)+(∑j : Fin 2,beta j*q.1.2 j)+gamma*q.2
  map_add' q r := by
    simp only [Fin.sum_univ_two,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' s q := by
    simp only [Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def coefficientFunctional (alpha beta : Fin 2→ℝ) (gamma : ℝ) :
    CoordinateSpace 2→L[ℝ]ℝ :=
  (coefficientLinear alpha beta gamma).toContinuousLinearMap

theorem coefficientFunctional_apply (alpha beta : Fin 2→ℝ) (gamma : ℝ)
    (q : CoordinateSpace 2) :
    coefficientFunctional alpha beta gamma q=
      (∑j : Fin 2,alpha j*q.1.1 j)+(∑j : Fin 2,beta j*q.1.2 j)+gamma*q.2 := rfl


/-- Actual ordinary symmetric-coordinate basis labels, not a lattice rotation. -/
def sourceBasis (i : Fin 5) : CoordinateSpace 2 :=
  if i=0 then ((![1,0],0),0)
  else if i=1 then ((![0,1],0),0)
  else if i=2 then ((0,![1,0]),0)
  else if i=3 then ((0,![0,1]),0)
  else ((0,0),1)

def sourceEvaluationVector (i : Fin 5) : PlaneSpace :=
  RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv (sourceBasis i)

def sourceCoefficient (n : PlaneSpace) (i : Fin 5) : ℝ :=
  ⟪n,sourceEvaluationVector i⟫_ℝ

theorem sourceCoefficient_normalized
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) (i : Fin 5) :
    sourceCoefficient (normalizedCoordinatePlane f c).1 i=
      f (sourceBasis i)/‖functionalNormal (euclideanFunctional f)‖ := by
  change ⟪‖functionalNormal (euclideanFunctional f)‖⁻¹ • functionalNormal (euclideanFunctional f),
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv (sourceBasis i)⟫_ℝ=
      f (sourceBasis i)/‖functionalNormal (euclideanFunctional f)‖
  rw [real_inner_smul_left,functionalNormal_apply]
  change ‖functionalNormal (euclideanFunctional f)‖⁻¹ *
      f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm
        (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv (sourceBasis i)))=
      f (sourceBasis i)/‖functionalNormal (euclideanFunctional f)‖
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ring

def originalCoefficientVector (alpha beta : Fin 2→ℝ) (gamma : ℝ) : Fin 5→ℝ :=
  ![alpha 0,alpha 1,beta 0,beta 1,gamma]

theorem coefficientFunctional_sourceBasis
    (alpha beta : Fin 2→ℝ) (gamma : ℝ) (i : Fin 5) :
    coefficientFunctional alpha beta gamma (sourceBasis i)=
      originalCoefficientVector alpha beta gamma i := by
  fin_cases i <;>
    simp [sourceBasis,coefficientFunctional_apply,originalCoefficientVector,Fin.sum_univ_two]

theorem sourceCoefficient_normalized_affine
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (i : Fin 5) :
    sourceCoefficient (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1 i=
      originalCoefficientVector alpha beta gamma i/
        ‖functionalNormal (euclideanFunctional (coefficientFunctional alpha beta gamma))‖ := by
  rw [sourceCoefficient_normalized,coefficientFunctional_sourceBasis]

/-- The actual five SOURCE coefficients have a common modulus even though the
paid CLE is not an isometry. Its finite basis-evaluation bound is constructed. -/
theorem exists_uniform_source_coefficient_cube_modulus (H epsilon : ℝ)
    (hH : 0≤H) (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀p q : PlaneParam,
      ‖p.1‖=1 → ‖q.1‖=1 →
      (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
      (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
      (∫x in openEuclideanCube (5*H+1),‖planeIndicator p x-planeIndicator q x‖ ∂volume)<delta →
        (∀i : Fin 5,|sourceCoefficient p.1 i-sourceCoefficient q.1 i|<epsilon) ∧
          |p.2-q.2|<epsilon := by
  let C : ℝ := 1+∑i : Fin 5,‖sourceEvaluationVector i‖
  have hC1 : 1≤C := by
    have hsum : 0≤∑i : Fin 5,‖sourceEvaluationVector i‖ :=
      Finset.sum_nonneg (fun _i _hi => norm_nonneg _)
    dsimp only [C]
    linarith only [hsum]
  have hC : 0<C := by linarith only [hC1]
  have heps : 0<epsilon/C := div_pos hepsilon hC
  obtain ⟨delta,hdelta,hmod⟩ := exists_uniform_inner_outer_cube_modulus H (epsilon/C) hH heps
  refine ⟨delta,hdelta,?_⟩
  intro p q hp hq hbp hbq herr
  obtain ⟨hdist,hlevel⟩ := hmod p q hp hq hbp hbq herr
  refine ⟨?_,?_⟩
  · intro i
    have hvi : ‖sourceEvaluationVector i‖≤C := by
      have hi : ‖sourceEvaluationVector i‖≤∑j : Fin 5,‖sourceEvaluationVector j‖ :=
        Finset.single_le_sum (fun _j _hj => norm_nonneg _) (Finset.mem_univ i)
      dsimp only [C]
      linarith only [hi]
    have hbound : |sourceCoefficient p.1 i-sourceCoefficient q.1 i|≤dist p.1 q.1*C := by
      change |⟪p.1,sourceEvaluationVector i⟫_ℝ-⟪q.1,sourceEvaluationVector i⟫_ℝ|≤dist p.1 q.1*C
      rw [←inner_sub_left]
      calc
        _≤‖p.1-q.1‖ * ‖sourceEvaluationVector i‖ := by
          exact abs_real_inner_le_norm (p.1-q.1) (sourceEvaluationVector i)
        _≤‖p.1-q.1‖ * C := mul_le_mul_of_nonneg_left hvi (norm_nonneg _)
        _=dist p.1 q.1*C := by rw [dist_eq_norm]
    calc
      _≤dist p.1 q.1*C := hbound
      _<(epsilon/C)*C := mul_lt_mul_of_pos_right hdist hC
      _=epsilon := div_mul_cancel₀ epsilon hC.ne'
  · have hsmall : epsilon/C≤epsilon := by
      apply (div_le_iff₀ hC).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hC1 hepsilon.le
    exact hlevel.trans_le hsmall

theorem coefficientFunctional_eq_zero_iff (alpha beta : Fin 2→ℝ) (gamma : ℝ) :
    coefficientFunctional alpha beta gamma=0 ↔
      (∀j,alpha j=0) ∧ (∀j,beta j=0) ∧ gamma=0 := by
  constructor
  · intro hf
    have heval (q : CoordinateSpace 2) :
        (∑j : Fin 2,alpha j*q.1.1 j)+(∑j : Fin 2,beta j*q.1.2 j)+gamma*q.2=0 := by
      change coefficientFunctional alpha beta gamma q=0
      rw [hf]
      rfl
    refine ⟨?_,?_,?_⟩
    · intro j
      fin_cases j
      · simpa [Fin.sum_univ_two] using heval ((![1,0],0),0)
      · simpa [Fin.sum_univ_two] using heval ((![0,1],0),0)
    · intro j
      fin_cases j
      · simpa [Fin.sum_univ_two] using heval ((0,![1,0]),0)
      · simpa [Fin.sum_univ_two] using heval ((0,![0,1]),0)
    · simpa [Fin.sum_univ_two] using heval ((0,0),1)
  · rintro ⟨ha,hb,hgamma⟩
    apply ContinuousLinearMap.ext
    intro q
    simp [coefficientFunctional_apply,ha,hb,hgamma]

theorem coefficientFunctional_ne_zero (alpha beta : Fin 2→ℝ) (gamma : ℝ)
    (h : (∃j,alpha j≠0) ∨ (∃j,beta j≠0) ∨ gamma≠0) :
    coefficientFunctional alpha beta gamma≠0 := by
  intro hz
  obtain ⟨ha,hb,hgamma⟩ := (coefficientFunctional_eq_zero_iff alpha beta gamma).mp hz
  rcases h with ha' | hb' | hg'
  · obtain ⟨j,hj⟩ := ha'
    exact hj (ha j)
  · obtain ⟨j,hj⟩ := hb'
    exact hj (hb j)
  · exact hg' hgamma

/-- Exact oriented normalization of the actual symmetric-coordinate expression.
The input q is the ordinary symmetric coordinate, with central variable w. -/
theorem normalized_affine_coordinate_phase
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ)
    (h : (∃j,alpha j≠0) ∨ (∃j,beta j≠0) ∨ gamma≠0)
    (q : CoordinateSpace 2) :
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv q∈
      orientedHalfspace (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)) ↔
      0<(∑j : Fin 2,alpha j*q.1.1 j)+(∑j : Fin 2,beta j*q.1.2 j)+gamma*q.2+d := by
  rw [normalizedCoordinatePlane_phase _ (coefficientFunctional_ne_zero alpha beta gamma h),
    coefficientFunctional_apply]
  constructor <;> intro hh <;> linarith only [hh]

def characteristicCenter (alpha beta : Fin 2→ℝ) (gamma : ℝ) : HorizontalSpace 2 :=
  ((fun j => -2*beta j/gamma),(fun j => 2*alpha j/gamma))

def effectiveHorizontalCoefficients (alpha beta : Fin 2→ℝ) (gamma : ℝ)
    (a : CoordinateSpace 2) : HorizontalSpace 2 :=
  ((fun j => alpha j-gamma*a.1.2 j/2),(fun j => beta j+gamma*a.1.1 j/2))

/-- Exact signed recentering of the actual BCH effective coefficients. -/
theorem effectiveHorizontalCoefficients_center
    (alpha beta : Fin 2→ℝ) (gamma : ℝ) (hgamma : gamma≠0) (a : CoordinateSpace 2) :
    effectiveHorizontalCoefficients alpha beta gamma a=
      ((fun j => gamma*((characteristicCenter alpha beta gamma).2 j-a.1.2 j)/2),
       (fun j => gamma*(a.1.1 j-(characteristicCenter alpha beta gamma).1 j)/2)) := by
  apply Prod.ext <;> funext j <;>
    dsimp only [effectiveHorizontalCoefficients,characteristicCenter] <;>
    field_simp [hgamma] <;> ring

theorem effective_zero_iff_characteristic
    (alpha beta : Fin 2→ℝ) (gamma : ℝ) (hgamma : gamma≠0) (a : CoordinateSpace 2) :
    effectiveHorizontalCoefficients alpha beta gamma a=0 ↔
      a.1=characteristicCenter alpha beta gamma := by
  constructor
  · intro hz
    apply Prod.ext
    · funext j
      have he := congrArg (fun v : HorizontalSpace 2 => v.2 j) hz
      change beta j+gamma*a.1.1 j/2=0 at he
      change a.1.1 j=(-2*beta j)/gamma
      apply (eq_div_iff hgamma).mpr
      nlinarith only [he]
    · funext j
      have he := congrArg (fun v : HorizontalSpace 2 => v.1 j) hz
      change alpha j-gamma*a.1.2 j/2=0 at he
      change a.1.2 j=(2*alpha j)/gamma
      apply (eq_div_iff hgamma).mpr
      nlinarith only [he]
  · intro ha
    rw [effectiveHorizontalCoefficients_center alpha beta gamma hgamma]
    apply Prod.ext <;> funext j
    · have he := congrArg (fun v : HorizontalSpace 2 => v.2 j) ha
      change gamma*((characteristicCenter alpha beta gamma).2 j-a.1.2 j)/2=0
      rw [he,sub_self,mul_zero,zero_div]
    · have he := congrArg (fun v : HorizontalSpace 2 => v.1 j) ha
      change gamma*(a.1.1 j-(characteristicCenter alpha beta gamma).1 j)/2=0
      rw [he,sub_self,mul_zero,zero_div]


/-- Positive normalization does not change the characteristic horizontal center;
the algebra actually needs only nonzero common scale and gamma. -/
theorem characteristicCenter_scale
    (alpha beta : Fin 2→ℝ) (gamma : ℝ) (hgamma : gamma≠0)
    (s : ℝ) (hs : s≠0) :
    characteristicCenter (s • alpha) (s • beta) (s*gamma)=
      characteristicCenter alpha beta gamma := by
  apply Prod.ext <;> funext j <;>
    simp only [characteristicCenter,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hs,hgamma] <;> ring

/-- Center continuity is paid only on the genuine nonzero-gamma patch. -/
theorem continuousOn_characteristicCenter :
    ContinuousOn (fun u : HorizontalSpace 2×ℝ =>
      characteristicCenter u.1.1 u.1.2 u.2) {u | u.2≠0} := by
  intro u hu
  have hX : ContinuousAt (fun v : HorizontalSpace 2×ℝ =>
      fun j => -2*v.1.2 j/v.2) u := by
    apply continuousAt_pi.mpr
    intro j
    have hb : Continuous (fun v : HorizontalSpace 2×ℝ => v.1.2 j) :=
      (continuous_apply j).comp continuous_fst.snd
    exact (continuous_const.mul hb).continuousAt.div continuous_snd.continuousAt hu
  have hY : ContinuousAt (fun v : HorizontalSpace 2×ℝ =>
      fun j => 2*v.1.1 j/v.2) u := by
    apply continuousAt_pi.mpr
    intro j
    have ha : Continuous (fun v : HorizontalSpace 2×ℝ => v.1.1 j) :=
      (continuous_apply j).comp continuous_fst.fst
    exact (continuous_const.mul ha).continuousAt.div continuous_snd.continuousAt hu
  have hpair : ContinuousAt
      (fun v : HorizontalSpace 2×ℝ =>
        ((fun j => -2*v.1.2 j/v.2),(fun j => 2*v.1.1 j/v.2))) u := hX.prodMk_nhds hY
  exact hpair.continuousWithinAt

end
end RicciVerification.L1OrientedPlaneStability
end

#print axioms RicciVerification.L1OrientedPlaneStability.PlaneSpace
#print axioms RicciVerification.L1OrientedPlaneStability.PlaneParam
#print axioms RicciVerification.L1OrientedPlaneStability.orientedHalfspace
#print axioms RicciVerification.L1OrientedPlaneStability.planeIndicator
#print axioms RicciVerification.L1OrientedPlaneStability.planeError
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedFamily
#print axioms RicciVerification.L1OrientedPlaneStability.isOpen_orientedHalfspace
#print axioms RicciVerification.L1OrientedPlaneStability.measurable_planeIndicator
#print axioms RicciVerification.L1OrientedPlaneStability.integrableOn_planeIndicator
#print axioms RicciVerification.L1OrientedPlaneStability.planeIndicator_difference_le_one
#print axioms RicciVerification.L1OrientedPlaneStability.integrableOn_planeDifference
#print axioms RicciVerification.L1OrientedPlaneStability.planeError_nonneg
#print axioms RicciVerification.L1OrientedPlaneStability.unit_inner_self
#print axioms RicciVerification.L1OrientedPlaneStability.exists_positive_perturbation
#print axioms RicciVerification.L1OrientedPlaneStability.no_strict_opposition
#print axioms RicciVerification.L1OrientedPlaneStability.boundary_value_of_local_ae
#print axioms RicciVerification.L1OrientedPlaneStability.unit_params_eq_of_local_ae
#print axioms RicciVerification.L1OrientedPlaneStability.normal_level_null
#print axioms RicciVerification.L1OrientedPlaneStability.scalar_indicator_tendsto
#print axioms RicciVerification.L1OrientedPlaneStability.continuousAt_planeError
#print axioms RicciVerification.L1OrientedPlaneStability.planeError_zero_imp_eq
#print axioms RicciVerification.L1OrientedPlaneStability.isCompact_normalizedFamily
#print axioms RicciVerification.L1OrientedPlaneStability.exists_uniform_oriented_plane_modulus
#print axioms RicciVerification.L1OrientedPlaneStability.exists_uniform_normal_and_level_modulus
#print axioms RicciVerification.L1OrientedPlaneStability.exists_uniform_modulus_on_larger_observation
#print axioms RicciVerification.L1OrientedPlaneStability.euclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.openEuclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.isClosed_euclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.isOpen_openEuclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.euclideanCube_norm_le
#print axioms RicciVerification.L1OrientedPlaneStability.euclideanCube_volume_ne_top
#print axioms RicciVerification.L1OrientedPlaneStability.ball_subset_euclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.openEuclideanCube_volume_ne_top
#print axioms RicciVerification.L1OrientedPlaneStability.ball_subset_openEuclideanCube
#print axioms RicciVerification.L1OrientedPlaneStability.unit_family_of_cube_boundary
#print axioms RicciVerification.L1OrientedPlaneStability.exists_uniform_inner_outer_cube_modulus
#print axioms RicciVerification.L1OrientedPlaneStability.normalizePlane
#print axioms RicciVerification.L1OrientedPlaneStability.normalizePlane_unit
#print axioms RicciVerification.L1OrientedPlaneStability.normalizePlane_halfspace
#print axioms RicciVerification.L1OrientedPlaneStability.normalizePlane_boundary
#print axioms RicciVerification.L1OrientedPlaneStability.normalizePlane_mem_family_of_boundary
#print axioms RicciVerification.L1OrientedPlaneStability.functionalNormal
#print axioms RicciVerification.L1OrientedPlaneStability.functionalNormal_apply
#print axioms RicciVerification.L1OrientedPlaneStability.functionalNormal_ne_zero
#print axioms RicciVerification.L1OrientedPlaneStability.euclideanFunctional
#print axioms RicciVerification.L1OrientedPlaneStability.euclideanFunctional_ne_zero
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedCoordinatePlane
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedCoordinatePlane_unit
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedCoordinatePlane_boundary
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedCoordinatePlane_phase
#print axioms RicciVerification.L1OrientedPlaneStability.normalizedCoordinatePlane_mem_family
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientLinear
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientFunctional
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientFunctional_apply
#print axioms RicciVerification.L1OrientedPlaneStability.sourceBasis
#print axioms RicciVerification.L1OrientedPlaneStability.sourceEvaluationVector
#print axioms RicciVerification.L1OrientedPlaneStability.sourceCoefficient
#print axioms RicciVerification.L1OrientedPlaneStability.sourceCoefficient_normalized
#print axioms RicciVerification.L1OrientedPlaneStability.originalCoefficientVector
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientFunctional_sourceBasis
#print axioms RicciVerification.L1OrientedPlaneStability.sourceCoefficient_normalized_affine
#print axioms RicciVerification.L1OrientedPlaneStability.exists_uniform_source_coefficient_cube_modulus
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientFunctional_eq_zero_iff
#print axioms RicciVerification.L1OrientedPlaneStability.coefficientFunctional_ne_zero
#print axioms RicciVerification.L1OrientedPlaneStability.normalized_affine_coordinate_phase
#print axioms RicciVerification.L1OrientedPlaneStability.characteristicCenter
#print axioms RicciVerification.L1OrientedPlaneStability.effectiveHorizontalCoefficients
#print axioms RicciVerification.L1OrientedPlaneStability.effectiveHorizontalCoefficients_center
#print axioms RicciVerification.L1OrientedPlaneStability.effective_zero_iff_characteristic
#print axioms RicciVerification.L1OrientedPlaneStability.characteristicCenter_scale
#print axioms RicciVerification.L1OrientedPlaneStability.continuousOn_characteristicCenter
