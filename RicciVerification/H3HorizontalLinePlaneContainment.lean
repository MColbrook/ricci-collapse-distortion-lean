module

public import RicciVerification.H3CoordinateIdentification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Actual H3 horizontal incidence and the CK4.11 plane-containment step.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these new
bodies and is excluded from independent complete-body review. Earlier owned
coordinate, exponential, flow, symmetric-coordinate and CK/NY planning
contributions retain their separately recorded provenance. No Lean, native
check, SSH, native log or Comparator was run by this draft author.

All lines are literal ranges of H3CoordinateIdentification.rightFlow on the
actual nonsymmetric coordinates ((x,y),z). Arbitrary nonzero directions are
retained, including zero-X directions. Projected lines are literal affine
ranges in R x R. Horizontal planes use the exact raw equation
  q.z-p.z = (p.x+q.x)*(q.y-p.y)/2,
equivalently w(q)-w(p)=omega(p.h,q.h)/2 for w=z-x*y/2.

The triangle calculation is proved directly in the actual coordinates:
three pairwise horizontally related points have zero projected alternating
area. This forces a third horizontal line meeting two transverse lines to
pass through their common point. No Euclidean horizontal triangle, generic
concurrency theorem, affine-plane classifier or saturation theorem is assumed.

The final theorem has TWO explicit geometric inputs:
* every point of G lies on a nonconstant actual horizontal line contained in G;
* two such contained lines have the same projected affine line or intersect.
The second input is precisely the auxiliary exclusion to be supplied later
from actual skew/parallel saturation. It is not proved or hidden here.
The conclusion is containment in a vertical projected-line preimage or in an
actual horizontal plane. Empty G and the common-projection/single-line cases
are included. An actual nonzero continuous linear functional and level are
also constructed in the symmetric coordinates, ready for the generic Haar
AE classifier without an exact-plane-equality auxiliary. No closedness,
measure, essential-boundary properness, exact
plane equality, phase coverage, halfspace classification or NY is asserted.

The incidence organization follows Cheeger--Kleiner, arXiv:0907.3295v2,
Lemma 4.11. The scalar proofs below are newly written for the owned raw
coordinate convention. Canonical product/vector-space and ring/field tactic
reuse retains the pinned Mathlib Apache 2.0 notices and original contributors.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open Set
namespace RicciVerification.H3HorizontalLinePlaneContainment
noncomputable section
open H3TwoLeg
attribute [local instance] Classical.propDecidable

def omega (v w : Horizontal) : ℝ := v.1*w.2-v.2*w.1

def symmetricHeight (p : CoordinatePoint) : ℝ := p.2-p.1.1*p.1.2/2

def HorizontallyRelated (p q : CoordinatePoint) : Prop :=
  q.2-p.2=(p.1.1+q.1.1)*(q.1.2-p.1.2)/2

def fullLine (p : CoordinatePoint) (v : Horizontal) : Set CoordinatePoint :=
  range (fun t : ℝ => H3CoordinateIdentification.rightFlow v t p)

def projectedLine (p : CoordinatePoint) (v : Horizontal) : Set Horizontal :=
  range (fun t : ℝ => p.1+t • v)

def horizontalPlane (p : CoordinatePoint) : Set CoordinatePoint :=
  {q | HorizontallyRelated p q}

def IsUnionOfContainedHorizontalLines (G : Set CoordinatePoint) : Prop :=
  ∀x∈G,∃(p : CoordinatePoint)(v : Horizontal),
    v≠0 ∧ x∈fullLine p v ∧ fullLine p v⊆G

def HasContainedLineIncidence (G : Set CoordinatePoint) : Prop :=
  ∀(p : CoordinatePoint)(v : Horizontal)(q : CoordinatePoint)(w : Horizontal),
    v≠0 → w≠0 → fullLine p v⊆G → fullLine q w⊆G →
      projectedLine p v=projectedLine q w ∨
        (fullLine p v∩fullLine q w).Nonempty

theorem rightFlow_formula (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow v t p=
      ((p.1.1+t*v.1,p.1.2+t*v.2),
        p.2+(t*v.1)*(t*v.2)/2+p.1.1*(t*v.2)) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem mem_fullLine_self (p : CoordinatePoint) (v : Horizontal) :
    p∈fullLine p v := by
  refine ⟨0,?_⟩
  (try dsimp only)
  rw [rightFlow_formula]
  ext <;> simp

theorem omega_smul_both (a b : ℝ) (v w : Horizontal) :
    omega (a • v) (b • w)=a*b*omega v w := by
  simp only [omega,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem omega_swap (v w : Horizontal) : omega w v= -omega v w := by
  unfold omega
  ring

theorem horizontallyRelated_iff_symmetric (p q : CoordinatePoint) :
    HorizontallyRelated p q ↔
      symmetricHeight q-symmetricHeight p=omega p.1 q.1/2 := by
  unfold HorizontallyRelated symmetricHeight omega
  constructor <;> intro h <;> nlinarith only [h]

theorem fullLine_pair_related {p : CoordinatePoint} {v : Horizontal}
    {q r : CoordinatePoint} (hq : q∈fullLine p v) (hr : r∈fullLine p v) :
    HorizontallyRelated q r := by
  rcases hq with ⟨s,rfl⟩
  rcases hr with ⟨t,rfl⟩
  (try dsimp only)
  rw [rightFlow_formula,rightFlow_formula]
  unfold HorizontallyRelated
  dsimp only
  ring

theorem projected_mem_of_mem_fullLine {p q : CoordinatePoint} {v : Horizontal}
    (hq : q∈fullLine p v) : q.1∈projectedLine p v := by
  rcases hq with ⟨t,rfl⟩
  refine ⟨t,?_⟩
  (try dsimp only)
  rw [rightFlow_formula]
  ext <;> rfl

theorem projectedLine_rebase {a p : CoordinatePoint} {v : Horizontal}
    (hp : p∈fullLine a v) : projectedLine p v=projectedLine a v := by
  rcases hp with ⟨s,rfl⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨s+t,?_⟩
    (try dsimp only)
    rw [rightFlow_formula]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · rintro ⟨t,rfl⟩
    refine ⟨t-s,?_⟩
    (try dsimp only)
    rw [rightFlow_formula]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- Nonzero horizontal direction makes the horizontal projection injective
on the ACTUAL full line, including a zero-X direction. -/
theorem eq_of_mem_fullLine_of_projection_eq {a p q : CoordinatePoint}
    {v : Horizontal} (hv : v≠0) (hp : p∈fullLine a v) (hq : q∈fullLine a v)
    (he : p.1=q.1) : p=q := by
  rcases hp with ⟨s,rfl⟩
  rcases hq with ⟨t,rfl⟩
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  (try dsimp only at hx hy)
  rw [rightFlow_formula,rightFlow_formula] at hx hy
  change a.1.1+s*v.1=a.1.1+t*v.1 at hx
  change a.1.2+s*v.2=a.1.2+t*v.2 at hy
  have hst : s=t := by
    by_cases hvx : v.1=0
    · have hvy : v.2≠0 := by
        intro hz
        exact hv (Prod.ext hvx hz)
      have hm : (s-t)*v.2=0 := by nlinarith only [hy]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hvy)
    · have hm : (s-t)*v.1=0 := by nlinarith only [hx]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hvx)
  rw [hst]

theorem exists_smul_of_omega_zero {v w : Horizontal} (hv : v≠0)
    (h : omega v w=0) : ∃c : ℝ,w=c • v := by
  have he : v.1*w.2-v.2*w.1=0 := h
  by_cases hvx : v.1=0
  · have hvy : v.2≠0 := by
      intro hz
      exact hv (Prod.ext hvx hz)
    refine ⟨w.2/v.2,?_⟩
    ext
    · change w.1=(w.2/v.2)*v.1
      rw [hvx,mul_zero]
      have hm : v.2*w.1=0 := by rw [hvx] at he; nlinarith only [he]
      exact (mul_eq_zero.mp hm).resolve_left hvy
    · change w.2=(w.2/v.2)*v.2
      field_simp [hvy]
  · refine ⟨w.1/v.1,?_⟩
    ext
    · change w.1=(w.1/v.1)*v.1
      field_simp [hvx]
    · change w.2=(w.1/v.1)*v.2
      field_simp [hvx]
      nlinarith only [he]

theorem projectedLine_subset_of_omega_zero (p : CoordinatePoint)
    {v w : Horizontal} (hv : v≠0) (h : omega v w=0) :
    projectedLine p w⊆projectedLine p v := by
  obtain ⟨c,hc⟩ := exists_smul_of_omega_zero hv h
  rintro x ⟨t,rfl⟩
  refine ⟨t*c,?_⟩
  dsimp only
  rw [hc,smul_smul]

theorem projectedLine_eq_of_omega_zero (p : CoordinatePoint)
    {v w : Horizontal} (hv : v≠0) (hw : w≠0) (h : omega v w=0) :
    projectedLine p v=projectedLine p w := by
  apply Set.Subset.antisymm
  · apply projectedLine_subset_of_omega_zero p hw
    rw [omega_swap,h,neg_zero]
  · exact projectedLine_subset_of_omega_zero p hv h

theorem omega_ne_zero_of_distinct_projectedLines
    {a b p : CoordinatePoint} {v w : Horizontal}
    (hv : v≠0) (hw : w≠0) (hp1 : p∈fullLine a v) (hp2 : p∈fullLine b w)
    (hne : projectedLine a v≠projectedLine b w) : omega v w≠0 := by
  intro hz
  apply hne
  calc
    projectedLine a v=projectedLine p v := (projectedLine_rebase hp1).symm
    _=projectedLine p w := projectedLine_eq_of_omega_zero p hv hw hz
    _=projectedLine b w := projectedLine_rebase hp2

/-- The nontrivial horizontal triangle is impossible in the actual raw convention. -/
theorem horizontal_triangle_omega_zero (p q r : CoordinatePoint)
    (hpq : HorizontallyRelated p q) (hpr : HorizontallyRelated p r)
    (hqr : HorizontallyRelated q r) :
    omega (q.1-p.1) (r.1-p.1)=0 := by
  unfold HorizontallyRelated at hpq hpr hqr
  unfold omega
  dsimp only [Prod.fst_sub,Prod.snd_sub]
  nlinarith only [hpq,hpr,hqr]

theorem projected_intersection_at_base (p : CoordinatePoint) (v w x : Horizontal)
    (hvw : omega v w≠0)
    (hxv : x∈projectedLine p v) (hxw : x∈projectedLine p w) : x=p.1 := by
  rcases hxv with ⟨s,hs⟩
  rcases hxw with ⟨t,ht⟩
  have hx := congrArg Prod.fst (hs.trans ht.symm)
  have hy := congrArg Prod.snd (hs.trans ht.symm)
  change p.1.1+s*v.1=p.1.1+t*w.1 at hx
  change p.1.2+s*v.2=p.1.2+t*w.2 at hy
  have hm : s*omega v w=0 := by
    unfold omega
    have hx' := congrArg (fun u : ℝ => u*w.2) hx
    have hy' := congrArg (fun u : ℝ => u*w.1) hy
    nlinarith only [hx',hy']
  have hs0 : s=0 := (mul_eq_zero.mp hm).resolve_right hvw
  dsimp only at hs
  rw [hs0,zero_smul,add_zero] at hs
  exact hs.symm

theorem projected_intersection_unique {a b p : CoordinatePoint} {v w x : Horizontal}
    (hp1 : p∈fullLine a v) (hp2 : p∈fullLine b w) (hvw : omega v w≠0)
    (hxv : x∈projectedLine a v) (hxw : x∈projectedLine b w) : x=p.1 := by
  apply projected_intersection_at_base p v w x hvw
  · rwa [projectedLine_rebase hp1]
  · rwa [projectedLine_rebase hp2]

/-- A horizontally related pair, one point on each transverse line through p,
has one endpoint equal to p; the missing Euclidean triangle is derived. -/
theorem triangle_on_transverse_lines
    {a b p q r : CoordinatePoint} {v w : Horizontal}
    (hvw : omega v w≠0)
    (hp1 : p∈fullLine a v) (hp2 : p∈fullLine b w)
    (hq : q∈fullLine a v) (hr : r∈fullLine b w)
    (hqr : HorizontallyRelated q r) : q=p ∨ r=p := by
  have htri := horizontal_triangle_omega_zero p q r
    (fullLine_pair_related hp1 hq) (fullLine_pair_related hp2 hr) hqr
  obtain ⟨s,hs⟩ := hq
  obtain ⟨s0,hs0⟩ := hp1
  obtain ⟨t,ht⟩ := hr
  obtain ⟨t0,ht0⟩ := hp2
  have hd1 : q.1-p.1=(s-s0) • v := by
    rw [←hs,←hs0]
    dsimp only
    rw [rightFlow_formula,rightFlow_formula]
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hd2 : r.1-p.1=(t-t0) • w := by
    rw [←ht,←ht0]
    dsimp only
    rw [rightFlow_formula,rightFlow_formula]
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [hd1,hd2,omega_smul_both] at htri
  have hm : (s-s0)*(t-t0)=0 := (mul_eq_zero.mp htri).resolve_right hvw
  rcases mul_eq_zero.mp hm with h|h
  · left
    rw [←hs,←hs0,sub_eq_zero.mp h]
  · right
    rw [←ht,←ht0,sub_eq_zero.mp h]


/-- The incidence alternatives alone force a third contained line through the
intersection of the two different projected lines. No saturation is hidden. -/
theorem mem_thirdLine_of_incidence
    {a b c p : CoordinatePoint} {v w u : Horizontal}
    (hv : v≠0) (hw : w≠0)
    (hp1 : p∈fullLine a v) (hp2 : p∈fullLine b w)
    (hne : projectedLine a v≠projectedLine b w)
    (h1 : projectedLine a v=projectedLine c u ∨ (fullLine a v∩fullLine c u).Nonempty)
    (h2 : projectedLine b w=projectedLine c u ∨ (fullLine b w∩fullLine c u).Nonempty) :
    p∈fullLine c u := by
  have hvw := omega_ne_zero_of_distinct_projectedLines hv hw hp1 hp2 hne
  rcases h1 with hproj1|hinter1
  · rcases h2 with hproj2|hinter2
    · exact False.elim (hne (hproj1.trans hproj2.symm))
    · rcases hinter2 with ⟨q,hq2,hq3⟩
      have hqproj1 : q.1∈projectedLine a v := by
        rw [hproj1]
        exact projected_mem_of_mem_fullLine hq3
      have hqproj2 := projected_mem_of_mem_fullLine hq2
      have hqp := projected_intersection_unique hp1 hp2 hvw hqproj1 hqproj2
      have he := eq_of_mem_fullLine_of_projection_eq hw hq2 hp2 hqp
      simpa only [he] using hq3
  · rcases hinter1 with ⟨q,hq1,hq3⟩
    rcases h2 with hproj2|hinter2
    · have hqproj1 := projected_mem_of_mem_fullLine hq1
      have hqproj2 : q.1∈projectedLine b w := by
        rw [hproj2]
        exact projected_mem_of_mem_fullLine hq3
      have hqp := projected_intersection_unique hp1 hp2 hvw hqproj1 hqproj2
      have he := eq_of_mem_fullLine_of_projection_eq hv hq1 hp1 hqp
      simpa only [he] using hq3
    · rcases hinter2 with ⟨r,hr2,hr3⟩
      rcases triangle_on_transverse_lines hvw hp1 hp2 hq1 hr2
        (fullLine_pair_related hq3 hr3) with h|h
      · simpa only [h] using hq3
      · simpa only [h] using hr3

/-- Actual three-line concurrency, including the cases where the third line
coincides with one of the first two. Only the first two projected lines differ. -/
theorem three_lines_concurrent
    {a b c : CoordinatePoint} {v w u : Horizontal}
    (hv : v≠0) (hw : w≠0)
    (hne : projectedLine a v≠projectedLine b w)
    (h12 : (fullLine a v∩fullLine b w).Nonempty)
    (h13 : (fullLine a v∩fullLine c u).Nonempty)
    (h23 : (fullLine b w∩fullLine c u).Nonempty) :
    ∃p : CoordinatePoint,p∈fullLine a v ∧ p∈fullLine b w ∧ p∈fullLine c u := by
  rcases h12 with ⟨p,hp1,hp2⟩
  exact ⟨p,hp1,hp2,
    mem_thirdLine_of_incidence hv hw hp1 hp2 hne (Or.inr h13) (Or.inr h23)⟩

theorem mem_horizontalPlane_iff (p q : CoordinatePoint) :
    q∈horizontalPlane p ↔ q.2-p.2=(p.1.1+q.1.1)*(q.1.2-p.1.2)/2 := Iff.rfl

theorem mem_horizontalPlane_iff_symmetric (p q : CoordinatePoint) :
    q∈horizontalPlane p ↔ symmetricHeight q-symmetricHeight p=omega p.1 q.1/2 :=
  horizontallyRelated_iff_symmetric p q

/-- CK4.11's actual incidence/plane step. The union-of-contained-lines and
projection-equality-or-intersection premises are explicit; no conclusion about
saturation, properness, exact plane equality or phases is an input or output. -/
theorem subset_vertical_or_horizontal
    (G : Set CoordinatePoint)
    (hUnion : IsUnionOfContainedHorizontalLines G)
    (hInc : HasContainedLineIncidence G) :
    (∃(p : CoordinatePoint)(v : Horizontal),v≠0 ∧
      G⊆{q : CoordinatePoint | q.1∈projectedLine p v}) ∨
      ∃p : CoordinatePoint,G⊆horizontalPlane p := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨x,hx⟩ := hG
    obtain ⟨a,v,hv,hxv,haG⟩ := hUnion x hx
    by_cases hsame : ∀(b : CoordinatePoint)(w : Horizontal),
        w≠0 → fullLine b w⊆G → projectedLine b w=projectedLine a v
    · left
      refine ⟨a,v,hv,?_⟩
      intro q hq
      obtain ⟨b,w,hw,hqw,hbG⟩ := hUnion q hq
      have hp := projected_mem_of_mem_fullLine hqw
      change q.1∈projectedLine a v
      simpa only [hsame b w hw hbG] using hp
    · push_neg at hsame
      obtain ⟨b,w,hw,hbG,hne'⟩ := hsame
      have hne : projectedLine a v≠projectedLine b w := Ne.symm hne'
      have hinter := (hInc a v b w hv hw haG hbG).resolve_left hne
      rcases hinter with ⟨p,hp1,hp2⟩
      right
      refine ⟨p,?_⟩
      intro q hq
      obtain ⟨c,u,hu,hqu,hcG⟩ := hUnion q hq
      have hp3 : p∈fullLine c u :=
        mem_thirdLine_of_incidence hv hw hp1 hp2 hne
          (hInc a v c u hv hu haG hcG) (hInc b w c u hw hu hbG hcG)
      exact fullLine_pair_related hp3 hqu
  · left
    refine ⟨0,((1 : ℝ),0),by norm_num,?_⟩
    intro q hq
    exact False.elim (hG ⟨q,hq⟩)


/-- Explicit old-coordinate symmetric chart; no raw-point instance is installed. -/
def symmetricPoint (q : CoordinatePoint) : CoordinatePoint := (q.1,symmetricHeight q)

/-- Coefficients (-v.y,v.x,0), hence a genuine nonzero functional when v != 0. -/
def verticalFunctional (v : Horizontal) : CoordinatePoint→L[ℝ]ℝ :=
  let px : CoordinatePoint→L[ℝ]ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Horizontal ℝ)
  let py : CoordinatePoint→L[ℝ]ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Horizontal ℝ)
  v.1 • py-v.2 • px

theorem verticalFunctional_apply (v : Horizontal) (q : CoordinatePoint) :
    verticalFunctional v q=omega v q.1 := rfl

theorem verticalFunctional_ne_zero (v : Horizontal) (hv : v≠0) :
    verticalFunctional v≠0 := by
  intro h
  have hx : v.1=0 := by
    have he := congrArg (fun f : CoordinatePoint→L[ℝ]ℝ => f (((0,1),0) : CoordinatePoint)) h
    simpa [verticalFunctional_apply,omega] using he
  have hy : -v.2=0 := by
    have he := congrArg (fun f : CoordinatePoint→L[ℝ]ℝ => f (((1,0),0) : CoordinatePoint)) h
    simpa [verticalFunctional_apply,omega] using he
  exact hv (Prod.ext hx (neg_eq_zero.mp hy))

/-- Coefficients (p.y/2,-p.x/2,1); its central coefficient is exactly one. -/
def horizontalFunctional (p : CoordinatePoint) : CoordinatePoint→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ Horizontal ℝ)-(1/2 : ℝ) • verticalFunctional p.1

theorem horizontalFunctional_apply (p q : CoordinatePoint) :
    horizontalFunctional p q=q.2-omega p.1 q.1/2 := by
  change q.2-(1/2 : ℝ)*omega p.1 q.1=q.2-omega p.1 q.1/2
  ring

theorem horizontalFunctional_ne_zero (p : CoordinatePoint) :
    horizontalFunctional p≠0 := by
  intro h
  have he := congrArg (fun f : CoordinatePoint→L[ℝ]ℝ => f ((0,1) : CoordinatePoint)) h
  have hz : (1 : ℝ)=0 := by
    simpa [horizontalFunctional_apply,omega] using he
  exact one_ne_zero hz

/-- The usable AE-classification interface: an ACTUAL nonzero continuous
linear functional and level in SYMMETRIC coordinates. No exact-plane equality
or ordinary raw-coordinate convexity is needed or asserted. -/
theorem exists_symmetric_affine_constraint
    (G : Set CoordinatePoint)
    (hUnion : IsUnionOfContainedHorizontalLines G)
    (hInc : HasContainedLineIncidence G) :
    ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
      G⊆{q : CoordinatePoint | f (symmetricPoint q)=c} := by
  rcases subset_vertical_or_horizontal G hUnion hInc with hvertical|hhorizontal
  · obtain ⟨p,v,hv,hG⟩ := hvertical
    refine ⟨verticalFunctional v,omega v p.1,verticalFunctional_ne_zero v hv,?_⟩
    intro q hq
    obtain ⟨t,ht⟩ := hG hq
    change omega v q.1=omega v p.1
    rw [←ht]
    simp only [omega,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · obtain ⟨p,hG⟩ := hhorizontal
    refine ⟨horizontalFunctional p,symmetricHeight p,horizontalFunctional_ne_zero p,?_⟩
    intro q hq
    have hq' := (mem_horizontalPlane_iff_symmetric p q).mp (hG hq)
    change symmetricHeight q-(1/2 : ℝ)*omega p.1 q.1=symmetricHeight p
    nlinarith only [hq']


end
end RicciVerification.H3HorizontalLinePlaneContainment
end

#print axioms RicciVerification.H3HorizontalLinePlaneContainment.omega
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.symmetricHeight
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.HorizontallyRelated
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.fullLine
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projectedLine
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontalPlane
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.IsUnionOfContainedHorizontalLines
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.HasContainedLineIncidence
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.rightFlow_formula
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.mem_fullLine_self
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.omega_smul_both
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.omega_swap
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontallyRelated_iff_symmetric
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.fullLine_pair_related
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projected_mem_of_mem_fullLine
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projectedLine_rebase
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.eq_of_mem_fullLine_of_projection_eq
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.exists_smul_of_omega_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projectedLine_subset_of_omega_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projectedLine_eq_of_omega_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.omega_ne_zero_of_distinct_projectedLines
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontal_triangle_omega_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projected_intersection_at_base
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.projected_intersection_unique
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.triangle_on_transverse_lines
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.mem_thirdLine_of_incidence
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.three_lines_concurrent
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.mem_horizontalPlane_iff
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.mem_horizontalPlane_iff_symmetric
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.subset_vertical_or_horizontal
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.symmetricPoint
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.verticalFunctional
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.verticalFunctional_apply
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.verticalFunctional_ne_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontalFunctional
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontalFunctional_apply
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.horizontalFunctional_ne_zero
#print axioms RicciVerification.H3HorizontalLinePlaneContainment.exists_symmetric_affine_constraint
