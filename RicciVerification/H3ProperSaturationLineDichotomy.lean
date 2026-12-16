module

public import RicciVerification.H3HorizontalLinePlaneContainment
public import RicciVerification.H3PointDirectionLineCoordinates
public import RicciVerification.H3SkewLineSaturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proper actual H3 line saturation implies the full incidence dichotomy.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these new
bodies and is excluded from independent review. The Source_inventory-authored
canonical/LineData saturation suppliers, primary-authored LineData incidence
charts and separately credited coordinate/flow/point-direction/plane-containment
implementations retain their recorded provenance. This author did not execute
Lean/native checks, SSH, native logs, a kernel replay or Comparator.

The set G is ACTUALLY proper and satisfies actual two-distinct-point horizontal
line saturation. The desired projected-equality-or-intersection alternative
is derived here for arbitrary nonzero horizontal directions, not assumed.

An explicit finite choice s in {0,1,2} makes BOTH sheared directions have
nonzero X component. The actual raw-coordinate shear is
  T_s((x,y),z)=((x+s*y,y),z+s*y^2/2).
Its inverse, group/flow covariance and set/saturation/properness transport
are algebraically proved. No MP, determinant, topology or chart assumption
is needed. A single quarter-turn would not suffice for a general pair.

On the resulting nonzero-X patch, the literal full flow range equals the
literal LineData range by the actual point-direction chart and surjective
physical time, with signed speeds retained. The nonparallel case uses the
actual Source discriminant/height-gap identity: a nonzero discriminant would
force G=univ, while zero gives an actual common point. Projected-parallel
distinct intercepts likewise force G=univ. Equal slope/intercept means equal
projected lines even when the raw central offsets differ.

The final theorem supplies precisely HasContainedLineIncidence G from the
separately authored plane-containment module. The optional final corollary
constructs its actual nonzero symmetric affine constraint after the explicit
union-of-contained-lines input. No essential-boundary properness, union-of-lines
fact, halfspace classification, exact-plane equality or NY conclusion is
manufactured. Canonical sets, products and real ring/field tactics retain
their pinned Mathlib Apache 2.0 attribution and original contributors.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open Set
namespace RicciVerification.H3ProperSaturationLineDichotomy
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3PointDirectionLineCoordinates
  H3HorizontalLinePlaneContainment
attribute [local instance] Classical.propDecidable

def horizontalShear (s : ℝ) (v : Horizontal) : Horizontal := (v.1+s*v.2,v.2)

def pointShear (s : ℝ) (p : CoordinatePoint) : CoordinatePoint :=
  ((p.1.1+s*p.1.2,p.1.2),p.2+s*p.1.2^2/2)

theorem horizontalShear_inverse (s : ℝ) (v : Horizontal) :
    horizontalShear (-s) (horizontalShear s v)=v := by
  ext <;> dsimp only [horizontalShear] <;> ring

theorem horizontalShear_inverse' (s : ℝ) (v : Horizontal) :
    horizontalShear s (horizontalShear (-s) v)=v := by
  ext <;> dsimp only [horizontalShear] <;> ring

theorem pointShear_inverse (s : ℝ) (p : CoordinatePoint) :
    pointShear (-s) (pointShear s p)=p := by
  ext <;> dsimp only [pointShear] <;> ring

theorem pointShear_inverse' (s : ℝ) (p : CoordinatePoint) :
    pointShear s (pointShear (-s) p)=p := by
  ext <;> dsimp only [pointShear] <;> ring

def pointShearEquiv (s : ℝ) : CoordinatePoint≃CoordinatePoint where
  toFun := pointShear s
  invFun := pointShear (-s)
  left_inv := pointShear_inverse s
  right_inv := pointShear_inverse' s

theorem horizontalShear_injective (s : ℝ) : Function.Injective (horizontalShear s) := by
  intro v w he
  have h := congrArg (horizontalShear (-s)) he
  simpa only [horizontalShear_inverse] using h

theorem pointShear_injective (s : ℝ) : Function.Injective (pointShear s) :=
  (pointShearEquiv s).injective

theorem pointShear_mul (s : ℝ) (p q : CoordinatePoint) :
    pointShear s (coordinateMul p q)=coordinateMul (pointShear s p) (pointShear s q) := by
  ext <;> dsimp only [pointShear,coordinateMul] <;> ring

theorem pointShear_flow (s : ℝ) (p : CoordinatePoint) (v : Horizontal) (t : ℝ) :
    pointShear s (H3CoordinateIdentification.rightFlow v t p)=
      H3CoordinateIdentification.rightFlow (horizontalShear s v) t (pointShear s p) := by
  rw [rightFlow_formula,rightFlow_formula]
  ext <;> dsimp only [pointShear,horizontalShear] <;> ring

theorem horizontalShear_affine (s t : ℝ) (p v : Horizontal) :
    horizontalShear s (p+t • v)=horizontalShear s p+t • horizontalShear s v := by
  ext <;> simp only [horizontalShear,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def shearedSet (s : ℝ) (G : Set CoordinatePoint) : Set CoordinatePoint :=
  pointShear s '' G

theorem mem_shearedSet_iff (s : ℝ) (G : Set CoordinatePoint) (q : CoordinatePoint) :
    q∈shearedSet s G ↔ pointShear (-s) q∈G := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa only [pointShear_inverse] using hp
  · intro hq
    exact ⟨pointShear (-s) q,hq,pointShear_inverse' s q⟩

theorem shearedSet_proper (s : ℝ) (G : Set CoordinatePoint) (hproper : G≠univ) :
    shearedSet s G≠univ := by
  intro hall
  apply hproper
  apply Set.eq_univ_iff_forall.mpr
  intro q
  have hq : pointShear s q∈shearedSet s G := by rw [hall];exact Set.mem_univ _
  have hi := (mem_shearedSet_iff s G (pointShear s q)).mp hq
  simpa only [pointShear_inverse] using hi

theorem shearedSet_saturated (s : ℝ) (G : Set CoordinatePoint)
    (hG : H3CanonicalSkewSaturation.HorizontalLineSaturated G) :
    H3CanonicalSkewSaturation.HorizontalLineSaturated (shearedSet s G) := by
  intro p v a b hne ha hb r
  apply (mem_shearedSet_iff s G _).mpr
  rw [pointShear_flow]
  have ha' := (mem_shearedSet_iff s G _).mp ha
  have hb' := (mem_shearedSet_iff s G _).mp hb
  rw [pointShear_flow] at ha' hb'
  have hne' :
      H3CoordinateIdentification.rightFlow (horizontalShear (-s) v) a (pointShear (-s) p)≠
        H3CoordinateIdentification.rightFlow (horizontalShear (-s) v) b (pointShear (-s) p) := by
    intro he
    apply hne
    apply pointShear_injective (-s)
    simpa only [pointShear_flow] using he
  exact hG (pointShear (-s) p) (horizontalShear (-s) v) a b hne' ha' hb' r

theorem image_fullLine (s : ℝ) (p : CoordinatePoint) (v : Horizontal) :
    pointShear s '' fullLine p v=fullLine (pointShear s p) (horizontalShear s v) := by
  ext q
  constructor
  · rintro ⟨z,⟨t,rfl⟩,rfl⟩
    exact ⟨t,(pointShear_flow s p v t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨H3CoordinateIdentification.rightFlow v t p,⟨t,rfl⟩,pointShear_flow s p v t⟩

theorem image_projectedLine (s : ℝ) (p : CoordinatePoint) (v : Horizontal) :
    horizontalShear s '' projectedLine p v=
      projectedLine (pointShear s p) (horizontalShear s v) := by
  ext q
  constructor
  · rintro ⟨z,⟨t,rfl⟩,rfl⟩
    refine ⟨t,?_⟩
    change horizontalShear s p.1+t • horizontalShear s v=horizontalShear s (p.1+t • v)
    exact (horizontalShear_affine s t p.1 v).symm
  · rintro ⟨t,rfl⟩
    refine ⟨p.1+t • v,⟨t,rfl⟩,?_⟩
    exact horizontalShear_affine s t p.1 v

/-- A finite shear suffices for BOTH directions; no generic-position choice
or null exceptional direction argument is used. -/
theorem exists_common_nonzero_x_shear (v w : Horizontal) (hv : v≠0) (hw : w≠0) :
    ∃s : ℝ,(s=0 ∨ s=1 ∨ s=2) ∧
      (horizontalShear s v).1≠0 ∧ (horizontalShear s w).1≠0 := by
  by_cases hvx : v.1=0
  · have hvy : v.2≠0 := by
      intro h
      exact hv (Prod.ext hvx h)
    by_cases hw1 : w.1+w.2=0
    · refine ⟨2,Or.inr (Or.inr rfl),?_,?_⟩
      · change v.1+2*v.2≠0
        rw [hvx,zero_add]
        exact mul_ne_zero (by norm_num) hvy
      · change w.1+2*w.2≠0
        intro h2
        apply hw
        change w=((0 : ℝ),(0 : ℝ))
        exact Prod.ext (by linarith only [hw1,h2]) (by linarith only [hw1,h2])
    · refine ⟨1,Or.inr (Or.inl rfl),?_,?_⟩
      · simpa only [horizontalShear,hvx,zero_add,one_mul] using hvy
      · simpa only [horizontalShear,one_mul] using hw1
  · by_cases hwx : w.1=0
    · have hwy : w.2≠0 := by
        intro h
        exact hw (Prod.ext hwx h)
      by_cases hv1 : v.1+v.2=0
      · refine ⟨2,Or.inr (Or.inr rfl),?_,?_⟩
        · change v.1+2*v.2≠0
          intro h2
          apply hvx
          linarith only [hv1,h2]
        · change w.1+2*w.2≠0
          rw [hwx,zero_add]
          exact mul_ne_zero (by norm_num) hwy
      · refine ⟨1,Or.inr (Or.inl rfl),?_,?_⟩
        · simpa only [horizontalShear,one_mul] using hv1
        · simpa only [horizontalShear,hwx,zero_add,one_mul] using hwy
    · refine ⟨0,Or.inl rfl,?_,?_⟩
      · simpa only [horizontalShear,zero_mul,add_zero] using hvx
      · simpa only [horizontalShear,zero_mul,add_zero] using hwx


def dataProjected (l : LineData) : Set Horizontal :=
  range (fun t : ℝ => (linePoint l t).1)

theorem projectedLine_eq_image_fst (p : CoordinatePoint) (v : Horizontal) :
    projectedLine p v=(fun q : CoordinatePoint => q.1) '' fullLine p v := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨H3CoordinateIdentification.rightFlow v t p,⟨t,rfl⟩,?_⟩
    rw [rightFlow_formula]
    ext <;> rfl
  · rintro ⟨q,⟨t,rfl⟩,rfl⟩
    refine ⟨t,?_⟩
    dsimp only
    rw [rightFlow_formula]
    ext <;> rfl

/-- Signed nonzero physical X speed gives the ENTIRE actual LineData range. -/
theorem fullLine_eq_dataRange (p : CoordinatePoint) (v : Horizontal) (hvx : v.1≠0) :
    fullLine p v=range (linePoint (lineParameters p v)) := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨p.1.1+t*v.1,(rightFlow_linePoint p v t hvx).symm⟩
  · rintro ⟨u,rfl⟩
    refine ⟨(u-p.1.1)/v.1,?_⟩
    dsimp only
    rw [rightFlow_linePoint p v _ hvx]
    congr 1
    field_simp [hvx] <;> ring

theorem projectedLine_eq_dataProjected (p : CoordinatePoint) (v : Horizontal)
    (hvx : v.1≠0) : projectedLine p v=dataProjected (lineParameters p v) := by
  rw [projectedLine_eq_image_fst,fullLine_eq_dataRange p v hvx]
  ext x
  constructor
  · rintro ⟨q,⟨t,rfl⟩,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨linePoint (lineParameters p v) t,⟨t,rfl⟩,rfl⟩

/-- Actual common point in the zero-discriminant nonparallel case. The raw
height identity is the proved Source normalization formula, not an assumption. -/
theorem dataRanges_intersect_of_discriminant_zero (l k : LineData)
    (hd : k.1-l.1≠0) (hD : discriminant l k=0) :
    (range (linePoint l)∩range (linePoint k)).Nonempty := by
  let u : ℝ := H3SkewLineSaturation.intersectionTime l k
  have hh : H3SkewLineSaturation.heightGap l k=0 := by
    rw [H3SkewLineSaturation.heightGap_formula l k hd,hD,zero_div]
  have he : linePoint k u=linePoint l u := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change k.1*u+k.2.1=(H3SkewLineSaturation.basePoint l k).1.2
        exact (H3SkewLineSaturation.intersection_y_eq l k hd).symm
    · change (linePoint k u).2-(linePoint l u).2=0 at hh
      exact sub_eq_zero.mp hh
  exact ⟨linePoint l u,⟨u,rfl⟩,⟨u,he⟩⟩

theorem proper_saturated_data_incidence
    (G : Set CoordinatePoint)
    (hG : H3CanonicalSkewSaturation.HorizontalLineSaturated G)
    (hproper : G≠univ) (l k : LineData)
    (hl : ∀t : ℝ,linePoint l t∈G) (hk : ∀t : ℝ,linePoint k t∈G) :
    dataProjected l=dataProjected k ∨
      (range (linePoint l)∩range (linePoint k)).Nonempty := by
  by_cases ha : k.1=l.1
  · by_cases hb : k.2.1=l.2.1
    · left
      have he : (fun t : ℝ => (linePoint l t).1)=
          (fun t : ℝ => (linePoint k t).1) := by
        funext t
        ext <;> simp only [linePoint,ha,hb]
      exact congrArg Set.range he
    · exact False.elim (hproper
        (H3SkewLineSaturation.saturation_of_projected_parallel_distinct_lines
          G hG l k ha (sub_ne_zero.mpr hb) hl hk))
  · have hd : k.1-l.1≠0 := sub_ne_zero.mpr ha
    have hD : discriminant l k=0 := by
      by_contra hD
      exact hproper
        (H3SkewLineSaturation.saturation_of_nonparallel_skew_lines G hG l k hd hD hl hk)
    exact Or.inr (dataRanges_intersect_of_discriminant_zero l k hd hD)

theorem nonzero_x_incidence
    (G : Set CoordinatePoint)
    (hG : H3CanonicalSkewSaturation.HorizontalLineSaturated G) (hproper : G≠univ)
    (p : CoordinatePoint) (v : Horizontal) (q : CoordinatePoint) (w : Horizontal)
    (hvx : v.1≠0) (hwx : w.1≠0)
    (hp : fullLine p v⊆G) (hq : fullLine q w⊆G) :
    projectedLine p v=projectedLine q w ∨ (fullLine p v∩fullLine q w).Nonempty := by
  have hl : ∀t : ℝ,linePoint (lineParameters p v) t∈G := by
    intro t
    apply hp
    rw [fullLine_eq_dataRange p v hvx]
    exact ⟨t,rfl⟩
  have hk : ∀t : ℝ,linePoint (lineParameters q w) t∈G := by
    intro t
    apply hq
    rw [fullLine_eq_dataRange q w hwx]
    exact ⟨t,rfl⟩
  rcases proper_saturated_data_incidence G hG hproper
    (lineParameters p v) (lineParameters q w) hl hk with h|h
  · left
    calc
      projectedLine p v=dataProjected (lineParameters p v) :=
        projectedLine_eq_dataProjected p v hvx
      _=dataProjected (lineParameters q w) := h
      _=projectedLine q w := (projectedLine_eq_dataProjected q w hwx).symm
  · right
    simpa only [fullLine_eq_dataRange p v hvx,fullLine_eq_dataRange q w hwx] using h

theorem horizontalShear_image_injective (s : ℝ) (A B : Set Horizontal)
    (h : horizontalShear s '' A=horizontalShear s '' B) : A=B := by
  apply Set.Subset.antisymm
  · intro x hx
    have hi : horizontalShear s x∈horizontalShear s '' B := by
      rw [←h]
      exact ⟨x,hx,rfl⟩
    rcases hi with ⟨y,hy,hyx⟩
    have he : y=x := horizontalShear_injective s hyx
    simpa only [he] using hy
  · intro x hx
    have hi : horizontalShear s x∈horizontalShear s '' A := by
      rw [h]
      exact ⟨x,hx,rfl⟩
    rcases hi with ⟨y,hy,hyx⟩
    have he : y=x := horizontalShear_injective s hyx
    simpa only [he] using hy

/-- ALL nonzero actual directions satisfy the required dichotomy. Properness
and actual two-point saturation are the only new hypotheses; the incidence
alternative itself is proved by the finite shear and Source normalization. -/
theorem proper_saturation_has_line_incidence
    (G : Set CoordinatePoint) (hproper : G≠univ)
    (hG : H3CanonicalSkewSaturation.HorizontalLineSaturated G) :
    HasContainedLineIncidence G := by
  intro p v q w hv hw hp hq
  obtain ⟨s,_hs,hvx,hwx⟩ := exists_common_nonzero_x_shear v w hv hw
  have hp' : fullLine (pointShear s p) (horizontalShear s v)⊆shearedSet s G := by
    rw [←image_fullLine s p v]
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,hp hx,rfl⟩
  have hq' : fullLine (pointShear s q) (horizontalShear s w)⊆shearedSet s G := by
    rw [←image_fullLine s q w]
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,hq hx,rfl⟩
  rcases nonzero_x_incidence (shearedSet s G) (shearedSet_saturated s G hG)
    (shearedSet_proper s G hproper)
    (pointShear s p) (horizontalShear s v) (pointShear s q) (horizontalShear s w)
    hvx hwx hp' hq' with hsame|hinter
  · left
    apply horizontalShear_image_injective s (projectedLine p v) (projectedLine q w)
    rw [image_projectedLine,image_projectedLine]
    exact hsame
  · right
    rcases hinter with ⟨z,hz1,hz2⟩
    refine ⟨pointShear (-s) z,?_,?_⟩
    · apply (mem_shearedSet_iff s (fullLine p v) z).mp
      change z∈pointShear s '' fullLine p v
      rw [image_fullLine s p v]
      exact hz1
    · apply (mem_shearedSet_iff s (fullLine q w) z).mp
      change z∈pointShear s '' fullLine q w
      rw [image_fullLine s q w]
      exact hz2

/-- The plane-containment input is now discharged from actual proper
saturation. The actual union-of-contained-lines property remains explicit. -/
theorem proper_saturated_union_has_symmetric_affine_constraint
    (G : Set CoordinatePoint) (hproper : G≠univ)
    (hG : H3CanonicalSkewSaturation.HorizontalLineSaturated G)
    (hUnion : IsUnionOfContainedHorizontalLines G) :
    ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
      G⊆{q : CoordinatePoint | f (symmetricPoint q)=c} :=
  exists_symmetric_affine_constraint G hUnion
    (proper_saturation_has_line_incidence G hproper hG)

end
end RicciVerification.H3ProperSaturationLineDichotomy
end


#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear_inverse
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear_inverse'
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear_inverse
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear_inverse'
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShearEquiv
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear_injective
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear_injective
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear_mul
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.pointShear_flow
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear_affine
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.shearedSet
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.mem_shearedSet_iff
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.shearedSet_proper
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.shearedSet_saturated
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.image_fullLine
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.image_projectedLine
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.exists_common_nonzero_x_shear
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.dataProjected
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.projectedLine_eq_image_fst
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.fullLine_eq_dataRange
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.projectedLine_eq_dataProjected
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.dataRanges_intersect_of_discriminant_zero
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.proper_saturated_data_incidence
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.nonzero_x_incidence
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.horizontalShear_image_injective
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.proper_saturation_has_line_incidence
#print axioms RicciVerification.H3ProperSaturationLineDichotomy.proper_saturated_union_has_symmetric_affine_constraint
