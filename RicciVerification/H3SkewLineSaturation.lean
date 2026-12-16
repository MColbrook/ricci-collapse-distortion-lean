module

public import RicciVerification.H3CanonicalSkewSaturation
public import RicciVerification.H3HorizontalIncidenceChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual algebraic skew-line normalization and saturation in scalar H3.

Author: source_inventory Codex AI, exclusively authorized to author this NEW
source-only module. The author participated in prior CK research and source
reviews and authored separate real/phase/X-chart/flags/canonical-saturation
suppliers. The author is excluded from independent review of these new bodies.
No Lean, SSH, native check, native log, kernel or Comparator was run here.

The primary Codex agent proposed the explicit determinant-one frame and parallel
bridge reduction. Owned actual coordinate multiplication, line/discriminant and
X-chart interfaces retain their separately recorded authorship. Canonical
product equivalences, field cancellation and real polynomial APIs retain their
pinned Mathlib Apache 2.0 notices and original contributors' credits.

For nonparallel LineData l=(a,b,c), k=(A,B,C), delta=A-a is nonzero.
The two projected lines meet at t0=(b-B)/delta. The raw vertical difference is
  cHeight = discriminant(l,k)/(2*delta),
not a presumed symmetric/raw-height identification. The horizontal frame is
  (x,y) |-> (x+y/delta, a*x+A*y/delta),
with columns (1,a) and (1,A)/delta and determinant exactly one. Its inverse is
explicit. The lift preserves zSym=z-x*y/2 and therefore corrects RAW z by
(xy(Bh)-xy(h))/2. Left translation by the actual first point is applied AFTER
this lift. Every inverse and actual horizontal-flow identity is proved.

The preimage of a two-distinct-point line-saturated set is line saturated.
The canonical xAxis maps to the literal first line, and yAxis at cHeight maps
to the literal second line at t0+s/delta. Thus the canonical theorem proves the
ENTIRE original set is univ; no frame, bijection or accessibility is assumed.

For projected-parallel lines with d=B-b nonzero, put K=(C-c)/d. The actual
bridgeMinus starts at first time K-1 and has slope a+d/2; bridgePlus starts at
K+1 and has slope a-d/2. Their second endpoints lie on the second original line.
Their projections meet at (K,a*K+b+d/2); raw midpoint height PLUS minus MINUS
is d/2, their slope gap is -d, and their discriminant is EXACTLY -d^2.
Both complete bridge lines are obtained by actual two-point saturation.

No statement is asserted for vertically stacked lines with identical projected
line (delta=d=0). No measurability, closure, Haar/MP, topology on raw group
points, ambient phase coverage, essential-phase saturation, CK classification
or NY conclusion is assumed or derived by this algebraic normalization.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option Elab.async false
open Set
namespace RicciVerification.H3SkewLineSaturation
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3CanonicalSkewSaturation
attribute [local instance] Classical.propDecidable

def alternating (h v : Horizontal) : ℝ := h.1*v.2-h.2*v.1

def horizontalForward (a A : ℝ) (h : Horizontal) : Horizontal :=
  (h.1+h.2/(A-a),a*h.1+A*(h.2/(A-a)))

def horizontalBackward (a A : ℝ) (h : Horizontal) : Horizontal :=
  ((A*h.1-h.2)/(A-a),h.2-a*h.1)

theorem horizontalForward_affine (a A : ℝ) (h v : Horizontal) (t : ℝ) :
    horizontalForward a A (h.1+t*v.1,h.2+t*v.2)=
      ((horizontalForward a A h).1+t*(horizontalForward a A v).1,
        (horizontalForward a A h).2+t*(horizontalForward a A v).2) := by
  ext <;> dsimp only [horizontalForward] <;> ring

theorem horizontalForward_alternating (a A : ℝ) (hd : A-a≠0) (h v : Horizontal) :
    alternating (horizontalForward a A h) (horizontalForward a A v)=alternating h v := by
  dsimp only [alternating,horizontalForward]
  field_simp [hd] <;> ring

theorem horizontalForward_backward (a A : ℝ) (hd : A-a≠0) (h : Horizontal) :
    horizontalForward a A (horizontalBackward a A h)=h := by
  ext <;> dsimp only [horizontalForward,horizontalBackward] <;> field_simp [hd] <;> ring

theorem horizontalBackward_forward (a A : ℝ) (hd : A-a≠0) (h : Horizontal) :
    horizontalBackward a A (horizontalForward a A h)=h := by
  ext <;> dsimp only [horizontalForward,horizontalBackward] <;> field_simp [hd] <;> ring

def linearLift (a A : ℝ) (p : CoordinatePoint) : CoordinatePoint :=
  symmetricPoint (horizontalForward a A p.1).1
    (horizontalForward a A p.1).2 (symmetricZ p)

def linearUnlift (a A : ℝ) (p : CoordinatePoint) : CoordinatePoint :=
  symmetricPoint (horizontalBackward a A p.1).1
    (horizontalBackward a A p.1).2 (symmetricZ p)

theorem linearLift_raw (a A : ℝ) (p : CoordinatePoint) :
    linearLift a A p=
      (horizontalForward a A p.1,
        p.2+((horizontalForward a A p.1).1*(horizontalForward a A p.1).2-
          p.1.1*p.1.2)/2) := by
  ext <;> dsimp only [linearLift,symmetricPoint,symmetricZ] <;> ring

theorem linearLift_symmetricPoint (a A x y z : ℝ) :
    linearLift a A (symmetricPoint x y z)=
      symmetricPoint (horizontalForward a A (x,y)).1
        (horizontalForward a A (x,y)).2 z := by
  unfold linearLift
  rw [symmetricZ_symmetricPoint]
  simp only [symmetricPoint]

theorem linearUnlift_symmetricPoint (a A x y z : ℝ) :
    linearUnlift a A (symmetricPoint x y z)=
      symmetricPoint (horizontalBackward a A (x,y)).1
        (horizontalBackward a A (x,y)).2 z := by
  unfold linearUnlift
  rw [symmetricZ_symmetricPoint]
  simp only [symmetricPoint]

theorem linearLift_linearUnlift (a A : ℝ) (hd : A-a≠0) (p : CoordinatePoint) :
    linearLift a A (linearUnlift a A p)=p := by
  unfold linearUnlift
  rw [linearLift_symmetricPoint]
  simpa only [horizontalForward_backward a A hd] using symmetricPoint_reconstruct p

theorem linearUnlift_linearLift (a A : ℝ) (hd : A-a≠0) (p : CoordinatePoint) :
    linearUnlift a A (linearLift a A p)=p := by
  unfold linearLift
  rw [linearUnlift_symmetricPoint]
  simpa only [horizontalBackward_forward a A hd] using symmetricPoint_reconstruct p

def linearLiftEquiv (a A : ℝ) (hd : A-a≠0) : CoordinatePoint ≃ CoordinatePoint where
  toFun := linearLift a A
  invFun := linearUnlift a A
  left_inv := linearUnlift_linearLift a A hd
  right_inv := linearLift_linearUnlift a A hd

theorem flow_symmetricPoint (v : Horizontal) (t x y z : ℝ) :
    H3CoordinateIdentification.rightFlow v t (symmetricPoint x y z)=
      symmetricPoint (x+t*v.1) (y+t*v.2) (z+t*alternating (x,y) v/2) := by
  rw [flow_formula]
  ext <;> dsimp only [symmetricPoint,alternating] <;> ring

theorem linearLift_flow_symmetricPoint (a A : ℝ) (hd : A-a≠0)
    (v : Horizontal) (t x y z : ℝ) :
    linearLift a A (H3CoordinateIdentification.rightFlow v t (symmetricPoint x y z))=
      H3CoordinateIdentification.rightFlow (horizontalForward a A v) t
        (linearLift a A (symmetricPoint x y z)) := by
  simp only [flow_symmetricPoint,linearLift_symmetricPoint,
    horizontalForward_affine a A (x,y) v t,
    horizontalForward_alternating a A hd (x,y) v]

theorem linearLift_flow (a A : ℝ) (hd : A-a≠0)
    (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    linearLift a A (H3CoordinateIdentification.rightFlow v t p)=
      H3CoordinateIdentification.rightFlow (horizontalForward a A v) t
        (linearLift a A p) := by
  simpa only [symmetricPoint_reconstruct] using
    linearLift_flow_symmetricPoint a A hd v t p.1.1 p.1.2 (symmetricZ p)

def leftTranslate (p q : CoordinatePoint) : CoordinatePoint := coordinateMul p q

def leftUntranslate (p q : CoordinatePoint) : CoordinatePoint :=
  ((q.1.1-p.1.1,q.1.2-p.1.2),q.2-p.2-p.1.1*(q.1.2-p.1.2))

theorem leftTranslate_leftUntranslate (p q : CoordinatePoint) :
    leftTranslate p (leftUntranslate p q)=q := by
  ext <;> dsimp only [leftTranslate,leftUntranslate,coordinateMul] <;> ring

theorem leftUntranslate_leftTranslate (p q : CoordinatePoint) :
    leftUntranslate p (leftTranslate p q)=q := by
  ext <;> dsimp only [leftTranslate,leftUntranslate,coordinateMul] <;> ring

theorem leftTranslate_flow (p : CoordinatePoint) (v : Horizontal) (t : ℝ)
    (q : CoordinatePoint) :
    leftTranslate p (H3CoordinateIdentification.rightFlow v t q)=
      H3CoordinateIdentification.rightFlow v t (leftTranslate p q) := by
  simp only [flow_formula]
  ext <;> dsimp only [leftTranslate,coordinateMul] <;> ring

def leftTranslateEquiv (p : CoordinatePoint) : CoordinatePoint ≃ CoordinatePoint where
  toFun := leftTranslate p
  invFun := leftUntranslate p
  left_inv := leftUntranslate_leftTranslate p
  right_inv := leftTranslate_leftUntranslate p

def algebraNormalizer (p : CoordinatePoint) (a A : ℝ) (hd : A-a≠0) :
    CoordinatePoint ≃ CoordinatePoint :=
  (linearLiftEquiv a A hd).trans (leftTranslateEquiv p)

theorem algebraNormalizer_apply (p q : CoordinatePoint) (a A : ℝ) (hd : A-a≠0) :
    algebraNormalizer p a A hd q=leftTranslate p (linearLift a A q) := rfl

theorem algebraNormalizer_flow (p : CoordinatePoint) (a A : ℝ) (hd : A-a≠0)
    (v : Horizontal) (t : ℝ) (q : CoordinatePoint) :
    algebraNormalizer p a A hd (H3CoordinateIdentification.rightFlow v t q)=
      H3CoordinateIdentification.rightFlow (horizontalForward a A v) t
        (algebraNormalizer p a A hd q) := by
  simp only [algebraNormalizer_apply,linearLift_flow a A hd,leftTranslate_flow]

theorem saturation_preimage (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (p : CoordinatePoint) (a A : ℝ) (hd : A-a≠0) :
    HorizontalLineSaturated ((algebraNormalizer p a A hd) ⁻¹' G) := by
  intro x v s t hne hs ht r
  let e : CoordinatePoint ≃ CoordinatePoint := algebraNormalizer p a A hd
  have hne' : H3CoordinateIdentification.rightFlow (horizontalForward a A v) s (e x)≠
      H3CoordinateIdentification.rightFlow (horizontalForward a A v) t (e x) := by
    intro he
    apply hne
    apply e.injective
    calc
      e (H3CoordinateIdentification.rightFlow v s x)=
          H3CoordinateIdentification.rightFlow (horizontalForward a A v) s (e x) :=
        algebraNormalizer_flow p a A hd v s x
      _ = H3CoordinateIdentification.rightFlow (horizontalForward a A v) t (e x) := he
      _ = e (H3CoordinateIdentification.rightFlow v t x) :=
        (algebraNormalizer_flow p a A hd v t x).symm
  have hs' : H3CoordinateIdentification.rightFlow (horizontalForward a A v) s (e x)∈G := by
    rw [←algebraNormalizer_flow p a A hd v s x]
    exact hs
  have ht' : H3CoordinateIdentification.rightFlow (horizontalForward a A v) t (e x)∈G := by
    rw [←algebraNormalizer_flow p a A hd v t x]
    exact ht
  have hr := hG (e x) (horizontalForward a A v) s t hne' hs' ht' r
  change e (H3CoordinateIdentification.rightFlow v r x)∈G
  rw [algebraNormalizer_flow]
  exact hr

def slopeGap (l k : LineData) : ℝ := k.1-l.1

def intersectionTime (l k : LineData) : ℝ := (l.2.1-k.2.1)/slopeGap l k

def basePoint (l k : LineData) : CoordinatePoint := linePoint l (intersectionTime l k)

def heightGap (l k : LineData) : ℝ :=
  (linePoint k (intersectionTime l k)).2-(basePoint l k).2

theorem intersection_y_eq (l k : LineData) (hd : k.1-l.1≠0) :
    (basePoint l k).1.2=k.1*intersectionTime l k+k.2.1 := by
  dsimp only [basePoint,linePoint,intersectionTime,slopeGap]
  field_simp [hd] <;> ring

theorem heightGap_formula (l k : LineData) (hd : k.1-l.1≠0) :
    heightGap l k=discriminant l k/(2*(k.1-l.1)) := by
  dsimp only [heightGap,basePoint,linePoint,intersectionTime,slopeGap,discriminant]
  field_simp [hd] <;> ring

theorem heightGap_ne_zero (l k : LineData) (hd : k.1-l.1≠0)
    (hD : discriminant l k≠0) : heightGap l k≠0 := by
  rw [heightGap_formula l k hd]
  exact div_ne_zero hD (mul_ne_zero (by norm_num : (2 : ℝ)≠0) hd)

def normalizer (l k : LineData) (hd : k.1-l.1≠0) : CoordinatePoint ≃ CoordinatePoint :=
  algebraNormalizer (basePoint l k) l.1 k.1 hd

theorem normalizer_apply (l k : LineData) (hd : k.1-l.1≠0) (p : CoordinatePoint) :
    normalizer l k hd p=leftTranslate (basePoint l k) (linearLift l.1 k.1 p) := rfl

theorem linearLift_xAxis (a A t : ℝ) :
    linearLift a A (xAxis t)=((t,a*t),a*t^2/2) := by
  ext <;> simp [linearLift,xAxis,symmetricPoint,symmetricZ,horizontalForward] <;> ring

theorem linearLift_yAxis (a A c s : ℝ) :
    linearLift a A (yAxis c s)=symmetricPoint (s/(A-a)) (A*(s/(A-a))) c := by
  simp [linearLift,yAxis,symmetricZ,horizontalForward]

theorem normalizer_xAxis (l k : LineData) (hd : k.1-l.1≠0) (t : ℝ) :
    normalizer l k hd (xAxis t)=linePoint l (intersectionTime l k+t) := by
  rw [normalizer_apply,linearLift_xAxis]
  ext <;> dsimp only [leftTranslate,coordinateMul,basePoint,linePoint] <;> ring

theorem normalizer_yAxis (l k : LineData) (hd : k.1-l.1≠0) (s : ℝ) :
    normalizer l k hd (yAxis (heightGap l k) s)=
      linePoint k (intersectionTime l k+s/(k.1-l.1)) := by
  rw [normalizer_apply,linearLift_yAxis]
  apply Prod.ext
  · apply Prod.ext
    · dsimp only [leftTranslate,coordinateMul,basePoint,linePoint,symmetricPoint]
    · change (basePoint l k).1.2+k.1*(s/(k.1-l.1))=
        k.1*(intersectionTime l k+s/(k.1-l.1))+k.2.1
      rw [intersection_y_eq l k hd]
      ring
  · dsimp only [leftTranslate,coordinateMul,symmetricPoint,heightGap,basePoint,linePoint]
    ring

/-- Every normalization, inverse and flow-intertwining premise is constructed
from the actual two nonparallel skew LineData lines. -/
theorem saturation_of_nonparallel_skew_lines
    (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G) (l k : LineData)
    (hd : k.1-l.1≠0) (hD : discriminant l k≠0)
    (hl : ∀t : ℝ,linePoint l t∈G) (hk : ∀s : ℝ,linePoint k s∈G) : G=univ := by
  let e : CoordinatePoint ≃ CoordinatePoint := normalizer l k hd
  let H : Set CoordinatePoint := e ⁻¹' G
  have hH : HorizontalLineSaturated H :=
    saturation_preimage G hG (basePoint l k) l.1 k.1 hd
  have hX : ∀t : ℝ,xAxis t∈H := by
    intro t
    change e (xAxis t)∈G
    rw [normalizer_xAxis]
    exact hl _
  have hY : ∀s : ℝ,yAxis (heightGap l k) s∈H := by
    intro s
    change e (yAxis (heightGap l k) s)∈G
    rw [normalizer_yAxis]
    exact hk _
  have hall : H=univ := canonical_skew_saturation H hH (heightGap l k)
    (heightGap_ne_zero l k hd hD) hX hY
  apply Set.eq_univ_iff_forall.mpr
  intro q
  have hp : e.symm q∈H := by rw [hall];exact Set.mem_univ _
  change e (e.symm q)∈G at hp
  rw [e.apply_symm_apply] at hp
  exact hp

def lineThrough (a : ℝ) (p : CoordinatePoint) : LineData :=
  (a,(p.1.2-a*p.1.1,p.2-a*p.1.1^2/2))

theorem lineThrough_point (a : ℝ) (p : CoordinatePoint) :
    linePoint (lineThrough a p) p.1.1=p := by
  ext <;> dsimp only [lineThrough,linePoint] <;> ring

theorem flow_linePoint_zero (l : LineData) (t : ℝ) :
    H3CoordinateIdentification.rightFlow (1,l.1) t (linePoint l 0)=linePoint l t := by
  rw [flow_formula]
  ext <;> dsimp only [linePoint] <;> ring

theorem line_saturation (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (l : LineData) (s t : ℝ) (hst : s≠t)
    (hs : linePoint l s∈G) (ht : linePoint l t∈G) :
    ∀r : ℝ,linePoint l r∈G := by
  have hne : H3CoordinateIdentification.rightFlow (1,l.1) s (linePoint l 0)≠
      H3CoordinateIdentification.rightFlow (1,l.1) t (linePoint l 0) := by
    rw [flow_linePoint_zero,flow_linePoint_zero]
    intro he
    exact hst (congrArg (fun p : CoordinatePoint => p.1.1) he)
  intro r
  have hr := hG (linePoint l 0) (1,l.1) s t hne
    (by rw [flow_linePoint_zero];exact hs) (by rw [flow_linePoint_zero];exact ht) r
  simpa only [flow_linePoint_zero] using hr

def parallelCompanion (l : LineData) (K d : ℝ) : LineData :=
  (l.1,(l.2.1+d,l.2.2+d*K))

def parallelBridgeMinus (l : LineData) (K d : ℝ) : LineData :=
  lineThrough (l.1+d/2) (linePoint l (K-1))

def parallelBridgePlus (l : LineData) (K d : ℝ) : LineData :=
  lineThrough (l.1-d/2) (linePoint l (K+1))

theorem parallelBridgeMinus_first (l : LineData) (K d : ℝ) :
    linePoint (parallelBridgeMinus l K d) (K-1)=linePoint l (K-1) :=
  lineThrough_point _ _

theorem parallelBridgePlus_first (l : LineData) (K d : ℝ) :
    linePoint (parallelBridgePlus l K d) (K+1)=linePoint l (K+1) :=
  lineThrough_point _ _

theorem parallelBridgeMinus_second (l : LineData) (K d : ℝ) :
    linePoint (parallelBridgeMinus l K d) (K+1)=
      linePoint (parallelCompanion l K d) (K+1) := by
  ext <;> dsimp only [parallelBridgeMinus,parallelCompanion,lineThrough,linePoint] <;> ring

theorem parallelBridgePlus_second (l : LineData) (K d : ℝ) :
    linePoint (parallelBridgePlus l K d) (K-1)=
      linePoint (parallelCompanion l K d) (K-1) := by
  ext <;> dsimp only [parallelBridgePlus,parallelCompanion,lineThrough,linePoint] <;> ring

theorem parallel_bridge_midpoint_horizontal (l : LineData) (K d : ℝ) :
    (linePoint (parallelBridgeMinus l K d) K).1=(K,l.1*K+l.2.1+d/2) ∧
      (linePoint (parallelBridgePlus l K d) K).1=(K,l.1*K+l.2.1+d/2) := by
  constructor <;> ext <;>
    dsimp only [parallelBridgeMinus,parallelBridgePlus,lineThrough,linePoint] <;> ring

/-- PLUS minus MINUS is +d/2 with the explicit first times K+1 and K-1. -/
theorem parallel_bridge_midpoint_height_difference (l : LineData) (K d : ℝ) :
    (linePoint (parallelBridgePlus l K d) K).2-
      (linePoint (parallelBridgeMinus l K d) K).2=d/2 := by
  dsimp only [parallelBridgeMinus,parallelBridgePlus,lineThrough,linePoint]
  ring

theorem parallel_bridge_slope_gap (l : LineData) (K d : ℝ) :
    (parallelBridgePlus l K d).1-(parallelBridgeMinus l K d).1= -d := by
  dsimp only [parallelBridgeMinus,parallelBridgePlus,lineThrough]
  ring

theorem parallel_bridge_discriminant (l : LineData) (K d : ℝ) :
    discriminant (parallelBridgeMinus l K d) (parallelBridgePlus l K d)= -(d^2) := by
  dsimp only [discriminant,parallelBridgeMinus,parallelBridgePlus,lineThrough,linePoint]
  ring

theorem parallel_bridges_mem (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (l : LineData) (K d : ℝ) (hl : ∀t : ℝ,linePoint l t∈G)
    (hk : ∀s : ℝ,linePoint (parallelCompanion l K d) s∈G) :
    (∀r : ℝ,linePoint (parallelBridgeMinus l K d) r∈G) ∧
      (∀r : ℝ,linePoint (parallelBridgePlus l K d) r∈G) := by
  constructor
  · exact line_saturation G hG (parallelBridgeMinus l K d) (K-1) (K+1)
      (by linarith) (by rw [parallelBridgeMinus_first];exact hl _)
        (by rw [parallelBridgeMinus_second];exact hk _)
  · exact line_saturation G hG (parallelBridgePlus l K d) (K+1) (K-1)
      (by linarith) (by rw [parallelBridgePlus_first];exact hl _)
        (by rw [parallelBridgePlus_second];exact hk _)

theorem parallelCompanion_actual (l k : LineData) (ha : k.1=l.1)
    (hd : k.2.1-l.2.1≠0) :
    parallelCompanion l ((k.2.2-l.2.2)/(k.2.1-l.2.1)) (k.2.1-l.2.1)=k := by
  apply Prod.ext
  · exact ha.symm
  · apply Prod.ext
    · dsimp only [parallelCompanion]
      ring
    · dsimp only [parallelCompanion]
      field_simp [hd] <;> ring

/-- The parallel distinct-projection case is reduced through two ACTUAL
saturated bridge lines with slope gap -d and discriminant -d^2. -/
theorem saturation_of_projected_parallel_distinct_lines
    (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G) (l k : LineData)
    (ha : k.1=l.1) (hd : k.2.1-l.2.1≠0)
    (hl : ∀t : ℝ,linePoint l t∈G) (hk : ∀s : ℝ,linePoint k s∈G) : G=univ := by
  let d : ℝ := k.2.1-l.2.1
  let K : ℝ := (k.2.2-l.2.2)/d
  have hcomp : parallelCompanion l K d=k := parallelCompanion_actual l k ha hd
  have hk' : ∀s : ℝ,linePoint (parallelCompanion l K d) s∈G := by
    rw [hcomp]
    exact hk
  obtain ⟨hminus,hplus⟩ := parallel_bridges_mem G hG l K d hl hk'
  have hgap : (parallelBridgePlus l K d).1-(parallelBridgeMinus l K d).1≠0 := by
    rw [parallel_bridge_slope_gap]
    exact neg_ne_zero.mpr hd
  have hD : discriminant (parallelBridgeMinus l K d) (parallelBridgePlus l K d)≠0 := by
    rw [parallel_bridge_discriminant]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hd)
  exact saturation_of_nonparallel_skew_lines G hG
    (parallelBridgeMinus l K d) (parallelBridgePlus l K d) hgap hD hminus hplus

end
end RicciVerification.H3SkewLineSaturation

#print axioms RicciVerification.H3SkewLineSaturation.alternating
#print axioms RicciVerification.H3SkewLineSaturation.horizontalForward
#print axioms RicciVerification.H3SkewLineSaturation.horizontalBackward
#print axioms RicciVerification.H3SkewLineSaturation.horizontalForward_affine
#print axioms RicciVerification.H3SkewLineSaturation.horizontalForward_alternating
#print axioms RicciVerification.H3SkewLineSaturation.horizontalForward_backward
#print axioms RicciVerification.H3SkewLineSaturation.horizontalBackward_forward
#print axioms RicciVerification.H3SkewLineSaturation.linearLift
#print axioms RicciVerification.H3SkewLineSaturation.linearUnlift
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_raw
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_symmetricPoint
#print axioms RicciVerification.H3SkewLineSaturation.linearUnlift_symmetricPoint
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_linearUnlift
#print axioms RicciVerification.H3SkewLineSaturation.linearUnlift_linearLift
#print axioms RicciVerification.H3SkewLineSaturation.linearLiftEquiv
#print axioms RicciVerification.H3SkewLineSaturation.flow_symmetricPoint
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_flow_symmetricPoint
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_flow
#print axioms RicciVerification.H3SkewLineSaturation.leftTranslate
#print axioms RicciVerification.H3SkewLineSaturation.leftUntranslate
#print axioms RicciVerification.H3SkewLineSaturation.leftTranslate_leftUntranslate
#print axioms RicciVerification.H3SkewLineSaturation.leftUntranslate_leftTranslate
#print axioms RicciVerification.H3SkewLineSaturation.leftTranslate_flow
#print axioms RicciVerification.H3SkewLineSaturation.leftTranslateEquiv
#print axioms RicciVerification.H3SkewLineSaturation.algebraNormalizer
#print axioms RicciVerification.H3SkewLineSaturation.algebraNormalizer_apply
#print axioms RicciVerification.H3SkewLineSaturation.algebraNormalizer_flow
#print axioms RicciVerification.H3SkewLineSaturation.saturation_preimage
#print axioms RicciVerification.H3SkewLineSaturation.slopeGap
#print axioms RicciVerification.H3SkewLineSaturation.intersectionTime
#print axioms RicciVerification.H3SkewLineSaturation.basePoint
#print axioms RicciVerification.H3SkewLineSaturation.heightGap
#print axioms RicciVerification.H3SkewLineSaturation.intersection_y_eq
#print axioms RicciVerification.H3SkewLineSaturation.heightGap_formula
#print axioms RicciVerification.H3SkewLineSaturation.heightGap_ne_zero
#print axioms RicciVerification.H3SkewLineSaturation.normalizer
#print axioms RicciVerification.H3SkewLineSaturation.normalizer_apply
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_xAxis
#print axioms RicciVerification.H3SkewLineSaturation.linearLift_yAxis
#print axioms RicciVerification.H3SkewLineSaturation.normalizer_xAxis
#print axioms RicciVerification.H3SkewLineSaturation.normalizer_yAxis
#print axioms RicciVerification.H3SkewLineSaturation.saturation_of_nonparallel_skew_lines
#print axioms RicciVerification.H3SkewLineSaturation.lineThrough
#print axioms RicciVerification.H3SkewLineSaturation.lineThrough_point
#print axioms RicciVerification.H3SkewLineSaturation.flow_linePoint_zero
#print axioms RicciVerification.H3SkewLineSaturation.line_saturation
#print axioms RicciVerification.H3SkewLineSaturation.parallelCompanion
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgeMinus
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgePlus
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgeMinus_first
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgePlus_first
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgeMinus_second
#print axioms RicciVerification.H3SkewLineSaturation.parallelBridgePlus_second
#print axioms RicciVerification.H3SkewLineSaturation.parallel_bridge_midpoint_horizontal
#print axioms RicciVerification.H3SkewLineSaturation.parallel_bridge_midpoint_height_difference
#print axioms RicciVerification.H3SkewLineSaturation.parallel_bridge_slope_gap
#print axioms RicciVerification.H3SkewLineSaturation.parallel_bridge_discriminant
#print axioms RicciVerification.H3SkewLineSaturation.parallel_bridges_mem
#print axioms RicciVerification.H3SkewLineSaturation.parallelCompanion_actual
#print axioms RicciVerification.H3SkewLineSaturation.saturation_of_projected_parallel_distinct_lines
