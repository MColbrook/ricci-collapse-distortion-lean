module

public import RicciVerification.IntegerAffineStripCounting
public import RicciVerification.L1AffinePhaseStability
public import Mathlib.Data.Fin.VecNotation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Finite H5 approximation of a nearly vertical actual symmetric affine cut.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The author participated
in upstream source word geometry, continuum sampling, affine/vertical band
planning and the NY route, and is excluded from independent review of these
bodies. No Lean, native checks, SSH, logs or Comparator were run by the author.

The actual cut is L1Perimeter.symmetricPlanarBoxCut at the identity anchor,
with signed real alpha,beta,gamma,d. Its actual symmetric central coordinate
is (2*z-sum(x*y))/2. The proof adapts source_inventory's owned word-ball
central-coordinate estimate to the literal integer box, where the same exact
bound is 2*R^2. lean_reuse_review's actual planar-cut/clipping definitions
and Primary's IntegerAffineStripCounting retain their separate provenance.

All four horizontal choices are handled by (side : Bool,j : Fin 2):
false selects x_j with alpha_j, true selects y_j with beta_j. Encoding the
OTHER three horizontal labels and the raw integer central label gives an
actual finite product of cardinal (2R+1)^3*(2R^2+1). This is a coordinate
bijection used for finite counting, with no lattice/group rotation claim.
The finite integer affine-strip theorem pays every slice.

Disagreement of the two ACTUAL clipped cuts is contained in
  |symmetricAffineValue alpha beta 0 d p| <= 2*|gamma| *R^2.
For any selected nonzero horizontal coefficient a, its actual cardinal is
at most (2R+1)^3*(2R^2+1)*(4*|gamma| *R^2/|a|+1), all R>=0.
For R>=1 the normalized error is bounded by
  324*|gamma| *R/|a|+81/R.
Thus an explicit ratio/resolution condition gives error <=epsilon*R^6.
Both gamma signs, gamma=0, R=0 and every signed offset are retained.

No claim is made that the approximating planes satisfy this ratio on most
scales. Coherent verticalization/Carleson control and the critical NY bound
remain separate. No Euclidean or CC distance-to-plane statement, enlargement
of a source regularity horizon, determinant/lattice rotation, or corona
hypothesis occurs. The proof uses actual finite domains and no assumed
strip-cardinality bound.

Canonical finite products, integer intervals, injections, absolute values,
finite sums and proof-producing tactics retain the pinned Lean/Mathlib
Apache 2.0 notices and original contributors, including the source notices
already recorded by IntegerAffineStripCounting and L1AffinePhaseStability.
No imported proof implementation is independently re-certified here. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false

open scoped BigOperators Pointwise symmDiff
namespace RicciVerification.L1NearVerticalPlanarApproximation
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.IntegerAffineStripCounting
attribute [local instance] Classical.propDecidable

theorem symmetricCentral_abs_le_integerBox {R : ℕ} {p : Point 2}
    (hp : p∈integerBox 2 R) :
    |(doubledSymmetricZ p : ℝ)/2|≤2*(R : ℝ)^2 := by
  have hb := (mem_integerBox p).mp hp
  have hx (j : Fin 2) : |(p.x j : ℝ)|≤(R : ℝ) := by exact_mod_cast hb.1 j
  have hy (j : Fin 2) : |(p.y j : ℝ)|≤(R : ℝ) := by exact_mod_cast hb.2.1 j
  have hz : |(p.z : ℝ)|≤(R : ℝ)^2 := by exact_mod_cast hb.2.2
  have hprod (j : Fin 2) : |(p.x j : ℝ)*(p.y j : ℝ)|≤(R : ℝ)^2 := by
    rw [abs_mul]
    calc
      _≤(R : ℝ)*(R : ℝ) :=
        mul_le_mul (hx j) (hy j) (abs_nonneg _) (Nat.cast_nonneg R)
      _=_ := by ring
  have hsum :
      |(p.x 0 : ℝ)*(p.y 0 : ℝ)+(p.x 1 : ℝ)*(p.y 1 : ℝ)|≤2*(R : ℝ)^2 :=
    (abs_add_le _ _).trans (by linarith only [hprod 0,hprod 1])
  have he : (doubledSymmetricZ p : ℝ)/2=(p.z : ℝ)-
      ((p.x 0 : ℝ)*(p.y 0 : ℝ)+(p.x 1 : ℝ)*(p.y 1 : ℝ))/2 := by
    simp only [doubledSymmetricZ,Fin.sum_univ_two]
    push_cast
    ring
  have hhalf :
      |((p.x 0 : ℝ)*(p.y 0 : ℝ)+(p.x 1 : ℝ)*(p.y 1 : ℝ))/2|≤(R : ℝ)^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    linarith only [hsum]
  rw [he]
  calc
    _≤|(p.z : ℝ)|+
        |((p.x 0 : ℝ)*(p.y 0 : ℝ)+(p.x 1 : ℝ)*(p.y 1 : ℝ))/2| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (p.z : ℝ)
          (((p.x 0 : ℝ)*(p.y 0 : ℝ)+(p.x 1 : ℝ)*(p.y 1 : ℝ))/2)
    _≤2*(R : ℝ)^2 := by linarith only [hz,hhalf]

theorem symmetricAffineValue_central_split
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (p : Point 2) :
    symmetricAffineValue alpha beta gamma d p=
      symmetricAffineValue alpha beta 0 d p+gamma*((doubledSymmetricZ p : ℝ)/2) := by
  unfold symmetricAffineValue
  ring

theorem sign_disagreement_abs_le (v e : ℝ) (h : ¬(0<v+e ↔ 0<v)) :
    |v|≤|e| := by
  by_cases hv : 0<v
  · have hve : v+e≤0 := le_of_not_gt
      (fun hh => h (iff_of_true hh hv))
    rw [abs_of_pos hv]
    have he := neg_le_abs e
    linarith only [hve,he]
  · have hve : 0<v+e := by
      by_contra hh
      exact h (iff_of_false hh hv)
    rw [abs_of_nonpos (le_of_not_gt hv)]
    have he := le_abs_self e
    linarith only [hve,he]

def nearVerticalDisagreement (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (R : ℕ) :
    Finset (Point 2) :=
  (symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) R)∆
    (symmetricPlanarBoxCut alpha beta 0 d (1 : Point 2) R)

theorem mem_nearVerticalDisagreement
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (R : ℕ) (p : Point 2) :
    p∈nearVerticalDisagreement alpha beta gamma d R ↔
      p∈integerBox 2 R ∧ ¬(0<symmetricAffineValue alpha beta gamma d p ↔
        0<symmetricAffineValue alpha beta 0 d p) := by
  simp only [nearVerticalDisagreement,Finset.mem_symmDiff,
    mem_symmetricPlanarBoxCut,one_smul]
  tauto

def verticalStrip (alpha beta : Fin 2→ℝ) (d delta : ℝ) (R : ℕ) :
    Finset (Point 2) :=
  (integerBox 2 R).filter (fun p => |symmetricAffineValue alpha beta 0 d p|≤delta)

theorem nearVerticalDisagreement_subset_strip
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (R : ℕ) :
    nearVerticalDisagreement alpha beta gamma d R⊆
      verticalStrip alpha beta d (2*|gamma| *(R : ℝ)^2) R := by
  intro p hp
  obtain ⟨hbox,hphase⟩ := (mem_nearVerticalDisagreement alpha beta gamma d R p).mp hp
  rw [symmetricAffineValue_central_split] at hphase
  apply Finset.mem_filter.mpr
  refine ⟨hbox,?_⟩
  calc
    _≤|gamma*((doubledSymmetricZ p : ℝ)/2)| :=
      sign_disagreement_abs_le _ _ hphase
    _=|gamma| *|(doubledSymmetricZ p : ℝ)/2| := abs_mul _ _
    _≤|gamma| *(2*(R : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (symmetricCentral_abs_le_integerBox hbox) (abs_nonneg gamma)
    _=_ := by ring

theorem nearVerticalDisagreement_gamma_zero (alpha beta : Fin 2→ℝ) (d : ℝ) (R : ℕ) :
    nearVerticalDisagreement alpha beta 0 d R=∅ := by
  simp [nearVerticalDisagreement]

theorem nearVerticalDisagreement_radius_zero
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) :
    nearVerticalDisagreement alpha beta gamma d 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hbox,hphase⟩ := (mem_nearVerticalDisagreement alpha beta gamma d 0 p).mp hp
  have hzbound := symmetricCentral_abs_le_integerBox hbox
  have hz : (doubledSymmetricZ p : ℝ)/2=0 := by
    apply abs_eq_zero.mp
    have hu : |(doubledSymmetricZ p : ℝ)/2|≤0 := by simpa using hzbound
    exact le_antisymm hu (abs_nonneg _)
  have he : symmetricAffineValue alpha beta gamma d p=
      symmetricAffineValue alpha beta 0 d p := by
    rw [symmetricAffineValue_central_split,hz,mul_zero,add_zero]
  exact hphase (by rw [he])

/-- False means x/alpha, true means y/beta. These are all four choices. -/
def horizontalCoefficient (alpha beta : Fin 2→ℝ) (side : Bool) (j : Fin 2) : ℝ :=
  if side then beta j else alpha j

def horizontalCoordinate (side : Bool) (j : Fin 2) (p : Point 2) : ℤ :=
  if side then p.y j else p.x j

def otherIndex (j : Fin 2) : Fin 2 := if j=0 then 1 else 0

def otherCoordinates (side : Bool) (j : Fin 2) (p : Point 2) : Fin 3→ℤ :=
  if side then ![p.y (otherIndex j),p.x 0,p.x 1]
  else ![p.x (otherIndex j),p.y 0,p.y 1]

abbrev SliceBase := (Fin 3→ℤ)×ℤ

def sliceEncode (side : Bool) (j : Fin 2) (p : Point 2) : SliceBase×ℤ :=
  ((otherCoordinates side j p,p.z),horizontalCoordinate side j p)

def sliceDecode (side : Bool) (j : Fin 2) (u : SliceBase×ℤ) : Point 2 :=
  if side then
    ⟨![u.1.1 1,u.1.1 2],
      (if j=0 then ![u.2,u.1.1 0] else ![u.1.1 0,u.2]),u.1.2⟩
  else
    ⟨(if j=0 then ![u.2,u.1.1 0] else ![u.1.1 0,u.2]),
      ![u.1.1 1,u.1.1 2],u.1.2⟩

theorem sliceDecode_encode (side : Bool) (j : Fin 2) (p : Point 2) :
    sliceDecode side j (sliceEncode side j p)=p := by
  cases side <;> fin_cases j <;> apply Point.ext
  all_goals
    first
    | (funext i; fin_cases i <;>
        simp [sliceDecode,sliceEncode,otherCoordinates,horizontalCoordinate,otherIndex])
    | simp [sliceDecode,sliceEncode,otherCoordinates,horizontalCoordinate,otherIndex]

theorem sliceEncode_injective (side : Bool) (j : Fin 2) :
    Function.Injective (sliceEncode side j) := by
  intro p q he
  have h := congrArg (sliceDecode side j) he
  simpa only [sliceDecode_encode] using h

def sliceBaseWindow (R : ℕ) : Finset SliceBase :=
  (Fintype.piFinset (fun _ : Fin 3 => signedInterval R)).product (signedInterval (R^2))

theorem sliceBaseWindow_card (R : ℕ) :
    (sliceBaseWindow R).card=(2*R+1)^3*(2*R^2+1) := by
  simp [sliceBaseWindow,Fintype.card_piFinset]

theorem sliceEncode_window {R : ℕ} (side : Bool) (j : Fin 2) {p : Point 2}
    (hp : p∈integerBox 2 R) :
    (sliceEncode side j p).1∈sliceBaseWindow R ∧
      (sliceEncode side j p).2∈signedInterval R := by
  have hb := (mem_integerBox p).mp hp
  have hx (i : Fin 2) : p.x i∈signedInterval R := by
    simpa only [signedInterval,Finset.mem_Icc,←abs_le] using hb.1 i
  have hy (i : Fin 2) : p.y i∈signedInterval R := by
    simpa only [signedInterval,Finset.mem_Icc,←abs_le] using hb.2.1 i
  have hz : p.z∈signedInterval (R^2) := by
    simpa only [signedInterval,Finset.mem_Icc,←abs_le,Nat.cast_pow] using hb.2.2
  refine ⟨?_,?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨?_,hz⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    cases side
    · fin_cases i
      · exact hx (otherIndex j)
      · exact hy 0
      · exact hy 1
    · fin_cases i
      · exact hy (otherIndex j)
      · exact hx 0
      · exact hx 1
  · cases side
    · exact hx j
    · exact hy j

def sliceOffset (alpha beta : Fin 2→ℝ) (d : ℝ) (side : Bool) (j : Fin 2)
    (u : SliceBase) : ℝ :=
  if side then
    beta (otherIndex j)*(u.1 0 : ℝ)+alpha 0*(u.1 1 : ℝ)+alpha 1*(u.1 2 : ℝ)+d
  else
    alpha (otherIndex j)*(u.1 0 : ℝ)+beta 0*(u.1 1 : ℝ)+beta 1*(u.1 2 : ℝ)+d

theorem vertical_value_slice (alpha beta : Fin 2→ℝ) (d : ℝ)
    (side : Bool) (j : Fin 2) (p : Point 2) :
    symmetricAffineValue alpha beta 0 d p=
      horizontalCoefficient alpha beta side j*((sliceEncode side j p).2 : ℝ)+
        sliceOffset alpha beta d side j (sliceEncode side j p).1 := by
  cases side <;> fin_cases j <;>
    simp [symmetricAffineValue,horizontalCoefficient,sliceEncode,horizontalCoordinate,
      otherCoordinates,otherIndex,sliceOffset,Fin.sum_univ_two] <;> ring

theorem verticalStrip_encode_mem
    (alpha beta : Fin 2→ℝ) (d delta : ℝ) (R : ℕ)
    (side : Bool) (j : Fin 2) {p : Point 2}
    (hp : p∈verticalStrip alpha beta d delta R) :
    sliceEncode side j p∈affineStripPairs (sliceBaseWindow R) (signedInterval R)
      (horizontalCoefficient alpha beta side j) (sliceOffset alpha beta d side j) delta := by
  have hbox := (Finset.mem_filter.mp hp).1
  have hwindow := sliceEncode_window side j hbox
  apply (mem_affineStripPairs (sliceBaseWindow R) (signedInterval R)
    (horizontalCoefficient alpha beta side j) (sliceOffset alpha beta d side j) delta
      (sliceEncode side j p).1 (sliceEncode side j p).2).mpr
  refine ⟨hwindow.1,hwindow.2,?_⟩
  rw [←vertical_value_slice]
  exact (Finset.mem_filter.mp hp).2

/-- Actual finite injections into the proved one-dimensional strip products. -/
theorem verticalStrip_card_le
    (alpha beta : Fin 2→ℝ) (d delta : ℝ) (R : ℕ)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0)
    (hdelta : 0≤delta) :
    ((verticalStrip alpha beta d delta R).card : ℝ)≤
      (2*(R : ℝ)+1)^3*(2*(R : ℝ)^2+1)*
        (2*delta/|horizontalCoefficient alpha beta side j|+1) := by
  let T := affineStripPairs (sliceBaseWindow R) (signedInterval R)
    (horizontalCoefficient alpha beta side j) (sliceOffset alpha beta d side j) delta
  have hmaps : Set.MapsTo (sliceEncode side j) (verticalStrip alpha beta d delta R) T := by
    intro p hp
    exact verticalStrip_encode_mem alpha beta d delta R side j hp
  have hinj : Set.InjOn (sliceEncode side j) (verticalStrip alpha beta d delta R) := by
    intro p _hp q _hq he
    exact sliceEncode_injective side j he
  have hn := Finset.card_le_card_of_injOn (sliceEncode side j) hmaps hinj
  have hc : ((verticalStrip alpha beta d delta R).card : ℝ)≤(T.card : ℝ) := by
    exact_mod_cast hn
  have hstrip := affineStripPairs_card_le (sliceBaseWindow R) (signedInterval R)
    (horizontalCoefficient alpha beta side j) (sliceOffset alpha beta d side j) delta ha hdelta
  have hbase : ((sliceBaseWindow R).card : ℝ)=
      (2*(R : ℝ)+1)^3*(2*(R : ℝ)^2+1) := by
    rw [sliceBaseWindow_card]
    push_cast <;> ring
  exact hc.trans (by simpa only [T,hbase] using hstrip)

/-- Any of the four nonzero horizontal coefficients supplies the same bound. -/
theorem nearVerticalDisagreement_card_le
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (R : ℕ)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0) :
    ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)≤
      (2*(R : ℝ)+1)^3*(2*(R : ℝ)^2+1)*
        (4*|gamma| *(R : ℝ)^2/|horizontalCoefficient alpha beta side j|+1) := by
  have hn := Finset.card_le_card
    (nearVerticalDisagreement_subset_strip alpha beta gamma d R)
  have hc : ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)≤
      ((verticalStrip alpha beta d (2*|gamma| *(R : ℝ)^2) R).card : ℝ) := by
    exact_mod_cast hn
  have hstrip := verticalStrip_card_le alpha beta d (2*|gamma| *(R : ℝ)^2) R
    side j ha (by positivity)
  have he : 2*(2*|gamma| *(R : ℝ)^2)=4*|gamma| *(R : ℝ)^2 := by ring
  exact hc.trans (by simpa only [he] using hstrip)

theorem slice_factor_le_r5 {R : ℕ} (hR : 1≤R) :
    (2*(R : ℝ)+1)^3*(2*(R : ℝ)^2+1)≤81*(R : ℝ)^5 := by
  have hr : (1 : ℝ)≤(R : ℝ) := by exact_mod_cast hR
  have hr2 : (1 : ℝ)≤(R : ℝ)^2 := by nlinarith only [hr,sq_nonneg ((R : ℝ)-1)]
  have hX : 2*(R : ℝ)+1≤3*(R : ℝ) := by linarith only [hr]
  have hY : 2*(R : ℝ)^2+1≤3*(R : ℝ)^2 := by linarith only [hr2]
  have hpower : (2*(R : ℝ)+1)^3≤(3*(R : ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) hX 3
  calc
    _≤(3*(R : ℝ))^3*(3*(R : ℝ)^2) :=
      mul_le_mul hpower hY (by positivity) (by positivity)
    _=_ := by ring

theorem nearVerticalDisagreement_scaled_bound
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) {R : ℕ} (hR : 1≤R)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0) :
    ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)≤
      324*(|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|)*(R : ℝ)^6+
        81*(R : ℝ)^5 := by
  have h := nearVerticalDisagreement_card_le alpha beta gamma d R side j ha
  have hwidth : 0≤4*|gamma| *(R : ℝ)^2/|horizontalCoefficient alpha beta side j|+1 := by
    positivity
  calc
    _≤(2*(R : ℝ)+1)^3*(2*(R : ℝ)^2+1)*
        (4*|gamma| *(R : ℝ)^2/|horizontalCoefficient alpha beta side j|+1) := h
    _≤81*(R : ℝ)^5*
        (4*|gamma| *(R : ℝ)^2/|horizontalCoefficient alpha beta side j|+1) :=
      mul_le_mul_of_nonneg_right (slice_factor_le_r5 hR) hwidth
    _=_ := by ring

theorem nearVerticalDisagreement_normalized_bound
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) {R : ℕ} (hR : 1≤R)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0) :
    ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)/(R : ℝ)^6≤
      324*|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|+81/(R : ℝ) := by
  have hr : (0 : ℝ)<(R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hcancel : (R : ℝ)^6/(R : ℝ)=(R : ℝ)^5 := by
    rw [show (R : ℝ)^6=(R : ℝ)^5*(R : ℝ) by ring,mul_div_cancel_right₀ _ hr.ne']
  have htail : (81/(R : ℝ))*(R : ℝ)^6=81*(R : ℝ)^5 := by
    calc
      _=81*((R : ℝ)^6/(R : ℝ)) := by ring
      _=_ := by rw [hcancel]
  apply (div_le_iff₀ (pow_pos hr 6)).mpr
  have h := nearVerticalDisagreement_scaled_bound alpha beta gamma d hR side j ha
  have he : 324*|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|=
      324*(|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|) := by ring
  simpa only [he,add_mul,htail] using h

/-- A concrete sufficient ratio plus large-radius margin. These hypotheses
are not asserted automatically for any approximating family of planes. -/
theorem nearVerticalDisagreement_le_epsilon
    (alpha beta : Fin 2→ℝ) (gamma d epsilon : ℝ) {R : ℕ} (hR : 1≤R)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0)
    (hratio : |gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|≤epsilon/648)
    (hresolution : 162≤epsilon*(R : ℝ)) :
    ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)≤epsilon*(R : ℝ)^6 := by
  have h := nearVerticalDisagreement_scaled_bound alpha beta gamma d hR side j ha
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ)≤324))
    (pow_nonneg (Nat.cast_nonneg R) 6)
  have htail := mul_le_mul_of_nonneg_right hresolution (pow_nonneg (Nat.cast_nonneg R) 5)
  nlinarith only [h,hmain,htail]

/-- Exact actual finite L1 error, rather than an assumed proxy count. -/
theorem nearVertical_l1_error_eq
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (R : ℕ) :
    (∑p∈integerBox 2 R,
      |cutIndicator (symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) R) p-
        cutIndicator (symmetricPlanarBoxCut alpha beta 0 d (1 : Point 2) R) p|)=
      ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ) := by
  have hsub : nearVerticalDisagreement alpha beta gamma d R⊆integerBox 2 R := by
    intro p hp
    exact ((mem_nearVerticalDisagreement alpha beta gamma d R p).mp hp).1
  have he : nearVerticalDisagreement alpha beta gamma d R∩integerBox 2 R=
      nearVerticalDisagreement alpha beta gamma d R := Finset.inter_eq_left.mpr hsub
  have h := cut_l1_on_eq_disagreement_card
    (symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) R)
    (symmetricPlanarBoxCut alpha beta 0 d (1 : Point 2) R) (integerBox 2 R)
  change _=((nearVerticalDisagreement alpha beta gamma d R∩integerBox 2 R).card : ℝ) at h
  simpa only [he] using h

theorem nearVertical_l1_error_le_epsilon
    (alpha beta : Fin 2→ℝ) (gamma d epsilon : ℝ) {R : ℕ} (hR : 1≤R)
    (side : Bool) (j : Fin 2) (ha : horizontalCoefficient alpha beta side j≠0)
    (hratio : |gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|≤epsilon/648)
    (hresolution : 162≤epsilon*(R : ℝ)) :
    (∑p∈integerBox 2 R,
      |cutIndicator (symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) R) p-
        cutIndicator (symmetricPlanarBoxCut alpha beta 0 d (1 : Point 2) R) p|)≤
          epsilon*(R : ℝ)^6 := by
  rw [nearVertical_l1_error_eq]
  exact nearVerticalDisagreement_le_epsilon alpha beta gamma d epsilon hR side j ha
    hratio hresolution

end
end RicciVerification.L1NearVerticalPlanarApproximation
end

#print axioms RicciVerification.L1NearVerticalPlanarApproximation.symmetricCentral_abs_le_integerBox
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.symmetricAffineValue_central_split
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sign_disagreement_abs_le
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.mem_nearVerticalDisagreement
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.verticalStrip
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_subset_strip
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_gamma_zero
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_radius_zero
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.horizontalCoefficient
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.horizontalCoordinate
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.otherIndex
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.otherCoordinates
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.SliceBase
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceEncode
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceDecode
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceDecode_encode
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceEncode_injective
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceBaseWindow
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceBaseWindow_card
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceEncode_window
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.sliceOffset
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.vertical_value_slice
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.verticalStrip_encode_mem
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.verticalStrip_card_le
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_card_le
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.slice_factor_le_r5
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_scaled_bound
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_normalized_bound
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVerticalDisagreement_le_epsilon
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVertical_l1_error_eq
#print axioms RicciVerification.L1NearVerticalPlanarApproximation.nearVertical_l1_error_le_epsilon
