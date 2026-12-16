module

public import RicciVerification.L1AffineBoundaryLocalization
public import RicciVerification.L1PolygonConeGraphExtension
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Resolved actual boundary pairs avoid a source polygon cone.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf. Earlier participation includes the affine phase and crossing-localization
suppliers, real/symmetric Heisenberg and CK research, finite-cell planning and
source reviews. The author is excluded from independent review of these bodies.
No Lean, native checks, SSH, logs, kernels or Comparator were run here.

Naor--Young, Vertical perimeter versus horizontal perimeter, Annals 188 (2018),
Section 9.6, Lemma 83, motivates the resolved-pair scope: plane control gives a
pair slope above the stopping distance. Here every comparison uses the actual
source real-axis words and their sum of absolute axis amounts, with no assumed
CC-distance identity, slope conclusion or cone-free premise.

The gauge is max(horizontal L1 displacement, sqrt(2*abs(symmetric central
displacement))). Induction on actual axis words proves that this gauge is at
most EVERY word cost. The nonsymmetric source law and the factor one half in
the symmetric central coordinate are retained.

Both points are actual inside crossing starts of the SAME finite cut. The
original SourceRegularThrough at the SAME radius s<=N and ONE literal finite
affine-disagreement set supply both crossing residuals. Only geometry uses
radius s+1. At the first point, the three other effective coefficients are at
most twice the nonzero x_1 coefficient m. The guards
  abs(gamma)*rho <= m/64,     64*(s+1) <= rho
retain the central quadratic term and the finite bottom-scale resolution.
The resulting absolute height bound is 3*rho/4, hence 3*cost/4 for every
actual polygon. The skeleton wrapper derives ordered-pair ConeFree at 3/4
from those model, error, crossing and resolution data for every DISTINCT pair;
the diagonal is handled separately.

This does not construct coherent models, prove the guards on most cells,
treat unresolved bottom pairs, build stopping regions, prove small boundary
or Carleson estimates, or conclude a corona/Naor--Young theorem. The height
axis is the literal source x_1; no arbitrary rotation is assumed.

Owned affine localization, polygon cones, realification and word objects
retain their separately recorded authorship. Canonical square-root APIs retain
Mario Carneiro's 2020 Mathlib Apache 2.0 notice, with Floris van Doorn and
Yury Kudryashov as listed contributors. Canonical absolute-value, finite-sum,
group and proof-producing arithmetic APIs retain their pinned Lean/Mathlib
original notices. No canonical proof implementation is copied or modified.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1ResolvedBoundaryConeFree
noncomputable section
open Lattice L1Perimeter L1PolygonCones
open L1PolygonConeGraphExtension L1AffineBoundaryLocalization
attribute [local instance] Classical.propDecidable

def horizontalL1 (g : HeisenbergPoint 2) : ℝ :=
  |g.x 0|+|g.x 1|+|g.y 0|+|g.y 1|

def symmetricZ (g : HeisenbergPoint 2) : ℝ :=
  g.z-(g.x 0*g.y 0+g.x 1*g.y 1)/2

def polygonGauge (g : HeisenbergPoint 2) : ℝ :=
  max (horizontalL1 g) (Real.sqrt (2*|symmetricZ g|))

theorem horizontalL1_nonneg (g : HeisenbergPoint 2) : 0 ≤ horizontalL1 g := by
  unfold horizontalL1
  positivity

theorem horizontal_coordinates_le (g : HeisenbergPoint 2) (j : Fin 2) :
    |g.x j| ≤ horizontalL1 g ∧ |g.y j| ≤ horizontalL1 g := by
  have hx0 := abs_nonneg (g.x 0)
  have hx1 := abs_nonneg (g.x 1)
  have hy0 := abs_nonneg (g.y 0)
  have hy1 := abs_nonneg (g.y 1)
  have hx : |g.x j| ≤ ∑i : Fin 2,|g.x i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (g.x i)) (Finset.mem_univ j)
  have hy : |g.y j| ≤ ∑i : Fin 2,|g.y i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (g.y i)) (Finset.mem_univ j)
  simp only [Fin.sum_univ_two] at hx hy
  unfold horizontalL1
  constructor <;> linarith only [hx,hy,hx0,hx1,hy0,hy1]

theorem horizontalL1_step_mul_le (s : RealHorizontalStep 2) (g : HeisenbergPoint 2) :
    horizontalL1 (heisenbergMul s.value g) ≤ |s.amount|+horizontalL1 g := by
  have hx0 := abs_add_le s.amount (g.x 0)
  have hx1 := abs_add_le s.amount (g.x 1)
  have hy0 := abs_add_le s.amount (g.y 0)
  have hy1 := abs_add_le s.amount (g.y 1)
  rcases s with ⟨j,b,t⟩
  cases b <;> fin_cases j <;>
    simp [horizontalL1,RealHorizontalStep.value,heisenbergMul,
      heisenbergX,heisenbergY,Fin.sum_univ_two] <;>
    linarith only [hx0,hx1,hy0,hy1]

def stepCross (s : RealHorizontalStep 2) (g : HeisenbergPoint 2) : ℝ :=
  if s.xDirection then s.amount*g.y s.coordinate else -s.amount*g.x s.coordinate

theorem symmetricZ_step_mul (s : RealHorizontalStep 2) (g : HeisenbergPoint 2) :
    symmetricZ (heisenbergMul s.value g)=symmetricZ g+stepCross s g/2 := by
  rcases s with ⟨j,b,t⟩
  cases b <;> fin_cases j <;>
    simp [symmetricZ,stepCross,RealHorizontalStep.value,heisenbergMul,
      heisenbergX,heisenbergY,Fin.sum_univ_two] <;> ring

theorem stepCross_abs_le (s : RealHorizontalStep 2) (g : HeisenbergPoint 2) :
    |stepCross s g| ≤ |s.amount| *horizontalL1 g := by
  have hx := (horizontal_coordinates_le g s.coordinate).1
  have hy := (horizontal_coordinates_le g s.coordinate).2
  cases hb : s.xDirection
  · simpa [stepCross,hb,abs_mul] using
      mul_le_mul_of_nonneg_left hx (abs_nonneg s.amount)
  · simpa [stepCross,hb,abs_mul] using
      mul_le_mul_of_nonneg_left hy (abs_nonneg s.amount)

theorem symmetricZ_step_abs_le (s : RealHorizontalStep 2) (g : HeisenbergPoint 2) :
    2*|symmetricZ (heisenbergMul s.value g)| ≤
      2*|symmetricZ g|+|s.amount| *horizontalL1 g := by
  rw [symmetricZ_step_mul]
  have ht := abs_add_le (symmetricZ g) (stepCross s g/2)
  have hc := stepCross_abs_le s g
  rw [abs_div,show |(2 : ℝ)|=2 by norm_num] at ht
  linarith only [ht,hc]

/-- Every actual real-axis polygon pays both gauge components. -/
theorem realAxisWord_bounds (w : List (RealHorizontalStep 2)) :
    horizontalL1 (realHorizontalEvaluate w) ≤ realHorizontalCost w ∧
      2*|symmetricZ (realHorizontalEvaluate w)| ≤ (realHorizontalCost w)^2 := by
  induction w with
  | nil =>
      norm_num [realHorizontalEvaluate,realHorizontalCost,horizontalL1,
        symmetricZ,heisenbergIdentity]
  | cons s w ih =>
      have hH := horizontalL1_step_mul_le s (realHorizontalEvaluate w)
      have hZ := symmetricZ_step_abs_le s (realHorizontalEvaluate w)
      have hC := realHorizontalCost_nonneg w
      have hmul := mul_le_mul_of_nonneg_left ih.1 (abs_nonneg s.amount)
      have hprod := mul_nonneg (abs_nonneg s.amount) hC
      change horizontalL1 (heisenbergMul s.value (realHorizontalEvaluate w)) ≤
          |s.amount|+realHorizontalCost w ∧
        2*|symmetricZ (heisenbergMul s.value (realHorizontalEvaluate w))| ≤
          (|s.amount|+realHorizontalCost w)^2
      constructor
      · exact hH.trans (add_le_add le_rfl ih.1)
      · nlinarith only [hZ,ih.2,hmul,hprod,sq_nonneg |s.amount|]

theorem polygonGauge_nonneg (g : HeisenbergPoint 2) : 0 ≤ polygonGauge g :=
  (horizontalL1_nonneg g).trans (le_max_left _ _)

theorem horizontalL1_le_polygonGauge (g : HeisenbergPoint 2) :
    horizontalL1 g ≤ polygonGauge g := le_max_left _ _

theorem symmetricZ_le_polygonGauge (g : HeisenbergPoint 2) :
    |symmetricZ g| ≤ (polygonGauge g)^2/2 := by
  have hs : Real.sqrt (2*|symmetricZ g|) ≤ polygonGauge g := le_max_right _ _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (2*|symmetricZ g|)) hs 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*|symmetricZ g|)] at hsq
  linarith only [hsq]

theorem polygonGauge_le_word_cost (w : List (RealHorizontalStep 2)) :
    polygonGauge (realHorizontalEvaluate w) ≤ realHorizontalCost w := by
  obtain ⟨hH,hZ⟩ := realAxisWord_bounds w
  exact max_le hH (Real.sqrt_le_iff.mpr ⟨realHorizontalCost_nonneg w,hZ⟩)

def boundaryPairGauge (p q : Point 2) : ℝ :=
  polygonGauge (realify (p⁻¹*q))

theorem realify_relative_x (p q : Point 2) (j : Fin 2) :
    (realify (p⁻¹*q)).x j=(q.x j : ℝ)-(p.x j : ℝ) := by
  change ((-p.x j+q.x j : ℤ) : ℝ)=(q.x j : ℝ)-(p.x j : ℝ)
  push_cast
  ring

theorem realify_relative_y (p q : Point 2) (j : Fin 2) :
    (realify (p⁻¹*q)).y j=(q.y j : ℝ)-(p.y j : ℝ) := by
  change ((-p.y j+q.y j : ℤ) : ℝ)=(q.y j : ℝ)-(p.y j : ℝ)
  push_cast
  ring

theorem symmetricZ_realify (p : Point 2) :
    symmetricZ (realify p)=(doubledSymmetricZ p : ℝ)/2 := by
  unfold symmetricZ realify doubledSymmetricZ
  simp only [Fin.sum_univ_two]
  push_cast
  ring

theorem boundaryPairGauge_le_polygon_cost (p q : Point 2)
    (w : List (RealHorizontalStep 2))
    (hw : realHorizontalEvaluate w=relativePoint (realify p) (realify q)) :
    boundaryPairGauge p q ≤ realHorizontalCost w := by
  have he : relativePoint (realify p) (realify q)=realify (p⁻¹*q) := by
    simp only [relativePoint,realify_mul,realify_inv]
  have h := polygonGauge_le_word_cost w
  simpa only [hw,he,boundaryPairGauge] using h

def leftXCoefficient (alpha : Fin 2 → ℝ) (gamma : ℝ) (p : Point 2) (j : Fin 2) : ℝ :=
  alpha j-gamma*(p.y j : ℝ)/2

def leftYCoefficient (beta : Fin 2 → ℝ) (gamma : ℝ) (p : Point 2) (j : Fin 2) : ℝ :=
  beta j+gamma*(p.x j : ℝ)/2

def coefficientMass (alpha beta : Fin 2 → ℝ) (gamma : ℝ) (p : Point 2) : ℝ :=
  |leftXCoefficient alpha gamma p 0|+|leftXCoefficient alpha gamma p 1|+
    |leftYCoefficient beta gamma p 0|+|leftYCoefficient beta gamma p 1|

theorem coefficientMass_recenter_le (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (p q : Point 2) :
    coefficientMass alpha beta gamma q ≤ coefficientMass alpha beta gamma p+
      |gamma| *horizontalL1 (realify (p⁻¹*q))/2 := by
  have hX (j : Fin 2) :
      leftXCoefficient alpha gamma q j=
        leftXCoefficient alpha gamma p j-gamma*(realify (p⁻¹*q)).y j/2 := by
    rw [realify_relative_y]
    unfold leftXCoefficient
    ring
  have hY (j : Fin 2) :
      leftYCoefficient beta gamma q j=
        leftYCoefficient beta gamma p j+gamma*(realify (p⁻¹*q)).x j/2 := by
    rw [realify_relative_x]
    unfold leftYCoefficient
    ring
  have hx (j : Fin 2) :
      |leftXCoefficient alpha gamma q j| ≤ |leftXCoefficient alpha gamma p j|+
        |gamma| *|(realify (p⁻¹*q)).y j|/2 := by
    rw [hX]
    simpa only [Real.norm_eq_abs,abs_div,abs_mul,show |(2 : ℝ)|=2 by norm_num] using
      norm_sub_le (leftXCoefficient alpha gamma p j)
        (gamma*(realify (p⁻¹*q)).y j/2)
  have hy (j : Fin 2) :
      |leftYCoefficient beta gamma q j| ≤ |leftYCoefficient beta gamma p j|+
        |gamma| *|(realify (p⁻¹*q)).x j|/2 := by
    rw [hY]
    have h := abs_add_le (leftYCoefficient beta gamma p j)
      (gamma*(realify (p⁻¹*q)).x j/2)
    simpa only [abs_div,abs_mul,show |(2 : ℝ)|=2 by norm_num] using h
  unfold coefficientMass horizontalL1
  nlinarith only [hx 0,hx 1,hy 0,hy 1]

theorem affineWordVariation_eq_mass (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (p : Point 2) (s : ℕ) :
    affineWordVariation alpha beta gamma p s=
      (s : ℝ)*coefficientMass alpha beta gamma p+2*|gamma| *(s : ℝ)^2 := by
  simp only [affineWordVariation,coefficientMass,leftXCoefficient,leftYCoefficient,
    Fin.sum_univ_two]
  ring

theorem pair_affine_expansion (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (p q : Point 2) :
    symmetricAffineValue alpha beta gamma d q-symmetricAffineValue alpha beta gamma d p=
      leftXCoefficient alpha gamma p 0*(realify (p⁻¹*q)).x 0+
      leftXCoefficient alpha gamma p 1*(realify (p⁻¹*q)).x 1+
      leftYCoefficient beta gamma p 0*(realify (p⁻¹*q)).y 0+
      leftYCoefficient beta gamma p 1*(realify (p⁻¹*q)).y 1+
      gamma*symmetricZ (realify (p⁻¹*q)) := by
  have h := symmetricAffineValue_mul_sub alpha beta gamma d p (p⁻¹*q)
  simp only [mul_inv_cancel_left,Fin.sum_univ_two] at h
  rw [symmetricZ_realify]
  simpa only [leftXCoefficient,leftYCoefficient,realify,add_assoc] using h

/-- The height term itself consumes horizontal L1 displacement. -/
theorem affine_height_control (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (p q : Point 2) (m : ℝ) (hm : m=|leftXCoefficient alpha gamma p 1|)
    (hX : |leftXCoefficient alpha gamma p 0| ≤ 2*m)
    (hY0 : |leftYCoefficient beta gamma p 0| ≤ 2*m)
    (hY1 : |leftYCoefficient beta gamma p 1| ≤ 2*m) :
    m*|(realify (p⁻¹*q)).x 1| ≤
      2*m*(horizontalL1 (realify (p⁻¹*q))-|(realify (p⁻¹*q)).x 1|)+
      |symmetricAffineValue alpha beta gamma d p|+
      |symmetricAffineValue alpha beta gamma d q|+
      |gamma| *|symmetricZ (realify (p⁻¹*q))| := by
  let g := realify (p⁻¹*q)
  let A0 := leftXCoefficient alpha gamma p 0*g.x 0
  let A1 := leftXCoefficient alpha gamma p 1*g.x 1
  let B0 := leftYCoefficient beta gamma p 0*g.y 0
  let B1 := leftYCoefficient beta gamma p 1*g.y 1
  let Z := gamma*symmetricZ g
  let Fp := symmetricAffineValue alpha beta gamma d p
  let Fq := symmetricAffineValue alpha beta gamma d q
  have hexp : Fq-Fp=A0+A1+B0+B1+Z := pair_affine_expansion alpha beta gamma d p q
  have heq : A1=(Fq-Fp)-(A0+B0+B1+Z) := by linarith only [hexp]
  have hsum : |A0+B0+B1+Z| ≤ |A0|+|B0|+|B1|+|Z| := by
    calc
      _ ≤ |A0+B0+B1|+|Z| := abs_add_le _ _
      _ ≤ (|A0+B0|+|B1|)+|Z| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|A0|+|B0|)+|B1|)+|Z| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = _ := by ring
  have hdiff : |Fq-Fp| ≤ |Fq|+|Fp| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le Fq Fp
  have hmain : |A1| ≤ |Fq|+|Fp|+|A0|+|B0|+|B1|+|Z| := by
    calc
      _ = |(Fq-Fp)-(A0+B0+B1+Z)| := congrArg abs heq
      _ ≤ |Fq-Fp|+|A0+B0+B1+Z| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (Fq-Fp) (A0+B0+B1+Z)
      _ ≤ (|Fq|+|Fp|)+(|A0|+|B0|+|B1|+|Z|) := add_le_add hdiff hsum
      _ = _ := by ring
  have hXmul := mul_le_mul_of_nonneg_right hX (abs_nonneg (g.x 0))
  have hY0mul := mul_le_mul_of_nonneg_right hY0 (abs_nonneg (g.y 0))
  have hY1mul := mul_le_mul_of_nonneg_right hY1 (abs_nonneg (g.y 1))
  have hscaled : m*|g.x 1| ≤ |Fq|+|Fp|+
      |leftXCoefficient alpha gamma p 0| *|g.x 0|+
      |leftYCoefficient beta gamma p 0| *|g.y 0|+
      |leftYCoefficient beta gamma p 1| *|g.y 1|+
      |gamma| *|symmetricZ g| := by
    simpa only [A0,A1,B0,B1,Z,abs_mul,←hm] using hmain
  change m*|g.x 1| ≤
    2*m*(horizontalL1 g-|g.x 1|)+|Fp|+|Fq|+|gamma| *|symmetricZ g|
  unfold horizontalL1
  nlinarith only [hscaled,hXmul,hY0mul,hY1mul]

/-- The displayed constants leave a strict numerical safety margin. -/
theorem resolved_error_budget {m rho z g : ℝ}
    (hm : 0 ≤ m) (hrho : 0 ≤ rho) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (hgamma : g*rho ≤ m/64) (hresolution : 64*z ≤ rho) :
    15*m*z+4*g*z^2+g*rho^2/2 ≤ m*rho/4 := by
  have hzle : z ≤ rho/64 := by linarith only [hresolution]
  have hlin0 := mul_le_mul_of_nonneg_left hresolution hm
  have hlin : 15*m*z ≤ 15*m*rho/64 := by nlinarith only [hlin0]
  have hpow := pow_le_pow_left₀ hz hzle 2
  have hquad0 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4*g)
  have hgamma0 := mul_le_mul_of_nonneg_right hgamma hrho
  have hquad : 4*g*z^2 ≤ m*rho/65536 := by nlinarith only [hquad0,hgamma0]
  have hcentral : g*rho^2/2 ≤ m*rho/128 := by nlinarith only [hgamma0]
  have hmr := mul_nonneg hm hrho
  nlinarith only [hlin,hquad,hcentral,hmr]

/-- Actual crossing/regularity/error data imply the pair bound, including
comparison with EVERY real-axis polygon. Both regularity applications use s. -/
theorem sourceRegularThrough_resolved_boundary_pair
    {A T : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N)
    (p q : Point 2) (stepP stepQ : Letter 2)
    (hp : p∈A) (hpout : p*stepP.value∉A)
    (hq : q∈A) (hqout : q*stepQ.value∉A)
    (hs : 1 ≤ s) (hsN : s ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontainP : leftWordBall p (s+1) ⊆ T)
    (hcontainQ : leftWordBall q (s+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < s^6)
    (hm : 0 < |leftXCoefficient alpha gamma p 1|)
    (hX : |leftXCoefficient alpha gamma p 0| ≤
      2*|leftXCoefficient alpha gamma p 1|)
    (hY0 : |leftYCoefficient beta gamma p 0| ≤
      2*|leftXCoefficient alpha gamma p 1|)
    (hY1 : |leftYCoefficient beta gamma p 1| ≤
      2*|leftXCoefficient alpha gamma p 1|)
    (hgamma : |gamma| *boundaryPairGauge p q ≤
      |leftXCoefficient alpha gamma p 1|/64)
    (hresolution : 64*((s : ℝ)+1) ≤ boundaryPairGauge p q) :
    |(q.x 1 : ℝ)-(p.x 1 : ℝ)| ≤ (3/4 : ℝ)*boundaryPairGauge p q ∧
      ∀ (w : List (RealHorizontalStep 2)),
        realHorizontalEvaluate w=relativePoint (realify p) (realify q) →
          |(q.x 1 : ℝ)-(p.x 1 : ℝ)| ≤ (3/4 : ℝ)*realHorizontalCost w := by
  let m : ℝ := |leftXCoefficient alpha gamma p 1|
  let rho := boundaryPairGauge p q
  let z : ℝ := (s : ℝ)+1
  let g := realify (p⁻¹*q)
  have hmpos : 0 < m := hm
  have hX' : |leftXCoefficient alpha gamma p 0| ≤ 2*m := hX
  have hY0' : |leftYCoefficient beta gamma p 0| ≤ 2*m := hY0
  have hY1' : |leftYCoefficient beta gamma p 1| ≤ 2*m := hY1
  have hrho : 0 ≤ rho := polygonGauge_nonneg g
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hL : horizontalL1 g ≤ rho := horizontalL1_le_polygonGauge g
  have hZ : |symmetricZ g| ≤ rho^2/2 := symmetricZ_le_polygonGauge g
  have hmassP : coefficientMass alpha beta gamma p ≤ 7*m := by
    unfold coefficientMass
    change |leftXCoefficient alpha gamma p 0|+m+
      |leftYCoefficient beta gamma p 0|+|leftYCoefficient beta gamma p 1| ≤ 7*m
    nlinarith only [hX',hY0',hY1']
  have hgL : |gamma| *horizontalL1 g ≤ m/64 :=
    (mul_le_mul_of_nonneg_left hL (abs_nonneg gamma)).trans hgamma
  have hmassQ : coefficientMass alpha beta gamma q ≤ 8*m := by
    have h := coefficientMass_recenter_le alpha beta gamma p q
    change coefficientMass alpha beta gamma q ≤
      coefficientMass alpha beta gamma p+|gamma| *horizontalL1 g/2 at h
    nlinarith only [h,hmassP,hgL,hmpos]
  have hresP := sourceRegularThrough_affine_crossing_localization hreg p stepP hp hpout
    hs hsN alpha beta gamma d hcontainP hsmall
  have hresQ := sourceRegularThrough_affine_crossing_localization hreg q stepQ hq hqout
    hs hsN alpha beta gamma d hcontainQ hsmall
  rw [affineWordVariation_eq_mass] at hresP hresQ
  simp only [Nat.cast_add,Nat.cast_one] at hresP hresQ
  change |symmetricAffineValue alpha beta gamma d p| ≤
    z*coefficientMass alpha beta gamma p+2*|gamma| *z^2 at hresP
  change |symmetricAffineValue alpha beta gamma d q| ≤
    z*coefficientMass alpha beta gamma q+2*|gamma| *z^2 at hresQ
  have hmassPmul := mul_le_mul_of_nonneg_left hmassP hz
  have hmassQmul := mul_le_mul_of_nonneg_left hmassQ hz
  have hres : |symmetricAffineValue alpha beta gamma d p|+
      |symmetricAffineValue alpha beta gamma d q| ≤ 15*m*z+4*|gamma| *z^2 := by
    nlinarith only [hresP,hresQ,hmassPmul,hmassQmul]
  have hheight := affine_height_control alpha beta gamma d p q m rfl hX hY0 hY1
  change m*|g.x 1| ≤ 2*m*(horizontalL1 g-|g.x 1|)+
    |symmetricAffineValue alpha beta gamma d p|+
    |symmetricAffineValue alpha beta gamma d q|+|gamma| *|symmetricZ g| at hheight
  have hZmul := mul_le_mul_of_nonneg_left hZ (abs_nonneg gamma)
  have hLmul := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*m)
  have hbudget := resolved_error_budget hmpos.le hrho hz (abs_nonneg gamma)
    hgamma hresolution
  have hraw : 3*m*|g.x 1| ≤ (9/4 : ℝ)*m*rho := by
    nlinarith only [hheight,hres,hZmul,hLmul,hbudget]
  have hscaled : m*|g.x 1| ≤ m*((3/4 : ℝ)*rho) := by nlinarith only [hraw]
  have hheight' : |g.x 1| ≤ (3/4 : ℝ)*rho := le_of_mul_le_mul_left hscaled hmpos
  have hpair : |(q.x 1 : ℝ)-(p.x 1 : ℝ)| ≤ (3/4 : ℝ)*boundaryPairGauge p q := by
    simpa only [g,realify_relative_x,rho] using hheight'
  refine ⟨hpair,?_⟩
  intro w hw
  exact hpair.trans (mul_le_mul_of_nonneg_left
    (boundaryPairGauge_le_polygon_cost p q w hw) (by norm_num))

/-- A selected skeleton is cone-free when every distinct pair admits the
literal resolved model data. No cone-free/slope field is present in the input. -/
theorem coneFree_of_resolved_boundary_models
    {A : Finset (Point 2)} {B N : ℕ} (hreg : SourceRegularThrough A B N)
    (S : Set (Point 2))
    (hboundary : ∀p∈S,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (hmodels : ∀p∈S,∀q∈S,p≠q →
      ∃ (T : Finset (Point 2)) (s : ℕ) (alpha beta : Fin 2 → ℝ) (gamma d : ℝ),
        1 ≤ s ∧ s ≤ N ∧
        leftWordBall p (s+1) ⊆ T ∧ leftWordBall q (s+1) ⊆ T ∧
        B^6*(affineDisagreement A T alpha beta gamma d).card < s^6 ∧
        0 < |leftXCoefficient alpha gamma p 1| ∧
        |leftXCoefficient alpha gamma p 0| ≤ 2*|leftXCoefficient alpha gamma p 1| ∧
        |leftYCoefficient beta gamma p 0| ≤ 2*|leftXCoefficient alpha gamma p 1| ∧
        |leftYCoefficient beta gamma p 1| ≤ 2*|leftXCoefficient alpha gamma p 1| ∧
        |gamma| *boundaryPairGauge p q ≤ |leftXCoefficient alpha gamma p 1|/64 ∧
        64*((s : ℝ)+1) ≤ boundaryPairGauge p q) :
    ConeFree (3/4 : ℝ) (realify '' S) := by
  intro P hP Q hQ hcone
  rcases hP with ⟨p,hp,rfl⟩
  rcases hQ with ⟨q,hq,rfl⟩
  by_cases hpq : p=q
  · subst q
    have he : relativePoint (realify p) (realify p)=heisenbergIdentity 2 :=
      heisenbergInv_mul (realify p)
    rw [he] at hcone
    exact identity_not_positiveCone (by norm_num) hcone
  · obtain ⟨T,s,alpha,beta,gamma,d,hs,hsN,hcontainP,hcontainQ,hsmall,
        hm,hX,hY0,hY1,hgamma,hresolution⟩ := hmodels p hp q hq hpq
    obtain ⟨hpA,stepP,hpout⟩ := hboundary p hp
    obtain ⟨hqA,stepQ,hqout⟩ := hboundary q hq
    obtain ⟨w,hw,hcost⟩ := hcone
    have hpair := (sourceRegularThrough_resolved_boundary_pair hreg p q stepP stepQ
      hpA hpout hqA hqout hs hsN alpha beta gamma d hcontainP hcontainQ hsmall
      hm hX hY0 hY1 hgamma hresolution).2 w hw
    have hheight : (3/4 : ℝ)*realHorizontalCost w <
        (q.x 1 : ℝ)-(p.x 1 : ℝ) := by
      simpa only [relativePoint_height,realify] using hcost
    have habs := le_abs_self ((q.x 1 : ℝ)-(p.x 1 : ℝ))
    linarith only [hpair,hheight,habs]

end
end RicciVerification.L1ResolvedBoundaryConeFree
end

#print axioms RicciVerification.L1ResolvedBoundaryConeFree.horizontalL1
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.symmetricZ
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.polygonGauge
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.horizontalL1_nonneg
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.horizontal_coordinates_le
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.horizontalL1_step_mul_le
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.stepCross
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.symmetricZ_step_mul
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.stepCross_abs_le
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.symmetricZ_step_abs_le
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.realAxisWord_bounds
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.polygonGauge_nonneg
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.horizontalL1_le_polygonGauge
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.symmetricZ_le_polygonGauge
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.polygonGauge_le_word_cost
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.boundaryPairGauge
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.realify_relative_x
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.realify_relative_y
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.symmetricZ_realify
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.boundaryPairGauge_le_polygon_cost
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.leftXCoefficient
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.leftYCoefficient
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.coefficientMass
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.coefficientMass_recenter_le
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.affineWordVariation_eq_mass
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.pair_affine_expansion
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.affine_height_control
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.resolved_error_budget
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.sourceRegularThrough_resolved_boundary_pair
#print axioms RicciVerification.L1ResolvedBoundaryConeFree.coneFree_of_resolved_boundary_models
