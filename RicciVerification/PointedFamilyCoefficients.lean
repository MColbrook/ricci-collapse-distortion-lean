module

public import RicciVerification.PointedCharts
public import RicciVerification.CompactCoefficientBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint scalar coefficients for the actual pointed pullback family.
All pole dependence is through the squared Cartesian radius. The Hopf
rational denominator is `1+kappa*norm(w)^2`. At parameter zero the exact
original Cartesian weights are recovered. This scalar component does not
assume or claim the yet separate full pullback or convergence theorem. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 def poleParameters {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ × Cartesian.AngularAmbient p :=
    (z.1^2,firstLinear p m z.2)
 def capU {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ :=
    PoleRegularity.jointU (poleParameters z)
 def capL {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ := 100+Real.log (capU z)
 def capA {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ := capL z^(-(1:ℝ)/8)
 def capB {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ :=
    (1/2:ℝ)*(capU z^(-(1:ℝ)/2)*capL z^(-(3:ℝ)/4))
 def capD {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ :=
    PoleRegularity.jointD (poleParameters z)
 def capK {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ :=
    PoleRegularity.jointK (poleParameters z)
 def horizontalLinear (p m : ℕ) : Cartesian.Space p m →L[ℝ] HopfBlowup.Horizontal m :=
    (HeisenbergHopf.horizontalLinear m).comp (groupLinear p m)
 def hopfQ {p m : ℕ} (z : ℝ × Cartesian.Space p m) : ℝ :=
    1+z.1*‖horizontalLinear p m z.2‖^2

@[simp] theorem firstLinear_apply {p m : ℕ} (q : Cartesian.Space p m) (i : Fin (p+1)) :
    firstLinear p m q i = q.1 i := rfl

 theorem firstLinear_inner {p m : ℕ} (v w : Cartesian.Space p m) :
    inner ℝ (firstLinear p m v) (firstLinear p m w) = ∑ i, v.1 i*w.1 i := by
  simp [PiLp.inner_apply,mul_comm]

 theorem firstLinear_norm_sq {p m : ℕ} (q : Cartesian.Space p m) :
    ‖firstLinear p m q‖^2 = Cartesian.radiusSquared q := by
  rw [←real_inner_self_eq_norm_sq,firstLinear_inner]
  simp only [Cartesian.radiusSquared,pow_two]

 theorem capU_one_le {p m : ℕ} (z : ℝ × Cartesian.Space p m) : 1 ≤ capU z := by
  dsimp [capU,PoleRegularity.jointU]
  exact le_add_of_nonneg_right (by positivity)

 theorem capU_pos {p m : ℕ} (z : ℝ × Cartesian.Space p m) : 0 < capU z :=
    lt_of_lt_of_le zero_lt_one (capU_one_le z)

 theorem capL_pos {p m : ℕ} (z : ℝ × Cartesian.Space p m) : 0 < capL z := by
  have h := Real.log_nonneg (capU_one_le z)
  dsimp [capL]
  linarith

@[fun_prop] theorem poleParameters_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@poleParameters p m) :=
    (contDiff_fst.pow 2).prodMk ((firstLinear p m).contDiff.comp contDiff_snd)
@[fun_prop] theorem capU_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capU p m) :=
    PoleRegularity.contDiff_jointU.comp (poleParameters_contDiff p m)
@[fun_prop] theorem capL_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capL p m) :=
    contDiff_const.add ((capU_contDiff p m).log (fun z => (capU_pos z).ne'))
@[fun_prop] theorem capA_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capA p m) :=
    (capL_contDiff p m).rpow_const_of_ne (fun z => (capL_pos z).ne')
@[fun_prop] theorem capB_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capB p m) :=
    contDiff_const.mul (((capU_contDiff p m).rpow_const_of_ne (fun z => (capU_pos z).ne')).mul
      ((capL_contDiff p m).rpow_const_of_ne (fun z => (capL_pos z).ne')))
@[fun_prop] theorem capD_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capD p m) :=
    PoleRegularity.contDiff_jointD.comp (poleParameters_contDiff p m)
@[fun_prop] theorem capK_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@capK p m) :=
    PoleRegularity.contDiff_jointK.comp (poleParameters_contDiff p m)
@[fun_prop] theorem hopfQ_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@hopfQ p m) :=
    contDiff_const.add (contDiff_fst.mul
      ((contDiff_norm_sq ℂ).comp ((horizontalLinear p m).contDiff.comp contDiff_snd)))

@[simp] theorem capU_zero {p m : ℕ} (q : Cartesian.Space p m) : capU (0,q) = Cartesian.baseU q := by
  simp [capU,poleParameters,PoleRegularity.jointU,PoleRegularity.radialScale,
    PoleRegularity.argument,firstLinear_norm_sq,Cartesian.baseU]
@[simp] theorem capL_zero {p m : ℕ} (q : Cartesian.Space p m) : capL (0,q) = Cartesian.baseL q := by
  simp [capL,Cartesian.baseL]
@[simp] theorem capA_zero {p m : ℕ} (q : Cartesian.Space p m) : capA (0,q) = Cartesian.horizontalWeight q := by
  simp [capA,Cartesian.horizontalWeight]
@[simp] theorem capB_zero {p m : ℕ} (q : Cartesian.Space p m) : capB (0,q) = Cartesian.centralWeight q := by
  simp [capB,Cartesian.centralWeight]
@[simp] theorem capD_zero {p m : ℕ} (q : Cartesian.Space p m) : capD (0,q) = Cartesian.sphericalWeight q := by
  rw [Cartesian.sphericalWeight_eq_inv_sqrt]
  simp [capD,poleParameters,PoleRegularity.jointD_zero,firstLinear_norm_sq,Cartesian.baseU]
@[simp] theorem capK_zero {p m : ℕ} (q : Cartesian.Space p m) : capK (0,q) = Cartesian.axisCorrection q := by
  simp [capK,poleParameters,PoleRegularity.jointK_zero,firstLinear_norm_sq,
    Cartesian.axisCorrection,Cartesian.baseU]
@[simp] theorem hopfQ_zero {p m : ℕ} (q : Cartesian.Space p m) : hopfQ (0,q) = 1 := by
  simp [hopfQ]

 theorem capU_ambientMap {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Cartesian.Space p m) :
    Compact.compactU S (ambientMap S q) = capU (Compact.κ S,q) := by
  have hκ : poleParameters (Compact.κ S,q) = (S⁻¹,firstLinear p m q) := by
    simp only [poleParameters,Compact.κ_square hS]
  rw [capU,hκ]
  simp only [Compact.compactU,Compact.latitudeSquared,Compact.firstCoordinate_apply,
    ambientMap,PoleRegularity.poleAmbient,Compact.poleAssemble_succ,
    PiLp.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  have hsum : (∑ i : Fin (p+1), (firstLinear p m q i)^2) = ‖firstLinear p m q‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [hsum]
  dsimp [PoleRegularity.jointU]
  field_simp [hS.ne']

 theorem capA_ambientMap {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Cartesian.Space p m) :
    Compact.A S (ambientMap S q) = capA (Compact.κ S,q) := by
  simp only [Compact.A,Compact.compactL,capA,capL,capU_ambientMap hS]

 theorem capB_ambientMap {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Cartesian.Space p m) :
    Compact.B S (ambientMap S q) = capB (Compact.κ S,q) := by
  simp only [Compact.B,Compact.compactL,capB,capL,capU_ambientMap hS]

#print axioms capD_contDiff
#print axioms capK_contDiff
#print axioms capA_zero
#print axioms capB_zero
#print axioms capD_zero
#print axioms capK_zero
#print axioms capU_ambientMap

end
end RicciVerification.Pointed
