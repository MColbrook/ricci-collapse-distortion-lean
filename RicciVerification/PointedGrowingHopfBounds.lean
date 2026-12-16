module

public import RicciVerification.PointedGrowingFactors
public import RicciVerification.PointedEnergyDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform horizontal and central-form energy estimates on the exact
n^4 Hopf chart. All energies are algebraic pieces of the actual pulled
metric, identified in PointedEnergyDecomposition. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Pointed
noncomputable section

 theorem centralWeight_le_horizontalWeight {p m : ℕ} (q : Cartesian.Space p m) :
    Cartesian.centralWeight q ≤ Cartesian.horizontalWeight q := by
  rw [Cartesian.centralWeight_eq_paperB,Cartesian.horizontalWeight_eq_paperA]
  let r := Real.sqrt (Cartesian.radiusSquared q)
  have ha := paperA_pos r
  have ha1 := Compact.paperA_le_one r
  have hb := (div_le_iff₀ (sq_pos_of_pos ha)).1 (Compact.paper_structure_le_twentieth r)
  have hsq : paperA r^2 ≤ paperA r := by
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  nlinarith only [hb,hsq,sq_nonneg (paperA r)]

 theorem growing_theta_weighted_error {p m n : ℕ} (hn : 2 ≤ n)
    (q v : Cartesian.Space p m) (hq : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4) :
    |Cartesian.centralWeight q*(thetaForm (Compact.κ (growingCap n),q) v-thetaForm (0,q) v)| ≤
      growingThetaFactor n*(Cartesian.horizontalWeight q*‖horizontalLinear p m v‖) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hk := Compact.κ_pos (growingCap_pos hn)
  have he := thetaForm_error hk.le q v
  have hw : ‖horizontalLinear p m q‖^3 ≤ (n : ℝ)^12 := by
    calc
      _ ≤ ((n : ℝ)^4)^3 := pow_le_pow_left₀ (norm_nonneg _) hq 3
      _ = _ := by ring
  have hc : Compact.κ (growingCap n)/2*‖horizontalLinear p m q‖^3 ≤ growingThetaFactor n := by
    calc
      _ ≤ Compact.κ (growingCap n)/2*(n : ℝ)^12 :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by
        rw [growingCap_kappa hn]
        dsimp only [growingThetaFactor]
        field_simp [hnpos.ne'] <;> ring
  have he' := he.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have ht0 : 0 ≤ growingThetaFactor n := by dsimp only [growingThetaFactor]; positivity
  rw [abs_mul,abs_of_nonneg (Cartesian.centralWeight_pos q).le]
  calc
    _ ≤ Cartesian.centralWeight q*(growingThetaFactor n*‖horizontalLinear p m v‖) :=
      mul_le_mul_of_nonneg_left he' (Cartesian.centralWeight_pos q).le
    _ ≤ Cartesian.horizontalWeight q*(growingThetaFactor n*‖horizontalLinear p m v‖) :=
      mul_le_mul_of_nonneg_right (centralWeight_le_horizontalWeight q)
        (mul_nonneg ht0 (norm_nonneg _))
    _ = _ := by ring

 theorem growing_theta_weighted_error_sq {p m n : ℕ} (hn : 2 ≤ n)
    (q v : Cartesian.Space p m) (hq : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4) :
    (Cartesian.centralWeight q*(thetaForm (Compact.κ (growingCap n),q) v-thetaForm (0,q) v))^2 ≤
      growingThetaFactor n^2*horizontalEnergy (0,q) v := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (growing_theta_weighted_error hn q v hq) 2
  rw [sq_abs] at he
  rw [horizontalEnergy_zero]
  convert he using 1 <;> ring

 theorem growing_horizontalEnergy_bounds {p m n : ℕ} (hn : 2 ≤ n)
    (q v : Cartesian.Space p m)
    (hr : ‖firstLinear p m q‖ ≤ (n : ℝ)^3)
    (hw : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4) :
    growingQFactor n*horizontalEnergy (0,q) v ≤
        horizontalEnergy (Compact.κ (growingCap n),q) v ∧
      horizontalEnergy (Compact.κ (growingCap n),q) v ≤
        growingAFactor n^2*horizontalEnergy (0,q) v := by
  let κ := Compact.κ (growingCap n)
  let Q := hopfQ (κ,q)
  let R : ℝ := 1+((n : ℝ)^8)⁻¹
  let a := Cartesian.horizontalWeight q
  let aC := capA (κ,q)
  let H := ‖horizontalLinear p m v‖^2
  have hk : 0 < κ := Compact.κ_pos (growingCap_pos hn)
  have hQb := growing_hopf_Q_bounds hn q hw
  have hQ1 : 1 ≤ Q := hQb.1
  have hQ : 0 < Q := zero_lt_one.trans_le hQ1
  have hR : 0 < R := hQ.trans_le hQb.2
  have ha : 0 ≤ a := (Cartesian.horizontalWeight_pos q).le
  have hAb := growing_capA_bounds hn q hr
  have haC : 0 ≤ aC := ha.trans hAb.1
  have hAlo : a^2 ≤ aC^2 := pow_le_pow_left₀ ha hAb.1 2
  have hAhi : aC^2 ≤ (growingAFactor n*a)^2 := pow_le_pow_left₀ haC hAb.2 2
  have hQs : Q^2 ≤ R^2 := pow_le_pow_left₀ hQ.le hQb.2 2
  have hH : 0 ≤ H := sq_nonneg _
  have hh := hopf_horizontal_quadratic_bounds hk.le (horizontalLinear p m q) (horizontalLinear p m v)
  have hE : horizontalEnergy (κ,q) v = aC^2*
      (H/Q-κ/Q^2*‖inner ℂ (horizontalLinear p m q) (horizontalLinear p m v)‖^2) := by
    simp only [horizontalEnergy,complexRadialForm_apply]
    rfl
  have hl := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg aC)
  have hu := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg aC)
  change aC^2*(H/Q^2) ≤ aC^2*(H/Q-κ/Q^2*‖inner ℂ (horizontalLinear p m q) (horizontalLinear p m v)‖^2) at hl
  change aC^2*(H/Q-κ/Q^2*‖inner ℂ (horizontalLinear p m q) (horizontalLinear p m v)‖^2) ≤ aC^2*(H/Q) at hu
  simp only [horizontalEnergy_zero,hE]
  constructor
  · calc
      growingQFactor n*(a^2*H) = a^2*H/R^2 := by dsimp only [growingQFactor,R]; ring
      _ ≤ a^2*H/Q^2 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hH)
        (sq_pos_of_pos hQ) hQs
      _ ≤ aC^2*(H/Q^2) := by
        have h := mul_le_mul_of_nonneg_right hAlo (div_nonneg hH (sq_nonneg Q))
        convert h using 1 <;> ring
      _ ≤ _ := hl
  · have hdiv : H/Q ≤ H := (div_le_iff₀ hQ).2 (by
      nlinarith only [mul_nonneg hH (sub_nonneg.mpr hQ1)])
    calc
      _ ≤ aC^2*(H/Q) := hu
      _ ≤ aC^2*H := mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      _ ≤ (growingAFactor n*a)^2*H := mul_le_mul_of_nonneg_right hAhi hH
      _ = _ := by ring

#print axioms growing_theta_weighted_error
#print axioms growing_theta_weighted_error_sq
#print axioms growing_horizontalEnergy_bounds

end
end RicciVerification.Pointed
