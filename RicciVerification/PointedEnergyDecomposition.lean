module

public import RicciVerification.PointedPolarError
public import RicciVerification.PointedHopfError
import Mathlib.Tactic.Ring

/-! Exact energy decomposition of the genuine chart pullback family.
These are algebraic pieces of the already identified metric tensor;
they do not define a replacement geometry or assume a comparison. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 def poleEnergy {p m : ℕ} (z : ℝ × Cartesian.Space p m) (v : Cartesian.Space p m) : ℝ :=
    capD z*‖firstLinear p m v‖^2+
      capK z*(inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2

 def horizontalEnergy {p m : ℕ} (z : ℝ × Cartesian.Space p m) (v : Cartesian.Space p m) : ℝ :=
    capA z^2*(‖horizontalLinear p m v‖^2/hopfQ z-
      z.1/hopfQ z^2*‖complexRadialForm z.2 v‖^2)

 def centralComponent {p m : ℕ} (z : ℝ × Cartesian.Space p m) (v : Cartesian.Space p m) : ℝ :=
    (capB z+z.1)*thetaForm z v

 theorem family_self_energy {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (v : Cartesian.Space p m) :
    family z v v = poleEnergy z v+horizontalEnergy z v+centralComponent z v^2 := by
  rw [family_apply]
  simp only [real_inner_self_eq_norm_sq]
  dsimp only [poleEnergy,horizontalEnergy,centralComponent]
  ring

 theorem source_energy {p m : ℕ} (q v : Cartesian.Space p m) :
    Cartesian.metricTensor q v v = poleEnergy (0,q) v+
      horizontalEnergy (0,q) v+centralComponent (0,q) v^2 := by
  rw [← family_zero q]
  exact family_self_energy (0,q) v

 theorem horizontalEnergy_zero {p m : ℕ} (q v : Cartesian.Space p m) :
    horizontalEnergy (0,q) v =
      Cartesian.horizontalWeight q^2*‖horizontalLinear p m v‖^2 := by
  simp only [horizontalEnergy,capA_zero,hopfQ_zero,div_one,zero_div,zero_mul,sub_zero]

 theorem centralComponent_zero {p m : ℕ} (q v : Cartesian.Space p m) :
    centralComponent (0,q) v = Cartesian.centralWeight q*thetaForm (0,q) v := by
  simp only [centralComponent,capB_zero,add_zero]

 theorem poleEnergy_zero_nonneg {p m : ℕ} (q v : Cartesian.Space p m) :
    0 ≤ poleEnergy (0,q) v := by
  simp only [poleEnergy,capD_zero,capK_zero]
  exact add_nonneg (mul_nonneg (Cartesian.sphericalWeight_pos q).le (sq_nonneg _))
    (mul_nonneg (Cartesian.axisCorrection_pos q).le (sq_nonneg _))

 theorem horizontalEnergy_zero_nonneg {p m : ℕ} (q v : Cartesian.Space p m) :
    0 ≤ horizontalEnergy (0,q) v := by
  rw [horizontalEnergy_zero]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

#print axioms family_self_energy
#print axioms source_energy
#print axioms horizontalEnergy_zero_nonneg

end
end RicciVerification.Pointed
