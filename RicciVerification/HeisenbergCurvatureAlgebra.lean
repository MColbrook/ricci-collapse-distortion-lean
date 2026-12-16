module

public import RicciVerification.HeisenbergConnectionAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Differentiation and finite traces for the Heisenberg connection coefficients.
The definitions here are algebraic; the actual curvature tensor is connected
to them separately in `ReducedCurvature.lean`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators

namespace RicciVerification.WarpedHeisenberg

noncomputable section

def gammaDot {m : ℕ} (A Ap App B Bp Bpp : ℝ) (u v : Coeff m) : Coeff m :=
  (-(Ap * Ap + A * App) * horizontal u v -
      (Bp * Bp + B * Bpp) * u.2.2.2 * v.2.2.2,
    fun i ↦ (App / A - (Ap / A) ^ 2) * (u.1 * v.2.1 i + v.1 * u.2.1 i) +
      (2 * (B ^ 2 / (2 * A ^ 2)) * (Bp / B - Ap / A)) *
        (u.2.2.1 i * v.2.2.2 + u.2.2.2 * v.2.2.1 i),
    fun i ↦ (App / A - (Ap / A) ^ 2) * (u.1 * v.2.2.1 i + v.1 * u.2.2.1 i) -
      (2 * (B ^ 2 / (2 * A ^ 2)) * (Bp / B - Ap / A)) *
        (u.2.1 i * v.2.2.2 + u.2.2.2 * v.2.1 i),
    (Bpp / B - (Bp / B) ^ 2) * (u.1 * v.2.2.2 + v.1 * u.2.2.2))

theorem hasDerivAt_gamma {m : ℕ} {a ap b bp : ℝ → ℝ} {App Bpp r : ℝ}
    (ha : HasDerivAt a (ap r) r) (hap : HasDerivAt ap App r)
    (hb : HasDerivAt b (bp r) r) (hbp : HasDerivAt bp Bpp r)
    (ha0 : a r ≠ 0) (hb0 : b r ≠ 0) (u v : Coeff m) :
    HasDerivAt (fun s ↦ gamma (a s) (ap s) (b s) (bp s) u v)
      (gammaDot (a r) (ap r) App (b r) (bp r) Bpp u v) r := by
  have halpha : HasDerivAt (fun s ↦ ap s / a s)
      (App / a r - (ap r / a r) ^ 2) r := by
    convert hap.div ha ha0 using 1
    field_simp [ha0]
  have hbeta : HasDerivAt (fun s ↦ bp s / b s)
      (Bpp / b r - (bp r / b r) ^ 2) r := by
    convert hbp.div hb hb0 using 1
    field_simp [hb0]
  have hden : 2 * a r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0)
  have hc : HasDerivAt (fun s ↦ b s ^ 2 / (2 * a s ^ 2))
      (2 * (b r ^ 2 / (2 * a r ^ 2)) * (bp r / b r - ap r / a r)) r := by
    convert (hb.pow 2).div ((ha.pow 2).const_mul 2) hden using 1
    simp only [Pi.pow_apply]
    field_simp [ha0, hb0]
    ring
  have hrad := ((ha.mul hap).neg.mul_const (horizontal u v)).sub
    (((hb.mul hbp).mul_const u.2.2.2).mul_const v.2.2.2)
  have hx : HasDerivAt
      (fun s i ↦ ap s / a s * (u.1 * v.2.1 i + v.1 * u.2.1 i) +
        b s ^ 2 / (2 * a s ^ 2) * (u.2.2.1 i * v.2.2.2 + u.2.2.2 * v.2.2.1 i))
      (fun i ↦ (App / a r - (ap r / a r) ^ 2) * (u.1 * v.2.1 i + v.1 * u.2.1 i) +
        (2 * (b r ^ 2 / (2 * a r ^ 2)) * (bp r / b r - ap r / a r)) *
          (u.2.2.1 i * v.2.2.2 + u.2.2.2 * v.2.2.1 i)) r := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (halpha.mul_const _).add (hc.mul_const _)
  have hy : HasDerivAt
      (fun s i ↦ ap s / a s * (u.1 * v.2.2.1 i + v.1 * u.2.2.1 i) -
        b s ^ 2 / (2 * a s ^ 2) * (u.2.1 i * v.2.2.2 + u.2.2.2 * v.2.1 i))
      (fun i ↦ (App / a r - (ap r / a r) ^ 2) * (u.1 * v.2.2.1 i + v.1 * u.2.2.1 i) -
        (2 * (b r ^ 2 / (2 * a r ^ 2)) * (bp r / b r - ap r / a r)) *
          (u.2.1 i * v.2.2.2 + u.2.2.2 * v.2.1 i)) r := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (halpha.mul_const _).sub (hc.mul_const _)
  have hz := (hbeta.mul_const (u.1 * v.2.2.2 + v.1 * u.2.2.2)).add_const (omega u v / 2)
  convert hrad.prodMk (hx.prodMk (hy.prodMk hz)) using 1
  · funext s
    ext <;> dsimp [gamma] <;> ring
  · ext <;> dsimp [gammaDot]

theorem gamma_add_right {m : ℕ} (A Ap B Bp : ℝ) (u v w : Coeff m) :
    gamma A Ap B Bp u (v + w) = gamma A Ap B Bp u v + gamma A Ap B Bp u w := by
  ext <;> simp [gamma, horizontal, omega, mul_add, add_mul, Finset.sum_add_distrib] <;> ring

theorem horizontal_smul_right {m : ℕ} (c : ℝ) (u v : Coeff m) :
    horizontal u (c • v) = c * horizontal u v := by
  change (∑ i, (u.2.1 i * (c * v.2.1 i) + u.2.2.1 i * (c * v.2.2.1 i))) =
    c * (∑ i, (u.2.1 i * v.2.1 i + u.2.2.1 i * v.2.2.1 i))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem omega_smul_right {m : ℕ} (c : ℝ) (u v : Coeff m) :
    omega u (c • v) = c * omega u v := by
  change (∑ i, (u.2.1 i * (c * v.2.2.1 i) - u.2.2.1 i * (c * v.2.1 i))) =
    c * (∑ i, (u.2.1 i * v.2.2.1 i - u.2.2.1 i * v.2.1 i))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gamma_smul_right {m : ℕ} (A Ap B Bp c : ℝ) (u v : Coeff m) :
    gamma A Ap B Bp u (c • v) = c • gamma A Ap B Bp u v := by
  unfold gamma
  rw [horizontal_smul_right, omega_smul_right]
  ext <;> simp [smul_eq_mul] <;> ring

def gammaRight {m : ℕ} (A Ap B Bp : ℝ) (u : Coeff m) : Coeff m →ₗ[ℝ] Coeff m where
  toFun := gamma A Ap B Bp u
  map_add' := gamma_add_right A Ap B Bp u
  map_smul' c v := gamma_smul_right A Ap B Bp c u v

def curvatureCoeff {m : ℕ} (A Ap App B Bp Bpp : ℝ) (u v w : Coeff m) : Coeff m :=
  u.1 • gammaDot A Ap App B Bp Bpp v w -
    v.1 • gammaDot A Ap App B Bp Bpp u w +
    gamma A Ap B Bp u (gamma A Ap B Bp v w) -
    gamma A Ap B Bp v (gamma A Ap B Bp u w) -
    gamma A Ap B Bp (bracket u v) w

abbrev CoeffIndex (m : ℕ) := Unit ⊕ (Fin m ⊕ (Fin m ⊕ Unit))

def coefficientBasis (m : ℕ) : Module.Basis (CoeffIndex m) ℝ (Coeff m) :=
  (Module.Basis.singleton Unit ℝ).prod
    ((Pi.basisFun ℝ (Fin m)).prod
      ((Pi.basisFun ℝ (Fin m)).prod (Module.Basis.singleton Unit ℝ)))

def ricciTraceCoeff (m : ℕ) (A Ap App B Bp Bpp : ℝ) (u v : Coeff m) : ℝ :=
  ∑ i, (coefficientBasis m).repr
    (curvatureCoeff A Ap App B Bp Bpp (coefficientBasis m i) u v) i

def ricciForm {m : ℕ} (A Ap App B Bp Bpp : ℝ) (u v : Coeff m) : ℝ :=
  (-2 * (m : ℝ) * App / A - Bpp / B) * u.1 * v.1 +
    A ^ 2 * (-B ^ 2 / (2 * A ^ 4) - App / A -
      (2 * (m : ℝ) - 1) * (Ap / A) ^ 2 - (Ap / A) * (Bp / B)) * horizontal u v +
    B ^ 2 * ((m : ℝ) * B ^ 2 / (2 * A ^ 4) - Bpp / B -
      2 * (m : ℝ) * (Ap / A) * (Bp / B)) * u.2.2.2 * v.2.2.2

theorem ricciTraceCoeff_one {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Ap App Bp Bpp : ℝ) (u v : Coeff 1) :
    ricciTraceCoeff 1 A Ap App B Bp Bpp u v = ricciForm A Ap App B Bp Bpp u v := by
  classical
  simp [ricciTraceCoeff, coefficientBasis, curvatureCoeff, gamma, gammaDot,
    bracket, horizontal, omega, ricciForm, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Pi.single_apply]
  field_simp [hA, hB]
  ring

theorem ricciTraceCoeff_two {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Ap App Bp Bpp : ℝ) (u v : Coeff 2) :
    ricciTraceCoeff 2 A Ap App B Bp Bpp u v = ricciForm A Ap App B Bp Bpp u v := by
  classical
  simp [ricciTraceCoeff, coefficientBasis, curvatureCoeff, gamma, gammaDot,
    bracket, horizontal, omega, ricciForm, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Pi.single_apply]
  field_simp [hA, hB]
  ring

end
end RicciVerification.WarpedHeisenberg

#print axioms RicciVerification.WarpedHeisenberg.hasDerivAt_gamma
#print axioms RicciVerification.WarpedHeisenberg.ricciTraceCoeff_one
#print axioms RicciVerification.WarpedHeisenberg.ricciTraceCoeff_two
