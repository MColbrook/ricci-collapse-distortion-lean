module

public import RicciVerification.CompactMetricCoordinates
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The genuine Hopf-sphere blowup map from the source pole chart.
The horizontal variable is the complex Euclidean vector w=x-i*y and the
real variable is the symmetric central coordinate z0. -/
@[expose] public section
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section
abbrev Horizontal (m : ℕ) := EuclideanSpace ℂ (Fin m)
abbrev Coordinates (m : ℕ) := Horizontal m × ℝ

def affineVector {m : ℕ} (κ : ℝ) (w : Horizontal m) : Compact.HopfAmbient m :=
  WithLp.toLp 2 (Fin.cons 1 (fun j => (Real.sqrt κ : ℂ) * w j))

@[simp] theorem affineVector_zero {m : ℕ} (κ : ℝ) (w : Horizontal m) :
    affineVector κ w 0 = 1 := rfl
@[simp] theorem affineVector_succ {m : ℕ} (κ : ℝ) (w : Horizontal m) (j : Fin m) :
    affineVector κ w j.succ = (Real.sqrt κ : ℂ) * w j := rfl

def denominator {m : ℕ} (κ : ℝ) (w : Horizontal m) : ℝ :=
  Real.sqrt (1 + κ * ‖w‖ ^ 2)

def phase (κ z0 : ℝ) : ℂ := Complex.exp (((2 * κ * z0 : ℝ) : ℂ) * Complex.I)

def ambientMap {m : ℕ} (κ : ℝ) (q : Coordinates m) : Compact.HopfAmbient m :=
  phase κ q.2 • ((denominator κ q.1)⁻¹ • affineVector κ q.1)

 theorem norm_sq_affineVector {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    ‖affineVector κ w‖ ^ 2 = 1 + κ * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [affineVector_zero, affineVector_succ, norm_one, one_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg κ), mul_pow]
  rw [← Finset.mul_sum, Real.sq_sqrt hκ, ← EuclideanSpace.norm_sq_eq]

 theorem denominator_pos {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    0 < denominator κ w := by
  unfold denominator
  apply Real.sqrt_pos.mpr
  positivity

 theorem norm_affineVector {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    ‖affineVector κ w‖ = denominator κ w := by
  apply (sq_eq_sq₀ (norm_nonneg _) (denominator_pos hκ w).le).mp
  rw [norm_sq_affineVector hκ, denominator, Real.sq_sqrt (by positivity)]

@[simp] theorem norm_phase (κ z0 : ℝ) : ‖phase κ z0‖ = 1 := by
  simp [phase, Complex.norm_exp]

 theorem norm_ambientMap {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q : Coordinates m) :
    ‖ambientMap κ q‖ = 1 := by
  rw [ambientMap, norm_smul, norm_phase, one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (denominator_pos hκ q.1)), norm_affineVector hκ]
  exact inv_mul_cancel₀ (denominator_pos hκ q.1).ne'

/-- The source chart takes values in the canonical unit Hopf sphere. -/
def sphereMap {m : ℕ} (κ : ℝ) (hκ : 0 ≤ κ) (q : Coordinates m) : Compact.HopfSphere m :=
  ⟨ambientMap κ q, by simpa only [Metric.mem_sphere, dist_zero_right] using norm_ambientMap hκ q⟩

 theorem contDiff_affineVector (m : ℕ) (κ : ℝ) :
    ContDiff ℝ ∞ (@affineVector m κ) := by
  apply (contDiff_piLp 2).mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [affineVector_zero] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Horizontal m => (1 : ℂ)))
  · simp only [affineVector_succ]
    fun_prop

 theorem contDiff_denominator {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ContDiff ℝ ∞ (@denominator m κ) := by
  apply ContDiff.sqrt
  · have hn : ContDiff ℝ ∞ (fun w : Horizontal m => ‖w‖ ^ 2) := contDiff_norm_sq ℂ
    exact contDiff_const.add (contDiff_const.mul hn)
  · intro w
    positivity

 theorem contDiff_ambientMap {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ContDiff ℝ ∞ (@ambientMap m κ) := by
  have hp : ContDiff ℝ ∞ (fun q : Coordinates m => phase κ q.2) := by
    unfold phase
    have ht : ContDiff ℝ ∞ (fun q : Coordinates m => 2 * κ * q.2) := by fun_prop
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ht).mul contDiff_const)
  have hd := (contDiff_denominator hκ).comp (contDiff_fst :
    ContDiff ℝ ∞ (Prod.fst : Coordinates m → Horizontal m))
  exact hp.smul ((hd.inv (fun q => (denominator_pos hκ q.1).ne')).smul
    ((contDiff_affineVector m κ).comp contDiff_fst))

#print axioms norm_ambientMap
#print axioms contDiff_ambientMap

end
end RicciVerification.HopfBlowup
