module

public import RicciVerification.HilbertVerticalUnitary
public import RicciVerification.HilbertVerticalFrequency
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.FunProp

/-!
# Actual permutation and phase operators on square-summable functions

The regular translations below act on the actual integer Heisenberg lattice.
Their norm preservation is proved by reindexing Mathlib's defining square
sum. Pointwise unit phases are handled by the same norm formula. No unitary
representation or spectral property is postulated. The `lp`, equivalence and
infinite-sum infrastructure is reused from Mathlib under Apache-2.0.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal

namespace RicciVerification.HilbertVertical

noncomputable section

abbrev Vec (ι : Type*) := lp (fun _ : ι => ℂ) 2

theorem memℓp_permute {ι : Type*} (e : ι ≃ ι) (f : Vec ι) :
    Memℓp (fun i => f (e i)) 2 := by
  apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
  exact e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))

def permute {ι : Type*} (e : ι ≃ ι) : Vec ι →ₗᵢ[ℂ] Vec ι where
  toFun f := ⟨fun i => f (e i), memℓp_permute e f⟩
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem permute_apply {ι : Type*} (e : ι ≃ ι) (f : Vec ι) (i : ι) :
    permute e f i = f (e i) := rfl

theorem memℓp_phase {ι : Type*} (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : Vec ι) :
    Memℓp (fun i => c i * f i) 2 := by
  apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
  simpa only [norm_mul, hc, one_mul] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

def modulate {ι : Type*} (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) : Vec ι →ₗᵢ[ℂ] Vec ι where
  toFun f := ⟨fun i => c i * f i, memℓp_phase c hc f⟩
  map_add' f g := by ext i; simp [mul_add]
  map_smul' a f := by ext i; simp [mul_left_comm]
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    apply tsum_congr
    intro i
    change ‖c i * f i‖ ^ (2 : ℝ≥0∞).toReal = ‖f i‖ ^ (2 : ℝ≥0∞).toReal
    simp only [norm_mul, hc, one_mul]

@[simp] theorem modulate_apply {ι : Type*} (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (f : Vec ι) (i : ι) : modulate c hc f i = c i * f i := rfl

/-- The source's actual right-regular translations `T_g f(h)=f(hg)`. -/
def rightTranslate {m : ℕ} (g : Lattice.Point m) : Vec (Lattice.Point m) →ₗᵢ[ℂ] Vec (Lattice.Point m) :=
  permute (Equiv.mulRight g)

@[simp] theorem rightTranslate_apply {m : ℕ} (g h : Lattice.Point m)
    (f : Vec (Lattice.Point m)) : rightTranslate g f h = f (h * g) := rfl

@[simp] theorem rightTranslate_one (m : ℕ) :
    rightTranslate (1 : Lattice.Point m) = 1 := by
  ext f h
  simp

theorem rightTranslate_mul {m : ℕ} (g h : Lattice.Point m) :
    rightTranslate (g * h) = rightTranslate g * rightTranslate h := by
  ext f q
  simp [mul_assoc]

/-- A genuine representation, with norm-preservation proved above. -/
def regularRepresentation (m : ℕ) :
    Lattice.Point m →* (Vec (Lattice.Point m) →ₗᵢ[ℂ] Vec (Lattice.Point m)) where
  toFun := rightTranslate
  map_one' := rightTranslate_one m
  map_mul' := rightTranslate_mul

@[simp] theorem regularRepresentation_apply {m : ℕ} (g : Lattice.Point m) :
    regularRepresentation m g = rightTranslate g := rfl

theorem regular_power_commutation {m : ℕ} (j : Fin m) (n : ℕ) :
    (rightTranslate (X j 1))^n * (rightTranslate (Y j 1))^n =
      (rightTranslate (Z m 1))^(n^2) *
        (rightTranslate (Y j 1))^n * (rightTranslate (X j 1))^n := by
  have h := congrArg (regularRepresentation m) (horizontal_power_commutation j n)
  simpa only [map_mul, map_pow, regularRepresentation_apply] using h

#print axioms permute
#print axioms modulate
#print axioms regularRepresentation
#print axioms regular_power_commutation

end
end RicciVerification.HilbertVertical
