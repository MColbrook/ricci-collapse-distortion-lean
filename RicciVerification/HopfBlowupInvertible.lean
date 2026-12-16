module

public import RicciVerification.HopfBlowupNative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The genuine smooth Hopf blowup map is locally a diffeomorphism:
its actual manifold differential is invertible at every coordinate point. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section
attribute [local instance] Compact.hopfDimension

 theorem horizontal_norm_lower {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q v : Coordinates m) :
    κ*‖v.1‖^2/(denominator κ q.1)^4 ≤
      ‖fderiv ℝ (ambientMap κ) q v‖^2-
        (inner ℂ (ambientMap κ q) (fderiv ℝ (ambientMap κ) q v)).im^2 := by
  rw [ambientMap_horizontal_norm_sq hκ]
  have hcs := pow_le_pow_left₀ (norm_nonneg (inner ℂ q.1 v.1)) (norm_inner_le_norm q.1 v.1) 2
  rw [mul_pow] at hcs
  have hscaled := mul_le_mul_of_nonneg_left hcs (sq_nonneg κ)
  have hD : (denominator κ q.1)^2 = 1+κ*‖q.1‖^2 := Real.sq_sqrt (by positivity)
  have hn : κ*‖v.1‖^2 ≤ κ*‖v.1‖^2*(denominator κ q.1)^2-κ^2*‖inner ℂ q.1 v.1‖^2 := by
    rw [hD]
    nlinarith only [hscaled]
  calc
    _ ≤ (κ*‖v.1‖^2*(denominator κ q.1)^2-κ^2*‖inner ℂ q.1 v.1‖^2)/(denominator κ q.1)^4 :=
      div_le_div_of_nonneg_right hn (pow_nonneg (denominator_pos hκ q.1).le _)
    _ = _ := by field_simp [(denominator_pos hκ q.1).ne'] <;> ring

 theorem ambientMap_differential_kernel {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q v : Coordinates m) (hv : fderiv ℝ (ambientMap κ) q v = 0) : v = 0 := by
  have hb := horizontal_norm_lower hκ.le q v
  rw [hv, norm_zero, zero_pow (by norm_num : 2 ≠ 0), inner_zero_right, Complex.zero_im,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hb
  have hn : κ*‖v.1‖^2 ≤ 0 := by
    have h := (div_le_iff₀ (pow_pos (denominator_pos hκ.le q.1) 4)).mp hb
    simpa only [zero_mul] using h
  have hw : v.1 = 0 := by
    by_contra hnz
    have hp := mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hnz))
    linarith
  have hz := im_inner_ambientMap_differential hκ.le q v
  simp only [hv, hw, inner_zero_right, Complex.zero_im, mul_zero, zero_div, add_zero] at hz
  exact Prod.ext hw ((mul_eq_zero.mp hz.symm).resolve_left (by positivity))

 theorem ambientMap_fderiv_injective {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (q : Coordinates m) :
    Function.Injective (fderiv ℝ (ambientMap κ) q) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply ambientMap_differential_kernel hκ q
  rw [map_sub, huv, sub_self]

 theorem sphereMap_mfderiv_injective {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (q : Coordinates m) :
    Function.Injective (mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ.le) q) := by
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).injective
  apply ambientMap_fderiv_injective hκ q
  have h := congrArg (Compact.hopfInclusionTangent (sphereMap κ hκ.le q)) huv
  simpa only [inclusion_sphereMap_mfderiv hκ.le] using h

 theorem sphereMap_mfderiv_isInvertible {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (q : Coordinates m) :
    (mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ.le) q).IsInvertible := by
  let L := mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ.le) q
  have hinj : Function.Injective L := sphereMap_mfderiv_injective hκ q
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coordinates m) q) =
      Module.finrank ℝ (TangentSpace (𝓡 (2*m+1)) (sphereMap κ hκ.le q)) := by
    change Module.finrank ℝ (Coordinates m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*m+1)))
    simp [Coordinates,Horizontal,TauCeti.finrank_real_euclideanSpace_complex_fin]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,?_⟩
  ext v
  rfl

#print axioms ambientMap_differential_kernel
#print axioms sphereMap_mfderiv_isInvertible

end
end RicciVerification.HopfBlowup
