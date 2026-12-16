module

public import RicciVerification.HopfBlowupHorizontal
public import RicciVerification.CompactMeridian

/-! Native Hopf-form and round-horizontal pullbacks under the actual
smooth sphere chart, derived from its genuine manifold differential. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section
attribute [local instance] Compact.hopfDimension

 theorem inclusion_sphereMap_mfderiv {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q : Coordinates m)
    (u : TangentSpace 𝓘(ℝ, Coordinates m) q) :
    Compact.hopfInclusionTangent (sphereMap κ hκ q)
      (mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ) q u) =
      fderiv ℝ (ambientMap κ) q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) u) := by
  have hg : MDifferentiableAt (𝓡 (2*m+1)) 𝓘(ℝ, Compact.HopfAmbient m)
      (Subtype.val : Compact.HopfSphere m → Compact.HopfAmbient m) (sphereMap κ hκ q) :=
    (contMDiff_coe_sphere (E := Compact.HopfAmbient m) (n := 2*m+1) (m := ∞)).mdifferentiableAt (by simp)
  have hf := (sphereMap_contMDiff hκ).mdifferentiableAt (x := q) (by simp)
  change mvfderiv (𝓡 (2*m+1)) (Subtype.val : Compact.HopfSphere m → Compact.HopfAmbient m)
    (sphereMap κ hκ q) (mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ) q u) = _
  rw [← mvfderiv_comp_apply q hg hf u]
  change mvfderiv 𝓘(ℝ, Coordinates m) (ambientMap κ) q u = _
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- The actual native tangent image of a coordinate vector. -/
 def chartTangent {m : ℕ} (κ : ℝ) (hκ : 0 ≤ κ) (q v : Coordinates m) :
    TangentSpace (𝓡 (2*m+1)) (sphereMap κ hκ q) :=
    mfderiv 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) (sphereMap κ hκ) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v)

 theorem inclusion_chartTangent {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q v : Coordinates m) :
    Compact.hopfInclusionTangent (sphereMap κ hκ q) (chartTangent κ hκ q v) =
      fderiv ℝ (ambientMap κ) q v := by
  rw [chartTangent, inclusion_sphereMap_mfderiv hκ]
  simp

 theorem hopfOneForm_chartTangent {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q v : Coordinates m) :
    Compact.hopfOneForm (sphereMap κ hκ q) (chartTangent κ hκ q v) =
      2*κ*v.2+κ*(inner ℂ q.1 v.1).im/(denominator κ q.1)^2 := by
  rw [Compact.hopfOneForm_eq_source, inclusion_chartTangent hκ]
  exact im_inner_ambientMap_differential hκ q v

/-- Exactly the source connection form, in complex coordinates w=x-i*y. -/
 theorem hopfOneForm_pullback_source {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (q v : Coordinates m) :
    Compact.hopfOneForm (sphereMap κ hκ.le q) (chartTangent κ hκ.le q v)/(2*κ) =
      v.2+(inner ℂ q.1 v.1).im/(2*(1+κ*‖q.1‖^2)) := by
  rw [hopfOneForm_chartTangent hκ.le]
  have hD : (denominator κ q.1)^2 = 1+κ*‖q.1‖^2 := Real.sq_sqrt (by positivity)
  rw [hD]
  field_simp [hκ.ne', show 1+κ*‖q.1‖^2 ≠ 0 by positivity]
  <;> ring

/-- Exactly the source horizontal tensor, now on genuine native tangents. -/
 theorem hopfHorizontalForm_pullback_source {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q v : Coordinates m) :
    Compact.hopfHorizontalForm (sphereMap κ hκ.le q)
      (chartTangent κ hκ.le q v) (chartTangent κ hκ.le q v)/κ =
      ‖v.1‖^2/(1+κ*‖q.1‖^2) - κ*‖inner ℂ q.1 v.1‖^2/(1+κ*‖q.1‖^2)^2 := by
  unfold Compact.hopfHorizontalForm
  rw [inclusion_chartTangent hκ.le, Compact.hopfOneForm_eq_source,
    inclusion_chartTangent hκ.le, real_inner_self_eq_norm_sq]
  simpa only [sphereMap, pow_two] using horizontal_pullback_source hκ q v

#print axioms inclusion_sphereMap_mfderiv
#print axioms hopfOneForm_pullback_source
#print axioms hopfHorizontalForm_pullback_source

end
end RicciVerification.HopfBlowup
