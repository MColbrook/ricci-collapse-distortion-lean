module

public import RicciVerification.GeneralOrbit
public import RicciVerification.MetricRescale

/-! Explicit inverse and moving-basepoint group normalization for the
actual source isometries. The full theta/tensor/path-distance preservation
is reused from GeneralOrbit, with its original Mathlib attribution.
These adapters retain the original Heisenberg group law and divided metric. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Cartesian.Orbit
noncomputable section

 def leftTranslationEquiv (p : ℕ) {m : ℕ} (h : HeisenbergPoint m) : Space p m≃Space p m where
  toFun := leftTranslation h
  invFun := leftTranslation (heisenbergInv h)
  left_inv := leftTranslation_inv_left h
  right_inv := leftTranslation_inv_right h

 @[simp] theorem leftTranslationEquiv_apply {p m : ℕ} (h : HeisenbergPoint m) (q : Space p m) :
    leftTranslationEquiv p h q=leftTranslation h q := rfl

 @[simp] theorem leftTranslationEquiv_symm_apply {p m : ℕ} (h : HeisenbergPoint m) (q : Space p m) :
    (leftTranslationEquiv p h).symm q=leftTranslation (heisenbergInv h) q := rfl

 theorem leftTranslationEquiv_isometry {p m : ℕ} (h : HeisenbergPoint m) :
    @Isometry (Space p m) (Space p m) (cartesianMetricSpace p m).toPseudoEMetricSpace
      (cartesianMetricSpace p m).toPseudoEMetricSpace (leftTranslationEquiv p h) :=
    leftTranslation_isometry h

 def groupPart {p m : ℕ} (q : Space p m) : HeisenbergPoint m :=
    ⟨q.2.1,q.2.2.1,q.2.2.2⟩

 theorem leftTranslation_groupPart_reconstruct {p m : ℕ} (q : Space p m) :
    leftTranslation (groupPart q) ((q.1,0) : Space p m)=q := by
  ext <;> simp [leftTranslation_apply,groupPart]

 /-- Exact group-coordinate normalization, retaining the entire Cartesian
 radial vector and therefore its norm and angular position. -/
 theorem leftTranslation_inverse_groupPart {p m : ℕ} (q : Space p m) :
    leftTranslation (heisenbergInv (groupPart q)) q=(q.1,0) := by
  have h := leftTranslation_inv_left (groupPart q) ((q.1,0) : Space p m)
  rw [leftTranslation_groupPart_reconstruct] at h
  exact h

 /-- The same actual map is an isometry after any positive distance rescaling. -/
 theorem leftTranslation_divided_isometry {p m : ℕ} {R : ℝ} (hR : 0<R) (h : HeisenbergPoint m) :
    @Isometry (Space p m) (Space p m)
      (Geometry.dividedMetric (cartesianMetricSpace p m) R hR).toPseudoEMetricSpace
      (Geometry.dividedMetric (cartesianMetricSpace p m) R hR).toPseudoEMetricSpace (leftTranslationEquiv p h) := by
  intro q r
  rw [@edist_dist (Space p m) (Geometry.dividedMetric (cartesianMetricSpace p m) R hR).toPseudoMetricSpace,
    @edist_dist (Space p m) (Geometry.dividedMetric (cartesianMetricSpace p m) R hR).toPseudoMetricSpace]
  change ENNReal.ofReal (@dist (Space p m) (cartesianMetricSpace p m).toDist
    (leftTranslation h q) (leftTranslation h r)/R)=
      ENNReal.ofReal (@dist (Space p m) (cartesianMetricSpace p m).toDist q r/R)
  rw [leftTranslation_distance]

#print axioms leftTranslationEquiv
#print axioms leftTranslationEquiv_isometry
#print axioms leftTranslation_groupPart_reconstruct
#print axioms leftTranslation_inverse_groupPart
#print axioms leftTranslation_divided_isometry
end
end RicciVerification.Cartesian.Orbit