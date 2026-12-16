module

public import RicciVerification.BergerMetric
public import RicciVerification.HopfPhiConnection
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Actual smooth metrics `dr²+A(r)g_H+B(r)eta²` on the real line times
the canonical Hopf sphere. `A,B` are squared-length coefficients. -/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
abbrev Ambient (m : ℕ) := ℝ × Hopf.Ambient m
abbrev Space (m : ℕ) := ℝ × Hopf.Sphere m
abbrev model (m : ℕ) := 𝓘(ℝ, ℝ).prod (Hopf.model m)
attribute [local instance] Compact.hopfDimension

def ambientTensor {m : ℕ} (A B : ℝ → ℝ) (q : Ambient m) :
    Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ :=
  Cartesian.squareCovector (ContinuousLinearMap.fst ℝ ℝ (Hopf.Ambient m)) +
    (Berger.ambientTensor (A q.1) (B q.1) q.2).bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ (Hopf.Ambient m))
      (ContinuousLinearMap.snd ℝ ℝ (Hopf.Ambient m))

theorem ambientTensor_apply {m : ℕ} (A B : ℝ → ℝ) (q v w : Ambient m) :
    ambientTensor A B q v w = v.1 * w.1 +
      Berger.ambientTensor (A q.1) (B q.1) q.2 v.2 w.2 := by
  simp [ambientTensor, Cartesian.squareCovector_apply, ContinuousLinearMap.bilinearComp_apply]

theorem ambientTensor_positive {m : ℕ} {A B : ℝ → ℝ}
    (hA : ∀ r, 0 < A r) (hB : ∀ r, 0 < B r) (q v : Ambient m) (hv : v ≠ 0) :
    0 < ambientTensor A B q v v := by
  rw [ambientTensor_apply]
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := by intro h; exact hv (Prod.ext h hv2)
    rw [hv2, map_zero]
    simpa using mul_self_pos.mpr hv1
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (Berger.ambientTensor_positive (hA q.1) (hB q.1) q.2 v.2 hv2)

theorem ambientTensor_symmetric {m : ℕ} (A B : ℝ → ℝ) (q v w : Ambient m) :
    ambientTensor A B q v w = ambientTensor A B q w v := by
  rw [ambientTensor_apply, ambientTensor_apply, Berger.ambientTensor_symmetric, mul_comm v.1 w.1]

theorem ambientTensor_contDiff (m : ℕ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (@ambientTensor m A B) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [ambientTensor_apply, Berger.ambientTensor_apply]
  have hAr := hA.comp (contDiff_fst (F := Hopf.Ambient m))
  have hBr := hB.comp (contDiff_fst (F := Hopf.Ambient m))
  have hJ : ContDiff ℝ ∞ (fun q : Ambient m => Complex.I • q.2) :=
    ContDiff.const_smul Complex.I contDiff_snd
  have hJJ := hJ.inner ℝ hJ
  have hηv : ContDiff ℝ ∞ (fun q : Ambient m => Berger.ambientEta q.2 v.2) :=
    hJ.inner ℝ contDiff_const
  have hηw : ContDiff ℝ ∞ (fun q : Ambient m => Berger.ambientEta q.2 w.2) :=
    hJ.inner ℝ contDiff_const
  fun_prop

def ambientMetric (m : ℕ) (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Ambient m) ∞ (Ambient m)
      (fun q : Ambient m => TangentSpace 𝓘(ℝ, Ambient m) q) :=
  Cartesian.metricFromCoercive (ambientTensor A B) (ambientTensor_contDiff m hA hB)
    (ambientTensor_symmetric A B)
    (fun q => Cartesian.positive_isCoercive _ (ambientTensor_positive hAp hBp q))

#print axioms ambientTensor_positive
#print axioms ambientTensor_contDiff
#print axioms ambientMetric

end
end RicciVerification.VariableBerger
