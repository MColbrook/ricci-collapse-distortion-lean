module

public import RicciVerification.CompactWarpedMetric
public import RicciVerification.BergerMetric

/-! Actual constant-meridian slices are exactly the constructed Berger metrics. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] hopfDimension

def horizontalWeight {S : ℝ} (s : meridianInterval S) : ℝ :=
  paperA (meridianRadius S s) ^ 2 / κ S

def verticalWeight {S : ℝ} (s : meridianInterval S) : ℝ :=
  (paperB (meridianRadius S s) + κ S) ^ 2 / (4 * κ S ^ 2)

theorem horizontalWeight_pos {S : ℝ} (hS : 0 < S) (s : meridianInterval S) :
    0 < horizontalWeight s :=
  div_pos (sq_pos_of_pos (paperA_pos _)) (κ_pos hS)

theorem verticalWeight_pos {S : ℝ} (hS : 0 < S) (s : meridianInterval S) :
    0 < verticalWeight s :=
  div_pos (sq_pos_of_pos (add_pos (paperB_pos _) (κ_pos hS)))
    (mul_pos (by norm_num) (sq_pos_of_pos (κ_pos hS)))

def sliceToBase {S : ℝ} {m : ℕ} (s : meridianInterval S) (z : HopfSphere m) : OpenBase S m :=
  (s, z)

theorem sliceToBase_contMDiff {S : ℝ} (m : ℕ) (s : meridianInterval S) :
    ContMDiff (𝓡 (2 * m + 1)) (openBaseModel m) ∞ (@sliceToBase S m s) :=
  contMDiff_const.prodMk contMDiff_id

theorem sliceToBase_mfderiv {S : ℝ} {m : ℕ} (s : meridianInterval S) (z : HopfSphere m)
    (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    mfderiv (𝓡 (2 * m + 1)) (openBaseModel m) (sliceToBase s) z v = (0, v) := by
  have hc : MDifferentiableAt (𝓡 (2 * m + 1)) 𝓘(ℝ, ℝ)
      (fun _ : HopfSphere m => s) z := mdifferentiableAt_const
  have hi : MDifferentiableAt (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1))
      (id : HopfSphere m → HopfSphere m) z := mdifferentiableAt_id
  have hp := hc.mfderiv_prodMk_apply hi v
  rw [mfderiv_const, mfderiv_id] at hp
  convert! hp using 1

theorem sliceToBase_injective_mfderiv {S : ℝ} {m : ℕ} (s : meridianInterval S) (z : HopfSphere m) :
    Function.Injective (mfderiv (𝓡 (2 * m + 1)) (openBaseModel m) (sliceToBase s) z) := by
  intro v w h
  rw [sliceToBase_mfderiv, sliceToBase_mfderiv] at h
  exact congrArg Prod.snd h

def sliceMetric {S : ℝ} (m : ℕ) (hS : 0 < S) (s : meridianInterval S) :
    ContMDiffRiemannianMetric (𝓡 (2 * m + 1)) ∞
      (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun z : HopfSphere m => TangentSpace (𝓡 (2 * m + 1)) z) :=
  (baseMetric S m hS).pullback (sliceToBase s)
    (by simpa using sliceToBase_contMDiff m s) (sliceToBase_injective_mfderiv s)

theorem sliceMetric_inner {S : ℝ} {m : ℕ} (hS : 0 < S) (s : meridianInterval S)
    (z : HopfSphere m) (v w : TangentSpace (𝓡 (2 * m + 1)) z) :
    (sliceMetric m hS s).inner z v w =
      horizontalWeight s * hopfHorizontalForm z v w +
        verticalWeight s * (hopfOneForm z v * hopfOneForm z w) := by
  rw [sliceMetric, ContMDiffRiemannianMetric.pullback_inner,
    sliceToBase_mfderiv, sliceToBase_mfderiv, baseMetric_inner]
  simp [sliceToBase, horizontalWeight, verticalWeight]

theorem sliceMetric_eq_Berger {S : ℝ} (m : ℕ) (hS : 0 < S) (s : meridianInterval S) :
    sliceMetric m hS s = Berger.riemannianMetric m (horizontalWeight s) (verticalWeight s)
      (horizontalWeight_pos hS s) (verticalWeight_pos hS s) := by
  apply ContMDiffRiemannianMetric.ext
  intro z v w
  rw [sliceMetric_inner, Berger.riemannianMetric_inner_horizontal]

#print axioms sliceToBase_mfderiv
#print axioms sliceMetric
#print axioms sliceMetric_eq_Berger

end
end RicciVerification.Compact
