module

public import RicciVerification.HeisenbergHopfMetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The exact polynomial real/complex Heisenberg coordinate change is a
genuine global smooth diffeomorphism. Its inverse is explicit in the
original coordinates; no inverse-map or chart assumption is introduced. -/
@[expose] public section
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.HeisenbergHopf
noncomputable section

 def rawRealLinear (m : ℕ) : HopfBlowup.Coordinates m →L[ℝ] RealCoordinates m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => (fun i => (q.1 i).re, (fun i => -(q.1 i).im, q.2))
    map_add' := by
      intro q v
      apply Prod.ext
      · ext i
        simp
      · apply Prod.ext
        · ext i
          simp [add_comm]
        · rfl
    map_smul' := by
      intro r q
      apply Prod.ext
      · ext i
        change (r • q.1 i).re = r*(q.1 i).re
        simp [Complex.real_smul]
      · apply Prod.ext
        · ext i
          change -(r • q.1 i).im = r*(-(q.1 i).im)
          simp [Complex.real_smul]
        · rfl }

 def inverseCoordinates {m : ℕ} (q : HopfBlowup.Coordinates m) : RealCoordinates m :=
  let v := rawRealLinear m q
  (v.1, (v.2.1, 2*zCoordinate m v-shearScalar v))

 theorem contDiff_inverseCoordinates (m : ℕ) : ContDiff ℝ ∞ (@inverseCoordinates m) := by
  have hv := (rawRealLinear m).contDiff (n := (∞ : ℕ∞ω))
  exact hv.fst.prodMk (hv.snd.fst.prodMk
    ((contDiff_const.mul ((zCoordinate m).contDiff.comp hv)).sub ((contDiff_shearScalar m).comp hv)))

 theorem rawRealLinear_coordinates {m : ℕ} (q : RealCoordinates m) :
    rawRealLinear m (coordinates q) = (q.1,(q.2.1,shearScalar q)) := by
  apply Prod.ext
  · ext i
    simp [rawRealLinear,coordinates,horizontalLinear_apply]
  · apply Prod.ext
    · ext i
      simp [rawRealLinear,coordinates,horizontalLinear_apply]
    · rfl

 theorem coordinates_left_inverse {m : ℕ} (q : RealCoordinates m) :
    inverseCoordinates (coordinates q) = q := by
  rw [inverseCoordinates,rawRealLinear_coordinates]
  dsimp only
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · simp [shearScalar,xCoordinate,yCoordinate,zCoordinate]
      ring

 theorem horizontalLinear_raw {m : ℕ} (q : HopfBlowup.Coordinates m) :
    horizontalLinear m (rawRealLinear m q) = q.1 := by
  ext i
  apply Complex.ext
  · simp [horizontalLinear_apply,rawRealLinear]
  · simp [horizontalLinear_apply,rawRealLinear]

 theorem coordinates_right_inverse {m : ℕ} (q : HopfBlowup.Coordinates m) :
    coordinates (inverseCoordinates q) = q := by
  apply Prod.ext
  · change horizontalLinear m (rawRealLinear m q) = q.1
    exact horizontalLinear_raw q
  · simp [coordinates,inverseCoordinates,shearScalar,xCoordinate,yCoordinate,zCoordinate,
      rawRealLinear]
    ring

 def coordinatesDiffeomorph (m : ℕ) : RealCoordinates m ≃ₘ[ℝ] HopfBlowup.Coordinates m where
  toFun := coordinates
  invFun := inverseCoordinates
  left_inv := coordinates_left_inverse
  right_inv := coordinates_right_inverse
  contMDiff_toFun := (contDiff_coordinates m).contMDiff
  contMDiff_invFun := (contDiff_inverseCoordinates m).contMDiff

#print axioms contDiff_inverseCoordinates
#print axioms coordinates_left_inverse
#print axioms coordinates_right_inverse
#print axioms coordinatesDiffeomorph

end
end RicciVerification.HeisenbergHopf
