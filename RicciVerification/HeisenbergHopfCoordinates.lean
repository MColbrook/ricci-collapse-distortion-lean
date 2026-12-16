module

public import RicciVerification.HopfBlowupNative
public import RicciVerification.PolarCharts
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

/-! The exact real Heisenberg coordinates of the Hopf blowup chart.

The polynomial change is `w=x-i*y`, `z0=z-(x dot y)/2`. Its actual
Frechet differential pulls the limiting Hopf connection form back to the
paper's `dz-x dot dy`. No group metric or curvature identity is assumed. -/
@[expose] public section
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.HeisenbergHopf
noncomputable section

abbrev RealCoordinates (m : ℕ) := Cartesian.GroupCoordinates m

 def xCoordinate (m : ℕ) (i : Fin m) : RealCoordinates m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ))
 def yCoordinate (m : ℕ) (i : Fin m) : RealCoordinates m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ)))
 def zCoordinate (m : ℕ) : RealCoordinates m →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ))

 def horizontalLinear (m : ℕ) : RealCoordinates m →L[ℝ] HopfBlowup.Horizontal m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => WithLp.toLp 2 (fun i => (q.1 i : ℂ)-(q.2.1 i : ℂ)*Complex.I)
    map_add' := by
      intro q v
      ext i
      change ((q.1 i+v.1 i : ℝ) : ℂ)-((q.2.1 i+v.2.1 i : ℝ) : ℂ)*Complex.I =
        ((q.1 i : ℂ)-(q.2.1 i : ℂ)*Complex.I)+((v.1 i : ℂ)-(v.2.1 i : ℂ)*Complex.I)
      push_cast
      ring
    map_smul' := by
      intro r q
      ext i
      change ((r*q.1 i : ℝ) : ℂ)-((r*q.2.1 i : ℝ) : ℂ)*Complex.I =
        r • ((q.1 i : ℂ)-(q.2.1 i : ℂ)*Complex.I)
      simp only [Complex.ofReal_mul,Complex.real_smul]
      ring }

@[simp] theorem horizontalLinear_apply {m : ℕ} (q : RealCoordinates m) (i : Fin m) :
    horizontalLinear m q i = (q.1 i : ℂ)-(q.2.1 i : ℂ)*Complex.I := rfl

 def shearScalar {m : ℕ} (q : RealCoordinates m) : ℝ :=
    zCoordinate m q-(1/2:ℝ)*(∑ i, xCoordinate m i q*yCoordinate m i q)

 def shearDerivative {m : ℕ} (q : RealCoordinates m) : RealCoordinates m →L[ℝ] ℝ :=
    zCoordinate m-(1/2:ℝ) •
      (∑ i, (xCoordinate m i q • yCoordinate m i + yCoordinate m i q • xCoordinate m i))

 def coordinates {m : ℕ} (q : RealCoordinates m) : HopfBlowup.Coordinates m :=
    (horizontalLinear m q, shearScalar q)

 theorem contDiff_shearScalar (m : ℕ) : ContDiff ℝ ∞ (@shearScalar m) := by
  have hsum : ContDiff ℝ ∞ (fun q : RealCoordinates m =>
      ∑ i, xCoordinate m i q*yCoordinate m i q) :=
    ContDiff.sum (fun i _ => (xCoordinate m i).contDiff.mul (yCoordinate m i).contDiff)
  exact (zCoordinate m).contDiff.sub (contDiff_const.mul hsum)

 theorem contDiff_coordinates (m : ℕ) : ContDiff ℝ ∞ (@coordinates m) :=
  (horizontalLinear m).contDiff.prodMk (contDiff_shearScalar m)

 theorem hasFDerivAt_shearScalar {m : ℕ} (q : RealCoordinates m) :
    HasFDerivAt shearScalar (shearDerivative q) q := by
  have hsum : HasFDerivAt (fun v : RealCoordinates m =>
      ∑ i, xCoordinate m i v*yCoordinate m i v)
      (∑ i, (xCoordinate m i q • yCoordinate m i + yCoordinate m i q • xCoordinate m i)) q :=
    HasFDerivAt.fun_sum (fun i _ => (xCoordinate m i).hasFDerivAt.mul (yCoordinate m i).hasFDerivAt)
  exact (zCoordinate m).hasFDerivAt.sub (hsum.const_mul (1/2))

 theorem hasFDerivAt_coordinates {m : ℕ} (q : RealCoordinates m) :
    HasFDerivAt coordinates ((horizontalLinear m).prod (shearDerivative q)) q :=
  (horizontalLinear m).hasFDerivAt.prodMk (hasFDerivAt_shearScalar q)

 theorem coordinates_fderiv {m : ℕ} (q : RealCoordinates m) :
    fderiv ℝ coordinates q = (horizontalLinear m).prod (shearDerivative q) :=
  (hasFDerivAt_coordinates q).fderiv

 theorem im_inner_horizontal {m : ℕ} (q v : RealCoordinates m) :
    (inner ℂ (horizontalLinear m q) (horizontalLinear m v)).im =
      ∑ i, (q.2.1 i*v.1 i-q.1 i*v.2.1 i) := by
  rw [PiLp.inner_apply]
  change Complex.imCLM (∑ i, inner ℂ (horizontalLinear m q i) (horizontalLinear m v i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [horizontalLinear_apply,RCLike.inner_apply',Complex.mul_im]
  ring
 theorem contact_form_limit {m : ℕ} (q v : RealCoordinates m) :
    (fderiv ℝ coordinates q v).2+
      (inner ℂ (coordinates q).1 (fderiv ℝ coordinates q v).1).im/2 =
        v.2.2-∑ i, q.1 i*v.2.1 i := by
  rw [coordinates_fderiv]
  simp only [ContinuousLinearMap.prod_apply, coordinates, im_inner_horizontal]
  simp [shearDerivative, xCoordinate,yCoordinate,zCoordinate,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring
#print axioms contDiff_coordinates
#print axioms hasFDerivAt_coordinates
#print axioms contact_form_limit

end
end RicciVerification.HeisenbergHopf
