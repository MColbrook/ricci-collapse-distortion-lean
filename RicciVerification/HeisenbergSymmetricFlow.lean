module

public import RicciVerification.HeisenbergSymmetricCoordinates
public import RicciVerification.H3TwoLegChart
import Mathlib.Tactic.Ring

/-! Actual real horizontal exponentials and right-flow lines in symmetric coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream H3 exponential, source-coordinate and continuum
planning and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The generic exponential below is an explicit element of the actual
HeisenbergPoint m source, with central coordinate (sum vx_j*vy_j)/2.
The owned H3TwoLeg.horizontalExp is recovered exactly at rank one.
The same-direction product law is proved from the actual source product.
Finite pairing/ring and equivalence APIs retain their original pinned
Lean/Mathlib authors' Apache2 attribution; the owned H3 chart and symmetric
pairing suppliers retain their separately recorded draft/primary authorship.

For every rank, including zero, and every real time, the ACTUAL right
multiplication g*exp(t*v) becomes the affine symmetric-coordinate line
a + t*(v, alternatingPairing(a.horizontal,v)/2).
In particular the right-flow skew sign is x*vy-y*vx. No source point topology
or measure instance, CC metric identity, submersion, halfspace classification,
propagation, compactness or Naor--Young endpoint is assumed or asserted.
The rank-one exponential identity is not an asserted identification between
the finite-Pi generic coordinate type and the H3 scalar-product coordinate type. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open scoped BigOperators

namespace RicciVerification.HeisenbergSymmetricFlow
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates

def horizontalExp {m : ℕ} (v : HorizontalSpace m) : HeisenbergPoint m :=
  ⟨v.1,v.2,horizontalPairing v/2⟩

theorem pointEquiv_horizontalExp {m : ℕ} (v : HorizontalSpace m) :
    pointEquiv m (horizontalExp v)=(v,horizontalPairing v/2) := by
  rcases v with ⟨x,y⟩
  rfl

theorem toSymmetric_horizontalExp {m : ℕ} (v : HorizontalSpace m) :
    toSymmetric (pointEquiv m (horizontalExp v))=(v,0) := by
  rw [pointEquiv_horizontalExp]
  apply Prod.ext
  · rfl
  · change horizontalPairing v/2-horizontalPairing v/2=0
    exact sub_self _

def rankOneHorizontal (v : H3TwoLeg.Horizontal) : HorizontalSpace 1 :=
  (fun _ => v.1,fun _ => v.2)

theorem horizontalExp_rankOne (v : H3TwoLeg.Horizontal) :
    horizontalExp (rankOneHorizontal v)=H3TwoLeg.horizontalExp v := by
  apply HeisenbergPoint.ext
  · rfl
  · rfl
  · change (∑_j : Fin 1,v.1*v.2)/2=v.1*v.2/2
    rw [Fin.sum_univ_one]

/-- A genuine horizontal one-parameter source subgroup identity. -/
theorem horizontalExp_same_direction_mul {m : ℕ} (v : HorizontalSpace m)
    (s t : ℝ) :
    heisenbergMul (horizontalExp (s • v)) (horizontalExp (t • v))=
      horizontalExp ((s+t) • v) := by
  apply (pointEquiv m).injective
  apply (symmetricCoordinateEquiv m).injective
  change
    toSymmetric (pointEquiv m
      (heisenbergMul (horizontalExp (s • v)) (horizontalExp (t • v))))=
    toSymmetric (pointEquiv m (horizontalExp ((s+t) • v)))
  rw [pointEquiv_mul,toSymmetric_mul,toSymmetric_horizontalExp,
    toSymmetric_horizontalExp,toSymmetric_horizontalExp]
  apply Prod.ext
  · change s • v+t • v=(s+t) • v
    exact (add_smul s t v).symm
  · change (0 : ℝ)+0+alternatingPairing (s • v) (t • v)/2=0
    have hzero : alternatingPairing (s • v) (t • v)=0 := by
      unfold alternatingPairing
      apply Finset.sum_eq_zero
      intro j _
      change (s*v.1 j)*(t*v.2 j)-(s*v.2 j)*(t*v.1 j)=0
      ring
    rw [hzero] <;> ring

def coordinateRightFlow {m : ℕ} (v : HorizontalSpace m) (t : ℝ)
    (q : CoordinateSpace m) : CoordinateSpace m :=
  coordinateMul q (pointEquiv m (horizontalExp (t • v)))

theorem pointEquiv_right_mul_horizontalExp {m : ℕ} (g : HeisenbergPoint m)
    (v : HorizontalSpace m) (t : ℝ) :
    pointEquiv m (heisenbergMul g (horizontalExp (t • v)))=
      coordinateRightFlow v t (pointEquiv m g) :=
  pointEquiv_mul g (horizontalExp (t • v))

def symmetricRightFlow {m : ℕ} (v : HorizontalSpace m) (t : ℝ)
    (a : CoordinateSpace m) : CoordinateSpace m :=
  (a.1+t • v,a.2+(t/2)*alternatingPairing a.1 v)

theorem symmetricRightFlow_affine {m : ℕ} (v : HorizontalSpace m)
    (t : ℝ) (a : CoordinateSpace m) :
    symmetricRightFlow v t a=a+t • (v,alternatingPairing a.1 v/2) := by
  apply Prod.ext
  · rfl
  · change a.2+(t/2)*alternatingPairing a.1 v=
      a.2+t*(alternatingPairing a.1 v/2)
    ring

theorem toSymmetric_coordinateRightFlow {m : ℕ} (v : HorizontalSpace m)
    (t : ℝ) (q : CoordinateSpace m) :
    toSymmetric (coordinateRightFlow v t q)=
      symmetricRightFlow v t (toSymmetric q) := by
  unfold coordinateRightFlow
  rw [toSymmetric_mul,toSymmetric_horizontalExp]
  apply Prod.ext
  · rfl
  · change
      (toSymmetric q).2+0+alternatingPairing q.1 (t • v)/2=
        (toSymmetric q).2+(t/2)*alternatingPairing q.1 v
    rw [alternatingPairing_smul_right]
    ring

theorem toSymmetric_actual_rightFlow {m : ℕ} (g : HeisenbergPoint m)
    (v : HorizontalSpace m) (t : ℝ) :
    toSymmetric (pointEquiv m (heisenbergMul g (horizontalExp (t • v))))=
      symmetricRightFlow v t (toSymmetric (pointEquiv m g)) := by
  rw [pointEquiv_right_mul_horizontalExp]
  exact toSymmetric_coordinateRightFlow v t (pointEquiv m g)

/-- Explicit actual anchor and right-flow skew signs. -/
theorem actual_rightFlow_symmetric_central {m : ℕ} (g : HeisenbergPoint m)
    (v : HorizontalSpace m) (t : ℝ) :
    (toSymmetric (pointEquiv m (heisenbergMul g (horizontalExp (t • v))))).2=
      g.z-(∑j,g.x j*g.y j)/2+
        (t/2)*(∑j,(g.x j*v.2 j-g.y j*v.1 j)) :=
  congrArg (fun q : CoordinateSpace m => q.2) (toSymmetric_actual_rightFlow g v t)

end
end RicciVerification.HeisenbergSymmetricFlow

#print axioms RicciVerification.HeisenbergSymmetricFlow.horizontalExp
#print axioms RicciVerification.HeisenbergSymmetricFlow.pointEquiv_horizontalExp
#print axioms RicciVerification.HeisenbergSymmetricFlow.toSymmetric_horizontalExp
#print axioms RicciVerification.HeisenbergSymmetricFlow.rankOneHorizontal
#print axioms RicciVerification.HeisenbergSymmetricFlow.horizontalExp_rankOne
#print axioms RicciVerification.HeisenbergSymmetricFlow.horizontalExp_same_direction_mul
#print axioms RicciVerification.HeisenbergSymmetricFlow.coordinateRightFlow
#print axioms RicciVerification.HeisenbergSymmetricFlow.pointEquiv_right_mul_horizontalExp
#print axioms RicciVerification.HeisenbergSymmetricFlow.symmetricRightFlow
#print axioms RicciVerification.HeisenbergSymmetricFlow.symmetricRightFlow_affine
#print axioms RicciVerification.HeisenbergSymmetricFlow.toSymmetric_coordinateRightFlow
#print axioms RicciVerification.HeisenbergSymmetricFlow.toSymmetric_actual_rightFlow
#print axioms RicciVerification.HeisenbergSymmetricFlow.actual_rightFlow_symmetric_central