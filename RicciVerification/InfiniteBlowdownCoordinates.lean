module

public import RicciVerification.FlatBlowdownCoordinates

/-! Literal standard R^(p+2m+2) coordinates for the infinite-sphere
escaping regime. Concatenation and a finite permutation give a genuine
continuous linear equivalence. The full sum-of-inner-products identity
is proved explicitly; the L2 tensor is retained. Mathlib PiLp and finite
linear-isometry proofs are reused (Apache-2.0, named source contributors).
The construction follows the separately reviewed FlatBlowdownCoordinates. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

abbrev InfiniteCoordinateSpace (p m : ℕ) := FlatSpace m × EuclideanSpace ℝ (Fin p)
abbrev InfiniteFlatSpace (p m : ℕ) := EuclideanSpace ℝ (Fin (p+2*m+2))
abbrev InfiniteIndex (p m : ℕ) := Fin (2*m+2) ⊕ Fin p

 def infiniteSumCoordinates (p m : ℕ) :
    InfiniteCoordinateSpace p m ≃L[ℝ] EuclideanSpace ℝ (InfiniteIndex p m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 (Sum.elim q.1 q.2)
      invFun := fun q => (WithLp.toLp 2 (fun i => q (Sum.inl i)),WithLp.toLp 2 (fun i => q (Sum.inr i)))
      left_inv := by intro q;apply Prod.ext <;> ext i <;> rfl
      right_inv := by intro q;ext i;cases i <;> rfl
      map_add' := by intro q q';ext i;cases i <;> rfl
      map_smul' := by intro c q;ext i;cases i <;> rfl }

 def infiniteIndex (p m : ℕ) : InfiniteIndex p m ≃ Fin (p+2*m+2) :=
    Fintype.equivOfCardEq (by simp [InfiniteIndex];omega)

 def infiniteCoordinates (p m : ℕ) : InfiniteCoordinateSpace p m ≃L[ℝ] InfiniteFlatSpace p m :=
    (infiniteSumCoordinates p m).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (infiniteIndex p m)).toContinuousLinearEquiv

 theorem infiniteCoordinates_inner (p m : ℕ) (v w : InfiniteCoordinateSpace p m) :
    inner ℝ (infiniteCoordinates p m v) (infiniteCoordinates p m w)=
      inner ℝ v.1 w.1+inner ℝ v.2 w.2 := by
  change inner ℝ
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (infiniteIndex p m)) (infiniteSumCoordinates p m v))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (infiniteIndex p m)) (infiniteSumCoordinates p m w))=_
  rw [LinearIsometryEquiv.inner_map_map]
  simp [infiniteSumCoordinates,PiLp.inner_apply,Fintype.sum_sum_type]

 def infiniteCoordinateTensor (p m : ℕ) :
    InfiniteCoordinateSpace p m →L[ℝ] InfiniteCoordinateSpace p m →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (infiniteCoordinates p m).toContinuousLinearMap
      (infiniteCoordinates p m).toContinuousLinearMap

 theorem infiniteCoordinateTensor_apply (p m : ℕ) (v w : InfiniteCoordinateSpace p m) :
    infiniteCoordinateTensor p m v w=inner ℝ v.1 w.1+inner ℝ v.2 w.2 :=
    infiniteCoordinates_inner p m v w

 theorem infiniteCoordinateTensor_symmetric (p m : ℕ) (v w : InfiniteCoordinateSpace p m) :
    infiniteCoordinateTensor p m v w=infiniteCoordinateTensor p m w v := by
  change inner ℝ (infiniteCoordinates p m v) (infiniteCoordinates p m w)=_
  exact real_inner_comm _ _

 theorem infiniteCoordinateTensor_positive (p m : ℕ) (v : InfiniteCoordinateSpace p m) (hv : v≠0) :
    0 < infiniteCoordinateTensor p m v v := by
  change 0 < inner ℝ (infiniteCoordinates p m v) (infiniteCoordinates p m v)
  apply real_inner_self_pos.mpr
  intro he
  exact hv ((infiniteCoordinates p m).injective (by simpa only [map_zero] using he))

#print axioms infiniteSumCoordinates
#print axioms infiniteCoordinates_inner
#print axioms infiniteCoordinateTensor_apply
#print axioms infiniteCoordinateTensor_symmetric
#print axioms infiniteCoordinateTensor_positive
end
end RicciVerification.Blowdown
