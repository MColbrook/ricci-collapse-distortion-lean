module

public import RicciVerification.BlowdownLimitSpace
public import RicciVerification.WarpedMetric
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! Literal positive-radius source coordinates for the limiting L2 product.
The horizontal linear map uses the original x and y coordinates and a
canonical reindexing; its full inner product is the original sum of squares.
No distance or convergence identity is assumed in this coordinate module. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def horizontalSumEquiv (m : ℕ) :
    ((Fin m → ℝ) × (Fin m → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 (Sum.elim q.1 q.2)
      invFun := fun q => ((fun i => q (Sum.inl i)),fun i => q (Sum.inr i))
      left_inv := fun _ => rfl
      right_inv := by intro q;ext i;cases i <;> rfl
      map_add' := by intro q q';ext i;cases i <;> rfl
      map_smul' := by intro c q;ext i;cases i <;> rfl }

 def horizontalIndex (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (by omega : m+m=2*m))

 def horizontalLinear (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) ≃L[ℝ] Horizontal m :=
    (horizontalSumEquiv m).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizontalIndex m)).toContinuousLinearEquiv

 theorem horizontalLinear_inner {m : ℕ} (a b : (Fin m → ℝ) × (Fin m → ℝ)) :
    inner ℝ (horizontalLinear m a) (horizontalLinear m b) =
      (∑ i,a.1 i*b.1 i)+∑ i,a.2 i*b.2 i := by
  change inner ℝ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizontalIndex m)) (horizontalSumEquiv m a))
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizontalIndex m)) (horizontalSumEquiv m b))=_
  rw [LinearIsometryEquiv.inner_map_map]
  simp [horizontalSumEquiv,PiLp.inner_apply,Fintype.sum_sum_type,Real.inner_apply,mul_comm]

 def horizontalProjection (m : ℕ) : Cartesian.GroupCoordinates m →L[ℝ] Horizontal m :=
    (horizontalLinear m).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

 def centralProjection (m : ℕ) : Cartesian.GroupCoordinates m →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

 def inverseGroupCoordinates (m : ℕ) : (Horizontal m × ℝ) →L[ℝ] Cartesian.GroupCoordinates m :=
    (((ContinuousLinearMap.fst ℝ _ _).comp (horizontalLinear m).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
        ((((ContinuousLinearMap.snd ℝ _ _).comp (horizontalLinear m).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))

 def positiveCoordinates (m : ℕ) (q : Cartesian.WarpedBase m) : Horizontal m × Grushin.PositiveSpace :=
    (horizontalProjection m q.2,(q.1,centralProjection m q.2))

 def inversePositiveCoordinates (m : ℕ) (q : Horizontal m × Grushin.PositiveSpace) : Cartesian.WarpedBase m :=
    (q.2.1,inverseGroupCoordinates m (q.1,q.2.2))

 theorem positiveCoordinates_left_inv (m : ℕ) (q : Cartesian.WarpedBase m) :
    inversePositiveCoordinates m (positiveCoordinates m q)=q := by
  have h := (horizontalLinear m).symm_apply_apply (q.2.1,q.2.2.1)
  change (q.1,((horizontalLinear m).symm (horizontalLinear m (q.2.1,q.2.2.1))).1,
    ((horizontalLinear m).symm (horizontalLinear m (q.2.1,q.2.2.1))).2,q.2.2.2)=q
  rw [h]

 theorem positiveCoordinates_right_inv (m : ℕ) (q : Horizontal m × Grushin.PositiveSpace) :
    positiveCoordinates m (inversePositiveCoordinates m q)=q := by
  have h := (horizontalLinear m).apply_symm_apply q.1
  change (horizontalLinear m ((horizontalLinear m).symm q.1),(q.2.1,q.2.2))=q
  rw [h]

 theorem positiveCoordinates_contMDiff (m : ℕ) :
    ContMDiff (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model) ∞
      (positiveCoordinates m) :=
  ((horizontalProjection m).contDiff.contMDiff.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk ((centralProjection m).contDiff.contMDiff.comp contMDiff_snd))

 theorem inversePositiveCoordinates_contMDiff (m : ℕ) :
    ContMDiff ((𝓘(ℝ,Horizontal m)).prod Grushin.model) (Cartesian.warpedBaseModel m) ∞
      (inversePositiveCoordinates m) :=
  (contMDiff_fst.comp contMDiff_snd).prodMk
    ((inverseGroupCoordinates m).contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))

 def positiveCoordinatesDiffeomorph (m : ℕ) :
    (Cartesian.WarpedBase m) ≃ₘ^∞⟮Cartesian.warpedBaseModel m,
      (𝓘(ℝ,Horizontal m)).prod Grushin.model⟯ (Horizontal m × Grushin.PositiveSpace) where
  toEquiv := ⟨positiveCoordinates m,inversePositiveCoordinates m,
    positiveCoordinates_left_inv m,positiveCoordinates_right_inv m⟩
  contMDiff_toFun := positiveCoordinates_contMDiff m
  contMDiff_invFun := inversePositiveCoordinates_contMDiff m

#print axioms horizontalLinear_inner
#print axioms positiveCoordinatesDiffeomorph
end
end RicciVerification.Blowdown
