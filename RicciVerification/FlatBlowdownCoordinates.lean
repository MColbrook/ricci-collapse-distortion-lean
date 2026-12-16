module

public import RicciVerification.BlowdownTensorLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal Euclidean R^(2m+2) coordinates for the genuine flat moving
limit. The continuous linear equivalence concatenates radial, horizontal
and central coordinates and reindexes by a finite permutation. Its full
inner-product identity is proved, not inferred from dimension alone. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 abbrev FlatSpace (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+2))
 abbrev FlatIndex (m : ℕ) := Fin 1 ⊕ (Fin m ⊕ (Fin m ⊕ Fin 1))

 def flatSumEquiv (m : ℕ) : Reduced.Space m ≃L[ℝ] EuclideanSpace ℝ (FlatIndex m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 (Sum.elim q.1 (Sum.elim q.2.1 (Sum.elim q.2.2.1 (fun _ => q.2.2.2))))
      invFun := fun q => ((fun i => q (Sum.inl i)),(fun i => q (Sum.inr (Sum.inl i))),
        (fun i => q (Sum.inr (Sum.inr (Sum.inl i)))),q (Sum.inr (Sum.inr (Sum.inr 0))))
      left_inv := fun _ => rfl
      right_inv := by
        intro q
        ext i
        rcases i with i | i | i | i
        · rfl
        · rfl
        · rfl
        · have hi : i=(0 : Fin 1) := by apply Fin.ext;omega
          subst i
          rfl
      map_add' := by intro q q';ext i;rcases i with i | i | i | i <;> rfl
      map_smul' := by intro c q;ext i;rcases i with i | i | i | i <;> rfl }

 def flatIndex (m : ℕ) : FlatIndex m ≃ Fin (2*m+2) :=
    Fintype.equivOfCardEq (by simp [FlatIndex];omega)

 def flatCoordinates (m : ℕ) : Reduced.Space m ≃L[ℝ] FlatSpace m :=
    (flatSumEquiv m).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (flatIndex m)).toContinuousLinearEquiv

 theorem flatCoordinates_inner {m : ℕ} (v w : Reduced.Space m) :
    inner ℝ (flatCoordinates m v) (flatCoordinates m w)=Reduced.radial v*Reduced.radial w+
      ((∑i,v.2.1 i*w.2.1 i)+∑i,v.2.2.1 i*w.2.2.1 i)+v.2.2.2*w.2.2.2 := by
  change inner ℝ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (flatIndex m)) (flatSumEquiv m v))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (flatIndex m)) (flatSumEquiv m w))=_
  rw [LinearIsometryEquiv.inner_map_map]
  simp [flatSumEquiv,PiLp.inner_apply,Fintype.sum_sum_type,Real.inner_apply,mul_comm,Reduced.radial,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

 def flatTensor (m : ℕ) : Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (flatCoordinates m).toContinuousLinearMap (flatCoordinates m).toContinuousLinearMap

 theorem flatTensor_apply {m : ℕ} (v w : Reduced.Space m) :
    flatTensor m v w=Reduced.radial v*Reduced.radial w+
      ((∑i,v.2.1 i*w.2.1 i)+∑i,v.2.2.1 i*w.2.2.1 i)+v.2.2.2*w.2.2.2 :=
    flatCoordinates_inner v w

 theorem flatTensor_symmetric {m : ℕ} (v w : Reduced.Space m) : flatTensor m v w=flatTensor m w v := by
  change inner ℝ (flatCoordinates m v) (flatCoordinates m w)=inner ℝ (flatCoordinates m w) (flatCoordinates m v)
  exact real_inner_comm _ _

 theorem flatTensor_positive {m : ℕ} (v : Reduced.Space m) (hv : v≠0) : 0<flatTensor m v v := by
  change 0 < inner ℝ (flatCoordinates m v) (flatCoordinates m v)
  apply real_inner_self_pos.mpr
  intro hzero
  exact hv ((flatCoordinates m).injective (by simpa only [map_zero] using hzero))

#print axioms flatSumEquiv
#print axioms flatCoordinates_inner
#print axioms flatTensor_apply
#print axioms flatTensor_positive
end
end RicciVerification.Blowdown
