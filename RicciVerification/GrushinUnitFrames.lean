module

public import RicciVerification.GrushinUnitCore

/-! Genuine coordinate isometries and 1/7 similarities for the 49 source pieces.
The signed permutations are computed from the exact doubled source data.
Their bijectivity and axis codes are kernel checked, then canonical L2
coordinate/sign isometries give actual Euclidean frames. No thick-block
containment or tube-annulus extension is assumed here. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu
abbrev UnitSpace := EuclideanSpace ℝ (Fin 3)

def gridSub (a b : GridPoint) : GridPoint := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def gridCross (a b : GridPoint) : GridPoint :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

def unitAxisZ (xs : List GridPoint) (j : Fin 49) : GridPoint :=
  gridSub (unitPoint xs j 1) (unitPoint xs j 0)

def unitAxisY (xs : List GridPoint) (j : Fin 49) : GridPoint :=
  if UnitStraight xs j then
    if (unitAxisZ xs j).2.2≠0 then (0,1,0) else (0,0,1)
  else gridSub (unitPoint xs j 2) (unitPoint xs j 1)

def unitAxis (xs : List GridPoint) (j : Fin 49) (k : Fin 3) : GridPoint :=
  ![gridCross (unitAxisY xs j) (unitAxisZ xs j),unitAxisY xs j,unitAxisZ xs j] k

def axisIndex (a : GridPoint) : Fin 3 := if a.1≠0 then 0 else if a.2.1≠0 then 1 else 2

def unitPermFun (xs : List GridPoint) (j : Fin 49) : Fin 3 → Fin 3 :=
  fun k => axisIndex (unitAxis xs j k)

def unitNeg (xs : List GridPoint) (j : Fin 49) (k : Fin 3) : Bool :=
  decide (gridCoord (unitAxis xs j k) (unitPermFun xs j k)<0)

theorem source_axis_permutations :
    (∀j : Fin 49,Function.Bijective (unitPermFun iCoreVertices j)) ∧
    (∀j : Fin 49,Function.Bijective (unitPermFun lCoreVertices j)) := by decide

theorem source_axis_codes :
    (∀(j : Fin 49)(k r : Fin 3),gridCoord (unitAxis iCoreVertices j k) r=
      if unitPermFun iCoreVertices j k=r then (if unitNeg iCoreVertices j k then -1 else 1) else 0) ∧
    (∀(j : Fin 49)(k r : Fin 3),gridCoord (unitAxis lCoreVertices j k) r=
      if unitPermFun lCoreVertices j k=r then (if unitNeg lCoreVertices j k then -1 else 1) else 0) := by decide

/-- Canonical actual Euclidean sign changes followed by a coordinate permutation. -/
def signedAxisIsometry (p : Fin 3≃Fin 3) (neg : Fin 3→Bool) : UnitSpace≃ₗᵢ[ℝ]UnitSpace :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun k =>
    if neg k then (LinearIsometryEquiv.neg ℝ : ℝ≃ₗᵢ[ℝ]ℝ) else LinearIsometryEquiv.refl ℝ ℝ)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p)

/-- The actual signed coordinate formula, with the original L2 norm preserved. -/
theorem signedAxisIsometry_apply_perm (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (q : UnitSpace) (k : Fin 3) :
    signedAxisIsometry p neg q (p k)=if neg k then -q k else q k := by
  cases hn : neg k <;>
    simp [signedAxisIsometry,LinearIsometryEquiv.piLpCongrLeft_apply,
      LinearIsometryEquiv.piLpCongrRight_apply,Equiv.piCongrLeft',hn]

/-- Actual source I-piece frames, with kernel-checked bijectivity. -/
def iUnitFrame (j : Fin 49) : UnitSpace≃ₗᵢ[ℝ]UnitSpace :=
  signedAxisIsometry (Equiv.ofBijective (unitPermFun iCoreVertices j) (source_axis_permutations.1 j))
    (unitNeg iCoreVertices j)

/-- Actual source L-piece frames, with kernel-checked bijectivity. -/
def lUnitFrame (j : Fin 49) : UnitSpace≃ₗᵢ[ℝ]UnitSpace :=
  signedAxisIsometry (Equiv.ofBijective (unitPermFun lCoreVertices j) (source_axis_permutations.2 j))
    (unitNeg lCoreVertices j)

/-- The genuine source similarity, scale 1/7 with its actual starting point. -/
def unitSimilarity (origin : GridPoint) (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace) (q : UnitSpace) : UnitSpace :=
  corePoint origin+(1/7 : ℝ) • e q

theorem unitSimilarity_dist (origin : GridPoint) (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace) (q q' : UnitSpace) :
    dist (unitSimilarity origin e q) (unitSimilarity origin e q')=dist q q'/7 := by
  rw [unitSimilarity,unitSimilarity,dist_add_left,dist_smul₀,e.dist_map]
  norm_num [Real.norm_eq_abs]
  ring

/-- Each source similarity is an actual global homeomorphism of Euclidean R^3. -/
def unitSimilarityHomeomorph (origin : GridPoint) (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace) : UnitSpace≃ₜUnitSpace where
  toFun := unitSimilarity origin e
  invFun q := e.symm ((7 : ℝ) • (q-corePoint origin))
  left_inv q := by
    simp [unitSimilarity,smul_smul]
  right_inv q := by
    simp [unitSimilarity,smul_smul]
  continuous_toFun := by
    unfold unitSimilarity
    fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem unitSimilarityHomeomorph_apply (origin : GridPoint)
    (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace) (q : UnitSpace) :
    unitSimilarityHomeomorph origin e q=unitSimilarity origin e q := rfl

end RicciVerification.Grushin.Wu
end
