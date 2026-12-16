module

public import RicciVerification.HeisenbergUnitTileMeasure
public import RicciVerification.HeisenbergCoordinateDilation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.MeasureTheory.Measure.Basic

/-! Actual finite LEFT unit-tile fillings in ordinary product coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream source-unit-tiles and coordinate-measure planning
and is excluded from independent complete-body reviews of this module.
The author ran no Lean, SSH, native checks, logs or Comparator.

Exact membership uses the actual signed latticeTileIndex and its LEFT
factorization. Pairwise disjoint half-open tiles have actual coordinate
volume one. Finite measurable union/sum APIs retain Johannes Holzl's and
Mario Carneiro's Apache2 attribution; finite symmetric-difference APIs
retain Leonardo de Moura's, Jeremy Avigad's, Minchao Wu's, Mario Carneiro's
and the original Mathlib contributors' attribution. Anisotropic scaling
uses the separately proved actual coordinate linear map and determinant.

All finite cuts and all ranks m, including zero, are included. Positive
normalization r has homogeneous measure exponent 2m+2, hence six at m=2.
No intrinsic Heisenberg topology/measure or CC identification is installed.
In particular, filled integer coarse cells are NOT identified with real
dilates of the half-open unit box. The proposed central-shear boundary-layer
comparison (including a possible H5 bound 4*k^5) is UNPROVED here.
No nesting, compactness, monotone classification or Naor--Young endpoint
is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators symmDiff ENNReal

namespace RicciVerification.HeisenbergFilledCuts
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergUnitTiles HeisenbergUnitTileMeasure
open HeisenbergCoordinateDilation

def filledCut {m : ℕ} (A : Finset (Lattice.Point m)) :
    Set (CoordinateSpace m) :=
  ⋃ q ∈ A,coordinateUnitTile q

theorem mem_coordinateUnitTile_iff {m : ℕ} (q : Lattice.Point m)
    (c : CoordinateSpace m) :
    c∈coordinateUnitTile q ↔ latticeTileIndex ((pointEquiv m).symm c)=q := by
  change c∈(pointEquiv m) '' unitTile q ↔ _
  constructor
  · rintro ⟨g,hg,rfl⟩
    simpa only [Equiv.symm_apply_apply] using (mem_unitTile_iff q g).mp hg
  · intro hq
    exact ⟨(pointEquiv m).symm c,(mem_unitTile_iff q _).mpr hq,
      (pointEquiv m).apply_symm_apply c⟩

theorem coordinateUnitTile_disjoint {m : ℕ} {q p : Lattice.Point m}
    (hqp : q≠p) : Disjoint (coordinateUnitTile q) (coordinateUnitTile p) := by
  apply Set.disjoint_left.mpr
  intro c hcq hcp
  exact hqp
    (((mem_coordinateUnitTile_iff q c).mp hcq).symm.trans
      ((mem_coordinateUnitTile_iff p c).mp hcp))

/-- Every ambient coordinate point has exactly its actual signed source tile index. -/
theorem mem_filledCut {m : ℕ} (A : Finset (Lattice.Point m))
    (c : CoordinateSpace m) :
    c∈filledCut A ↔ latticeTileIndex ((pointEquiv m).symm c)∈A := by
  simp only [filledCut,Set.mem_iUnion]
  constructor
  · rintro ⟨q,hq,hc⟩
    have he := (mem_coordinateUnitTile_iff q c).mp hc
    simpa only [he] using hq
  · intro hc
    exact ⟨_,hc,(mem_coordinateUnitTile_iff _ c).mpr rfl⟩

theorem measurableSet_filledCut {m : ℕ} (A : Finset (Lattice.Point m)) :
    MeasurableSet (filledCut A) := by
  exact A.measurableSet_biUnion (fun q _ => measurableSet_coordinateUnitTile q)

theorem filledCut_volume {m : ℕ} (A : Finset (Lattice.Point m)) :
    (volume : Measure (CoordinateSpace m)) (filledCut A)=(A.card : ℝ≥0∞) := by
  unfold filledCut
  calc
    (volume : Measure (CoordinateSpace m)) (⋃ q ∈ A,coordinateUnitTile q)=
        ∑ q ∈ A,(volume : Measure (CoordinateSpace m)) (coordinateUnitTile q) :=
      measure_biUnion_finset
        (fun q _ p _ hqp => coordinateUnitTile_disjoint hqp)
        (fun q _ => measurableSet_coordinateUnitTile q)
    _=(A.card : ℝ≥0∞) := by simp only [coordinateUnitTile_volume,
      Finset.sum_const,nsmul_eq_mul,mul_one]

theorem filledCut_empty (m : ℕ) :
    filledCut (∅ : Finset (Lattice.Point m))=∅ := by
  ext c
  simp only [mem_filledCut,Finset.notMem_empty,Set.notMem_empty]

theorem filledCut_union {m : ℕ} (A B : Finset (Lattice.Point m)) :
    filledCut (A∪B)=filledCut A∪filledCut B := by
  ext c
  simp only [mem_filledCut,Finset.mem_union,Set.mem_union]

/-- Exact set equality, not equality merely up to null sets. -/
theorem filledCut_symmDiff {m : ℕ} (A B : Finset (Lattice.Point m)) :
    filledCut A ∆ filledCut B=filledCut (A∆B) := by
  ext c
  simp only [Set.mem_symmDiff,mem_filledCut,Finset.mem_symmDiff]

theorem filledCut_symmDiff_volume {m : ℕ} (A B : Finset (Lattice.Point m)) :
    (volume : Measure (CoordinateSpace m)) (filledCut A∆filledCut B)=
      ((A∆B).card : ℝ≥0∞) := by
  rw [filledCut_symmDiff,filledCut_volume]

theorem filledCut_dilation_volume {m : ℕ} (s : ℝ)
    (A : Finset (Lattice.Point m)) :
    (volume : Measure (CoordinateSpace m)) (coordinateDilation s '' filledCut A)=
      (ENNReal.ofReal |s|)^(2*m+2)*(A.card : ℝ≥0∞) := by
  rw [coordinateDilation_volume_image,filledCut_volume]

def scaledFilledCut {m : ℕ} (r : ℝ) (A : Finset (Lattice.Point m)) :
    Set (CoordinateSpace m) :=
  coordinateDilation r⁻¹ '' filledCut A

theorem measurableSet_scaledFilledCut {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) :
    MeasurableSet (scaledFilledCut r A) := by
  exact measurableSet_coordinateDilation_image
    (inv_ne_zero hr.ne') (measurableSet_filledCut A)

theorem scaledFilledCut_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) :
    (volume : Measure (CoordinateSpace m)) (scaledFilledCut r A)=
      (A.card : ℝ≥0∞)/(ENNReal.ofReal r)^(2*m+2) := by
  rw [scaledFilledCut,coordinateDilation_volume_image_inv hr,filledCut_volume]

theorem scaledFilledCut_H5_volume {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point 2)) :
    (volume : Measure (CoordinateSpace 2)) (scaledFilledCut r A)=
      (A.card : ℝ≥0∞)/(ENNReal.ofReal r)^6 := by
  simpa only [Nat.mul_succ,Nat.mul_one,Nat.add_assoc] using scaledFilledCut_volume hr A

theorem scaledFilledCut_symmDiff {m : ℕ} {r : ℝ} (hr : 0<r)
    (A B : Finset (Lattice.Point m)) :
    scaledFilledCut r A∆scaledFilledCut r B=scaledFilledCut r (A∆B) := by
  unfold scaledFilledCut
  rw [←Set.image_symmDiff (coordinateDilation_injective (inv_ne_zero hr.ne')),
    filledCut_symmDiff]

theorem scaledFilledCut_symmDiff_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (A B : Finset (Lattice.Point m)) :
    (volume : Measure (CoordinateSpace m)) (scaledFilledCut r A∆scaledFilledCut r B)=
      ((A∆B).card : ℝ≥0∞)/(ENNReal.ofReal r)^(2*m+2) := by
  rw [scaledFilledCut_symmDiff hr,scaledFilledCut_volume hr]

end
end RicciVerification.HeisenbergFilledCuts

#print axioms RicciVerification.HeisenbergFilledCuts.filledCut
#print axioms RicciVerification.HeisenbergFilledCuts.mem_coordinateUnitTile_iff
#print axioms RicciVerification.HeisenbergFilledCuts.coordinateUnitTile_disjoint
#print axioms RicciVerification.HeisenbergFilledCuts.mem_filledCut
#print axioms RicciVerification.HeisenbergFilledCuts.measurableSet_filledCut
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_volume
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_empty
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_union
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_symmDiff
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_symmDiff_volume
#print axioms RicciVerification.HeisenbergFilledCuts.filledCut_dilation_volume
#print axioms RicciVerification.HeisenbergFilledCuts.scaledFilledCut
#print axioms RicciVerification.HeisenbergFilledCuts.measurableSet_scaledFilledCut
#print axioms RicciVerification.HeisenbergFilledCuts.scaledFilledCut_volume
#print axioms RicciVerification.HeisenbergFilledCuts.scaledFilledCut_H5_volume
#print axioms RicciVerification.HeisenbergFilledCuts.scaledFilledCut_symmDiff
#print axioms RicciVerification.HeisenbergFilledCuts.scaledFilledCut_symmDiff_volume
