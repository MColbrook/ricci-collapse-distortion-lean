module

public import RicciVerification.GrushinExteriorHeightData

/-! A concrete monotone height on Euclidean space, with the ORIGINAL complete
thick-core longitudinal data and identity on the WHOLE parent exterior.
The directed compatibility premise is supplied unconditionally by the actual
source geometry, including all ordered mixed pairs. The directed McShane
construction is reused with attribution in its defining module.
This scalar result asserts no section-starshape, framing or shell. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def iHeightDataDomain : Set UnitSpace := iThickCore∪(interior iBlock)ᶜ

instance iHeightDataDomainNonempty : Nonempty iHeightDataDomain := by
  refine ⟨⟨joinCrossHeight 0 (-1),Or.inr ?_⟩⟩
  intro hi
  have h := (interior_subset hi).2.2.1
  change (0 : ℝ)≤ -1 at h
  norm_num at h

def iHeightData (q : UnitSpace) : ℝ := by
  classical
  exact if hq : q∈iThickCore then iOriginalHeight ⟨q,hq⟩ else q 2

 theorem iHeightData_on (q : iThickCore) : iHeightData q=iOriginalHeight q := by
  simp only [iHeightData,dif_pos q.property]

 theorem iHeightData_exterior {q : UnitSpace} (hq : q∉interior iBlock) : iHeightData q=q 2 := by
  by_cases hs : q∈iThickCore
  · rw [iHeightData,dif_pos hs]
    exact iOriginalHeight_exterior_agreement ⟨q,hs⟩ hq
  · simp only [iHeightData,dif_neg hs]

/-- The actual entire prescribed domain satisfies every ordered-pair
inequality; no geometric data premise remains in the application. -/
theorem iHeightData_directed (x y : iHeightDataDomain) :
    iHeightData x-iHeightData y≤128*directedHeightCost x y := by
  by_cases hx : (x : UnitSpace)∈iThickCore
  · by_cases hy : (y : UnitSpace)∈iThickCore
    · simpa only [iHeightData,dif_pos hx,dif_pos hy] using
        iOriginalHeight_directed ⟨x,hx⟩ ⟨y,hy⟩
    · have hny : (y : UnitSpace)∉interior iBlock := y.property.resolve_left hy
      simpa only [iHeightData,dif_pos hx,dif_neg hy] using
        (iOriginalHeight_exterior_directed ⟨x,hx⟩ hny).1
  · by_cases hy : (y : UnitSpace)∈iThickCore
    · have hnx : (x : UnitSpace)∉interior iBlock := x.property.resolve_left hx
      simpa only [iHeightData,dif_neg hx,dif_pos hy] using
        (iOriginalHeight_exterior_directed ⟨y,hy⟩ hnx).2
    · simp only [iHeightData,dif_neg hx,dif_neg hy]
      unfold directedHeightCost
      linarith [le_max_left ((x : UnitSpace) 2-(y : UnitSpace) 2) 0,
        le_max_right ((x : UnitSpace) 2-(y : UnitSpace) 2) 0,
        dist_nonneg (x:=crossCoordinates x) (y:=crossCoordinates y)]

def iOriginalMonotoneHeight : UnitSpace→ℝ :=
  directedMcShane directedHeightCost 128 (fun q : iHeightDataDomain => iHeightData q)

 theorem iOriginalMonotoneHeight_on (q : iThickCore) :
    iOriginalMonotoneHeight q=iOriginalHeight q := by
  have h := directedHeightExtension_on (S:=iHeightDataDomain) 128
    (fun p => iHeightData p) iHeightData_directed ⟨q,Or.inl q.property⟩
  change iOriginalMonotoneHeight q=iHeightData q at h
  exact h.trans (iHeightData_on q)

 theorem iOriginalMonotoneHeight_exterior {q : UnitSpace} (hq : q∉interior iBlock) :
    iOriginalMonotoneHeight q=q 2 := by
  have h := directedHeightExtension_on (S:=iHeightDataDomain) 128
    (fun p => iHeightData p) iHeightData_directed ⟨q,Or.inr hq⟩
  change iOriginalMonotoneHeight q=iHeightData q at h
  exact h.trans (iHeightData_exterior hq)

 theorem iOriginalMonotoneHeight_lipschitz : LipschitzWith 256 iOriginalMonotoneHeight := by
  simpa only [iOriginalMonotoneHeight,show (128 : NNReal)*2=256 by norm_num] using
    directedHeightExtension_lipschitz (S:=iHeightDataDomain) 128
      (fun p => iHeightData p) iHeightData_directed

 theorem iOriginalMonotoneHeight_vertical_mono {x y : UnitSpace}
    (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2≤y 2) :
    iOriginalMonotoneHeight x≤ iOriginalMonotoneHeight y :=
  directedHeightExtension_vertical_mono (S:=iHeightDataDomain) 128
    (fun p => iHeightData p) iHeightData_directed hxy hz

 theorem iOriginalMonotoneHeight_directed (x y : UnitSpace) :
    iOriginalMonotoneHeight x-iOriginalMonotoneHeight y≤128*directedHeightCost x y :=
  directedMcShane_directed directedHeightCost 128 (fun p : iHeightDataDomain => iHeightData p)
    directedHeightCost_triangle iHeightData_directed x y

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iHeightDataDomainNonempty
#print axioms RicciVerification.Grushin.Wu.iHeightData_on
#print axioms RicciVerification.Grushin.Wu.iHeightData_exterior
#print axioms RicciVerification.Grushin.Wu.iHeightData_directed
#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_on
#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_exterior
#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_lipschitz
#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_vertical_mono
#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_directed
