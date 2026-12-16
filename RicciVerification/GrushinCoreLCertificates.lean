module

public import RicciVerification.GrushinFinitePolygon

/-! Exact source-core finite move certificates. Generated coordinate goals
from rational proposals; every affine and intersection claim is proved
by ordinary Lean linear arithmetic. No external solver is trusted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
namespace RicciVerification.Grushin.Wu

def wuLStage0 : Polygon ThreeSpace 3 :=
  ⟨![corePoint (0,0,0),corePoint (0,7,7),corePoint (20,-20,7)]⟩

def wuLStage1 : Polygon ThreeSpace 4 :=
  ⟨![corePoint (0,0,0),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta1 : wuLStage0.IsDeltaMove ℝ 0 (corePoint (0,4,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert1 : wuLStage0.insertVertex 0 (corePoint (0,4,7))=wuLStage1 := by
  apply congrArg (fun v : Fin 4 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 4))
  funext j
  change wuLStage0.insertVertex 0 (corePoint (0,4,7)) j=wuLStage1 j
  fin_cases j <;> simp [wuLStage0,wuLStage1,Polygon.insertVertex_apply]

def wuLStage2 : Polygon ThreeSpace 5 :=
  ⟨![corePoint (0,0,0),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta2 : wuLStage1.IsDeltaMove ℝ 0 (corePoint (0,4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert2 : wuLStage1.insertVertex 0 (corePoint (0,4,5))=wuLStage2 := by
  apply congrArg (fun v : Fin 5 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 5))
  funext j
  change wuLStage1.insertVertex 0 (corePoint (0,4,5)) j=wuLStage2 j
  fin_cases j <;> simp [wuLStage1,wuLStage2,Polygon.insertVertex_apply]

def wuLStage3 : Polygon ThreeSpace 6 :=
  ⟨![corePoint (0,0,0),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta3 : wuLStage2.IsDeltaMove ℝ 0 (corePoint (-4,4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage2,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage2,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage2,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage2,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert3 : wuLStage2.insertVertex 0 (corePoint (-4,4,5))=wuLStage3 := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuLStage2.insertVertex 0 (corePoint (-4,4,5)) j=wuLStage3 j
  fin_cases j <;> simp [wuLStage2,wuLStage3,Polygon.insertVertex_apply]

def wuLStage4 : Polygon ThreeSpace 7 :=
  ⟨![corePoint (0,0,0),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta4 : wuLStage3.IsDeltaMove ℝ 0 (corePoint (-4,4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage3,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage3,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage3,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage3,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert4 : wuLStage3.insertVertex 0 (corePoint (-4,4,11))=wuLStage4 := by
  apply congrArg (fun v : Fin 7 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 7))
  funext j
  change wuLStage3.insertVertex 0 (corePoint (-4,4,11)) j=wuLStage4 j
  fin_cases j <;> simp [wuLStage3,wuLStage4,Polygon.insertVertex_apply]

def wuLStage5 : Polygon ThreeSpace 8 :=
  ⟨![corePoint (0,0,0),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta5 : wuLStage4.IsDeltaMove ℝ 0 (corePoint (4,4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage4,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage4,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage4,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage4,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert5 : wuLStage4.insertVertex 0 (corePoint (4,4,11))=wuLStage5 := by
  apply congrArg (fun v : Fin 8 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 8))
  funext j
  change wuLStage4.insertVertex 0 (corePoint (4,4,11)) j=wuLStage5 j
  fin_cases j <;> simp [wuLStage4,wuLStage5,Polygon.insertVertex_apply]

def wuLStage6 : Polygon ThreeSpace 9 :=
  ⟨![corePoint (0,0,0),corePoint (4,2,11),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta6 : wuLStage5.IsDeltaMove ℝ 0 (corePoint (4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage5,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage5,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage5,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage5,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert6 : wuLStage5.insertVertex 0 (corePoint (4,2,11))=wuLStage6 := by
  apply congrArg (fun v : Fin 9 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 9))
  funext j
  change wuLStage5.insertVertex 0 (corePoint (4,2,11)) j=wuLStage6 j
  fin_cases j <;> simp [wuLStage5,wuLStage6,Polygon.insertVertex_apply]

def wuLStage7 : Polygon ThreeSpace 10 :=
  ⟨![corePoint (0,0,0),corePoint (4,2,11),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta7 : wuLStage6.IsDeltaMove ℝ 1 (corePoint (4,4,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage6,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage6,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage6,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage6,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert7 : wuLStage6.insertVertex 1 (corePoint (4,4,7))=wuLStage7 := by
  apply congrArg (fun v : Fin 10 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 10))
  funext j
  change wuLStage6.insertVertex 1 (corePoint (4,4,7)) j=wuLStage7 j
  fin_cases j <;> simp [wuLStage6,wuLStage7,Polygon.insertVertex_apply]

def wuLStage8 : Polygon ThreeSpace 11 :=
  ⟨![corePoint (0,0,0),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta8 : wuLStage7.IsDeltaMove ℝ 1 (corePoint (4,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage7,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage7,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage7,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage7,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert8 : wuLStage7.insertVertex 1 (corePoint (4,2,7))=wuLStage8 := by
  apply congrArg (fun v : Fin 11 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 11))
  funext j
  change wuLStage7.insertVertex 1 (corePoint (4,2,7)) j=wuLStage8 j
  fin_cases j <;> simp [wuLStage7,wuLStage8,Polygon.insertVertex_apply]

def wuLStage9 : Polygon ThreeSpace 12 :=
  ⟨![corePoint (0,0,0),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta9 : wuLStage8.IsDeltaMove ℝ 0 (corePoint (-4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage8,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage8,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage8,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage8,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert9 : wuLStage8.insertVertex 0 (corePoint (-4,2,11))=wuLStage9 := by
  apply congrArg (fun v : Fin 12 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 12))
  funext j
  change wuLStage8.insertVertex 0 (corePoint (-4,2,11)) j=wuLStage9 j
  fin_cases j <;> simp [wuLStage8,wuLStage9,Polygon.insertVertex_apply]

def wuLStage10 : Polygon ThreeSpace 13 :=
  ⟨![corePoint (0,0,0),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta10 : wuLStage9.IsDeltaMove ℝ 0 (corePoint (-4,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage9,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage9,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage9,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage9,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert10 : wuLStage9.insertVertex 0 (corePoint (-4,2,7))=wuLStage10 := by
  apply congrArg (fun v : Fin 13 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 13))
  funext j
  change wuLStage9.insertVertex 0 (corePoint (-4,2,7)) j=wuLStage10 j
  fin_cases j <;> simp [wuLStage9,wuLStage10,Polygon.insertVertex_apply]

def wuLStage11 : Polygon ThreeSpace 14 :=
  ⟨![corePoint (0,0,0),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta11 : wuLStage10.IsDeltaMove ℝ 0 (corePoint (-2,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage10,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage10,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage10,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage10,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert11 : wuLStage10.insertVertex 0 (corePoint (-2,2,7))=wuLStage11 := by
  apply congrArg (fun v : Fin 14 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 14))
  funext j
  change wuLStage10.insertVertex 0 (corePoint (-2,2,7)) j=wuLStage11 j
  fin_cases j <;> simp [wuLStage10,wuLStage11,Polygon.insertVertex_apply]

def wuLStage12 : Polygon ThreeSpace 15 :=
  ⟨![corePoint (0,0,0),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta12 : wuLStage11.IsDeltaMove ℝ 0 (corePoint (-2,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage11,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage11,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage11,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage11,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert12 : wuLStage11.insertVertex 0 (corePoint (-2,0,7))=wuLStage12 := by
  apply congrArg (fun v : Fin 15 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 15))
  funext j
  change wuLStage11.insertVertex 0 (corePoint (-2,0,7)) j=wuLStage12 j
  fin_cases j <;> simp [wuLStage11,wuLStage12,Polygon.insertVertex_apply]

def wuLStage13 : Polygon ThreeSpace 16 :=
  ⟨![corePoint (0,0,0),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta13 : wuLStage12.IsDeltaMove ℝ 0 (corePoint (-2,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage12,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage12,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage12,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage12,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert13 : wuLStage12.insertVertex 0 (corePoint (-2,0,5))=wuLStage13 := by
  apply congrArg (fun v : Fin 16 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 16))
  funext j
  change wuLStage12.insertVertex 0 (corePoint (-2,0,5)) j=wuLStage13 j
  fin_cases j <;> simp [wuLStage12,wuLStage13,Polygon.insertVertex_apply]

def wuLStage14 : Polygon ThreeSpace 17 :=
  ⟨![corePoint (0,0,0),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta14 : wuLStage13.IsDeltaMove ℝ 0 (corePoint (-4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage13,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage13,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage13,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage13,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert14 : wuLStage13.insertVertex 0 (corePoint (-4,0,5))=wuLStage14 := by
  apply congrArg (fun v : Fin 17 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 17))
  funext j
  change wuLStage13.insertVertex 0 (corePoint (-4,0,5)) j=wuLStage14 j
  fin_cases j <;> simp [wuLStage13,wuLStage14,Polygon.insertVertex_apply]

def wuLStage15 : Polygon ThreeSpace 18 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta15 : wuLStage14.IsDeltaMove ℝ 0 (corePoint (-4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage14,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage14,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage14,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage14,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert15 : wuLStage14.insertVertex 0 (corePoint (-4,-4,5))=wuLStage15 := by
  apply congrArg (fun v : Fin 18 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 18))
  funext j
  change wuLStage14.insertVertex 0 (corePoint (-4,-4,5)) j=wuLStage15 j
  fin_cases j <;> simp [wuLStage14,wuLStage15,Polygon.insertVertex_apply]

def wuLStage16 : Polygon ThreeSpace 19 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta16 : wuLStage15.IsDeltaMove ℝ 0 (corePoint (4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage15,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage15,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage15,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage15,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert16 : wuLStage15.insertVertex 0 (corePoint (4,-4,5))=wuLStage16 := by
  apply congrArg (fun v : Fin 19 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 19))
  funext j
  change wuLStage15.insertVertex 0 (corePoint (4,-4,5)) j=wuLStage16 j
  fin_cases j <;> simp [wuLStage15,wuLStage16,Polygon.insertVertex_apply]

def wuLStage17 : Polygon ThreeSpace 20 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta17 : wuLStage16.IsDeltaMove ℝ 0 (corePoint (4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage16,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage16,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage16,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage16,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert17 : wuLStage16.insertVertex 0 (corePoint (4,0,5))=wuLStage17 := by
  apply congrArg (fun v : Fin 20 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 20))
  funext j
  change wuLStage16.insertVertex 0 (corePoint (4,0,5)) j=wuLStage17 j
  fin_cases j <;> simp [wuLStage16,wuLStage17,Polygon.insertVertex_apply]

def wuLStage18 : Polygon ThreeSpace 21 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta18 : wuLStage17.IsDeltaMove ℝ 0 (corePoint (4,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage17,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage17,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage17,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage17,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert18 : wuLStage17.insertVertex 0 (corePoint (4,0,3))=wuLStage18 := by
  apply congrArg (fun v : Fin 21 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 21))
  funext j
  change wuLStage17.insertVertex 0 (corePoint (4,0,3)) j=wuLStage18 j
  fin_cases j <;> simp [wuLStage17,wuLStage18,Polygon.insertVertex_apply]

def wuLStage19 : Polygon ThreeSpace 22 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta19 : wuLStage18.IsDeltaMove ℝ 0 (corePoint (4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage18,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage18,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage18,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage18,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert19 : wuLStage18.insertVertex 0 (corePoint (4,-4,3))=wuLStage19 := by
  apply congrArg (fun v : Fin 22 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 22))
  funext j
  change wuLStage18.insertVertex 0 (corePoint (4,-4,3)) j=wuLStage19 j
  fin_cases j <;> simp [wuLStage18,wuLStage19,Polygon.insertVertex_apply]

def wuLStage20 : Polygon ThreeSpace 23 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta20 : wuLStage19.IsDeltaMove ℝ 0 (corePoint (-4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage19,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage19,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage19,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage19,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert20 : wuLStage19.insertVertex 0 (corePoint (-4,-4,3))=wuLStage20 := by
  apply congrArg (fun v : Fin 23 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 23))
  funext j
  change wuLStage19.insertVertex 0 (corePoint (-4,-4,3)) j=wuLStage20 j
  fin_cases j <;> simp [wuLStage19,wuLStage20,Polygon.insertVertex_apply]

def wuLStage21 : Polygon ThreeSpace 24 :=
  ⟨![corePoint (0,0,0),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta21 : wuLStage20.IsDeltaMove ℝ 0 (corePoint (-4,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage20,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage20,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage20,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage20,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert21 : wuLStage20.insertVertex 0 (corePoint (-4,2,3))=wuLStage21 := by
  apply congrArg (fun v : Fin 24 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 24))
  funext j
  change wuLStage20.insertVertex 0 (corePoint (-4,2,3)) j=wuLStage21 j
  fin_cases j <;> simp [wuLStage20,wuLStage21,Polygon.insertVertex_apply]

def wuLStage22 : Polygon ThreeSpace 25 :=
  ⟨![corePoint (0,0,0),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta22 : wuLStage21.IsDeltaMove ℝ 0 (corePoint (0,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage21,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage21,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage21,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage21,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert22 : wuLStage21.insertVertex 0 (corePoint (0,2,3))=wuLStage22 := by
  apply congrArg (fun v : Fin 25 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 25))
  funext j
  change wuLStage21.insertVertex 0 (corePoint (0,2,3)) j=wuLStage22 j
  fin_cases j <;> simp [wuLStage21,wuLStage22,Polygon.insertVertex_apply]

def wuLStage23 : Polygon ThreeSpace 26 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLDelta23 : wuLStage22.IsDeltaMove ℝ 0 (corePoint (0,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage22,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage22,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage22,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage22,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLInsert23 : wuLStage22.insertVertex 0 (corePoint (0,0,3))=wuLStage23 := by
  apply congrArg (fun v : Fin 26 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 26))
  funext j
  change wuLStage22.insertVertex 0 (corePoint (0,0,3)) j=wuLStage23 j
  fin_cases j <;> simp [wuLStage22,wuLStage23,Polygon.insertVertex_apply]

end RicciVerification.Grushin.Wu
end
