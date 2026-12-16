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

def wuIStage0 : Polygon ThreeSpace 3 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,14),corePoint (20,-20,7)]⟩

def wuIStage1 : Polygon ThreeSpace 4 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuISubdivision1 : corePoint (0,0,11)=wuIStage0.edgePath ℝ 0 (11/14) := by
  ext j
  fin_cases j <;>
    norm_num [wuIStage0,corePoint,gridCoord,Polygon.edgePath,AffineMap.lineMap_apply,finRotate_apply]

theorem wuIInsert1 : wuIStage0.insertVertex 0 (corePoint (0,0,11))=wuIStage1 := by
  apply congrArg (fun v : Fin 4 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 4))
  funext j
  change wuIStage0.insertVertex 0 (corePoint (0,0,11)) j=wuIStage1 j
  fin_cases j <;> simp [wuIStage0,wuIStage1,Polygon.insertVertex_apply]

def wuIStage2 : Polygon ThreeSpace 5 :=
  ⟨![corePoint (0,0,0),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta2 : wuIStage1.IsDeltaMove ℝ 0 (corePoint (0,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage1,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage1,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage1,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage1,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert2 : wuIStage1.insertVertex 0 (corePoint (0,2,11))=wuIStage2 := by
  apply congrArg (fun v : Fin 5 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 5))
  funext j
  change wuIStage1.insertVertex 0 (corePoint (0,2,11)) j=wuIStage2 j
  fin_cases j <;> simp [wuIStage1,wuIStage2,Polygon.insertVertex_apply]

def wuIStage3 : Polygon ThreeSpace 6 :=
  ⟨![corePoint (0,0,0),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta3 : wuIStage2.IsDeltaMove ℝ 0 (corePoint (-4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage2,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage2,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage2,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage2,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert3 : wuIStage2.insertVertex 0 (corePoint (-4,2,11))=wuIStage3 := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuIStage2.insertVertex 0 (corePoint (-4,2,11)) j=wuIStage3 j
  fin_cases j <;> simp [wuIStage2,wuIStage3,Polygon.insertVertex_apply]

def wuIStage4 : Polygon ThreeSpace 7 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta4 : wuIStage3.IsDeltaMove ℝ 0 (corePoint (-4,-4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage3,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage3,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage3,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage3,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert4 : wuIStage3.insertVertex 0 (corePoint (-4,-4,11))=wuIStage4 := by
  apply congrArg (fun v : Fin 7 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 7))
  funext j
  change wuIStage3.insertVertex 0 (corePoint (-4,-4,11)) j=wuIStage4 j
  fin_cases j <;> simp [wuIStage3,wuIStage4,Polygon.insertVertex_apply]

def wuIStage5 : Polygon ThreeSpace 8 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta5 : wuIStage4.IsDeltaMove ℝ 0 (corePoint (4,-4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage4,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage4,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage4,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage4,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert5 : wuIStage4.insertVertex 0 (corePoint (4,-4,11))=wuIStage5 := by
  apply congrArg (fun v : Fin 8 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 8))
  funext j
  change wuIStage4.insertVertex 0 (corePoint (4,-4,11)) j=wuIStage5 j
  fin_cases j <;> simp [wuIStage4,wuIStage5,Polygon.insertVertex_apply]

def wuIStage6 : Polygon ThreeSpace 9 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta6 : wuIStage5.IsDeltaMove ℝ 0 (corePoint (4,0,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage5,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage5,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage5,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage5,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert6 : wuIStage5.insertVertex 0 (corePoint (4,0,11))=wuIStage6 := by
  apply congrArg (fun v : Fin 9 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 9))
  funext j
  change wuIStage5.insertVertex 0 (corePoint (4,0,11)) j=wuIStage6 j
  fin_cases j <;> simp [wuIStage5,wuIStage6,Polygon.insertVertex_apply]

def wuIStage7 : Polygon ThreeSpace 10 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta7 : wuIStage6.IsDeltaMove ℝ 0 (corePoint (4,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage6,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage6,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage6,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage6,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert7 : wuIStage6.insertVertex 0 (corePoint (4,0,9))=wuIStage7 := by
  apply congrArg (fun v : Fin 10 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 10))
  funext j
  change wuIStage6.insertVertex 0 (corePoint (4,0,9)) j=wuIStage7 j
  fin_cases j <;> simp [wuIStage6,wuIStage7,Polygon.insertVertex_apply]

def wuIStage8 : Polygon ThreeSpace 11 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta8 : wuIStage7.IsDeltaMove ℝ 0 (corePoint (4,-4,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage7,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage7,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage7,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage7,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert8 : wuIStage7.insertVertex 0 (corePoint (4,-4,9))=wuIStage8 := by
  apply congrArg (fun v : Fin 11 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 11))
  funext j
  change wuIStage7.insertVertex 0 (corePoint (4,-4,9)) j=wuIStage8 j
  fin_cases j <;> simp [wuIStage7,wuIStage8,Polygon.insertVertex_apply]

def wuIStage9 : Polygon ThreeSpace 12 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta9 : wuIStage8.IsDeltaMove ℝ 0 (corePoint (-4,-4,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage8,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage8,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage8,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage8,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert9 : wuIStage8.insertVertex 0 (corePoint (-4,-4,9))=wuIStage9 := by
  apply congrArg (fun v : Fin 12 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 12))
  funext j
  change wuIStage8.insertVertex 0 (corePoint (-4,-4,9)) j=wuIStage9 j
  fin_cases j <;> simp [wuIStage8,wuIStage9,Polygon.insertVertex_apply]

def wuIStage10 : Polygon ThreeSpace 13 :=
  ⟨![corePoint (0,0,0),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta10 : wuIStage9.IsDeltaMove ℝ 0 (corePoint (-4,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage9,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage9,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage9,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage9,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert10 : wuIStage9.insertVertex 0 (corePoint (-4,0,9))=wuIStage10 := by
  apply congrArg (fun v : Fin 13 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 13))
  funext j
  change wuIStage9.insertVertex 0 (corePoint (-4,0,9)) j=wuIStage10 j
  fin_cases j <;> simp [wuIStage9,wuIStage10,Polygon.insertVertex_apply]

def wuIStage11 : Polygon ThreeSpace 14 :=
  ⟨![corePoint (0,0,0),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta11 : wuIStage10.IsDeltaMove ℝ 0 (corePoint (-2,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage10,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage10,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage10,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage10,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert11 : wuIStage10.insertVertex 0 (corePoint (-2,0,9))=wuIStage11 := by
  apply congrArg (fun v : Fin 14 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 14))
  funext j
  change wuIStage10.insertVertex 0 (corePoint (-2,0,9)) j=wuIStage11 j
  fin_cases j <;> simp [wuIStage10,wuIStage11,Polygon.insertVertex_apply]

def wuIStage12 : Polygon ThreeSpace 15 :=
  ⟨![corePoint (0,0,0),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta12 : wuIStage11.IsDeltaMove ℝ 0 (corePoint (-2,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage11,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage11,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage11,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage11,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert12 : wuIStage11.insertVertex 0 (corePoint (-2,0,7))=wuIStage12 := by
  apply congrArg (fun v : Fin 15 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 15))
  funext j
  change wuIStage11.insertVertex 0 (corePoint (-2,0,7)) j=wuIStage12 j
  fin_cases j <;> simp [wuIStage11,wuIStage12,Polygon.insertVertex_apply]

def wuIStage13 : Polygon ThreeSpace 16 :=
  ⟨![corePoint (0,0,0),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta13 : wuIStage12.IsDeltaMove ℝ 0 (corePoint (-2,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage12,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage12,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage12,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage12,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert13 : wuIStage12.insertVertex 0 (corePoint (-2,0,5))=wuIStage13 := by
  apply congrArg (fun v : Fin 16 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 16))
  funext j
  change wuIStage12.insertVertex 0 (corePoint (-2,0,5)) j=wuIStage13 j
  fin_cases j <;> simp [wuIStage12,wuIStage13,Polygon.insertVertex_apply]

def wuIStage14 : Polygon ThreeSpace 17 :=
  ⟨![corePoint (0,0,0),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta14 : wuIStage13.IsDeltaMove ℝ 0 (corePoint (-4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage13,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage13,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage13,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage13,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert14 : wuIStage13.insertVertex 0 (corePoint (-4,0,5))=wuIStage14 := by
  apply congrArg (fun v : Fin 17 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 17))
  funext j
  change wuIStage13.insertVertex 0 (corePoint (-4,0,5)) j=wuIStage14 j
  fin_cases j <;> simp [wuIStage13,wuIStage14,Polygon.insertVertex_apply]

def wuIStage15 : Polygon ThreeSpace 18 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta15 : wuIStage14.IsDeltaMove ℝ 0 (corePoint (-4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage14,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage14,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage14,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage14,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert15 : wuIStage14.insertVertex 0 (corePoint (-4,-4,5))=wuIStage15 := by
  apply congrArg (fun v : Fin 18 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 18))
  funext j
  change wuIStage14.insertVertex 0 (corePoint (-4,-4,5)) j=wuIStage15 j
  fin_cases j <;> simp [wuIStage14,wuIStage15,Polygon.insertVertex_apply]

def wuIStage16 : Polygon ThreeSpace 19 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta16 : wuIStage15.IsDeltaMove ℝ 0 (corePoint (4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage15,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage15,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage15,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage15,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert16 : wuIStage15.insertVertex 0 (corePoint (4,-4,5))=wuIStage16 := by
  apply congrArg (fun v : Fin 19 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 19))
  funext j
  change wuIStage15.insertVertex 0 (corePoint (4,-4,5)) j=wuIStage16 j
  fin_cases j <;> simp [wuIStage15,wuIStage16,Polygon.insertVertex_apply]

def wuIStage17 : Polygon ThreeSpace 20 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta17 : wuIStage16.IsDeltaMove ℝ 0 (corePoint (4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage16,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage16,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage16,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage16,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert17 : wuIStage16.insertVertex 0 (corePoint (4,0,5))=wuIStage17 := by
  apply congrArg (fun v : Fin 20 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 20))
  funext j
  change wuIStage16.insertVertex 0 (corePoint (4,0,5)) j=wuIStage17 j
  fin_cases j <;> simp [wuIStage16,wuIStage17,Polygon.insertVertex_apply]

def wuIStage18 : Polygon ThreeSpace 21 :=
  ⟨![corePoint (0,0,0),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta18 : wuIStage17.IsDeltaMove ℝ 0 (corePoint (4,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage17,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage17,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage17,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage17,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert18 : wuIStage17.insertVertex 0 (corePoint (4,0,3))=wuIStage18 := by
  apply congrArg (fun v : Fin 21 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 21))
  funext j
  change wuIStage17.insertVertex 0 (corePoint (4,0,3)) j=wuIStage18 j
  fin_cases j <;> simp [wuIStage17,wuIStage18,Polygon.insertVertex_apply]

def wuIStage19 : Polygon ThreeSpace 22 :=
  ⟨![corePoint (0,0,0),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta19 : wuIStage18.IsDeltaMove ℝ 0 (corePoint (4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage18,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage18,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage18,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage18,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert19 : wuIStage18.insertVertex 0 (corePoint (4,-4,3))=wuIStage19 := by
  apply congrArg (fun v : Fin 22 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 22))
  funext j
  change wuIStage18.insertVertex 0 (corePoint (4,-4,3)) j=wuIStage19 j
  fin_cases j <;> simp [wuIStage18,wuIStage19,Polygon.insertVertex_apply]

def wuIStage20 : Polygon ThreeSpace 23 :=
  ⟨![corePoint (0,0,0),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta20 : wuIStage19.IsDeltaMove ℝ 0 (corePoint (-4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage19,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage19,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage19,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage19,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert20 : wuIStage19.insertVertex 0 (corePoint (-4,-4,3))=wuIStage20 := by
  apply congrArg (fun v : Fin 23 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 23))
  funext j
  change wuIStage19.insertVertex 0 (corePoint (-4,-4,3)) j=wuIStage20 j
  fin_cases j <;> simp [wuIStage19,wuIStage20,Polygon.insertVertex_apply]

def wuIStage21 : Polygon ThreeSpace 24 :=
  ⟨![corePoint (0,0,0),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta21 : wuIStage20.IsDeltaMove ℝ 0 (corePoint (-4,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage20,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage20,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage20,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage20,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert21 : wuIStage20.insertVertex 0 (corePoint (-4,2,3))=wuIStage21 := by
  apply congrArg (fun v : Fin 24 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 24))
  funext j
  change wuIStage20.insertVertex 0 (corePoint (-4,2,3)) j=wuIStage21 j
  fin_cases j <;> simp [wuIStage20,wuIStage21,Polygon.insertVertex_apply]

def wuIStage22 : Polygon ThreeSpace 25 :=
  ⟨![corePoint (0,0,0),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta22 : wuIStage21.IsDeltaMove ℝ 0 (corePoint (0,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage21,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage21,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage21,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage21,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert22 : wuIStage21.insertVertex 0 (corePoint (0,2,3))=wuIStage22 := by
  apply congrArg (fun v : Fin 25 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 25))
  funext j
  change wuIStage21.insertVertex 0 (corePoint (0,2,3)) j=wuIStage22 j
  fin_cases j <;> simp [wuIStage21,wuIStage22,Polygon.insertVertex_apply]

def wuIStage23 : Polygon ThreeSpace 26 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuIDelta23 : wuIStage22.IsDeltaMove ℝ 0 (corePoint (0,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuIStage22,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuIStage22,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuIStage22,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuIStage22,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuIInsert23 : wuIStage22.insertVertex 0 (corePoint (0,0,3))=wuIStage23 := by
  apply congrArg (fun v : Fin 26 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 26))
  funext j
  change wuIStage22.insertVertex 0 (corePoint (0,0,3)) j=wuIStage23 j
  fin_cases j <;> simp [wuIStage22,wuIStage23,Polygon.insertVertex_apply]

end RicciVerification.Grushin.Wu
end
