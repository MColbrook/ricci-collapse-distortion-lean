module

public import RicciVerification.GrushinCoreBox

/-! Relative source-core finite move certificates preserving both stubs. Generated coordinate goals
from rational proposals; every affine and intersection claim is proved
by ordinary Lean linear arithmetic. No external solver is trusted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
namespace RicciVerification.Grushin.Wu

def wuRelativeIStage0 : Polygon ThreeSpace 5 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

def wuRelativeIStage1 : Polygon ThreeSpace 6 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta1 : wuRelativeIStage0.IsDeltaMove ℝ 1 (corePoint (0,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage0,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage0,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage0,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage0,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert1 : wuRelativeIStage0.insertVertex 1 (corePoint (0,2,11))=wuRelativeIStage1 := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuRelativeIStage0.insertVertex 1 (corePoint (0,2,11)) j=wuRelativeIStage1 j
  fin_cases j <;> simp [wuRelativeIStage0,wuRelativeIStage1,Polygon.insertVertex_apply]

theorem wuRelativeIBox1 : wuRelativeIStage0 1∈coreOpenBox ∧
    wuRelativeIStage0 (finRotate 5 1)∈coreOpenBox ∧
    corePoint (0,2,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage0,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage2 : Polygon ThreeSpace 7 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta2 : wuRelativeIStage1.IsDeltaMove ℝ 1 (corePoint (-4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage1,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage1,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage1,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage1,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert2 : wuRelativeIStage1.insertVertex 1 (corePoint (-4,2,11))=wuRelativeIStage2 := by
  apply congrArg (fun v : Fin 7 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 7))
  funext j
  change wuRelativeIStage1.insertVertex 1 (corePoint (-4,2,11)) j=wuRelativeIStage2 j
  fin_cases j <;> simp [wuRelativeIStage1,wuRelativeIStage2,Polygon.insertVertex_apply]

theorem wuRelativeIBox2 : wuRelativeIStage1 1∈coreOpenBox ∧
    wuRelativeIStage1 (finRotate 6 1)∈coreOpenBox ∧
    corePoint (-4,2,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage1,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage3 : Polygon ThreeSpace 8 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta3 : wuRelativeIStage2.IsDeltaMove ℝ 1 (corePoint (-4,-4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage2,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage2,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage2,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage2,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert3 : wuRelativeIStage2.insertVertex 1 (corePoint (-4,-4,11))=wuRelativeIStage3 := by
  apply congrArg (fun v : Fin 8 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 8))
  funext j
  change wuRelativeIStage2.insertVertex 1 (corePoint (-4,-4,11)) j=wuRelativeIStage3 j
  fin_cases j <;> simp [wuRelativeIStage2,wuRelativeIStage3,Polygon.insertVertex_apply]

theorem wuRelativeIBox3 : wuRelativeIStage2 1∈coreOpenBox ∧
    wuRelativeIStage2 (finRotate 7 1)∈coreOpenBox ∧
    corePoint (-4,-4,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage2,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage4 : Polygon ThreeSpace 9 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta4 : wuRelativeIStage3.IsDeltaMove ℝ 1 (corePoint (4,-4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage3,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage3,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage3,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage3,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert4 : wuRelativeIStage3.insertVertex 1 (corePoint (4,-4,11))=wuRelativeIStage4 := by
  apply congrArg (fun v : Fin 9 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 9))
  funext j
  change wuRelativeIStage3.insertVertex 1 (corePoint (4,-4,11)) j=wuRelativeIStage4 j
  fin_cases j <;> simp [wuRelativeIStage3,wuRelativeIStage4,Polygon.insertVertex_apply]

theorem wuRelativeIBox4 : wuRelativeIStage3 1∈coreOpenBox ∧
    wuRelativeIStage3 (finRotate 8 1)∈coreOpenBox ∧
    corePoint (4,-4,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage3,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage5 : Polygon ThreeSpace 10 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta5 : wuRelativeIStage4.IsDeltaMove ℝ 1 (corePoint (4,0,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage4,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage4,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage4,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage4,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert5 : wuRelativeIStage4.insertVertex 1 (corePoint (4,0,11))=wuRelativeIStage5 := by
  apply congrArg (fun v : Fin 10 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 10))
  funext j
  change wuRelativeIStage4.insertVertex 1 (corePoint (4,0,11)) j=wuRelativeIStage5 j
  fin_cases j <;> simp [wuRelativeIStage4,wuRelativeIStage5,Polygon.insertVertex_apply]

theorem wuRelativeIBox5 : wuRelativeIStage4 1∈coreOpenBox ∧
    wuRelativeIStage4 (finRotate 9 1)∈coreOpenBox ∧
    corePoint (4,0,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage4,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage6 : Polygon ThreeSpace 11 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta6 : wuRelativeIStage5.IsDeltaMove ℝ 1 (corePoint (4,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage5,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage5,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage5,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage5,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert6 : wuRelativeIStage5.insertVertex 1 (corePoint (4,0,9))=wuRelativeIStage6 := by
  apply congrArg (fun v : Fin 11 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 11))
  funext j
  change wuRelativeIStage5.insertVertex 1 (corePoint (4,0,9)) j=wuRelativeIStage6 j
  fin_cases j <;> simp [wuRelativeIStage5,wuRelativeIStage6,Polygon.insertVertex_apply]

theorem wuRelativeIBox6 : wuRelativeIStage5 1∈coreOpenBox ∧
    wuRelativeIStage5 (finRotate 10 1)∈coreOpenBox ∧
    corePoint (4,0,9)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage5,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage7 : Polygon ThreeSpace 12 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta7 : wuRelativeIStage6.IsDeltaMove ℝ 1 (corePoint (4,-4,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage6,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage6,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage6,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage6,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert7 : wuRelativeIStage6.insertVertex 1 (corePoint (4,-4,9))=wuRelativeIStage7 := by
  apply congrArg (fun v : Fin 12 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 12))
  funext j
  change wuRelativeIStage6.insertVertex 1 (corePoint (4,-4,9)) j=wuRelativeIStage7 j
  fin_cases j <;> simp [wuRelativeIStage6,wuRelativeIStage7,Polygon.insertVertex_apply]

theorem wuRelativeIBox7 : wuRelativeIStage6 1∈coreOpenBox ∧
    wuRelativeIStage6 (finRotate 11 1)∈coreOpenBox ∧
    corePoint (4,-4,9)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage6,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage8 : Polygon ThreeSpace 13 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta8 : wuRelativeIStage7.IsDeltaMove ℝ 1 (corePoint (-4,-4,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage7,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage7,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage7,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage7,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert8 : wuRelativeIStage7.insertVertex 1 (corePoint (-4,-4,9))=wuRelativeIStage8 := by
  apply congrArg (fun v : Fin 13 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 13))
  funext j
  change wuRelativeIStage7.insertVertex 1 (corePoint (-4,-4,9)) j=wuRelativeIStage8 j
  fin_cases j <;> simp [wuRelativeIStage7,wuRelativeIStage8,Polygon.insertVertex_apply]

theorem wuRelativeIBox8 : wuRelativeIStage7 1∈coreOpenBox ∧
    wuRelativeIStage7 (finRotate 12 1)∈coreOpenBox ∧
    corePoint (-4,-4,9)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage7,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage9 : Polygon ThreeSpace 14 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta9 : wuRelativeIStage8.IsDeltaMove ℝ 1 (corePoint (-4,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage8,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage8,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage8,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage8,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert9 : wuRelativeIStage8.insertVertex 1 (corePoint (-4,0,9))=wuRelativeIStage9 := by
  apply congrArg (fun v : Fin 14 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 14))
  funext j
  change wuRelativeIStage8.insertVertex 1 (corePoint (-4,0,9)) j=wuRelativeIStage9 j
  fin_cases j <;> simp [wuRelativeIStage8,wuRelativeIStage9,Polygon.insertVertex_apply]

theorem wuRelativeIBox9 : wuRelativeIStage8 1∈coreOpenBox ∧
    wuRelativeIStage8 (finRotate 13 1)∈coreOpenBox ∧
    corePoint (-4,0,9)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage8,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage10 : Polygon ThreeSpace 15 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta10 : wuRelativeIStage9.IsDeltaMove ℝ 1 (corePoint (-2,0,9)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage9,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage9,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage9,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage9,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert10 : wuRelativeIStage9.insertVertex 1 (corePoint (-2,0,9))=wuRelativeIStage10 := by
  apply congrArg (fun v : Fin 15 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 15))
  funext j
  change wuRelativeIStage9.insertVertex 1 (corePoint (-2,0,9)) j=wuRelativeIStage10 j
  fin_cases j <;> simp [wuRelativeIStage9,wuRelativeIStage10,Polygon.insertVertex_apply]

theorem wuRelativeIBox10 : wuRelativeIStage9 1∈coreOpenBox ∧
    wuRelativeIStage9 (finRotate 14 1)∈coreOpenBox ∧
    corePoint (-2,0,9)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage9,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage11 : Polygon ThreeSpace 16 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta11 : wuRelativeIStage10.IsDeltaMove ℝ 1 (corePoint (-2,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage10,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage10,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage10,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage10,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert11 : wuRelativeIStage10.insertVertex 1 (corePoint (-2,0,7))=wuRelativeIStage11 := by
  apply congrArg (fun v : Fin 16 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 16))
  funext j
  change wuRelativeIStage10.insertVertex 1 (corePoint (-2,0,7)) j=wuRelativeIStage11 j
  fin_cases j <;> simp [wuRelativeIStage10,wuRelativeIStage11,Polygon.insertVertex_apply]

theorem wuRelativeIBox11 : wuRelativeIStage10 1∈coreOpenBox ∧
    wuRelativeIStage10 (finRotate 15 1)∈coreOpenBox ∧
    corePoint (-2,0,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage10,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage12 : Polygon ThreeSpace 17 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta12 : wuRelativeIStage11.IsDeltaMove ℝ 1 (corePoint (-2,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage11,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage11,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage11,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage11,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert12 : wuRelativeIStage11.insertVertex 1 (corePoint (-2,0,5))=wuRelativeIStage12 := by
  apply congrArg (fun v : Fin 17 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 17))
  funext j
  change wuRelativeIStage11.insertVertex 1 (corePoint (-2,0,5)) j=wuRelativeIStage12 j
  fin_cases j <;> simp [wuRelativeIStage11,wuRelativeIStage12,Polygon.insertVertex_apply]

theorem wuRelativeIBox12 : wuRelativeIStage11 1∈coreOpenBox ∧
    wuRelativeIStage11 (finRotate 16 1)∈coreOpenBox ∧
    corePoint (-2,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage11,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage13 : Polygon ThreeSpace 18 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta13 : wuRelativeIStage12.IsDeltaMove ℝ 1 (corePoint (-4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage12,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage12,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage12,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage12,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert13 : wuRelativeIStage12.insertVertex 1 (corePoint (-4,0,5))=wuRelativeIStage13 := by
  apply congrArg (fun v : Fin 18 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 18))
  funext j
  change wuRelativeIStage12.insertVertex 1 (corePoint (-4,0,5)) j=wuRelativeIStage13 j
  fin_cases j <;> simp [wuRelativeIStage12,wuRelativeIStage13,Polygon.insertVertex_apply]

theorem wuRelativeIBox13 : wuRelativeIStage12 1∈coreOpenBox ∧
    wuRelativeIStage12 (finRotate 17 1)∈coreOpenBox ∧
    corePoint (-4,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage12,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage14 : Polygon ThreeSpace 19 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta14 : wuRelativeIStage13.IsDeltaMove ℝ 1 (corePoint (-4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage13,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage13,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage13,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage13,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert14 : wuRelativeIStage13.insertVertex 1 (corePoint (-4,-4,5))=wuRelativeIStage14 := by
  apply congrArg (fun v : Fin 19 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 19))
  funext j
  change wuRelativeIStage13.insertVertex 1 (corePoint (-4,-4,5)) j=wuRelativeIStage14 j
  fin_cases j <;> simp [wuRelativeIStage13,wuRelativeIStage14,Polygon.insertVertex_apply]

theorem wuRelativeIBox14 : wuRelativeIStage13 1∈coreOpenBox ∧
    wuRelativeIStage13 (finRotate 18 1)∈coreOpenBox ∧
    corePoint (-4,-4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage13,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage15 : Polygon ThreeSpace 20 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta15 : wuRelativeIStage14.IsDeltaMove ℝ 1 (corePoint (4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage14,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage14,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage14,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage14,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert15 : wuRelativeIStage14.insertVertex 1 (corePoint (4,-4,5))=wuRelativeIStage15 := by
  apply congrArg (fun v : Fin 20 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 20))
  funext j
  change wuRelativeIStage14.insertVertex 1 (corePoint (4,-4,5)) j=wuRelativeIStage15 j
  fin_cases j <;> simp [wuRelativeIStage14,wuRelativeIStage15,Polygon.insertVertex_apply]

theorem wuRelativeIBox15 : wuRelativeIStage14 1∈coreOpenBox ∧
    wuRelativeIStage14 (finRotate 19 1)∈coreOpenBox ∧
    corePoint (4,-4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage14,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage16 : Polygon ThreeSpace 21 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta16 : wuRelativeIStage15.IsDeltaMove ℝ 1 (corePoint (4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage15,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage15,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage15,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage15,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert16 : wuRelativeIStage15.insertVertex 1 (corePoint (4,0,5))=wuRelativeIStage16 := by
  apply congrArg (fun v : Fin 21 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 21))
  funext j
  change wuRelativeIStage15.insertVertex 1 (corePoint (4,0,5)) j=wuRelativeIStage16 j
  fin_cases j <;> simp [wuRelativeIStage15,wuRelativeIStage16,Polygon.insertVertex_apply]

theorem wuRelativeIBox16 : wuRelativeIStage15 1∈coreOpenBox ∧
    wuRelativeIStage15 (finRotate 20 1)∈coreOpenBox ∧
    corePoint (4,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage15,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage17 : Polygon ThreeSpace 22 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta17 : wuRelativeIStage16.IsDeltaMove ℝ 1 (corePoint (4,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage16,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage16,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage16,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage16,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert17 : wuRelativeIStage16.insertVertex 1 (corePoint (4,0,3))=wuRelativeIStage17 := by
  apply congrArg (fun v : Fin 22 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 22))
  funext j
  change wuRelativeIStage16.insertVertex 1 (corePoint (4,0,3)) j=wuRelativeIStage17 j
  fin_cases j <;> simp [wuRelativeIStage16,wuRelativeIStage17,Polygon.insertVertex_apply]

theorem wuRelativeIBox17 : wuRelativeIStage16 1∈coreOpenBox ∧
    wuRelativeIStage16 (finRotate 21 1)∈coreOpenBox ∧
    corePoint (4,0,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage16,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage18 : Polygon ThreeSpace 23 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta18 : wuRelativeIStage17.IsDeltaMove ℝ 1 (corePoint (4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage17,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage17,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage17,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage17,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert18 : wuRelativeIStage17.insertVertex 1 (corePoint (4,-4,3))=wuRelativeIStage18 := by
  apply congrArg (fun v : Fin 23 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 23))
  funext j
  change wuRelativeIStage17.insertVertex 1 (corePoint (4,-4,3)) j=wuRelativeIStage18 j
  fin_cases j <;> simp [wuRelativeIStage17,wuRelativeIStage18,Polygon.insertVertex_apply]

theorem wuRelativeIBox18 : wuRelativeIStage17 1∈coreOpenBox ∧
    wuRelativeIStage17 (finRotate 22 1)∈coreOpenBox ∧
    corePoint (4,-4,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage17,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage19 : Polygon ThreeSpace 24 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta19 : wuRelativeIStage18.IsDeltaMove ℝ 1 (corePoint (-4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage18,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage18,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage18,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage18,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert19 : wuRelativeIStage18.insertVertex 1 (corePoint (-4,-4,3))=wuRelativeIStage19 := by
  apply congrArg (fun v : Fin 24 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 24))
  funext j
  change wuRelativeIStage18.insertVertex 1 (corePoint (-4,-4,3)) j=wuRelativeIStage19 j
  fin_cases j <;> simp [wuRelativeIStage18,wuRelativeIStage19,Polygon.insertVertex_apply]

theorem wuRelativeIBox19 : wuRelativeIStage18 1∈coreOpenBox ∧
    wuRelativeIStage18 (finRotate 23 1)∈coreOpenBox ∧
    corePoint (-4,-4,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage18,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage20 : Polygon ThreeSpace 25 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta20 : wuRelativeIStage19.IsDeltaMove ℝ 1 (corePoint (-4,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage19,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage19,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage19,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage19,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert20 : wuRelativeIStage19.insertVertex 1 (corePoint (-4,2,3))=wuRelativeIStage20 := by
  apply congrArg (fun v : Fin 25 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 25))
  funext j
  change wuRelativeIStage19.insertVertex 1 (corePoint (-4,2,3)) j=wuRelativeIStage20 j
  fin_cases j <;> simp [wuRelativeIStage19,wuRelativeIStage20,Polygon.insertVertex_apply]

theorem wuRelativeIBox20 : wuRelativeIStage19 1∈coreOpenBox ∧
    wuRelativeIStage19 (finRotate 24 1)∈coreOpenBox ∧
    corePoint (-4,2,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage19,corePoint,gridCoord,finRotate_apply]

def wuRelativeIStage21 : Polygon ThreeSpace 26 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,0,9),corePoint (-4,0,9),corePoint (-4,-4,9),corePoint (4,-4,9),corePoint (4,0,9),corePoint (4,0,11),corePoint (4,-4,11),corePoint (-4,-4,11),corePoint (-4,2,11),corePoint (0,2,11),corePoint (0,0,11),corePoint (0,0,14),corePoint (20,-20,7)]⟩

theorem wuRelativeIDelta21 : wuRelativeIStage20.IsDeltaMove ℝ 1 (corePoint (0,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeIStage20,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeIStage20,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeIStage20,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeIStage20,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeIInsert21 : wuRelativeIStage20.insertVertex 1 (corePoint (0,2,3))=wuRelativeIStage21 := by
  apply congrArg (fun v : Fin 26 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 26))
  funext j
  change wuRelativeIStage20.insertVertex 1 (corePoint (0,2,3)) j=wuRelativeIStage21 j
  fin_cases j <;> simp [wuRelativeIStage20,wuRelativeIStage21,Polygon.insertVertex_apply]

theorem wuRelativeIBox21 : wuRelativeIStage20 1∈coreOpenBox ∧
    wuRelativeIStage20 (finRotate 25 1)∈coreOpenBox ∧
    corePoint (0,2,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeIStage20,corePoint,gridCoord,finRotate_apply]

end RicciVerification.Grushin.Wu
end
