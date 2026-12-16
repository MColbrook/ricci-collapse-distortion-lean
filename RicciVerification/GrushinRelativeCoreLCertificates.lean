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

def wuRelativeLStage0 : Polygon ThreeSpace 5 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

def wuRelativeLStage1 : Polygon ThreeSpace 6 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta1 : wuRelativeLStage0.IsDeltaMove ℝ 1 (corePoint (0,4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert1 : wuRelativeLStage0.insertVertex 1 (corePoint (0,4,5))=wuRelativeLStage1 := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuRelativeLStage0.insertVertex 1 (corePoint (0,4,5)) j=wuRelativeLStage1 j
  fin_cases j <;> simp [wuRelativeLStage0,wuRelativeLStage1,Polygon.insertVertex_apply]

theorem wuRelativeLBox1 : wuRelativeLStage0 1∈coreOpenBox ∧
    wuRelativeLStage0 (finRotate 5 1)∈coreOpenBox ∧
    corePoint (0,4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage0,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage2 : Polygon ThreeSpace 7 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta2 : wuRelativeLStage1.IsDeltaMove ℝ 1 (corePoint (-4,4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage1,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage1,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage1,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage1,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert2 : wuRelativeLStage1.insertVertex 1 (corePoint (-4,4,5))=wuRelativeLStage2 := by
  apply congrArg (fun v : Fin 7 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 7))
  funext j
  change wuRelativeLStage1.insertVertex 1 (corePoint (-4,4,5)) j=wuRelativeLStage2 j
  fin_cases j <;> simp [wuRelativeLStage1,wuRelativeLStage2,Polygon.insertVertex_apply]

theorem wuRelativeLBox2 : wuRelativeLStage1 1∈coreOpenBox ∧
    wuRelativeLStage1 (finRotate 6 1)∈coreOpenBox ∧
    corePoint (-4,4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage1,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage3 : Polygon ThreeSpace 8 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta3 : wuRelativeLStage2.IsDeltaMove ℝ 1 (corePoint (-4,4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage2,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage2,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage2,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage2,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert3 : wuRelativeLStage2.insertVertex 1 (corePoint (-4,4,11))=wuRelativeLStage3 := by
  apply congrArg (fun v : Fin 8 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 8))
  funext j
  change wuRelativeLStage2.insertVertex 1 (corePoint (-4,4,11)) j=wuRelativeLStage3 j
  fin_cases j <;> simp [wuRelativeLStage2,wuRelativeLStage3,Polygon.insertVertex_apply]

theorem wuRelativeLBox3 : wuRelativeLStage2 1∈coreOpenBox ∧
    wuRelativeLStage2 (finRotate 7 1)∈coreOpenBox ∧
    corePoint (-4,4,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage2,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage4 : Polygon ThreeSpace 9 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta4 : wuRelativeLStage3.IsDeltaMove ℝ 1 (corePoint (4,4,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage3,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage3,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage3,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage3,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert4 : wuRelativeLStage3.insertVertex 1 (corePoint (4,4,11))=wuRelativeLStage4 := by
  apply congrArg (fun v : Fin 9 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 9))
  funext j
  change wuRelativeLStage3.insertVertex 1 (corePoint (4,4,11)) j=wuRelativeLStage4 j
  fin_cases j <;> simp [wuRelativeLStage3,wuRelativeLStage4,Polygon.insertVertex_apply]

theorem wuRelativeLBox4 : wuRelativeLStage3 1∈coreOpenBox ∧
    wuRelativeLStage3 (finRotate 8 1)∈coreOpenBox ∧
    corePoint (4,4,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage3,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage5 : Polygon ThreeSpace 10 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,2,11),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta5 : wuRelativeLStage4.IsDeltaMove ℝ 1 (corePoint (4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage4,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage4,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage4,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage4,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert5 : wuRelativeLStage4.insertVertex 1 (corePoint (4,2,11))=wuRelativeLStage5 := by
  apply congrArg (fun v : Fin 10 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 10))
  funext j
  change wuRelativeLStage4.insertVertex 1 (corePoint (4,2,11)) j=wuRelativeLStage5 j
  fin_cases j <;> simp [wuRelativeLStage4,wuRelativeLStage5,Polygon.insertVertex_apply]

theorem wuRelativeLBox5 : wuRelativeLStage4 1∈coreOpenBox ∧
    wuRelativeLStage4 (finRotate 9 1)∈coreOpenBox ∧
    corePoint (4,2,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage4,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage6 : Polygon ThreeSpace 11 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,2,11),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta6 : wuRelativeLStage5.IsDeltaMove ℝ 2 (corePoint (4,4,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage5,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage5,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage5,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage5,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert6 : wuRelativeLStage5.insertVertex 2 (corePoint (4,4,7))=wuRelativeLStage6 := by
  apply congrArg (fun v : Fin 11 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 11))
  funext j
  change wuRelativeLStage5.insertVertex 2 (corePoint (4,4,7)) j=wuRelativeLStage6 j
  fin_cases j <;> simp [wuRelativeLStage5,wuRelativeLStage6,Polygon.insertVertex_apply]

theorem wuRelativeLBox6 : wuRelativeLStage5 2∈coreOpenBox ∧
    wuRelativeLStage5 (finRotate 10 2)∈coreOpenBox ∧
    corePoint (4,4,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage5,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage7 : Polygon ThreeSpace 12 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta7 : wuRelativeLStage6.IsDeltaMove ℝ 2 (corePoint (4,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage6,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage6,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage6,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage6,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert7 : wuRelativeLStage6.insertVertex 2 (corePoint (4,2,7))=wuRelativeLStage7 := by
  apply congrArg (fun v : Fin 12 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 12))
  funext j
  change wuRelativeLStage6.insertVertex 2 (corePoint (4,2,7)) j=wuRelativeLStage7 j
  fin_cases j <;> simp [wuRelativeLStage6,wuRelativeLStage7,Polygon.insertVertex_apply]

theorem wuRelativeLBox7 : wuRelativeLStage6 2∈coreOpenBox ∧
    wuRelativeLStage6 (finRotate 11 2)∈coreOpenBox ∧
    corePoint (4,2,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage6,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage8 : Polygon ThreeSpace 13 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta8 : wuRelativeLStage7.IsDeltaMove ℝ 1 (corePoint (-4,2,11)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage7,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage7,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage7,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage7,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert8 : wuRelativeLStage7.insertVertex 1 (corePoint (-4,2,11))=wuRelativeLStage8 := by
  apply congrArg (fun v : Fin 13 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 13))
  funext j
  change wuRelativeLStage7.insertVertex 1 (corePoint (-4,2,11)) j=wuRelativeLStage8 j
  fin_cases j <;> simp [wuRelativeLStage7,wuRelativeLStage8,Polygon.insertVertex_apply]

theorem wuRelativeLBox8 : wuRelativeLStage7 1∈coreOpenBox ∧
    wuRelativeLStage7 (finRotate 12 1)∈coreOpenBox ∧
    corePoint (-4,2,11)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage7,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage9 : Polygon ThreeSpace 14 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta9 : wuRelativeLStage8.IsDeltaMove ℝ 1 (corePoint (-4,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage8,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage8,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage8,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage8,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert9 : wuRelativeLStage8.insertVertex 1 (corePoint (-4,2,7))=wuRelativeLStage9 := by
  apply congrArg (fun v : Fin 14 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 14))
  funext j
  change wuRelativeLStage8.insertVertex 1 (corePoint (-4,2,7)) j=wuRelativeLStage9 j
  fin_cases j <;> simp [wuRelativeLStage8,wuRelativeLStage9,Polygon.insertVertex_apply]

theorem wuRelativeLBox9 : wuRelativeLStage8 1∈coreOpenBox ∧
    wuRelativeLStage8 (finRotate 13 1)∈coreOpenBox ∧
    corePoint (-4,2,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage8,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage10 : Polygon ThreeSpace 15 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta10 : wuRelativeLStage9.IsDeltaMove ℝ 1 (corePoint (-2,2,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage9,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage9,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage9,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage9,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert10 : wuRelativeLStage9.insertVertex 1 (corePoint (-2,2,7))=wuRelativeLStage10 := by
  apply congrArg (fun v : Fin 15 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 15))
  funext j
  change wuRelativeLStage9.insertVertex 1 (corePoint (-2,2,7)) j=wuRelativeLStage10 j
  fin_cases j <;> simp [wuRelativeLStage9,wuRelativeLStage10,Polygon.insertVertex_apply]

theorem wuRelativeLBox10 : wuRelativeLStage9 1∈coreOpenBox ∧
    wuRelativeLStage9 (finRotate 14 1)∈coreOpenBox ∧
    corePoint (-2,2,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage9,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage11 : Polygon ThreeSpace 16 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta11 : wuRelativeLStage10.IsDeltaMove ℝ 1 (corePoint (-2,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage10,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage10,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage10,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage10,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert11 : wuRelativeLStage10.insertVertex 1 (corePoint (-2,0,7))=wuRelativeLStage11 := by
  apply congrArg (fun v : Fin 16 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 16))
  funext j
  change wuRelativeLStage10.insertVertex 1 (corePoint (-2,0,7)) j=wuRelativeLStage11 j
  fin_cases j <;> simp [wuRelativeLStage10,wuRelativeLStage11,Polygon.insertVertex_apply]

theorem wuRelativeLBox11 : wuRelativeLStage10 1∈coreOpenBox ∧
    wuRelativeLStage10 (finRotate 15 1)∈coreOpenBox ∧
    corePoint (-2,0,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage10,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage12 : Polygon ThreeSpace 17 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta12 : wuRelativeLStage11.IsDeltaMove ℝ 1 (corePoint (-2,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage11,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage11,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage11,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage11,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert12 : wuRelativeLStage11.insertVertex 1 (corePoint (-2,0,5))=wuRelativeLStage12 := by
  apply congrArg (fun v : Fin 17 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 17))
  funext j
  change wuRelativeLStage11.insertVertex 1 (corePoint (-2,0,5)) j=wuRelativeLStage12 j
  fin_cases j <;> simp [wuRelativeLStage11,wuRelativeLStage12,Polygon.insertVertex_apply]

theorem wuRelativeLBox12 : wuRelativeLStage11 1∈coreOpenBox ∧
    wuRelativeLStage11 (finRotate 16 1)∈coreOpenBox ∧
    corePoint (-2,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage11,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage13 : Polygon ThreeSpace 18 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta13 : wuRelativeLStage12.IsDeltaMove ℝ 1 (corePoint (-4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage12,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage12,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage12,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage12,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert13 : wuRelativeLStage12.insertVertex 1 (corePoint (-4,0,5))=wuRelativeLStage13 := by
  apply congrArg (fun v : Fin 18 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 18))
  funext j
  change wuRelativeLStage12.insertVertex 1 (corePoint (-4,0,5)) j=wuRelativeLStage13 j
  fin_cases j <;> simp [wuRelativeLStage12,wuRelativeLStage13,Polygon.insertVertex_apply]

theorem wuRelativeLBox13 : wuRelativeLStage12 1∈coreOpenBox ∧
    wuRelativeLStage12 (finRotate 17 1)∈coreOpenBox ∧
    corePoint (-4,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage12,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage14 : Polygon ThreeSpace 19 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta14 : wuRelativeLStage13.IsDeltaMove ℝ 1 (corePoint (-4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage13,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage13,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage13,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage13,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert14 : wuRelativeLStage13.insertVertex 1 (corePoint (-4,-4,5))=wuRelativeLStage14 := by
  apply congrArg (fun v : Fin 19 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 19))
  funext j
  change wuRelativeLStage13.insertVertex 1 (corePoint (-4,-4,5)) j=wuRelativeLStage14 j
  fin_cases j <;> simp [wuRelativeLStage13,wuRelativeLStage14,Polygon.insertVertex_apply]

theorem wuRelativeLBox14 : wuRelativeLStage13 1∈coreOpenBox ∧
    wuRelativeLStage13 (finRotate 18 1)∈coreOpenBox ∧
    corePoint (-4,-4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage13,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage15 : Polygon ThreeSpace 20 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta15 : wuRelativeLStage14.IsDeltaMove ℝ 1 (corePoint (4,-4,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage14,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage14,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage14,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage14,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert15 : wuRelativeLStage14.insertVertex 1 (corePoint (4,-4,5))=wuRelativeLStage15 := by
  apply congrArg (fun v : Fin 20 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 20))
  funext j
  change wuRelativeLStage14.insertVertex 1 (corePoint (4,-4,5)) j=wuRelativeLStage15 j
  fin_cases j <;> simp [wuRelativeLStage14,wuRelativeLStage15,Polygon.insertVertex_apply]

theorem wuRelativeLBox15 : wuRelativeLStage14 1∈coreOpenBox ∧
    wuRelativeLStage14 (finRotate 19 1)∈coreOpenBox ∧
    corePoint (4,-4,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage14,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage16 : Polygon ThreeSpace 21 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta16 : wuRelativeLStage15.IsDeltaMove ℝ 1 (corePoint (4,0,5)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage15,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage15,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage15,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage15,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert16 : wuRelativeLStage15.insertVertex 1 (corePoint (4,0,5))=wuRelativeLStage16 := by
  apply congrArg (fun v : Fin 21 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 21))
  funext j
  change wuRelativeLStage15.insertVertex 1 (corePoint (4,0,5)) j=wuRelativeLStage16 j
  fin_cases j <;> simp [wuRelativeLStage15,wuRelativeLStage16,Polygon.insertVertex_apply]

theorem wuRelativeLBox16 : wuRelativeLStage15 1∈coreOpenBox ∧
    wuRelativeLStage15 (finRotate 20 1)∈coreOpenBox ∧
    corePoint (4,0,5)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage15,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage17 : Polygon ThreeSpace 22 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta17 : wuRelativeLStage16.IsDeltaMove ℝ 1 (corePoint (4,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage16,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage16,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage16,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage16,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert17 : wuRelativeLStage16.insertVertex 1 (corePoint (4,0,3))=wuRelativeLStage17 := by
  apply congrArg (fun v : Fin 22 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 22))
  funext j
  change wuRelativeLStage16.insertVertex 1 (corePoint (4,0,3)) j=wuRelativeLStage17 j
  fin_cases j <;> simp [wuRelativeLStage16,wuRelativeLStage17,Polygon.insertVertex_apply]

theorem wuRelativeLBox17 : wuRelativeLStage16 1∈coreOpenBox ∧
    wuRelativeLStage16 (finRotate 21 1)∈coreOpenBox ∧
    corePoint (4,0,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage16,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage18 : Polygon ThreeSpace 23 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta18 : wuRelativeLStage17.IsDeltaMove ℝ 1 (corePoint (4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage17,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage17,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage17,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage17,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert18 : wuRelativeLStage17.insertVertex 1 (corePoint (4,-4,3))=wuRelativeLStage18 := by
  apply congrArg (fun v : Fin 23 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 23))
  funext j
  change wuRelativeLStage17.insertVertex 1 (corePoint (4,-4,3)) j=wuRelativeLStage18 j
  fin_cases j <;> simp [wuRelativeLStage17,wuRelativeLStage18,Polygon.insertVertex_apply]

theorem wuRelativeLBox18 : wuRelativeLStage17 1∈coreOpenBox ∧
    wuRelativeLStage17 (finRotate 22 1)∈coreOpenBox ∧
    corePoint (4,-4,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage17,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage19 : Polygon ThreeSpace 24 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta19 : wuRelativeLStage18.IsDeltaMove ℝ 1 (corePoint (-4,-4,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage18,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage18,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage18,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage18,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert19 : wuRelativeLStage18.insertVertex 1 (corePoint (-4,-4,3))=wuRelativeLStage19 := by
  apply congrArg (fun v : Fin 24 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 24))
  funext j
  change wuRelativeLStage18.insertVertex 1 (corePoint (-4,-4,3)) j=wuRelativeLStage19 j
  fin_cases j <;> simp [wuRelativeLStage18,wuRelativeLStage19,Polygon.insertVertex_apply]

theorem wuRelativeLBox19 : wuRelativeLStage18 1∈coreOpenBox ∧
    wuRelativeLStage18 (finRotate 23 1)∈coreOpenBox ∧
    corePoint (-4,-4,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage18,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage20 : Polygon ThreeSpace 25 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta20 : wuRelativeLStage19.IsDeltaMove ℝ 1 (corePoint (-4,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage19,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage19,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage19,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage19,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert20 : wuRelativeLStage19.insertVertex 1 (corePoint (-4,2,3))=wuRelativeLStage20 := by
  apply congrArg (fun v : Fin 25 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 25))
  funext j
  change wuRelativeLStage19.insertVertex 1 (corePoint (-4,2,3)) j=wuRelativeLStage20 j
  fin_cases j <;> simp [wuRelativeLStage19,wuRelativeLStage20,Polygon.insertVertex_apply]

theorem wuRelativeLBox20 : wuRelativeLStage19 1∈coreOpenBox ∧
    wuRelativeLStage19 (finRotate 24 1)∈coreOpenBox ∧
    corePoint (-4,2,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage19,corePoint,gridCoord,finRotate_apply]

def wuRelativeLStage21 : Polygon ThreeSpace 26 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,2,3),corePoint (-4,2,3),corePoint (-4,-4,3),corePoint (4,-4,3),corePoint (4,0,3),corePoint (4,0,5),corePoint (4,-4,5),corePoint (-4,-4,5),corePoint (-4,0,5),corePoint (-2,0,5),corePoint (-2,0,7),corePoint (-2,2,7),corePoint (-4,2,7),corePoint (-4,2,11),corePoint (4,2,11),corePoint (4,2,7),corePoint (4,4,7),corePoint (4,4,11),corePoint (-4,4,11),corePoint (-4,4,5),corePoint (0,4,5),corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLDelta21 : wuRelativeLStage20.IsDeltaMove ℝ 1 (corePoint (0,2,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage20,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage20,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage20,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage20,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLInsert21 : wuRelativeLStage20.insertVertex 1 (corePoint (0,2,3))=wuRelativeLStage21 := by
  apply congrArg (fun v : Fin 26 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 26))
  funext j
  change wuRelativeLStage20.insertVertex 1 (corePoint (0,2,3)) j=wuRelativeLStage21 j
  fin_cases j <;> simp [wuRelativeLStage20,wuRelativeLStage21,Polygon.insertVertex_apply]

theorem wuRelativeLBox21 : wuRelativeLStage20 1∈coreOpenBox ∧
    wuRelativeLStage20 (finRotate 25 1)∈coreOpenBox ∧
    corePoint (0,2,3)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage20,corePoint,gridCoord,finRotate_apply]

end RicciVerification.Grushin.Wu
end
