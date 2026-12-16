module

public import RicciVerification.GrushinRelativeCoreBase

/-! Actual finite relative Wu core maps. Every source stub remains fixed,
as do both closing anchor edges and the complement of the inner box.
All finite move hypotheses have genuine coordinate certificates.
The regular tube and infinite recursion are separate further obligations. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

theorem wuRelativeISimple1 : wuRelativeIStage1.IsSimple ℝ := by
  rw [←wuRelativeIInsert1]
  exact wuRelativeIDelta1.isSimple_insertVertex wuRelativeISimple0

theorem wuRelativeIStep1 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage0.boundary ℝ) (wuRelativeIStage1.boundary ℝ) := by
  rw [←wuRelativeIInsert1]
  apply relative_delta_boundary_fixedSet wuRelativeISimple0 wuRelativeIDelta1
    wuRelativeIBox1.1 wuRelativeIBox1.2.1 wuRelativeIBox1.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨3,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage0,finRotate_apply] using hx
  · refine ⟨4,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage0,finRotate_apply] using hx

theorem wuRelativeISimple2 : wuRelativeIStage2.IsSimple ℝ := by
  rw [←wuRelativeIInsert2]
  exact wuRelativeIDelta2.isSimple_insertVertex wuRelativeISimple1

theorem wuRelativeIStep2 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage1.boundary ℝ) (wuRelativeIStage2.boundary ℝ) := by
  rw [←wuRelativeIInsert2]
  apply relative_delta_boundary_fixedSet wuRelativeISimple1 wuRelativeIDelta2
    wuRelativeIBox2.1 wuRelativeIBox2.2.1 wuRelativeIBox2.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨4,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage1,finRotate_apply] using hx
  · refine ⟨5,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage1,finRotate_apply] using hx

theorem wuRelativeISimple3 : wuRelativeIStage3.IsSimple ℝ := by
  rw [←wuRelativeIInsert3]
  exact wuRelativeIDelta3.isSimple_insertVertex wuRelativeISimple2

theorem wuRelativeIStep3 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage2.boundary ℝ) (wuRelativeIStage3.boundary ℝ) := by
  rw [←wuRelativeIInsert3]
  apply relative_delta_boundary_fixedSet wuRelativeISimple2 wuRelativeIDelta3
    wuRelativeIBox3.1 wuRelativeIBox3.2.1 wuRelativeIBox3.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨5,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage2,finRotate_apply] using hx
  · refine ⟨6,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage2,finRotate_apply] using hx

theorem wuRelativeISimple4 : wuRelativeIStage4.IsSimple ℝ := by
  rw [←wuRelativeIInsert4]
  exact wuRelativeIDelta4.isSimple_insertVertex wuRelativeISimple3

theorem wuRelativeIStep4 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage3.boundary ℝ) (wuRelativeIStage4.boundary ℝ) := by
  rw [←wuRelativeIInsert4]
  apply relative_delta_boundary_fixedSet wuRelativeISimple3 wuRelativeIDelta4
    wuRelativeIBox4.1 wuRelativeIBox4.2.1 wuRelativeIBox4.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨6,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage3,finRotate_apply] using hx
  · refine ⟨7,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage3,finRotate_apply] using hx

theorem wuRelativeISimple5 : wuRelativeIStage5.IsSimple ℝ := by
  rw [←wuRelativeIInsert5]
  exact wuRelativeIDelta5.isSimple_insertVertex wuRelativeISimple4

theorem wuRelativeIStep5 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage4.boundary ℝ) (wuRelativeIStage5.boundary ℝ) := by
  rw [←wuRelativeIInsert5]
  apply relative_delta_boundary_fixedSet wuRelativeISimple4 wuRelativeIDelta5
    wuRelativeIBox5.1 wuRelativeIBox5.2.1 wuRelativeIBox5.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨7,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage4,finRotate_apply] using hx
  · refine ⟨8,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage4,finRotate_apply] using hx

theorem wuRelativeISimple6 : wuRelativeIStage6.IsSimple ℝ := by
  rw [←wuRelativeIInsert6]
  exact wuRelativeIDelta6.isSimple_insertVertex wuRelativeISimple5

theorem wuRelativeIStep6 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage5.boundary ℝ) (wuRelativeIStage6.boundary ℝ) := by
  rw [←wuRelativeIInsert6]
  apply relative_delta_boundary_fixedSet wuRelativeISimple5 wuRelativeIDelta6
    wuRelativeIBox6.1 wuRelativeIBox6.2.1 wuRelativeIBox6.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨8,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage5,finRotate_apply] using hx
  · refine ⟨9,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage5,finRotate_apply] using hx

theorem wuRelativeISimple7 : wuRelativeIStage7.IsSimple ℝ := by
  rw [←wuRelativeIInsert7]
  exact wuRelativeIDelta7.isSimple_insertVertex wuRelativeISimple6

theorem wuRelativeIStep7 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage6.boundary ℝ) (wuRelativeIStage7.boundary ℝ) := by
  rw [←wuRelativeIInsert7]
  apply relative_delta_boundary_fixedSet wuRelativeISimple6 wuRelativeIDelta7
    wuRelativeIBox7.1 wuRelativeIBox7.2.1 wuRelativeIBox7.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨9,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage6,finRotate_apply] using hx
  · refine ⟨10,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage6,finRotate_apply] using hx

theorem wuRelativeISimple8 : wuRelativeIStage8.IsSimple ℝ := by
  rw [←wuRelativeIInsert8]
  exact wuRelativeIDelta8.isSimple_insertVertex wuRelativeISimple7

theorem wuRelativeIStep8 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage7.boundary ℝ) (wuRelativeIStage8.boundary ℝ) := by
  rw [←wuRelativeIInsert8]
  apply relative_delta_boundary_fixedSet wuRelativeISimple7 wuRelativeIDelta8
    wuRelativeIBox8.1 wuRelativeIBox8.2.1 wuRelativeIBox8.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨10,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage7,finRotate_apply] using hx
  · refine ⟨11,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage7,finRotate_apply] using hx

theorem wuRelativeISimple9 : wuRelativeIStage9.IsSimple ℝ := by
  rw [←wuRelativeIInsert9]
  exact wuRelativeIDelta9.isSimple_insertVertex wuRelativeISimple8

theorem wuRelativeIStep9 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage8.boundary ℝ) (wuRelativeIStage9.boundary ℝ) := by
  rw [←wuRelativeIInsert9]
  apply relative_delta_boundary_fixedSet wuRelativeISimple8 wuRelativeIDelta9
    wuRelativeIBox9.1 wuRelativeIBox9.2.1 wuRelativeIBox9.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨11,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage8,finRotate_apply] using hx
  · refine ⟨12,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage8,finRotate_apply] using hx

theorem wuRelativeISimple10 : wuRelativeIStage10.IsSimple ℝ := by
  rw [←wuRelativeIInsert10]
  exact wuRelativeIDelta10.isSimple_insertVertex wuRelativeISimple9

theorem wuRelativeIStep10 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage9.boundary ℝ) (wuRelativeIStage10.boundary ℝ) := by
  rw [←wuRelativeIInsert10]
  apply relative_delta_boundary_fixedSet wuRelativeISimple9 wuRelativeIDelta10
    wuRelativeIBox10.1 wuRelativeIBox10.2.1 wuRelativeIBox10.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨12,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage9,finRotate_apply] using hx
  · refine ⟨13,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage9,finRotate_apply] using hx

theorem wuRelativeISimple11 : wuRelativeIStage11.IsSimple ℝ := by
  rw [←wuRelativeIInsert11]
  exact wuRelativeIDelta11.isSimple_insertVertex wuRelativeISimple10

theorem wuRelativeIStep11 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage10.boundary ℝ) (wuRelativeIStage11.boundary ℝ) := by
  rw [←wuRelativeIInsert11]
  apply relative_delta_boundary_fixedSet wuRelativeISimple10 wuRelativeIDelta11
    wuRelativeIBox11.1 wuRelativeIBox11.2.1 wuRelativeIBox11.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨13,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage10,finRotate_apply] using hx
  · refine ⟨14,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage10,finRotate_apply] using hx

theorem wuRelativeISimple12 : wuRelativeIStage12.IsSimple ℝ := by
  rw [←wuRelativeIInsert12]
  exact wuRelativeIDelta12.isSimple_insertVertex wuRelativeISimple11

theorem wuRelativeIStep12 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage11.boundary ℝ) (wuRelativeIStage12.boundary ℝ) := by
  rw [←wuRelativeIInsert12]
  apply relative_delta_boundary_fixedSet wuRelativeISimple11 wuRelativeIDelta12
    wuRelativeIBox12.1 wuRelativeIBox12.2.1 wuRelativeIBox12.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨14,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage11,finRotate_apply] using hx
  · refine ⟨15,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage11,finRotate_apply] using hx

theorem wuRelativeISimple13 : wuRelativeIStage13.IsSimple ℝ := by
  rw [←wuRelativeIInsert13]
  exact wuRelativeIDelta13.isSimple_insertVertex wuRelativeISimple12

theorem wuRelativeIStep13 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage12.boundary ℝ) (wuRelativeIStage13.boundary ℝ) := by
  rw [←wuRelativeIInsert13]
  apply relative_delta_boundary_fixedSet wuRelativeISimple12 wuRelativeIDelta13
    wuRelativeIBox13.1 wuRelativeIBox13.2.1 wuRelativeIBox13.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨15,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage12,finRotate_apply] using hx
  · refine ⟨16,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage12,finRotate_apply] using hx

theorem wuRelativeISimple14 : wuRelativeIStage14.IsSimple ℝ := by
  rw [←wuRelativeIInsert14]
  exact wuRelativeIDelta14.isSimple_insertVertex wuRelativeISimple13

theorem wuRelativeIStep14 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage13.boundary ℝ) (wuRelativeIStage14.boundary ℝ) := by
  rw [←wuRelativeIInsert14]
  apply relative_delta_boundary_fixedSet wuRelativeISimple13 wuRelativeIDelta14
    wuRelativeIBox14.1 wuRelativeIBox14.2.1 wuRelativeIBox14.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨16,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage13,finRotate_apply] using hx
  · refine ⟨17,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage13,finRotate_apply] using hx

theorem wuRelativeISimple15 : wuRelativeIStage15.IsSimple ℝ := by
  rw [←wuRelativeIInsert15]
  exact wuRelativeIDelta15.isSimple_insertVertex wuRelativeISimple14

theorem wuRelativeIStep15 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage14.boundary ℝ) (wuRelativeIStage15.boundary ℝ) := by
  rw [←wuRelativeIInsert15]
  apply relative_delta_boundary_fixedSet wuRelativeISimple14 wuRelativeIDelta15
    wuRelativeIBox15.1 wuRelativeIBox15.2.1 wuRelativeIBox15.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨17,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage14,finRotate_apply] using hx
  · refine ⟨18,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage14,finRotate_apply] using hx

theorem wuRelativeISimple16 : wuRelativeIStage16.IsSimple ℝ := by
  rw [←wuRelativeIInsert16]
  exact wuRelativeIDelta16.isSimple_insertVertex wuRelativeISimple15

theorem wuRelativeIStep16 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage15.boundary ℝ) (wuRelativeIStage16.boundary ℝ) := by
  rw [←wuRelativeIInsert16]
  apply relative_delta_boundary_fixedSet wuRelativeISimple15 wuRelativeIDelta16
    wuRelativeIBox16.1 wuRelativeIBox16.2.1 wuRelativeIBox16.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨18,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage15,finRotate_apply] using hx
  · refine ⟨19,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage15,finRotate_apply] using hx

theorem wuRelativeISimple17 : wuRelativeIStage17.IsSimple ℝ := by
  rw [←wuRelativeIInsert17]
  exact wuRelativeIDelta17.isSimple_insertVertex wuRelativeISimple16

theorem wuRelativeIStep17 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage16.boundary ℝ) (wuRelativeIStage17.boundary ℝ) := by
  rw [←wuRelativeIInsert17]
  apply relative_delta_boundary_fixedSet wuRelativeISimple16 wuRelativeIDelta17
    wuRelativeIBox17.1 wuRelativeIBox17.2.1 wuRelativeIBox17.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨19,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage16,finRotate_apply] using hx
  · refine ⟨20,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage16,finRotate_apply] using hx

theorem wuRelativeISimple18 : wuRelativeIStage18.IsSimple ℝ := by
  rw [←wuRelativeIInsert18]
  exact wuRelativeIDelta18.isSimple_insertVertex wuRelativeISimple17

theorem wuRelativeIStep18 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage17.boundary ℝ) (wuRelativeIStage18.boundary ℝ) := by
  rw [←wuRelativeIInsert18]
  apply relative_delta_boundary_fixedSet wuRelativeISimple17 wuRelativeIDelta18
    wuRelativeIBox18.1 wuRelativeIBox18.2.1 wuRelativeIBox18.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨20,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage17,finRotate_apply] using hx
  · refine ⟨21,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage17,finRotate_apply] using hx

theorem wuRelativeISimple19 : wuRelativeIStage19.IsSimple ℝ := by
  rw [←wuRelativeIInsert19]
  exact wuRelativeIDelta19.isSimple_insertVertex wuRelativeISimple18

theorem wuRelativeIStep19 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage18.boundary ℝ) (wuRelativeIStage19.boundary ℝ) := by
  rw [←wuRelativeIInsert19]
  apply relative_delta_boundary_fixedSet wuRelativeISimple18 wuRelativeIDelta19
    wuRelativeIBox19.1 wuRelativeIBox19.2.1 wuRelativeIBox19.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨21,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage18,finRotate_apply] using hx
  · refine ⟨22,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage18,finRotate_apply] using hx

theorem wuRelativeISimple20 : wuRelativeIStage20.IsSimple ℝ := by
  rw [←wuRelativeIInsert20]
  exact wuRelativeIDelta20.isSimple_insertVertex wuRelativeISimple19

theorem wuRelativeIStep20 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage19.boundary ℝ) (wuRelativeIStage20.boundary ℝ) := by
  rw [←wuRelativeIInsert20]
  apply relative_delta_boundary_fixedSet wuRelativeISimple19 wuRelativeIDelta20
    wuRelativeIBox20.1 wuRelativeIBox20.2.1 wuRelativeIBox20.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨22,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage19,finRotate_apply] using hx
  · refine ⟨23,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage19,finRotate_apply] using hx

theorem wuRelativeISimple21 : wuRelativeIStage21.IsSimple ℝ := by
  rw [←wuRelativeIInsert21]
  exact wuRelativeIDelta21.isSimple_insertVertex wuRelativeISimple20

theorem wuRelativeIStep21 :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage20.boundary ℝ) (wuRelativeIStage21.boundary ℝ) := by
  rw [←wuRelativeIInsert21]
  apply relative_delta_boundary_fixedSet wuRelativeISimple20 wuRelativeIDelta21
    wuRelativeIBox21.1 wuRelativeIBox21.2.1 wuRelativeIBox21.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨23,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage20,finRotate_apply] using hx
  · refine ⟨24,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeIStage20,finRotate_apply] using hx

theorem wuRelativeIFull :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuRelativeIStage0.boundary ℝ) (wuRelativeIStage21.boundary ℝ) := by
  exact ((((((((((((((((((((wuRelativeIStep1.trans wuRelativeIStep2).trans wuRelativeIStep3).trans wuRelativeIStep4).trans wuRelativeIStep5).trans wuRelativeIStep6).trans wuRelativeIStep7).trans wuRelativeIStep8).trans wuRelativeIStep9).trans wuRelativeIStep10).trans wuRelativeIStep11).trans wuRelativeIStep12).trans wuRelativeIStep13).trans wuRelativeIStep14).trans wuRelativeIStep15).trans wuRelativeIStep16).trans wuRelativeIStep17).trans wuRelativeIStep18).trans wuRelativeIStep19).trans wuRelativeIStep20).trans wuRelativeIStep21)

theorem wuRelativeIFinal : wuRelativeIStage21=wuIStage23 := rfl

theorem wuRelativeLSimple1 : wuRelativeLStage1.IsSimple ℝ := by
  rw [←wuRelativeLInsert1]
  exact wuRelativeLDelta1.isSimple_insertVertex wuRelativeLSimple0

theorem wuRelativeLStep1 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage0.boundary ℝ) (wuRelativeLStage1.boundary ℝ) := by
  rw [←wuRelativeLInsert1]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple0 wuRelativeLDelta1
    wuRelativeLBox1.1 wuRelativeLBox1.2.1 wuRelativeLBox1.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨3,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage0,finRotate_apply] using hx
  · refine ⟨4,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage0,finRotate_apply] using hx

theorem wuRelativeLSimple2 : wuRelativeLStage2.IsSimple ℝ := by
  rw [←wuRelativeLInsert2]
  exact wuRelativeLDelta2.isSimple_insertVertex wuRelativeLSimple1

theorem wuRelativeLStep2 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage1.boundary ℝ) (wuRelativeLStage2.boundary ℝ) := by
  rw [←wuRelativeLInsert2]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple1 wuRelativeLDelta2
    wuRelativeLBox2.1 wuRelativeLBox2.2.1 wuRelativeLBox2.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨4,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage1,finRotate_apply] using hx
  · refine ⟨5,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage1,finRotate_apply] using hx

theorem wuRelativeLSimple3 : wuRelativeLStage3.IsSimple ℝ := by
  rw [←wuRelativeLInsert3]
  exact wuRelativeLDelta3.isSimple_insertVertex wuRelativeLSimple2

theorem wuRelativeLStep3 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage2.boundary ℝ) (wuRelativeLStage3.boundary ℝ) := by
  rw [←wuRelativeLInsert3]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple2 wuRelativeLDelta3
    wuRelativeLBox3.1 wuRelativeLBox3.2.1 wuRelativeLBox3.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨5,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage2,finRotate_apply] using hx
  · refine ⟨6,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage2,finRotate_apply] using hx

theorem wuRelativeLSimple4 : wuRelativeLStage4.IsSimple ℝ := by
  rw [←wuRelativeLInsert4]
  exact wuRelativeLDelta4.isSimple_insertVertex wuRelativeLSimple3

theorem wuRelativeLStep4 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage3.boundary ℝ) (wuRelativeLStage4.boundary ℝ) := by
  rw [←wuRelativeLInsert4]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple3 wuRelativeLDelta4
    wuRelativeLBox4.1 wuRelativeLBox4.2.1 wuRelativeLBox4.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨6,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage3,finRotate_apply] using hx
  · refine ⟨7,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage3,finRotate_apply] using hx

theorem wuRelativeLSimple5 : wuRelativeLStage5.IsSimple ℝ := by
  rw [←wuRelativeLInsert5]
  exact wuRelativeLDelta5.isSimple_insertVertex wuRelativeLSimple4

theorem wuRelativeLStep5 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage4.boundary ℝ) (wuRelativeLStage5.boundary ℝ) := by
  rw [←wuRelativeLInsert5]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple4 wuRelativeLDelta5
    wuRelativeLBox5.1 wuRelativeLBox5.2.1 wuRelativeLBox5.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨7,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage4,finRotate_apply] using hx
  · refine ⟨8,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage4,finRotate_apply] using hx

theorem wuRelativeLSimple6 : wuRelativeLStage6.IsSimple ℝ := by
  rw [←wuRelativeLInsert6]
  exact wuRelativeLDelta6.isSimple_insertVertex wuRelativeLSimple5

theorem wuRelativeLStep6 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage5.boundary ℝ) (wuRelativeLStage6.boundary ℝ) := by
  rw [←wuRelativeLInsert6]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple5 wuRelativeLDelta6
    wuRelativeLBox6.1 wuRelativeLBox6.2.1 wuRelativeLBox6.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨8,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage5,finRotate_apply] using hx
  · refine ⟨9,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage5,finRotate_apply] using hx

theorem wuRelativeLSimple7 : wuRelativeLStage7.IsSimple ℝ := by
  rw [←wuRelativeLInsert7]
  exact wuRelativeLDelta7.isSimple_insertVertex wuRelativeLSimple6

theorem wuRelativeLStep7 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage6.boundary ℝ) (wuRelativeLStage7.boundary ℝ) := by
  rw [←wuRelativeLInsert7]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple6 wuRelativeLDelta7
    wuRelativeLBox7.1 wuRelativeLBox7.2.1 wuRelativeLBox7.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨9,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage6,finRotate_apply] using hx
  · refine ⟨10,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage6,finRotate_apply] using hx

theorem wuRelativeLSimple8 : wuRelativeLStage8.IsSimple ℝ := by
  rw [←wuRelativeLInsert8]
  exact wuRelativeLDelta8.isSimple_insertVertex wuRelativeLSimple7

theorem wuRelativeLStep8 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage7.boundary ℝ) (wuRelativeLStage8.boundary ℝ) := by
  rw [←wuRelativeLInsert8]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple7 wuRelativeLDelta8
    wuRelativeLBox8.1 wuRelativeLBox8.2.1 wuRelativeLBox8.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨10,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage7,finRotate_apply] using hx
  · refine ⟨11,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage7,finRotate_apply] using hx

theorem wuRelativeLSimple9 : wuRelativeLStage9.IsSimple ℝ := by
  rw [←wuRelativeLInsert9]
  exact wuRelativeLDelta9.isSimple_insertVertex wuRelativeLSimple8

theorem wuRelativeLStep9 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage8.boundary ℝ) (wuRelativeLStage9.boundary ℝ) := by
  rw [←wuRelativeLInsert9]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple8 wuRelativeLDelta9
    wuRelativeLBox9.1 wuRelativeLBox9.2.1 wuRelativeLBox9.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨11,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage8,finRotate_apply] using hx
  · refine ⟨12,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage8,finRotate_apply] using hx

theorem wuRelativeLSimple10 : wuRelativeLStage10.IsSimple ℝ := by
  rw [←wuRelativeLInsert10]
  exact wuRelativeLDelta10.isSimple_insertVertex wuRelativeLSimple9

theorem wuRelativeLStep10 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage9.boundary ℝ) (wuRelativeLStage10.boundary ℝ) := by
  rw [←wuRelativeLInsert10]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple9 wuRelativeLDelta10
    wuRelativeLBox10.1 wuRelativeLBox10.2.1 wuRelativeLBox10.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨12,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage9,finRotate_apply] using hx
  · refine ⟨13,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage9,finRotate_apply] using hx

theorem wuRelativeLSimple11 : wuRelativeLStage11.IsSimple ℝ := by
  rw [←wuRelativeLInsert11]
  exact wuRelativeLDelta11.isSimple_insertVertex wuRelativeLSimple10

theorem wuRelativeLStep11 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage10.boundary ℝ) (wuRelativeLStage11.boundary ℝ) := by
  rw [←wuRelativeLInsert11]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple10 wuRelativeLDelta11
    wuRelativeLBox11.1 wuRelativeLBox11.2.1 wuRelativeLBox11.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨13,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage10,finRotate_apply] using hx
  · refine ⟨14,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage10,finRotate_apply] using hx

theorem wuRelativeLSimple12 : wuRelativeLStage12.IsSimple ℝ := by
  rw [←wuRelativeLInsert12]
  exact wuRelativeLDelta12.isSimple_insertVertex wuRelativeLSimple11

theorem wuRelativeLStep12 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage11.boundary ℝ) (wuRelativeLStage12.boundary ℝ) := by
  rw [←wuRelativeLInsert12]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple11 wuRelativeLDelta12
    wuRelativeLBox12.1 wuRelativeLBox12.2.1 wuRelativeLBox12.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨14,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage11,finRotate_apply] using hx
  · refine ⟨15,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage11,finRotate_apply] using hx

theorem wuRelativeLSimple13 : wuRelativeLStage13.IsSimple ℝ := by
  rw [←wuRelativeLInsert13]
  exact wuRelativeLDelta13.isSimple_insertVertex wuRelativeLSimple12

theorem wuRelativeLStep13 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage12.boundary ℝ) (wuRelativeLStage13.boundary ℝ) := by
  rw [←wuRelativeLInsert13]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple12 wuRelativeLDelta13
    wuRelativeLBox13.1 wuRelativeLBox13.2.1 wuRelativeLBox13.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨15,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage12,finRotate_apply] using hx
  · refine ⟨16,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage12,finRotate_apply] using hx

theorem wuRelativeLSimple14 : wuRelativeLStage14.IsSimple ℝ := by
  rw [←wuRelativeLInsert14]
  exact wuRelativeLDelta14.isSimple_insertVertex wuRelativeLSimple13

theorem wuRelativeLStep14 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage13.boundary ℝ) (wuRelativeLStage14.boundary ℝ) := by
  rw [←wuRelativeLInsert14]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple13 wuRelativeLDelta14
    wuRelativeLBox14.1 wuRelativeLBox14.2.1 wuRelativeLBox14.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨16,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage13,finRotate_apply] using hx
  · refine ⟨17,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage13,finRotate_apply] using hx

theorem wuRelativeLSimple15 : wuRelativeLStage15.IsSimple ℝ := by
  rw [←wuRelativeLInsert15]
  exact wuRelativeLDelta15.isSimple_insertVertex wuRelativeLSimple14

theorem wuRelativeLStep15 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage14.boundary ℝ) (wuRelativeLStage15.boundary ℝ) := by
  rw [←wuRelativeLInsert15]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple14 wuRelativeLDelta15
    wuRelativeLBox15.1 wuRelativeLBox15.2.1 wuRelativeLBox15.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨17,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage14,finRotate_apply] using hx
  · refine ⟨18,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage14,finRotate_apply] using hx

theorem wuRelativeLSimple16 : wuRelativeLStage16.IsSimple ℝ := by
  rw [←wuRelativeLInsert16]
  exact wuRelativeLDelta16.isSimple_insertVertex wuRelativeLSimple15

theorem wuRelativeLStep16 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage15.boundary ℝ) (wuRelativeLStage16.boundary ℝ) := by
  rw [←wuRelativeLInsert16]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple15 wuRelativeLDelta16
    wuRelativeLBox16.1 wuRelativeLBox16.2.1 wuRelativeLBox16.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨18,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage15,finRotate_apply] using hx
  · refine ⟨19,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage15,finRotate_apply] using hx

theorem wuRelativeLSimple17 : wuRelativeLStage17.IsSimple ℝ := by
  rw [←wuRelativeLInsert17]
  exact wuRelativeLDelta17.isSimple_insertVertex wuRelativeLSimple16

theorem wuRelativeLStep17 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage16.boundary ℝ) (wuRelativeLStage17.boundary ℝ) := by
  rw [←wuRelativeLInsert17]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple16 wuRelativeLDelta17
    wuRelativeLBox17.1 wuRelativeLBox17.2.1 wuRelativeLBox17.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨19,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage16,finRotate_apply] using hx
  · refine ⟨20,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage16,finRotate_apply] using hx

theorem wuRelativeLSimple18 : wuRelativeLStage18.IsSimple ℝ := by
  rw [←wuRelativeLInsert18]
  exact wuRelativeLDelta18.isSimple_insertVertex wuRelativeLSimple17

theorem wuRelativeLStep18 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage17.boundary ℝ) (wuRelativeLStage18.boundary ℝ) := by
  rw [←wuRelativeLInsert18]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple17 wuRelativeLDelta18
    wuRelativeLBox18.1 wuRelativeLBox18.2.1 wuRelativeLBox18.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨20,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage17,finRotate_apply] using hx
  · refine ⟨21,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage17,finRotate_apply] using hx

theorem wuRelativeLSimple19 : wuRelativeLStage19.IsSimple ℝ := by
  rw [←wuRelativeLInsert19]
  exact wuRelativeLDelta19.isSimple_insertVertex wuRelativeLSimple18

theorem wuRelativeLStep19 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage18.boundary ℝ) (wuRelativeLStage19.boundary ℝ) := by
  rw [←wuRelativeLInsert19]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple18 wuRelativeLDelta19
    wuRelativeLBox19.1 wuRelativeLBox19.2.1 wuRelativeLBox19.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨21,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage18,finRotate_apply] using hx
  · refine ⟨22,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage18,finRotate_apply] using hx

theorem wuRelativeLSimple20 : wuRelativeLStage20.IsSimple ℝ := by
  rw [←wuRelativeLInsert20]
  exact wuRelativeLDelta20.isSimple_insertVertex wuRelativeLSimple19

theorem wuRelativeLStep20 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage19.boundary ℝ) (wuRelativeLStage20.boundary ℝ) := by
  rw [←wuRelativeLInsert20]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple19 wuRelativeLDelta20
    wuRelativeLBox20.1 wuRelativeLBox20.2.1 wuRelativeLBox20.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨22,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage19,finRotate_apply] using hx
  · refine ⟨23,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage19,finRotate_apply] using hx

theorem wuRelativeLSimple21 : wuRelativeLStage21.IsSimple ℝ := by
  rw [←wuRelativeLInsert21]
  exact wuRelativeLDelta21.isSimple_insertVertex wuRelativeLSimple20

theorem wuRelativeLStep21 :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage20.boundary ℝ) (wuRelativeLStage21.boundary ℝ) := by
  rw [←wuRelativeLInsert21]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple20 wuRelativeLDelta21
    wuRelativeLBox21.1 wuRelativeLBox21.2.1 wuRelativeLBox21.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨23,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage20,finRotate_apply] using hx
  · refine ⟨24,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage20,finRotate_apply] using hx

theorem wuRelativeLFull :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage0.boundary ℝ) (wuRelativeLStage21.boundary ℝ) := by
  exact ((((((((((((((((((((wuRelativeLStep1.trans wuRelativeLStep2).trans wuRelativeLStep3).trans wuRelativeLStep4).trans wuRelativeLStep5).trans wuRelativeLStep6).trans wuRelativeLStep7).trans wuRelativeLStep8).trans wuRelativeLStep9).trans wuRelativeLStep10).trans wuRelativeLStep11).trans wuRelativeLStep12).trans wuRelativeLStep13).trans wuRelativeLStep14).trans wuRelativeLStep15).trans wuRelativeLStep16).trans wuRelativeLStep17).trans wuRelativeLStep18).trans wuRelativeLStep19).trans wuRelativeLStep20).trans wuRelativeLStep21)

theorem wuRelativeLFinal : wuRelativeLStage21=wuLStage23 := rfl

end RicciVerification.Grushin.Wu
end
