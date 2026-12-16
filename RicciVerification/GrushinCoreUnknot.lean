module

public import RicciVerification.GrushinCoreICertificates
public import RicciVerification.GrushinCoreLCertificates
public import RicciVerification.GrushinSimplePolygonCertificates

/-! Actual finite unknot certificates for the two exact Wu source cores.
The closed curve uses the unchanged additional anchor (10,-10,7/2).
All moves, source coordinates, and actual bilipschitz ambient maps are
proved. No relative-boundary block straightening or recursive tube
construction is asserted by this finite closed-polygon result. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu
open TauCeti

theorem wuISimple0 : wuIStage0.IsSimple ℝ := by
  let t : Affine.Triangle ℝ ThreeSpace :=
    ⟨![corePoint (0,0,0),corePoint (0,0,14),corePoint (20,-20,7)],by
      apply affineIndependent_triple_of_coordinates
      intro x y z hsum hcoords
      have h0 := hcoords 0
      have h1 := hcoords 1
      have h2 := hcoords 2
      norm_num [corePoint,gridCoord] at h0 h1 h2
      exact ⟨by linarith,by linarith,by linarith⟩⟩
  exact t.toPolygon_isSimple

def wuIBundle0 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage0 wuISimple0

theorem wuISimple1 : wuIStage1.IsSimple ℝ := by
  rw [← wuIInsert1,wuISubdivision1]
  exact wuISimple0.insertVertex_edgePath 0 (by norm_num)

def wuIBundle1 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage1 wuISimple1

theorem wuIStep1 : SimplePolygon.CombinatoriallyEquivalent wuIBundle0 wuIBundle1 := by
  apply bundle_subdivision_equivalent wuISimple0 wuISimple1 0 (corePoint (0,0,11)) _ wuIInsert1
  rw [wuISubdivision1]
  exact ⟨11/14,⟨by norm_num,by norm_num⟩,rfl⟩

theorem wuISimple2 : wuIStage2.IsSimple ℝ := by
  rw [← wuIInsert2]
  exact wuIDelta2.isSimple_insertVertex wuISimple1

def wuIBundle2 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage2 wuISimple2

theorem wuIStep2 : SimplePolygon.CombinatoriallyEquivalent wuIBundle1 wuIBundle2 := by
  exact bundle_delta_equivalent wuISimple1 wuISimple2 0 (corePoint (0,2,11)) wuIDelta2 wuIInsert2

theorem wuISimple3 : wuIStage3.IsSimple ℝ := by
  rw [← wuIInsert3]
  exact wuIDelta3.isSimple_insertVertex wuISimple2

def wuIBundle3 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage3 wuISimple3

theorem wuIStep3 : SimplePolygon.CombinatoriallyEquivalent wuIBundle2 wuIBundle3 := by
  exact bundle_delta_equivalent wuISimple2 wuISimple3 0 (corePoint (-4,2,11)) wuIDelta3 wuIInsert3

theorem wuISimple4 : wuIStage4.IsSimple ℝ := by
  rw [← wuIInsert4]
  exact wuIDelta4.isSimple_insertVertex wuISimple3

def wuIBundle4 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage4 wuISimple4

theorem wuIStep4 : SimplePolygon.CombinatoriallyEquivalent wuIBundle3 wuIBundle4 := by
  exact bundle_delta_equivalent wuISimple3 wuISimple4 0 (corePoint (-4,-4,11)) wuIDelta4 wuIInsert4

theorem wuISimple5 : wuIStage5.IsSimple ℝ := by
  rw [← wuIInsert5]
  exact wuIDelta5.isSimple_insertVertex wuISimple4

def wuIBundle5 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage5 wuISimple5

theorem wuIStep5 : SimplePolygon.CombinatoriallyEquivalent wuIBundle4 wuIBundle5 := by
  exact bundle_delta_equivalent wuISimple4 wuISimple5 0 (corePoint (4,-4,11)) wuIDelta5 wuIInsert5

theorem wuISimple6 : wuIStage6.IsSimple ℝ := by
  rw [← wuIInsert6]
  exact wuIDelta6.isSimple_insertVertex wuISimple5

def wuIBundle6 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage6 wuISimple6

theorem wuIStep6 : SimplePolygon.CombinatoriallyEquivalent wuIBundle5 wuIBundle6 := by
  exact bundle_delta_equivalent wuISimple5 wuISimple6 0 (corePoint (4,0,11)) wuIDelta6 wuIInsert6

theorem wuISimple7 : wuIStage7.IsSimple ℝ := by
  rw [← wuIInsert7]
  exact wuIDelta7.isSimple_insertVertex wuISimple6

def wuIBundle7 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage7 wuISimple7

theorem wuIStep7 : SimplePolygon.CombinatoriallyEquivalent wuIBundle6 wuIBundle7 := by
  exact bundle_delta_equivalent wuISimple6 wuISimple7 0 (corePoint (4,0,9)) wuIDelta7 wuIInsert7

theorem wuISimple8 : wuIStage8.IsSimple ℝ := by
  rw [← wuIInsert8]
  exact wuIDelta8.isSimple_insertVertex wuISimple7

def wuIBundle8 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage8 wuISimple8

theorem wuIStep8 : SimplePolygon.CombinatoriallyEquivalent wuIBundle7 wuIBundle8 := by
  exact bundle_delta_equivalent wuISimple7 wuISimple8 0 (corePoint (4,-4,9)) wuIDelta8 wuIInsert8

theorem wuISimple9 : wuIStage9.IsSimple ℝ := by
  rw [← wuIInsert9]
  exact wuIDelta9.isSimple_insertVertex wuISimple8

def wuIBundle9 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage9 wuISimple9

theorem wuIStep9 : SimplePolygon.CombinatoriallyEquivalent wuIBundle8 wuIBundle9 := by
  exact bundle_delta_equivalent wuISimple8 wuISimple9 0 (corePoint (-4,-4,9)) wuIDelta9 wuIInsert9

theorem wuISimple10 : wuIStage10.IsSimple ℝ := by
  rw [← wuIInsert10]
  exact wuIDelta10.isSimple_insertVertex wuISimple9

def wuIBundle10 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage10 wuISimple10

theorem wuIStep10 : SimplePolygon.CombinatoriallyEquivalent wuIBundle9 wuIBundle10 := by
  exact bundle_delta_equivalent wuISimple9 wuISimple10 0 (corePoint (-4,0,9)) wuIDelta10 wuIInsert10

theorem wuISimple11 : wuIStage11.IsSimple ℝ := by
  rw [← wuIInsert11]
  exact wuIDelta11.isSimple_insertVertex wuISimple10

def wuIBundle11 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage11 wuISimple11

theorem wuIStep11 : SimplePolygon.CombinatoriallyEquivalent wuIBundle10 wuIBundle11 := by
  exact bundle_delta_equivalent wuISimple10 wuISimple11 0 (corePoint (-2,0,9)) wuIDelta11 wuIInsert11

theorem wuISimple12 : wuIStage12.IsSimple ℝ := by
  rw [← wuIInsert12]
  exact wuIDelta12.isSimple_insertVertex wuISimple11

def wuIBundle12 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage12 wuISimple12

theorem wuIStep12 : SimplePolygon.CombinatoriallyEquivalent wuIBundle11 wuIBundle12 := by
  exact bundle_delta_equivalent wuISimple11 wuISimple12 0 (corePoint (-2,0,7)) wuIDelta12 wuIInsert12

theorem wuISimple13 : wuIStage13.IsSimple ℝ := by
  rw [← wuIInsert13]
  exact wuIDelta13.isSimple_insertVertex wuISimple12

def wuIBundle13 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage13 wuISimple13

theorem wuIStep13 : SimplePolygon.CombinatoriallyEquivalent wuIBundle12 wuIBundle13 := by
  exact bundle_delta_equivalent wuISimple12 wuISimple13 0 (corePoint (-2,0,5)) wuIDelta13 wuIInsert13

theorem wuISimple14 : wuIStage14.IsSimple ℝ := by
  rw [← wuIInsert14]
  exact wuIDelta14.isSimple_insertVertex wuISimple13

def wuIBundle14 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage14 wuISimple14

theorem wuIStep14 : SimplePolygon.CombinatoriallyEquivalent wuIBundle13 wuIBundle14 := by
  exact bundle_delta_equivalent wuISimple13 wuISimple14 0 (corePoint (-4,0,5)) wuIDelta14 wuIInsert14

theorem wuISimple15 : wuIStage15.IsSimple ℝ := by
  rw [← wuIInsert15]
  exact wuIDelta15.isSimple_insertVertex wuISimple14

def wuIBundle15 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage15 wuISimple15

theorem wuIStep15 : SimplePolygon.CombinatoriallyEquivalent wuIBundle14 wuIBundle15 := by
  exact bundle_delta_equivalent wuISimple14 wuISimple15 0 (corePoint (-4,-4,5)) wuIDelta15 wuIInsert15

theorem wuISimple16 : wuIStage16.IsSimple ℝ := by
  rw [← wuIInsert16]
  exact wuIDelta16.isSimple_insertVertex wuISimple15

def wuIBundle16 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage16 wuISimple16

theorem wuIStep16 : SimplePolygon.CombinatoriallyEquivalent wuIBundle15 wuIBundle16 := by
  exact bundle_delta_equivalent wuISimple15 wuISimple16 0 (corePoint (4,-4,5)) wuIDelta16 wuIInsert16

theorem wuISimple17 : wuIStage17.IsSimple ℝ := by
  rw [← wuIInsert17]
  exact wuIDelta17.isSimple_insertVertex wuISimple16

def wuIBundle17 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage17 wuISimple17

theorem wuIStep17 : SimplePolygon.CombinatoriallyEquivalent wuIBundle16 wuIBundle17 := by
  exact bundle_delta_equivalent wuISimple16 wuISimple17 0 (corePoint (4,0,5)) wuIDelta17 wuIInsert17

theorem wuISimple18 : wuIStage18.IsSimple ℝ := by
  rw [← wuIInsert18]
  exact wuIDelta18.isSimple_insertVertex wuISimple17

def wuIBundle18 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage18 wuISimple18

theorem wuIStep18 : SimplePolygon.CombinatoriallyEquivalent wuIBundle17 wuIBundle18 := by
  exact bundle_delta_equivalent wuISimple17 wuISimple18 0 (corePoint (4,0,3)) wuIDelta18 wuIInsert18

theorem wuISimple19 : wuIStage19.IsSimple ℝ := by
  rw [← wuIInsert19]
  exact wuIDelta19.isSimple_insertVertex wuISimple18

def wuIBundle19 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage19 wuISimple19

theorem wuIStep19 : SimplePolygon.CombinatoriallyEquivalent wuIBundle18 wuIBundle19 := by
  exact bundle_delta_equivalent wuISimple18 wuISimple19 0 (corePoint (4,-4,3)) wuIDelta19 wuIInsert19

theorem wuISimple20 : wuIStage20.IsSimple ℝ := by
  rw [← wuIInsert20]
  exact wuIDelta20.isSimple_insertVertex wuISimple19

def wuIBundle20 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage20 wuISimple20

theorem wuIStep20 : SimplePolygon.CombinatoriallyEquivalent wuIBundle19 wuIBundle20 := by
  exact bundle_delta_equivalent wuISimple19 wuISimple20 0 (corePoint (-4,-4,3)) wuIDelta20 wuIInsert20

theorem wuISimple21 : wuIStage21.IsSimple ℝ := by
  rw [← wuIInsert21]
  exact wuIDelta21.isSimple_insertVertex wuISimple20

def wuIBundle21 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage21 wuISimple21

theorem wuIStep21 : SimplePolygon.CombinatoriallyEquivalent wuIBundle20 wuIBundle21 := by
  exact bundle_delta_equivalent wuISimple20 wuISimple21 0 (corePoint (-4,2,3)) wuIDelta21 wuIInsert21

theorem wuISimple22 : wuIStage22.IsSimple ℝ := by
  rw [← wuIInsert22]
  exact wuIDelta22.isSimple_insertVertex wuISimple21

def wuIBundle22 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage22 wuISimple22

theorem wuIStep22 : SimplePolygon.CombinatoriallyEquivalent wuIBundle21 wuIBundle22 := by
  exact bundle_delta_equivalent wuISimple21 wuISimple22 0 (corePoint (0,2,3)) wuIDelta22 wuIInsert22

theorem wuISimple23 : wuIStage23.IsSimple ℝ := by
  rw [← wuIInsert23]
  exact wuIDelta23.isSimple_insertVertex wuISimple22

def wuIBundle23 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuIStage23 wuISimple23

theorem wuIStep23 : SimplePolygon.CombinatoriallyEquivalent wuIBundle22 wuIBundle23 := by
  exact bundle_delta_equivalent wuISimple22 wuISimple23 0 (corePoint (0,0,3)) wuIDelta23 wuIInsert23

theorem wuIEquivalent : SimplePolygon.CombinatoriallyEquivalent wuIBundle0 wuIBundle23 :=
  ((((((((((((((((((((((wuIStep1).trans wuIStep2).trans wuIStep3).trans wuIStep4).trans wuIStep5).trans wuIStep6).trans wuIStep7).trans wuIStep8).trans wuIStep9).trans wuIStep10).trans wuIStep11).trans wuIStep12).trans wuIStep13).trans wuIStep14).trans wuIStep15).trans wuIStep16).trans wuIStep17).trans wuIStep18).trans wuIStep19).trans wuIStep20).trans wuIStep21).trans wuIStep22).trans wuIStep23

theorem wuI_finite_unknot :
    ∃ T : ThreeSpace ≃ₜ ThreeSpace, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' wuIStage0.boundary ℝ=wuIStage23.boundary ℝ := by
  exact wuIEquivalent.exists_bilipschitz_homeomorph_image_boundary

theorem wuIStage23_source (j : Fin 26) :
    wuIStage23 j=corePoint (((iCoreVertices++[(20,-20,7)])[j.val]?).getD (0,0,0)) := by
  fin_cases j <;> rfl

theorem wuLSimple0 : wuLStage0.IsSimple ℝ := by
  let t : Affine.Triangle ℝ ThreeSpace :=
    ⟨![corePoint (0,0,0),corePoint (0,7,7),corePoint (20,-20,7)],by
      apply affineIndependent_triple_of_coordinates
      intro x y z hsum hcoords
      have h0 := hcoords 0
      have h1 := hcoords 1
      have h2 := hcoords 2
      norm_num [corePoint,gridCoord] at h0 h1 h2
      exact ⟨by linarith,by linarith,by linarith⟩⟩
  exact t.toPolygon_isSimple

def wuLBundle0 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage0 wuLSimple0

theorem wuLSimple1 : wuLStage1.IsSimple ℝ := by
  rw [← wuLInsert1]
  exact wuLDelta1.isSimple_insertVertex wuLSimple0

def wuLBundle1 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage1 wuLSimple1

theorem wuLStep1 : SimplePolygon.CombinatoriallyEquivalent wuLBundle0 wuLBundle1 := by
  exact bundle_delta_equivalent wuLSimple0 wuLSimple1 0 (corePoint (0,4,7)) wuLDelta1 wuLInsert1

theorem wuLSimple2 : wuLStage2.IsSimple ℝ := by
  rw [← wuLInsert2]
  exact wuLDelta2.isSimple_insertVertex wuLSimple1

def wuLBundle2 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage2 wuLSimple2

theorem wuLStep2 : SimplePolygon.CombinatoriallyEquivalent wuLBundle1 wuLBundle2 := by
  exact bundle_delta_equivalent wuLSimple1 wuLSimple2 0 (corePoint (0,4,5)) wuLDelta2 wuLInsert2

theorem wuLSimple3 : wuLStage3.IsSimple ℝ := by
  rw [← wuLInsert3]
  exact wuLDelta3.isSimple_insertVertex wuLSimple2

def wuLBundle3 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage3 wuLSimple3

theorem wuLStep3 : SimplePolygon.CombinatoriallyEquivalent wuLBundle2 wuLBundle3 := by
  exact bundle_delta_equivalent wuLSimple2 wuLSimple3 0 (corePoint (-4,4,5)) wuLDelta3 wuLInsert3

theorem wuLSimple4 : wuLStage4.IsSimple ℝ := by
  rw [← wuLInsert4]
  exact wuLDelta4.isSimple_insertVertex wuLSimple3

def wuLBundle4 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage4 wuLSimple4

theorem wuLStep4 : SimplePolygon.CombinatoriallyEquivalent wuLBundle3 wuLBundle4 := by
  exact bundle_delta_equivalent wuLSimple3 wuLSimple4 0 (corePoint (-4,4,11)) wuLDelta4 wuLInsert4

theorem wuLSimple5 : wuLStage5.IsSimple ℝ := by
  rw [← wuLInsert5]
  exact wuLDelta5.isSimple_insertVertex wuLSimple4

def wuLBundle5 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage5 wuLSimple5

theorem wuLStep5 : SimplePolygon.CombinatoriallyEquivalent wuLBundle4 wuLBundle5 := by
  exact bundle_delta_equivalent wuLSimple4 wuLSimple5 0 (corePoint (4,4,11)) wuLDelta5 wuLInsert5

theorem wuLSimple6 : wuLStage6.IsSimple ℝ := by
  rw [← wuLInsert6]
  exact wuLDelta6.isSimple_insertVertex wuLSimple5

def wuLBundle6 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage6 wuLSimple6

theorem wuLStep6 : SimplePolygon.CombinatoriallyEquivalent wuLBundle5 wuLBundle6 := by
  exact bundle_delta_equivalent wuLSimple5 wuLSimple6 0 (corePoint (4,2,11)) wuLDelta6 wuLInsert6

theorem wuLSimple7 : wuLStage7.IsSimple ℝ := by
  rw [← wuLInsert7]
  exact wuLDelta7.isSimple_insertVertex wuLSimple6

def wuLBundle7 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage7 wuLSimple7

theorem wuLStep7 : SimplePolygon.CombinatoriallyEquivalent wuLBundle6 wuLBundle7 := by
  exact bundle_delta_equivalent wuLSimple6 wuLSimple7 1 (corePoint (4,4,7)) wuLDelta7 wuLInsert7

theorem wuLSimple8 : wuLStage8.IsSimple ℝ := by
  rw [← wuLInsert8]
  exact wuLDelta8.isSimple_insertVertex wuLSimple7

def wuLBundle8 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage8 wuLSimple8

theorem wuLStep8 : SimplePolygon.CombinatoriallyEquivalent wuLBundle7 wuLBundle8 := by
  exact bundle_delta_equivalent wuLSimple7 wuLSimple8 1 (corePoint (4,2,7)) wuLDelta8 wuLInsert8

theorem wuLSimple9 : wuLStage9.IsSimple ℝ := by
  rw [← wuLInsert9]
  exact wuLDelta9.isSimple_insertVertex wuLSimple8

def wuLBundle9 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage9 wuLSimple9

theorem wuLStep9 : SimplePolygon.CombinatoriallyEquivalent wuLBundle8 wuLBundle9 := by
  exact bundle_delta_equivalent wuLSimple8 wuLSimple9 0 (corePoint (-4,2,11)) wuLDelta9 wuLInsert9

theorem wuLSimple10 : wuLStage10.IsSimple ℝ := by
  rw [← wuLInsert10]
  exact wuLDelta10.isSimple_insertVertex wuLSimple9

def wuLBundle10 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage10 wuLSimple10

theorem wuLStep10 : SimplePolygon.CombinatoriallyEquivalent wuLBundle9 wuLBundle10 := by
  exact bundle_delta_equivalent wuLSimple9 wuLSimple10 0 (corePoint (-4,2,7)) wuLDelta10 wuLInsert10

theorem wuLSimple11 : wuLStage11.IsSimple ℝ := by
  rw [← wuLInsert11]
  exact wuLDelta11.isSimple_insertVertex wuLSimple10

def wuLBundle11 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage11 wuLSimple11

theorem wuLStep11 : SimplePolygon.CombinatoriallyEquivalent wuLBundle10 wuLBundle11 := by
  exact bundle_delta_equivalent wuLSimple10 wuLSimple11 0 (corePoint (-2,2,7)) wuLDelta11 wuLInsert11

theorem wuLSimple12 : wuLStage12.IsSimple ℝ := by
  rw [← wuLInsert12]
  exact wuLDelta12.isSimple_insertVertex wuLSimple11

def wuLBundle12 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage12 wuLSimple12

theorem wuLStep12 : SimplePolygon.CombinatoriallyEquivalent wuLBundle11 wuLBundle12 := by
  exact bundle_delta_equivalent wuLSimple11 wuLSimple12 0 (corePoint (-2,0,7)) wuLDelta12 wuLInsert12

theorem wuLSimple13 : wuLStage13.IsSimple ℝ := by
  rw [← wuLInsert13]
  exact wuLDelta13.isSimple_insertVertex wuLSimple12

def wuLBundle13 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage13 wuLSimple13

theorem wuLStep13 : SimplePolygon.CombinatoriallyEquivalent wuLBundle12 wuLBundle13 := by
  exact bundle_delta_equivalent wuLSimple12 wuLSimple13 0 (corePoint (-2,0,5)) wuLDelta13 wuLInsert13

theorem wuLSimple14 : wuLStage14.IsSimple ℝ := by
  rw [← wuLInsert14]
  exact wuLDelta14.isSimple_insertVertex wuLSimple13

def wuLBundle14 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage14 wuLSimple14

theorem wuLStep14 : SimplePolygon.CombinatoriallyEquivalent wuLBundle13 wuLBundle14 := by
  exact bundle_delta_equivalent wuLSimple13 wuLSimple14 0 (corePoint (-4,0,5)) wuLDelta14 wuLInsert14

theorem wuLSimple15 : wuLStage15.IsSimple ℝ := by
  rw [← wuLInsert15]
  exact wuLDelta15.isSimple_insertVertex wuLSimple14

def wuLBundle15 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage15 wuLSimple15

theorem wuLStep15 : SimplePolygon.CombinatoriallyEquivalent wuLBundle14 wuLBundle15 := by
  exact bundle_delta_equivalent wuLSimple14 wuLSimple15 0 (corePoint (-4,-4,5)) wuLDelta15 wuLInsert15

theorem wuLSimple16 : wuLStage16.IsSimple ℝ := by
  rw [← wuLInsert16]
  exact wuLDelta16.isSimple_insertVertex wuLSimple15

def wuLBundle16 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage16 wuLSimple16

theorem wuLStep16 : SimplePolygon.CombinatoriallyEquivalent wuLBundle15 wuLBundle16 := by
  exact bundle_delta_equivalent wuLSimple15 wuLSimple16 0 (corePoint (4,-4,5)) wuLDelta16 wuLInsert16

theorem wuLSimple17 : wuLStage17.IsSimple ℝ := by
  rw [← wuLInsert17]
  exact wuLDelta17.isSimple_insertVertex wuLSimple16

def wuLBundle17 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage17 wuLSimple17

theorem wuLStep17 : SimplePolygon.CombinatoriallyEquivalent wuLBundle16 wuLBundle17 := by
  exact bundle_delta_equivalent wuLSimple16 wuLSimple17 0 (corePoint (4,0,5)) wuLDelta17 wuLInsert17

theorem wuLSimple18 : wuLStage18.IsSimple ℝ := by
  rw [← wuLInsert18]
  exact wuLDelta18.isSimple_insertVertex wuLSimple17

def wuLBundle18 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage18 wuLSimple18

theorem wuLStep18 : SimplePolygon.CombinatoriallyEquivalent wuLBundle17 wuLBundle18 := by
  exact bundle_delta_equivalent wuLSimple17 wuLSimple18 0 (corePoint (4,0,3)) wuLDelta18 wuLInsert18

theorem wuLSimple19 : wuLStage19.IsSimple ℝ := by
  rw [← wuLInsert19]
  exact wuLDelta19.isSimple_insertVertex wuLSimple18

def wuLBundle19 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage19 wuLSimple19

theorem wuLStep19 : SimplePolygon.CombinatoriallyEquivalent wuLBundle18 wuLBundle19 := by
  exact bundle_delta_equivalent wuLSimple18 wuLSimple19 0 (corePoint (4,-4,3)) wuLDelta19 wuLInsert19

theorem wuLSimple20 : wuLStage20.IsSimple ℝ := by
  rw [← wuLInsert20]
  exact wuLDelta20.isSimple_insertVertex wuLSimple19

def wuLBundle20 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage20 wuLSimple20

theorem wuLStep20 : SimplePolygon.CombinatoriallyEquivalent wuLBundle19 wuLBundle20 := by
  exact bundle_delta_equivalent wuLSimple19 wuLSimple20 0 (corePoint (-4,-4,3)) wuLDelta20 wuLInsert20

theorem wuLSimple21 : wuLStage21.IsSimple ℝ := by
  rw [← wuLInsert21]
  exact wuLDelta21.isSimple_insertVertex wuLSimple20

def wuLBundle21 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage21 wuLSimple21

theorem wuLStep21 : SimplePolygon.CombinatoriallyEquivalent wuLBundle20 wuLBundle21 := by
  exact bundle_delta_equivalent wuLSimple20 wuLSimple21 0 (corePoint (-4,2,3)) wuLDelta21 wuLInsert21

theorem wuLSimple22 : wuLStage22.IsSimple ℝ := by
  rw [← wuLInsert22]
  exact wuLDelta22.isSimple_insertVertex wuLSimple21

def wuLBundle22 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage22 wuLSimple22

theorem wuLStep22 : SimplePolygon.CombinatoriallyEquivalent wuLBundle21 wuLBundle22 := by
  exact bundle_delta_equivalent wuLSimple21 wuLSimple22 0 (corePoint (0,2,3)) wuLDelta22 wuLInsert22

theorem wuLSimple23 : wuLStage23.IsSimple ℝ := by
  rw [← wuLInsert23]
  exact wuLDelta23.isSimple_insertVertex wuLSimple22

def wuLBundle23 : SimplePolygon ℝ ThreeSpace := bundleSimplePolygon wuLStage23 wuLSimple23

theorem wuLStep23 : SimplePolygon.CombinatoriallyEquivalent wuLBundle22 wuLBundle23 := by
  exact bundle_delta_equivalent wuLSimple22 wuLSimple23 0 (corePoint (0,0,3)) wuLDelta23 wuLInsert23

theorem wuLEquivalent : SimplePolygon.CombinatoriallyEquivalent wuLBundle0 wuLBundle23 :=
  ((((((((((((((((((((((wuLStep1).trans wuLStep2).trans wuLStep3).trans wuLStep4).trans wuLStep5).trans wuLStep6).trans wuLStep7).trans wuLStep8).trans wuLStep9).trans wuLStep10).trans wuLStep11).trans wuLStep12).trans wuLStep13).trans wuLStep14).trans wuLStep15).trans wuLStep16).trans wuLStep17).trans wuLStep18).trans wuLStep19).trans wuLStep20).trans wuLStep21).trans wuLStep22).trans wuLStep23

theorem wuL_finite_unknot :
    ∃ T : ThreeSpace ≃ₜ ThreeSpace, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' wuLStage0.boundary ℝ=wuLStage23.boundary ℝ := by
  exact wuLEquivalent.exists_bilipschitz_homeomorph_image_boundary

theorem wuLStage23_source (j : Fin 26) :
    wuLStage23 j=corePoint (((lCoreVertices++[(20,-20,7)])[j.val]?).getD (0,0,0)) := by
  fin_cases j <;> rfl

end RicciVerification.Grushin.Wu
end
