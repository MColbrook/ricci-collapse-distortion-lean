module

public import RicciVerification.GrushinRoundEntryShellGeometry

/-! Actual entry-face projection and its genuine marked annular preimage.
For both prototypes the original finite shell takes that preimage EXACTLY
to the projection. All distances use the actual Euclidean three-space. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] markedStraightAnnulusHomeomorph iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 def roundEntryProjection (p : UnitSpace) : UnitSpace := joinCrossHeight (crossCoordinates p) 0

 theorem roundEntryProjection_distance (p : UnitSpace) : dist p (roundEntryProjection p)=|p 2| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  have hc : crossCoordinates (roundEntryProjection p)=crossCoordinates p := crossCoordinates_joinCrossHeight _ _
  have hz : roundEntryProjection p 2=0 := rfl
  rw [dist_sq_cross_height,hc,hz,dist_self]
  simpa only [zero_pow (by decide : 2≠0),zero_add,sub_zero,sq_abs]

 def roundEntrySquareAnnulus (p : UnitSpace) (hg : crossGauge (crossCoordinates p)∈Icc (3/7 : ℝ) 3) :
    squareAnnulusCylinder :=
    ⟨roundEntryProjection p,by
      change crossGauge (crossCoordinates (roundEntryProjection p))∈Icc (3/7 : ℝ) 3 ∧
        roundEntryProjection p 2∈Icc (0 : ℝ) 7
      exact ⟨by simpa only [roundEntryProjection,crossCoordinates_joinCrossHeight] using hg,by norm_num [roundEntryProjection,joinCrossHeight]⟩⟩

 def roundEntryCapPreimage (p : UnitSpace) (hg : crossGauge (crossCoordinates p)∈Icc (3/7 : ℝ) 3) :
    roundAnnulusCylinder := markedStraightAnnulusHomeomorph.symm (roundEntrySquareAnnulus p hg)

 theorem roundEntryCapPreimage_marked (p : UnitSpace) (hg : crossGauge (crossCoordinates p)∈Icc (3/7 : ℝ) 3) :
    markedStraightAnnulusMap (roundEntryCapPreimage p hg : UnitSpace)=roundEntryProjection p := by
  have h : (markedStraightAnnulusHomeomorph (roundEntryCapPreimage p hg) : UnitSpace)=roundEntryProjection p :=
    congrArg (fun w : squareAnnulusCylinder => (w : UnitSpace))
      (markedStraightAnnulusHomeomorph.apply_symm_apply (roundEntrySquareAnnulus p hg))
  rwa [markedStraightAnnulusHomeomorph_apply] at h

 theorem roundEntryCapPreimage_height (p : UnitSpace) (hg : crossGauge (crossCoordinates p)∈Icc (3/7 : ℝ) 3) :
    (roundEntryCapPreimage p hg : UnitSpace) 2=0 := by
  have h := congrArg (fun v : UnitSpace => v 2) (roundEntryCapPreimage_marked p hg)
  change 7*(roundEntryCapPreimage p hg : UnitSpace) 2=0 at h
  linarith only [h]

 theorem roundEntryCapPreimage_shell (k : Bool) (p : UnitSpace)
    (hg : crossGauge (crossCoordinates p)∈Icc (3/7 : ℝ) 3) :
    roundPrototypeShell k (roundEntryCapPreimage p hg)=roundEntryProjection p := by
  have hz := roundEntryCapPreimage_height p hg
  cases k
  · change (iFiniteRoundShellHomeomorph (roundEntryCapPreimage p hg) : UnitSpace)=roundEntryProjection p
    rw [iFiniteRoundShellHomeomorph_cap _ (Or.inl hz)]
    exact roundEntryCapPreimage_marked p hg
  · change (lFiniteRoundShellHomeomorph (roundEntryCapPreimage p hg) : UnitSpace)=roundEntryProjection p
    rw [lFiniteRoundShellHomeomorph_cap _ (Or.inl hz)]
    change lBend (markedStraightAnnulusMap (roundEntryCapPreimage p hg : UnitSpace))=roundEntryProjection p
    rw [roundEntryCapPreimage_marked]
    exact lBend_joinCrossHeight_zero _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundEntryProjection
#print axioms RicciVerification.Grushin.Wu.roundEntryProjection_distance
#print axioms RicciVerification.Grushin.Wu.roundEntrySquareAnnulus
#print axioms RicciVerification.Grushin.Wu.roundEntryCapPreimage
#print axioms RicciVerification.Grushin.Wu.roundEntryCapPreimage_marked
#print axioms RicciVerification.Grushin.Wu.roundEntryCapPreimage_height
#print axioms RicciVerification.Grushin.Wu.roundEntryCapPreimage_shell
