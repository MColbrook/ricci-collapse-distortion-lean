module

public import RicciVerification.GrushinFiniteSquareShellBoundary
public import RicciVerification.GrushinMarkedAnnulus

/-! Compose the ORIGINAL marked round-annulus chart, including its pi/4
corner rotation and height factor7, with the proved original-tube-complement
homeomorphism. The source inner radius is1/49; the target children have
scale1/7. This finite map does not assert an infinite embedding. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] markedStraightAnnulusHomeomorph iFiniteSquareShellHomeomorph

 theorem markedStraightAnnulusHomeomorph_apply (q : roundAnnulusCylinder) :
    (markedStraightAnnulusHomeomorph q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) := by
  unfold markedStraightAnnulusHomeomorph
  rfl

 theorem markedStraightAnnulusHomeomorph_lipschitz : LipschitzWith 30000 markedStraightAnnulusHomeomorph := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  exact (markedStraightAnnulusHomeomorph_bilipschitz q w).1

 theorem markedStraightAnnulusHomeomorph_inverse_lipschitz :
    LipschitzWith 30000 markedStraightAnnulusHomeomorph.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  have h := (markedStraightAnnulusHomeomorph_bilipschitz
    (markedStraightAnnulusHomeomorph.symm q) (markedStraightAnnulusHomeomorph.symm w)).2
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
  exact h

 def iFiniteRoundShellHomeomorph : roundAnnulusCylinder≃ₜclosure (iBlock\iThickCore) :=
    markedStraightAnnulusHomeomorph.trans iFiniteSquareShellHomeomorph

 theorem iFiniteRoundShellHomeomorph_apply (q : roundAnnulusCylinder) :
    iFiniteRoundShellHomeomorph q=iFiniteSquareShellHomeomorph (markedStraightAnnulusHomeomorph q) := rfl

 theorem iFiniteRoundShellHomeomorph_bilateral_lipschitz :
    ∃C : NNReal,1≤C ∧ LipschitzWith C iFiniteRoundShellHomeomorph ∧
      LipschitzWith C iFiniteRoundShellHomeomorph.symm := by
  obtain ⟨K,_hK,hf,hi⟩ := iFiniteSquareShellHomeomorph_bilateral_lipschitz
  let P : NNReal := K*30000
  let Q : NNReal := 30000*K
  let C : NNReal := max 1 (max P Q)
  have hP : P≤C := (le_max_left P Q).trans (le_max_right 1 (max P Q))
  have hQ : Q≤C := (le_max_right P Q).trans (le_max_right 1 (max P Q))
  have hforward : LipschitzWith P
      (fun p => iFiniteSquareShellHomeomorph (markedStraightAnnulusHomeomorph p)) := by
    simpa only [P,Function.comp_def] using hf.comp markedStraightAnnulusHomeomorph_lipschitz
  have hinverse : LipschitzWith Q
      (fun q => markedStraightAnnulusHomeomorph.symm (iFiniteSquareShellHomeomorph.symm q)) := by
    simpa only [Q,Function.comp_def] using markedStraightAnnulusHomeomorph_inverse_lipschitz.comp hi
  refine ⟨C,le_max_left 1 (max P Q),?_,?_⟩
  · unfold iFiniteRoundShellHomeomorph
    change LipschitzWith C (fun p => iFiniteSquareShellHomeomorph (markedStraightAnnulusHomeomorph p))
    exact hforward.weaken hP
  · unfold iFiniteRoundShellHomeomorph
    change LipschitzWith C (fun q => markedStraightAnnulusHomeomorph.symm (iFiniteSquareShellHomeomorph.symm q))
    exact hinverse.weaken hQ

 theorem iFiniteRoundShellHomeomorph_cap (q : roundAnnulusCylinder)
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    (iFiniteRoundShellHomeomorph q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) := by
  rw [iFiniteRoundShellHomeomorph_apply]
  have hz : (markedStraightAnnulusHomeomorph q : UnitSpace) 2=0 ∨
      (markedStraightAnnulusHomeomorph q : UnitSpace) 2=7 := by
    rw [markedStraightAnnulusHomeomorph_apply]
    change 7*(q : UnitSpace) 2=0 ∨ 7*(q : UnitSpace) 2=7
    rcases hq with h | h <;> simp only [h,mul_zero,mul_one] <;> tauto
  simpa only [markedStraightAnnulusHomeomorph_apply] using
    iFiniteSquareShellHomeomorph_fix_cap (markedStraightAnnulusHomeomorph q) hz

 theorem iFiniteRoundShellHomeomorph_outer (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    (iFiniteRoundShellHomeomorph q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) := by
  rw [iFiniteRoundShellHomeomorph_apply]
  have hp : 0<‖cornerRotation (crossCoordinates (q : UnitSpace))‖ := by rw [cornerRotation_norm,hq];norm_num
  have hg : crossGauge (crossCoordinates (markedStraightAnnulusHomeomorph q : UnitSpace))=3 := by
    rw [markedStraightAnnulusHomeomorph_apply]
    change crossGauge (roundToSquare (cornerRotation (crossCoordinates (q : UnitSpace))))=3
    rw [roundToSquare_gauge hp,cornerRotation_norm,hq]
    norm_num [squareRadius]
  simpa only [markedStraightAnnulusHomeomorph_apply] using
    iFiniteSquareShellHomeomorph_fix_outer (markedStraightAnnulusHomeomorph q) hg

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusHomeomorph_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_cap
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusHomeomorph_apply
