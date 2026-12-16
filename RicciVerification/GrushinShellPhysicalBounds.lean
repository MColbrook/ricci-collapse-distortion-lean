module

public import RicciVerification.GrushinShellUncenteringBounds
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! True Euclidean3-space upper AND lower bounds for the constructed marked
physical map. The actual centered inverse and the proved uncentering lower
bound pay injectivity; no physical inverse is assumed. Canonical Mathlib
AntilipschitzWith.isEmbedding is reused (Yury Kudryashov,2020, Apache-2.0). -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellCenteredMarkedHomeomorph iShellUncenterPoint iShellMarkedPhysicalPoint

 theorem iShellMarkedPhysicalPoint_uncenter
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iShellMarkedPhysicalPoint a=iShellUncenterPoint (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel) := by
  unfold iShellMarkedPhysicalPoint iShellUncenterPoint
  rfl

 theorem iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz :
    ∃K : NNReal,1≤K ∧ LipschitzWith K iShellMarkedPhysicalPoint ∧
      AntilipschitzWith K iShellMarkedPhysicalPoint := by
  obtain ⟨D,_hD,hf,hi⟩ := iShellCenteredMarkedHomeomorph_bilateral_lipschitz
  let A : NNReal := 280000002*D
  let B : NNReal := D*280000001
  let K : NNReal := max 1 (max A B)
  have hA : A≤K := (le_max_left A B).trans (le_max_right 1 (max A B))
  have hB : B≤K := (le_max_right A B).trans (le_max_right 1 (max A B))
  have hforward : LipschitzWith A iShellMarkedPhysicalPoint := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hu := iShellUncenterPoint_lipschitz.dist_le_mul
      (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
      (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel)
    rw [←iShellMarkedPhysicalPoint_uncenter,←iShellMarkedPhysicalPoint_uncenter] at hu
    have hc := hf.dist_le_mul a b
    change dist (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
      (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel)≤(D : ℝ)*dist a b at hc
    calc
      _ ≤ (280000002 : ℝ)*dist (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
          (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel) := hu
      _ ≤ (280000002 : ℝ)*((D : ℝ)*dist a b) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = (A : ℝ)*dist a b := by change (280000002 : ℝ)*((D : ℝ)*dist a b)=((280000002 : ℝ)*(D : ℝ))*dist a b;ring
  have hlower : ∀a b,dist a b≤(B : ℝ)*dist (iShellMarkedPhysicalPoint a) (iShellMarkedPhysicalPoint b) := by
    intro a b
    have hc := hi.dist_le_mul (iShellCenteredMarkedHomeomorph a) (iShellCenteredMarkedHomeomorph b)
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hc
    change dist a b≤(D : ℝ)*dist (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
      (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel) at hc
    have hu := iShellUncenterPoint_lower (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
      (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel)
    rw [←iShellMarkedPhysicalPoint_uncenter,←iShellMarkedPhysicalPoint_uncenter] at hu
    calc
      _ ≤ (D : ℝ)*dist (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
          (iShellCenteredMarkedHomeomorph b : CrossSpace×HorizontalLevel) := hc
      _ ≤ (D : ℝ)*((280000001 : ℝ)*dist (iShellMarkedPhysicalPoint a) (iShellMarkedPhysicalPoint b)) :=
        mul_le_mul_of_nonneg_left hu D.property
      _ = (B : ℝ)*dist (iShellMarkedPhysicalPoint a) (iShellMarkedPhysicalPoint b) := by
        change (D : ℝ)*((280000001 : ℝ)*dist (iShellMarkedPhysicalPoint a) (iShellMarkedPhysicalPoint b))=
          ((D : ℝ)*(280000001 : ℝ))*dist (iShellMarkedPhysicalPoint a) (iShellMarkedPhysicalPoint b)
        ring
  refine ⟨K,le_max_left 1 (max A B),hforward.weaken hA,?_⟩
  apply AntilipschitzWith.of_le_mul_dist
  intro a b
  have hBR : (B : ℝ)≤(K : ℝ) := by exact_mod_cast hB
  exact (hlower a b).trans (mul_le_mul_of_nonneg_right hBR dist_nonneg)

 theorem iShellMarkedPhysicalPoint_isEmbedding : Topology.IsEmbedding iShellMarkedPhysicalPoint := by
  obtain ⟨K,_hK,hf,hi⟩ := iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz
  exact hi.isEmbedding hf.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_uncenter
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_isEmbedding
