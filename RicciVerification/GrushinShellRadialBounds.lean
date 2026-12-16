module

public import RicciVerification.GrushinShellRayFractionBounds
public import RicciVerification.GrushinShellRadialPoint

/-! Explicit joint metric bounds for the actual radial shell map. The
canonical product metrics are max metrics; all maps into CrossSpace use
its true Euclidean norm. These bounds do not yet bound the inverse. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 theorem unitRayInterpolation_abs_bound {s t l k : ℝ} (hs : s∈Icc (0 : ℝ) 1)
    (hk : k∈Icc (0 : ℝ) 1) :
    |(1-s)*l+s-((1-t)*k+t)|≤|s-t|+|l-k| := by
  have h1 : |1-s|≤1 := abs_le.mpr ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
  have h2 : |1-k|≤1 := abs_le.mpr ⟨by linarith only [hk.2],by linarith only [hk.1]⟩
  calc
    _ = |(1-s)*(l-k)+(s-t)*(1-k)| := by congr 1;ring
    _ ≤ |(1-s)*(l-k)|+|(s-t)*(1-k)| := abs_add_le _ _
    _ = |1-s| * |l-k|+|s-t| * |1-k| := by rw [abs_mul,abs_mul]
    _ ≤ 1*|l-k|+|s-t| *1 := add_le_add
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = _ := by ring

 theorem unitScalarPoint_dist_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b R : ℝ} (ha : a∈Icc (0 : ℝ) 1) {p q : E} (hq : ‖q‖≤R) :
    dist (a • p) (b • q)≤dist p q+R*|a-b| := by
  have ha1 : |a|≤1 := by rw [abs_of_nonneg ha.1];exact ha.2
  simp only [dist_eq_norm]
  calc
    _ = ‖a • (p-q)+(a-b) • q‖ := by congr 1;rw [smul_sub,sub_smul];abel
    _ ≤ |a| * ‖p-q‖+|a-b| * ‖q‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (a • (p-q)) ((a-b) • q)
    _ ≤ 1*‖p-q‖+|a-b| *R := add_le_add
      (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = _ := by ring

 theorem iShellRayCoefficient_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    |iShellRayCoefficient s z θ-iShellRayCoefficient t w ψ|≤
      dist s t+(10 : ℝ) ^ 41*(dist θ ψ+dist z w) := by
  have hl := iShellInnerRayFraction_bounds w ψ
  have hk : iShellInnerRayFraction w ψ∈Icc (0 : ℝ) 1 :=
    ⟨hl.1.le,by linarith only [hl.2]⟩
  have h := unitRayInterpolation_abs_bound (s:=(s : ℝ)) (t:=(t : ℝ))
    (l:=iShellInnerRayFraction z θ) s.property hk
  change |iShellRayCoefficient s z θ-iShellRayCoefficient t w ψ|≤
    dist s t+|iShellInnerRayFraction z θ-iShellInnerRayFraction w ψ| at h
  exact h.trans (add_le_add (le_refl _) (iShellInnerRayFraction_joint z w θ ψ))

 theorem iShellCenteredRadialPoint_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)≤
      (10 : ℝ) ^ 43*(dist s t+dist θ ψ+dist z w) := by
  have hlo := (iShellInnerRayFraction_bounds z θ).1.le.trans (iShellRayCoefficient_bounds s z θ).1
  have ha : iShellRayCoefficient s z θ∈Icc (0 : ℝ) 1 := ⟨hlo,(iShellRayCoefficient_bounds s z θ).2⟩
  have hv := unitScalarPoint_dist_bound (b:=iShellRayCoefficient t w ψ) ha
    (p:=iShellParentRayPoint z θ) (iShellParentRayPoint_norm_upper w ψ)
  have hp := iParentBoundaryPoint_joint z w θ ψ
  change dist (iShellParentRayPoint z θ) (iShellParentRayPoint w ψ)≤
    24*dist θ ψ+280000000*dist z w at hp
  have hc := iShellRayCoefficient_joint s t z w θ ψ
  calc
    _ ≤ dist (iShellParentRayPoint z θ) (iShellParentRayPoint w ψ)+
        11*|iShellRayCoefficient s z θ-iShellRayCoefficient t w ψ| := hv
    _ ≤ (24*dist θ ψ+280000000*dist z w)+
        11*(dist s t+(10 : ℝ) ^ 41*(dist θ ψ+dist z w)) :=
      add_le_add hp (mul_le_mul_of_nonneg_left hc (by norm_num))
    _ ≤ _ := by
      have hs : 0≤dist s t := dist_nonneg
      have hθ : 0≤dist θ ψ := dist_nonneg
      have hz : 0≤dist z w := dist_nonneg
      norm_num
      linarith only [hs,hθ,hz]

 theorem iShellCenteredRadialPoint_joint_lipschitz :
    LipschitzWith (10 ^ 44 : NNReal)
      (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
        iShellCenteredRadialPoint p.1.1 p.2 p.1.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iShellCenteredRadialPoint_joint p.1.1 q.1.1 p.2 q.2 p.1.2 q.1.2
  have hin : dist p.1 q.1≤dist p q := by
    change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have hs : dist p.1.1 q.1.1≤dist p q := by
    apply le_trans (b:=dist p.1 q.1) ?_ hin
    change dist p.1.1 q.1.1≤max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)
    exact le_max_left _ _
  have hθ : dist p.1.2 q.1.2≤dist p q := by
    apply le_trans (b:=dist p.1 q.1) ?_ hin
    change dist p.1.2 q.1.2≤max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)
    exact le_max_right _ _
  have hz : dist p.2 q.2≤dist p q := by
    change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_right _ _
  change dist (iShellCenteredRadialPoint p.1.1 p.2 p.1.2)
    (iShellCenteredRadialPoint q.1.1 q.2 q.1.2)≤((10 : ℝ) ^ 44)*dist p q
  have hd : 0≤dist p q := dist_nonneg
  norm_num at h ⊢
  linarith only [h,hs,hθ,hz,hd]

 theorem iShellCenteredRadialPoint_joint_continuous :
    Continuous (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
      iShellCenteredRadialPoint p.1.1 p.2 p.1.2) :=
    iShellCenteredRadialPoint_joint_lipschitz.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitRayInterpolation_abs_bound
#print axioms RicciVerification.Grushin.Wu.unitScalarPoint_dist_bound
#print axioms RicciVerification.Grushin.Wu.iShellRayCoefficient_joint
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_joint
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_joint_continuous
