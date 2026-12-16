module

public import RicciVerification.GrushinShellSourceSquarePoint
public import RicciVerification.GrushinRadialNormalizationBounds
public import RicciVerification.GrushinAnnulusBounds

/-! True Euclidean upper and inverse coordinate bounds for the original
source square annulus. Its radius is bounded below by3/7. The angle uses
Euclidean chord distance; source products use the canonical maximum metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iShellSourceSquarePoint_joint (s t : AngularContractionTime)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ)≤24*dist θ ψ+(36/7 : ℝ)*dist s t := by
  have hr0 : 0≤ iShellSourceSquareRadius s :=
    (show (0 : ℝ)≤3/7 by norm_num).trans (iShellSourceSquareRadius_bounds s).1
  have hr1 := (iShellSourceSquareRadius_bounds s).2
  have hdir := unitSquareDirection_dist_bound θ ψ
  rw [dist_eq_norm] at hdir
  unfold iShellSourceSquarePoint
  rw [dist_eq_norm]
  calc
    _ = ‖iShellSourceSquareRadius s • (unitSquareDirection θ-unitSquareDirection ψ)+
        (iShellSourceSquareRadius s-iShellSourceSquareRadius t) • unitSquareDirection ψ‖ := by
      congr 1
      rw [smul_sub,sub_smul]
      abel
    _ ≤ iShellSourceSquareRadius s*‖unitSquareDirection θ-unitSquareDirection ψ‖+
        |iShellSourceSquareRadius s-iShellSourceSquareRadius t| * ‖unitSquareDirection ψ‖ := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0] using
        norm_add_le (iShellSourceSquareRadius s • (unitSquareDirection θ-unitSquareDirection ψ))
          ((iShellSourceSquareRadius s-iShellSourceSquareRadius t) • unitSquareDirection ψ)
    _ ≤ 3*‖unitSquareDirection θ-unitSquareDirection ψ‖+
        |iShellSourceSquareRadius s-iShellSourceSquareRadius t| *2 := add_le_add
      (mul_le_mul_of_nonneg_right hr1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (unitSquareDirection_norm ψ) (abs_nonneg _))
    _ ≤ 3*(8*dist θ ψ)+|iShellSourceSquareRadius s-iShellSourceSquareRadius t| *2 :=
      add_le_add (mul_le_mul_of_nonneg_left hdir (by norm_num)) (le_refl _)
    _ = _ := by rw [iShellSourceSquareRadius_difference];ring

 theorem iShellSourceSquarePoint_angle_lower (s t : AngularContractionTime)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist θ ψ≤(14/3 : ℝ)*dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ) := by
  have h := normalize_dist_bound (ρ:=3/7) (by norm_num)
    (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ)
    (iShellSourceSquarePoint_norm_lower s θ) (iShellSourceSquarePoint_norm_lower t ψ)
  rw [iShellSourceSquarePoint_normalize,iShellSourceSquarePoint_normalize] at h
  change dist θ ψ≤(2/(3/7 : ℝ))*dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ) at h
  norm_num at h
  exact h

 theorem iShellSourceSquarePoint_time_lower (s t : AngularContractionTime)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist s t≤(7/18 : ℝ)*dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ) := by
  have h := crossGauge_difference_le_dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ)
  rw [iShellSourceSquarePoint_gauge,iShellSourceSquarePoint_gauge,iShellSourceSquareRadius_difference] at h
  linarith only [h]

 theorem iShellSourceSquarePoint_pair_lower (s t : AngularContractionTime)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist (s,θ) (t,ψ)≤5*dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ) := by
  have hs := iShellSourceSquarePoint_time_lower s t θ ψ
  have hθ := iShellSourceSquarePoint_angle_lower s t θ ψ
  have hd : 0≤dist (iShellSourceSquarePoint s θ) (iShellSourceSquarePoint t ψ) := dist_nonneg
  change max (dist s t) (dist θ ψ)≤_
  exact max_le
    (hs.trans (mul_le_mul_of_nonneg_right (by norm_num : (7/18 : ℝ)≤5) hd))
    (hθ.trans (mul_le_mul_of_nonneg_right (by norm_num : (14/3 : ℝ)≤5) hd))

 theorem iShellSourceSquarePoint_lipschitz : LipschitzWith 30
    (fun a : AngularContractionTime×sphere (0 : CrossSpace) 1 => iShellSourceSquarePoint a.1 a.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iShellSourceSquarePoint_joint p.1 q.1 p.2 q.2
  have hs : dist p.1 q.1≤dist p q := by
    change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have hθ : dist p.2 q.2≤dist p q := by
    change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_right _ _
  have hd : 0≤dist p q := dist_nonneg
  change dist (iShellSourceSquarePoint p.1 p.2) (iShellSourceSquarePoint q.1 q.2)≤(30 : ℝ)*dist p q
  linarith only [h,hs,hθ,hd]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_joint
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_angle_lower
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_time_lower
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_pair_lower
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_lipschitz
