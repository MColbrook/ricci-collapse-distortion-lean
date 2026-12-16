module

public import RicciVerification.GrushinNormalizedHeightRatio

/-! A bounded globally monotone extension of the ORIGINAL bilinear inverse height.
On the literal L cross-section it is exactly unbendS, not a new reference
parameter. The global denominator is at least1/2, and all metric estimates
are proved by real inequalities. No actual glued data or shell is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def bilinearHeightExtension (y z : ℝ) : ℝ :=
  (7/2)*(1+heightRatio (max z 0) (max (7/2-y) 0))

 theorem bilinearHeightExtension_bounds (y z : ℝ) :
    0≤bilinearHeightExtension y z ∧ bilinearHeightExtension y z≤7 := by
  have h := abs_le.mp (heightRatio_abs_le_one (le_max_right z 0) (le_max_right (7/2-y) 0))
  unfold bilinearHeightExtension
  constructor <;> linarith

 theorem bilinearHeightExtension_monotone_y (z : ℝ) : Monotone (fun y : ℝ => bilinearHeightExtension y z) := by
  intro y y' hyy
  have hR : max (7/2-y') 0≤max (7/2-y) 0 := max_le_max (by linarith) (le_refl 0)
  have h := heightRatio_antitone_second (a:=max z 0) (le_max_right z 0) hR
  unfold bilinearHeightExtension
  linarith

 theorem bilinearHeightExtension_monotone_z (y : ℝ) : Monotone (bilinearHeightExtension y) := by
  intro z z' hzz
  have hS : max z 0≤max z' 0 := max_le_max hzz (le_refl 0)
  have h := heightRatio_mono_first (b:=max (7/2-y) 0) (le_max_right _ _) hS
  unfold bilinearHeightExtension
  linarith

 theorem bilinearHeightExtension_difference {y z y' z' D : ℝ} (hD : 0≤D)
    (hy : |y-y'|≤D) (hz : |z-z'|≤D) :
    |bilinearHeightExtension y z-bilinearHeightExtension y' z'|≤21*D := by
  have hS := abs_max_sub_max_le_max z (0 : ℝ) z' 0
  simp only [sub_self,abs_zero] at hS
  have hS' := hS.trans (max_le hz hD)
  have hy' : |(7/2-y)-(7/2-y')|≤D := by
    rw [show (7/2-y)-(7/2-y')= -(y-y') by ring,abs_neg]
    exact hy
  have hR := abs_max_sub_max_le_max (7/2-y) (0 : ℝ) (7/2-y') 0
  simp only [sub_self,abs_zero] at hR
  have hR' := hR.trans (max_le hy' hD)
  have h := heightRatio_difference hD (le_max_right z 0) (le_max_right (7/2-y) 0)
    (le_max_right z' 0) (le_max_right (7/2-y') 0) hS' hR'
  rw [show bilinearHeightExtension y z-bilinearHeightExtension y' z'=
      (7/2)*(heightRatio (max z 0) (max (7/2-y) 0)-
        heightRatio (max z' 0) (max (7/2-y') 0)) by unfold bilinearHeightExtension; ring,
    abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7/2)]
  linarith

/-- The extension is exactly the inverse longitudinal coordinate on the
whole original L cross-section, including both closed rectangles and seam. -/
theorem bilinearHeightExtension_eq_unbendS {y z : ℝ} (h : InLRectangle y z) :
    bilinearHeightExtension y z=unbendS y z := by
  have hz0 : 0≤z := by rcases h with h | h <;> linarith [h.2.2.1]
  have hy7 : y≤7/2 := by rcases h with h | h <;> linarith [h.2.1]
  have hd0 := (unbendA_bounds h).2.2
  unfold bilinearHeightExtension
  rw [max_eq_left hz0,max_eq_left (show 0≤7/2-y by linarith)]
  unfold heightRatio heightRatioDenom
  by_cases hrel : y+z≤7/2
  · have hA : unbendA y z=y := min_eq_left (by linarith)
    rw [hA] at hd0
    have hp : 0<7/2-y := by linarith
    rw [max_eq_right (show z≤7/2-y by linarith),max_eq_right hd0,
      unbendS,hA,max_eq_right (show y+z-7/2≤0 by linarith)]
    field_simp [hp.ne',show (7 : ℝ)-y*2≠0 by linarith,show (7 : ℝ)-2*y≠0 by linarith] <;> ring
  · have hA : unbendA y z=7/2-z := min_eq_right (by linarith)
    rw [hA] at hd0
    have hd : (1/2 : ℝ)≤z := by linarith
    have hp : 0<z := by linarith
    rw [max_eq_left (show 7/2-y≤z by linarith),max_eq_right hd,
      unbendS,hA,max_eq_left (show 0≤y+z-7/2 by linarith),
      show (7/2 : ℝ)-(7/2-z)=z by ring]
    field_simp [hp.ne'] <;> ring

 theorem bilinearHeightExtension_bend {a s : ℝ} (ha0 : -3≤a) (ha1 : a≤3)
    (hs0 : 0≤s) (hs1 : s≤7) :
    bilinearHeightExtension (bendY a s) (bendZ a s)=s := by
  rw [bilinearHeightExtension_eq_unbendS (bend_mem_L ha0 ha1 hs0 hs1)]
  exact (unbend_bend ha0 ha1 hs0 hs1).2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_bounds
#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_monotone_y
#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_monotone_z
#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_difference
#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_eq_unbendS
#print axioms RicciVerification.Grushin.Wu.bilinearHeightExtension_bend
