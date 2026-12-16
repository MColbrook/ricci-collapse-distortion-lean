module

public import RicciVerification.GrushinBendAlgebra
public import Mathlib.Tactic.FunProp

/-! Generic exact horizontal-interface scalar geometry. Two endpoint-half
branches are joined by min/max, paying continuity at their shared zero.
All coefficient, width and height-offset conditions are explicit. This is
not an actual source-frame identification. Canonical real continuity and
kernel algebra are reused (Mathlib contributors, Apache-2.0). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def interfaceFactor (A B y b : ℝ) : ℝ := 1+(2/7)*(A*y+B*b)
 def interfaceBranch (μ k A B y b : ℝ) : ℝ := (k-μ*b)*interfaceFactor A B y b
 def interfaceJoined (μ k A B C D y b : ℝ) : ℝ :=
    min (k-μ*b) 0*interfaceFactor A B y b+max (k-μ*b) 0*interfaceFactor C D y b

 theorem interface_abs_mul_le {A y r : ℝ} (hA : |A|≤1) (hy : |y|≤r) : |A*y|≤r := by
  rw [abs_mul]
  calc
    _ ≤ 1*|y| := mul_le_mul_of_nonneg_right hA (abs_nonneg y)
    _ ≤ _ := by simpa only [one_mul] using hy

 theorem interfaceFactor_difference {A B y b r : ℝ}
    (hA : |A|≤1) (hB : |B|≤1) (hy : |y|≤r) (hb : |b|≤r) :
    |interfaceFactor A B y b-1|≤(4/7)*r := by
  have hsum : |A*y+B*b|≤2*r := (abs_add_le _ _).trans
    (by linarith [interface_abs_mul_le hA hy,interface_abs_mul_le hB hb])
  unfold interfaceFactor
  rw [show (1 : ℝ)+(2/7)*(A*y+B*b)-1=(2/7)*(A*y+B*b) by ring,
    abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2/7)]
  nlinarith

 theorem interfaceFactor_lower {A B y b r : ℝ} (hr : r≤7/16)
    (hA : |A|≤1) (hB : |B|≤1) (hy : |y|≤r) (hb : |b|≤r) :
    (3/4 : ℝ)≤ interfaceFactor A B y b := by
  have h := (abs_le.mp (interfaceFactor_difference hA hB hy hb)).1
  linarith

 theorem interfaceBranch_secant {r μ k A B y s t : ℝ} (hμ : 0≤μ) (hr : r≤7/16)
    (hA : |A|≤1) (hB : |B|≤1) (hy : |y|≤r) (hs : |s|≤r) (ht : |t|≤r)
    (hk : |k|≤μ*r) (hst : s≤t) :
    (μ/2)*(t-s)≤ interfaceBranch μ k A B y s-interfaceBranch μ k A B y t := by
  have h1 : |μ*A*y|≤μ*r := by
    rw [mul_assoc,abs_mul,abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (interface_abs_mul_le hA hy) hμ
  have h2 : |B*k|≤μ*r := interface_abs_mul_le hB hk
  have hstB : |B*(s+t)|≤2*r := by
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith [interface_abs_mul_le hB hs,interface_abs_mul_le hB ht])
  have h3 : |μ*B*(s+t)|≤2*μ*r := by
    rw [mul_assoc,abs_mul,abs_of_nonneg hμ]
    have h := mul_le_mul_of_nonneg_left hstB hμ
    nlinarith
  have hE : |μ*A*y-B*k+μ*B*(s+t)|≤4*μ*r := by
    calc
      _ ≤ |μ*A*y-B*k|+|μ*B*(s+t)| := abs_add_le _ _
      _ ≤ (|μ*A*y|+|B*k|)+|μ*B*(s+t)| := add_le_add (abs_sub _ _) (le_refl _)
      _ ≤ (μ*r+μ*r)+2*μ*r := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  have hc : μ/2≤μ+(2/7)*(μ*A*y-B*k+μ*B*(s+t)) := by
    have hl := (abs_le.mp hE).1
    nlinarith [mul_nonneg hμ (sub_nonneg.mpr hr)]
  have hm := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hst)
  calc
    _ ≤ (t-s)*(μ+(2/7)*(μ*A*y-B*k+μ*B*(s+t))) := by nlinarith
    _ = _ := by unfold interfaceBranch interfaceFactor;ring

 theorem continuous_interfaceJoined (μ k A B C D y : ℝ) :
    Continuous (interfaceJoined μ k A B C D y) := by
  unfold interfaceJoined interfaceFactor
  fun_prop

 theorem interfaceJoined_low {μ k A B C D y b : ℝ} (hb : μ*b≤k) :
    interfaceJoined μ k A B C D y b=interfaceBranch μ k C D y b := by
  unfold interfaceJoined interfaceBranch
  rw [min_eq_right (sub_nonneg.mpr hb),max_eq_left (sub_nonneg.mpr hb)]
  simp only [zero_mul,zero_add]

 theorem interfaceJoined_high {μ k A B C D y b : ℝ} (hb : k≤μ*b) :
    interfaceJoined μ k A B C D y b=interfaceBranch μ k A B y b := by
  unfold interfaceJoined interfaceBranch
  rw [min_eq_left (sub_nonpos.mpr hb),max_eq_right (sub_nonpos.mpr hb)]
  simp only [zero_mul,add_zero]

 theorem interfaceBranch_zero {μ k b : ℝ} (A B y : ℝ) (he : μ*b=k) :
    interfaceBranch μ k A B y b=0 := by
  unfold interfaceBranch
  rw [he,sub_self,zero_mul]

 theorem interfaceJoined_secant {r μ k A B C D y s t : ℝ} (hμ : 0<μ) (hr : r≤7/16)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1)
    (hy : |y|≤r) (hs : |s|≤r) (ht : |t|≤r) (hk : |k|≤μ*r) (hst : s≤t) :
    (μ/2)*(t-s)≤ interfaceJoined μ k A B C D y s-interfaceJoined μ k A B C D y t := by
  by_cases hlow : μ*t≤k
  · have hls : μ*s≤k := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hst)]
    rw [interfaceJoined_low hls,interfaceJoined_low hlow]
    exact interfaceBranch_secant hμ.le hr hC hD hy hs ht hk hst
  · by_cases hhigh : k≤μ*s
    · have hht : k≤μ*t := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hst)]
      rw [interfaceJoined_high hhigh,interfaceJoined_high hht]
      exact interfaceBranch_secant hμ.le hr hA hB hy hs ht hk hst
    · let c : ℝ := k/μ
      have hsc : s≤c := (le_div_iff₀ hμ).mpr (by linarith)
      have hct : c≤t := (div_le_iff₀ hμ).mpr (by linarith)
      have hc : |c|≤r := abs_le.mpr ⟨(abs_le.mp hs).1.trans hsc,hct.trans (abs_le.mp ht).2⟩
      have hceq : μ*c=k := by dsimp [c];field_simp [hμ.ne'] <;> ring
      have h1 := interfaceBranch_secant hμ.le hr hC hD hy hs hc hk hsc
      have h2 := interfaceBranch_secant hμ.le hr hA hB hy hc ht hk hct
      rw [interfaceBranch_zero C D y hceq] at h1
      rw [interfaceBranch_zero A B y hceq] at h2
      rw [interfaceJoined_low (by linarith : μ*s≤k),interfaceJoined_high (by linarith : k≤μ*t)]
      nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.interface_abs_mul_le
#print axioms RicciVerification.Grushin.Wu.interfaceFactor_difference
#print axioms RicciVerification.Grushin.Wu.interfaceFactor_lower
#print axioms RicciVerification.Grushin.Wu.interfaceBranch_secant
#print axioms RicciVerification.Grushin.Wu.continuous_interfaceJoined
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_low
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_high
#print axioms RicciVerification.Grushin.Wu.interfaceBranch_zero
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_secant
