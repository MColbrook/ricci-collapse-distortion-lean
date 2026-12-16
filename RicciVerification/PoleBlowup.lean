module

public import RicciVerification.PoleJointCoefficients
public import RicciVerification.CompactMetricCoordinates
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuinely jointly smooth Cartesian pole chart into the canonical
unit sphere. The ambient formula is the round exponential expression
`(cos(t*norm x), t*sinc(t*norm x)*x)`, represented using analytic functions
of `t²*norm x²` so it is smooth at the polar axis and at `t=0`.
The map is injective on the actual open ball `t*norm x < pi` when `t>0`.
No metric pullback or convergence conclusion is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.PoleRegularity
noncomputable section

 theorem exists_squareCos :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Set.univ ∧
      ∀ z, g (z^2) = Complex.cos z := by
  have hf : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => Complex.cos q.2) Set.univ := by
    intro q _
    exact (Complex.analyticAt_cos (x := q.2)).comp analyticAt_snd
  obtain ⟨g,hg,heq⟩ := hf.exists_comp_sq_eq_of_even (fun p t => Complex.cos_neg t)
  refine ⟨fun z => g (0,z), ?_, fun z => heq 0 z⟩
  intro z _
  exact (hg (0,z) (Set.mem_univ _)).comp (analyticAt_const.prod analyticAt_id)

 def squareCosComplex : ℂ → ℂ := Classical.choose exists_squareCos
 def chi (s : ℝ) : ℝ := (squareCosComplex (s : ℂ)).re

 theorem analyticAt_chi (s : ℝ) : AnalyticAt ℝ chi s := by
  have hf : AnalyticAt ℝ squareCosComplex (s : ℂ) :=
    ((Classical.choose_spec exists_squareCos).1 _ (Set.mem_univ _)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hf.comp (Complex.ofRealCLM.analyticAt s))

 theorem contDiff_chi {n : WithTop ℕ∞} : ContDiff ℝ n chi :=
  AnalyticOnNhd.contDiff (fun s _ => analyticAt_chi s)

 theorem chi_sq (r : ℝ) : chi (r^2) = Real.cos r := by
  unfold chi squareCosComplex
  rw [Complex.ofReal_pow,(Classical.choose_spec exists_squareCos).2]
  exact Complex.cos_ofReal_re r

@[simp] theorem chi_zero : chi 0 = 1 := by simpa using chi_sq 0

 theorem chi_argument {E : Type*} [NormedAddCommGroup E] (q : ℝ × E) :
    chi (argument q) = Real.cos (q.1*‖q.2‖) := by
  have h : argument q = (q.1*‖q.2‖)^2 := by dsimp [argument]; ring
  rw [h,chi_sq]

 theorem real_mul_sinc (r : ℝ) : r*Real.sinc r = Real.sin r := by
  by_cases hr : r = 0
  · simp [hr]
  rw [Real.sinc_of_ne_zero hr]
  field_simp

 def poleAmbient (p : ℕ) (q : ℝ × Cartesian.AngularAmbient p) : Compact.PoleAmbient p :=
    Compact.poleAssemble p (chi (argument q), (q.1*radialScale q) • q.2)

 theorem poleAmbient_contDiff (p : ℕ) : ContDiff ℝ ∞ (poleAmbient p) :=
  (Compact.poleAssemble p).contDiff.comp
    ((contDiff_chi.comp contDiff_argument).prodMk
      ((contDiff_fst.mul contDiff_radialScale).smul contDiff_snd))

 theorem poleAmbient_memSphere {p : ℕ} (q : ℝ × Cartesian.AngularAmbient p) :
    poleAmbient p q ∈ Metric.sphere (0 : Compact.PoleAmbient p) 1 := by
  have hinner : inner ℝ (poleAmbient p q) (poleAmbient p q) = 1 := by
    rw [poleAmbient,Compact.poleAssemble_inner,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,chi_argument,radialScale_eq_sinc]
    have hm := real_mul_sinc (q.1*‖q.2‖)
    nlinarith [Real.sin_sq_add_cos_sq (q.1*‖q.2‖),congrArg (fun z : ℝ => z^2) hm]
  simp only [Metric.mem_sphere,dist_zero_right]
  nlinarith [real_inner_self_eq_norm_sq (poleAmbient p q),norm_nonneg (poleAmbient p q)]

 def poleSphere (p : ℕ) (q : ℝ × Cartesian.AngularAmbient p) : Compact.PoleSphere p :=
    ⟨poleAmbient p q,poleAmbient_memSphere q⟩

 theorem poleSphere_contMDiff (p : ℕ) :
    ContMDiff 𝓘(ℝ,ℝ × Cartesian.AngularAmbient p) (𝓡 (p+1)) ∞ (poleSphere p) := by
  letI := Compact.poleDimension p
  exact (poleAmbient_contDiff p).contMDiff.codRestrict_sphere poleAmbient_memSphere

 theorem poleAssemble_injective (p : ℕ) : Function.Injective (Compact.poleAssemble p) := by
  intro a b hab
  apply Prod.ext
  · exact congrArg (fun z : Compact.PoleAmbient p => z 0) hab
  · ext i
    exact congrArg (fun z : Compact.PoleAmbient p => z i.succ) hab

 theorem poleSphere_injOn {p : ℕ} {t : ℝ} (ht : 0 < t) :
    Set.InjOn (fun x : Cartesian.AngularAmbient p => poleSphere p (t,x))
      {x | t*‖x‖ < Real.pi} := by
  intro x hx y hy hxy
  have hab := poleAssemble_injective p (congrArg Subtype.val hxy)
  have hc : Real.cos (t*‖x‖) = Real.cos (t*‖y‖) := by
    simpa only [poleSphere,poleAmbient,chi_argument] using congrArg Prod.fst hab
  have hn : ‖x‖ = ‖y‖ := by
    have he := Real.injOn_cos ⟨by positivity, hx.le⟩ ⟨by positivity,hy.le⟩ hc
    exact mul_left_cancel₀ ht.ne' he
  have hs : 0 < t*Real.sinc (t*‖x‖) :=
    mul_pos ht (Real.sinc_pos (by rwa [abs_of_nonneg (by positivity)]))
  have hh : (t*Real.sinc (t*‖x‖)) • x = (t*Real.sinc (t*‖x‖)) • y := by
    simpa only [poleSphere,poleAmbient,radialScale_eq_sinc,hn] using congrArg Prod.snd hab
  exact (smul_right_injective (Cartesian.AngularAmbient p) hs.ne') hh

 theorem poleSphere_at_zero {p : ℕ} (x : Cartesian.AngularAmbient p) :
    poleSphere p (0,x) = poleSphere p (0,0) := by
  apply Subtype.ext
  simp [poleSphere,poleAmbient,argument,radialScale]

#print axioms contDiff_chi
#print axioms poleSphere_contMDiff
#print axioms poleSphere_injOn
#print axioms poleSphere_at_zero

end
end RicciVerification.PoleRegularity
