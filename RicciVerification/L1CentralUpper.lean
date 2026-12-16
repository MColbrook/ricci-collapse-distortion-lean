module

public import RicciVerification.L1TorusJets
public import RicciVerification.L1SourceCentralContrast
public import RicciVerification.L1TorusIntegration

/-! Genuine upper bounds for actual central oscillations. Actual periodic
jets reduce to compact-source jets at fractional parts, and actual finite
tails reduce at the same fractional parts. No modulus estimate is an input. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphPeriodize_vertical_eq_fract (ψ : CompactGraph) (q : ℝ × ℝ) :
    graphVerticalDerivative (graphPeriodize ψ) q =
      graphVerticalDerivative ψ (Int.fract q.1,Int.fract q.2) := by
  have hx := (graphPeriodize_vertical_periodic_x ψ q.2).int_mul (⌊q.1⌋ : ℤ) (Int.fract q.1)
  have hz := (graphPeriodize_vertical_periodic_z ψ (Int.fract q.1)).int_mul (⌊q.2⌋ : ℤ) (Int.fract q.2)
  simp only [mul_one,Int.fract_add_floor] at hx hz
  have hd := graphPeriodize_fderiv_eq ψ
    (q := (Int.fract q.1,Int.fract q.2))
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩
  exact hx.trans (hz.trans (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T ((0 : ℝ),1)) hd))

lemma sourceGraphPeriodize_vertical_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (graphPeriodize (sourceGraph α ρ hα hρ i)) q| ≤ sourceLipScale C ρ i := by
  rw [graphPeriodize_vertical_eq_fract]
  exact sourceGraph_verticalDerivative_lipScale_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i _

lemma sourceGraphPeriodize_tail_bound (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    {i n : ℕ} (hin : i ≤ n) (q : ℝ × ℝ) :
    |graphPeriodize (sourceGraph α ρ hα hρ n) q-graphPeriodize (sourceGraph α ρ hα hρ i) q| ≤
      2/((α : ℝ)^2*(ρ : ℝ)^i) := by
  rw [graphPeriodize_eq_fract,graphPeriodize_eq_fract]
  exact sourceGraph_height_difference α ρ hα hρ hρ2 hin _

/-- Genuine pointwise central upper bound using any earlier actual stage. -/
theorem sourceGraphPeriodize_central_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) {i n : ℕ} (hin : i ≤ n)
    (q : ℝ × ℝ) (t : ℝ) :
    |graphPeriodize (sourceGraph α ρ hα hρ n) (q.1,q.2+t)-
      graphPeriodize (sourceGraph α ρ hα hρ n) q| ≤
        sourceLipScale C ρ i*|t|+4/((α : ℝ)^2*(ρ : ℝ)^i) := by
  let f := graphPeriodize (sourceGraph α ρ hα hρ n)
  let g := graphPeriodize (sourceGraph α ρ hα hρ i)
  let v : ℝ × ℝ := (q.1,q.2+t)
  have hv := sourceGraphPeriodize_tail_bound α ρ hα hρ hρ2 hin v
  have hq := sourceGraphPeriodize_tail_bound α ρ hα hρ hρ2 hin q
  have hg := graph_function_vertical_variation g
    ((graphPeriodize_contDiff _).differentiable (by simp))
    (sourceGraphPeriodize_vertical_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i)
    q.1 (q.2+t) q.2
  simp only [add_sub_cancel_left] at hg
  change |f v-f q| ≤ _
  calc
    _ = |(f v-g v)+(g v-g q)+(g q-f q)| := by congr 1;ring
    _ ≤ |f v-g v|+|g v-g q|+|g q-f q| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2/((α : ℝ)^2*(ρ : ℝ)^i)+sourceLipScale C ρ i*|t|+
        2/((α : ℝ)^2*(ρ : ℝ)^i) := by
      rw [abs_sub_comm (g q) (f q)]
      exact add_le_add (add_le_add hv hg) hq
    _ = _ := by ring

lemma torusCentralOscillation_le_of_real_bound (ψ : CompactGraph) (t M : ℝ)
    (h : ∀ q : ℝ × ℝ, |graphPeriodize ψ (q.1,q.2+t)-graphPeriodize ψ q| ≤ M) :
    torusCentralOscillation ψ t ≤ M := by
  let D : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let G : ℝ × ℝ → ℝ := fun q => |graphPeriodize ψ (q.1,q.2+t)-graphPeriodize ψ q|
  have hvol : (volume : Measure (ℝ × ℝ)) D = 1 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    norm_num [D]
  have hcont : Continuous G :=
    (((graphPeriodize_contDiff ψ).continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
        (graphPeriodize_contDiff ψ).continuous).abs
  have hc : IntegrableOn (fun _ : ℝ × ℝ => M) D := integrableOn_const (by rw [hvol];norm_num)
  have hi : IntegrableOn G D := by
    apply hc.mono' hcont.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun q => by
      change ‖|graphPeriodize ψ (q.1,q.2+t)-graphPeriodize ψ q|‖ ≤ M
      simpa only [Real.norm_eq_abs,abs_abs] using h q)
  rw [torusCentralOscillation_unit_square]
  calc
    _ ≤ ∫ _q : ℝ × ℝ in D, M := integral_mono hi hc h
    _ = M := by
      rw [integral_const]
      simp only [Measure.real,Measure.restrict_apply_univ,hvol,ENNReal.toReal_one,smul_eq_mul,one_mul]

/-- Genuine integrated central upper bound, valid for every real shift
and every pair of ordered finite stages. -/
theorem sourceTorusOscillation_stage_upper (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) {i n : ℕ} (hin : i ≤ n) (t : ℝ) :
    torusCentralOscillation (sourceGraph α ρ hα hρ n) t ≤
      sourceLipScale C ρ i*|t|+4/((α : ℝ)^2*(ρ : ℝ)^i) :=
  torusCentralOscillation_le_of_real_bound _ t _
    (fun q => sourceGraphPeriodize_central_bound C hC hβx hβz α ρ hα hρ hρ2 hscale hin q t)

#print axioms graphPeriodize_vertical_eq_fract
#print axioms sourceGraphPeriodize_central_bound
#print axioms torusCentralOscillation_le_of_real_bound
#print axioms sourceTorusOscillation_stage_upper

end
end RicciVerification.L1Endpoint
