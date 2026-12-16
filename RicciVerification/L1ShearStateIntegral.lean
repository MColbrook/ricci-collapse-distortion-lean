module

public import RicciVerification.L1ShearFiberIntegral
public import RicciVerification.L1TorusJetEnergy

/-! Genuine globally integrated X velocity of the actual smoothed source
cut. True compact support in the real epigraph coordinate discharges
integrability on the infinite state space. Actual kernel fibre moments,
Fubini and the actual quotient jets give the intrinsic main term plus a
vanishing epsilon vertical error. No horizontal cut bound is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

local instance stateLocallyFinite : IsLocallyFiniteMeasure stateMeasure := by
  unfold stateMeasure
  infer_instance

def smoothedXVelocity (ψ : CompactGraph) (ε : ℝ) (w : State) : ℝ :=
  -scaledTransitionKernel ε (torusGraph ψ w.2) w.1*
    (torusIntrinsicDerivative ψ w.2+(torusGraph ψ w.2-w.1)*torusVerticalDerivative ψ w.2)

lemma smoothedXVelocity_continuous (ψ : CompactGraph) (ε : ℝ) : Continuous (smoothedXVelocity ψ ε) := by
  have hψ := (torusGraph_continuous ψ).comp (continuous_snd : Continuous (fun w : State => w.2))
  have hI := (torusIntrinsicDerivative_continuous ψ).comp (continuous_snd : Continuous (fun w : State => w.2))
  have hZ := (torusVerticalDerivative_continuous ψ).comp (continuous_snd : Continuous (fun w : State => w.2))
  have hk : Continuous (fun w : State => scaledTransitionKernel ε (torusGraph ψ w.2) w.1) := by
    exact (transitionKernel_continuous.comp ((continuous_fst.sub hψ).div_const ε)).div_const ε
  exact hk.neg.mul (hI.add ((hψ.sub continuous_fst).mul hZ))

lemma smoothedXVelocity_zero_off (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) {B : ℝ}
    (hB : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B) {w : State}
    (hw : w ∉ Icc (-B) (B+ε) ×ˢ (univ : Set (Circle × Circle))) : smoothedXVelocity ψ ε w = 0 := by
  have hk : scaledTransitionKernel ε (torusGraph ψ w.2) w.1 = 0 := by
    apply scaledTransitionKernel_zero_off hε
    intro hh
    apply hw
    exact ⟨⟨(abs_le.mp (hB w.2)).1.trans hh.1,
      hh.2.trans (by linarith [(abs_le.mp (hB w.2)).2])⟩,mem_univ _⟩
  rw [smoothedXVelocity,hk,neg_zero,zero_mul]

lemma smoothedXVelocity_hasCompactSupport (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (smoothedXVelocity ψ ε) := by
  obtain ⟨B,_,hB⟩ := ψ.height_bound
  have hb : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B := torusGraph_height ψ hB
  let C : Set State := Icc (-B) (B+ε) ×ˢ (univ : Set (Circle × Circle))
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hclosed : IsClosed C := isClosed_Icc.prod isClosed_univ
  have hs : Function.support (smoothedXVelocity ψ ε) ⊆ C := by
    intro w hw
    by_contra hn
    exact hw (smoothedXVelocity_zero_off ψ hε hb hn)
  apply hC.of_isClosed_subset (isClosed_tsupport _)
  change closure (Function.support (smoothedXVelocity ψ ε)) ⊆ C
  exact closure_minimal hs hclosed

/-- Actual X velocity is genuinely integrable on the infinite real-line
by torus state space; individual epigraph indicators need not be. -/
theorem smoothedXVelocity_integrable (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) :
    Integrable (smoothedXVelocity ψ ε) stateMeasure :=
  (smoothedXVelocity_continuous ψ ε).integrable_of_hasCompactSupport
    (smoothedXVelocity_hasCompactSupport ψ hε)

/-- Actual b-fibre estimate, specialized to the genuine quotient jets. -/
lemma smoothedXVelocity_fibre_integral (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) (q : Circle × Circle) :
    (∫ b : ℝ, ‖smoothedXVelocity ψ ε (b,q)‖) ≤
      |torusIntrinsicDerivative ψ q|+ε*|torusVerticalDerivative ψ q| :=
  (scaledKernel_shear_integral hε (torusGraph ψ q) (torusIntrinsicDerivative ψ q) (torusVerticalDerivative ψ q)).2

/-- Genuine full-state X-velocity integral: actual intrinsic L1 mass plus
explicit epsilon times actual vertical L1 mass. -/
theorem smoothedXVelocity_integral (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) :
    (∫ w : State, ‖smoothedXVelocity ψ ε w‖ ∂stateMeasure) ≤
      (∫ q : Circle × Circle, |torusIntrinsicDerivative ψ q|
        ∂((volume : Measure Circle).prod (volume : Measure Circle)))+
      ε*(∫ q : Circle × Circle, |torusVerticalDerivative ψ q|
        ∂((volume : Measure Circle).prod (volume : Measure Circle))) := by
  have hf := (smoothedXVelocity_integrable ψ hε).norm
  have hi := continuousTorus_integrable _ (torusIntrinsicDerivative_continuous ψ).abs
  have hz := continuousTorus_integrable _ (torusVerticalDerivative_continuous ψ).abs
  rw [stateMeasure] at hf ⊢
  rw [integral_prod_symm _ hf]
  calc
    _ ≤ ∫ q : Circle × Circle, (|torusIntrinsicDerivative ψ q|+ε*|torusVerticalDerivative ψ q|)
        ∂((volume : Measure Circle).prod (volume : Measure Circle)) := by
      apply integral_mono hf.integral_prod_right (hi.add (hz.const_mul ε))
      intro q
      exact smoothedXVelocity_fibre_integral ψ hε q
    _ = _ := by
      rw [integral_add (f := fun q => |torusIntrinsicDerivative ψ q|)
        (g := fun q => ε*|torusVerticalDerivative ψ q|) hi (hz.const_mul ε),integral_const_mul]

#print axioms smoothedXVelocity_hasCompactSupport
#print axioms smoothedXVelocity_integrable
#print axioms smoothedXVelocity_integral

end
end RicciVerification.L1Endpoint
