module

public import RicciVerification.L1GraphPeriodization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-! Exact integration of the actual unit torus over its genuine
fundamental square. Reuse: Mathlib's canonical measure-preserving
additive-circle projection (Oliver Nash and contributors, Apache-2.0),
product measures and the actual Bochner map theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Actual Haar-product integral equals the actual restricted Lebesgue
integral of its actual quotient pullback. -/
theorem torus_integral_unit_square (f : PeriodCircle × PeriodCircle → ℝ) (hf : Continuous f) :
    (∫ q : PeriodCircle × PeriodCircle, f q ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))) =
      ∫ q : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        f ((q.1 : PeriodCircle),(q.2 : PeriodCircle)) := by
  have hcircle := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
  have hmp := hcircle.prod hcircle
  have hsrc : ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0+1))).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0+1))) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    norm_num
  rw [hsrc] at hmp
  have hfm : AEStronglyMeasurable f
      (Measure.map (Prod.map ((↑) : ℝ → PeriodCircle) ((↑) : ℝ → PeriodCircle))
        ((volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  have hi := integral_map hmp.measurable.aemeasurable hfm
  rw [hmp.map_eq] at hi
  exact hi

def torusCentralOscillation (ψ : CompactGraph) (t : ℝ) : ℝ :=
  ∫ q : PeriodCircle × PeriodCircle,
    |torusGraph ψ (q.1,q.2+(t : PeriodCircle))-torusGraph ψ q|
      ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))

/-- Actual periodic central oscillation, integrated over the true unit
square; the displayed real lift is the actual smooth periodization. -/
theorem torusCentralOscillation_unit_square (ψ : CompactGraph) (t : ℝ) :
    torusCentralOscillation ψ t =
      ∫ q : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        |graphPeriodize ψ (q.1,q.2+t)-graphPeriodize ψ q| := by
  have hshift : Continuous (fun q : PeriodCircle × PeriodCircle => (q.1,q.2+(t : PeriodCircle))) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hf : Continuous (fun q : PeriodCircle × PeriodCircle =>
      |torusGraph ψ (q.1,q.2+(t : PeriodCircle))-torusGraph ψ q|) :=
    (((torusGraph_continuous ψ).comp hshift).sub (torusGraph_continuous ψ)).abs
  unfold torusCentralOscillation
  rw [torus_integral_unit_square _ hf]
  apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro q _
  change |torusGraph ψ ((q.1 : PeriodCircle),(q.2 : PeriodCircle)+(t : PeriodCircle))-
    torusGraph ψ ((q.1 : PeriodCircle),(q.2 : PeriodCircle))| = _
  rw [←AddCircle.coe_add,torusGraph_coe,torusGraph_coe]

#print axioms torus_integral_unit_square
#print axioms torusCentralOscillation_unit_square

end
end RicciVerification.L1Endpoint
