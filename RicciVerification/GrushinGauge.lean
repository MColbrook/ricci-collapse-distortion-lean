module

public import RicciVerification.GrushinQuasidistance

/-! A nonsingular coordinate gauge for the genuine positive Grushin metric.
Its denominator is radius plus square-root displacement. This form is
suitable for the coordinate estimates in Wu's embedding construction.
The estimates refer to the actual Riemannian distance defined in
GrushinMetric; they do not supply a Euclidean embedding. -/
@[expose] public section
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin
noncomputable section

/-- A coordinate gauge with a continuous extension to the closed half-plane. -/
def coordinateGauge (p q : PositiveSpace) : ℝ :=
  |(p.1 : ℝ)-(q.1 : ℝ)| + |p.2-q.2| /
    (max (p.1 : ℝ) (q.1 : ℝ)+Real.sqrt |p.2-q.2|)

/-- Elementary comparison of the two source coordinate expressions. -/
theorem coordinateGauge_comparison (p q : PositiveSpace) :
    coordinateGauge p q ≤ coordinateQuasidistance p q ∧
      coordinateQuasidistance p q ≤ 2*coordinateGauge p q := by
  let M := max (p.1 : ℝ) (q.1 : ℝ)
  let t := |p.2-q.2|
  have hM : 0 < M := lt_of_lt_of_le p.1.property (le_max_left _ _)
  have ht : 0 ≤ t := abs_nonneg _
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt t)^2=t := Real.sq_sqrt ht
  have hden : 0 < M+Real.sqrt t := add_pos_of_pos_of_nonneg hM hs
  have hrad : 0 ≤ |(p.1 : ℝ)-(q.1 : ℝ)| := abs_nonneg _
  have hu : t/(M+Real.sqrt t) ≤ min (Real.sqrt t) (t/M) := by
    apply le_min
    · apply (div_le_iff₀ hden).2
      nlinarith [mul_nonneg hM.le hs]
    · apply (div_le_div_iff₀ hden hM).2
      nlinarith [mul_nonneg ht hs]
  have hl : min (Real.sqrt t) (t/M) ≤ 2*(t/(M+Real.sqrt t)) := by
    by_cases h : Real.sqrt t ≤ M
    · have hmin : t/M ≤ Real.sqrt t := (div_le_iff₀ hM).2 (by nlinarith)
      rw [min_eq_right hmin,← mul_div_assoc]
      apply (div_le_div_iff₀ hM hden).2
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    · have hMs : M ≤ Real.sqrt t := le_of_not_ge h
      have hmin : Real.sqrt t ≤ t/M := (le_div_iff₀ hM).2 (by nlinarith)
      rw [min_eq_left hmin,← mul_div_assoc]
      apply (le_div_iff₀ hden).2
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hMs)]
  change |(p.1 : ℝ)-(q.1 : ℝ)|+t/(M+Real.sqrt t) ≤
      |(p.1 : ℝ)-(q.1 : ℝ)|+min (Real.sqrt t) (t/M) ∧
    |(p.1 : ℝ)-(q.1 : ℝ)|+min (Real.sqrt t) (t/M) ≤
      2*(|(p.1 : ℝ)-(q.1 : ℝ)|+t/(M+Real.sqrt t))
  constructor <;> linarith

/-- All-pair comparison with the actual positive Grushin path distance. -/
theorem coordinateGauge_bounds (p q : PositiveSpace) :
    coordinateGauge p q / 3 ≤ @dist PositiveSpace positiveMetricSpace.toDist p q ∧
      @dist PositiveSpace positiveMetricSpace.toDist p q ≤ 6*coordinateGauge p q := by
  have hc := coordinateGauge_comparison p q
  have hd := coordinateQuasidistance_bounds p q
  constructor <;> linarith

end
end RicciVerification.Grushin
