module

public import RicciVerification.GrushinCentralBound

/-! Coordinate estimates for the actual positive Grushin path metric.
The comparison expression is the one used in Jang-Mei Wu, Bilipschitz
embedding of Grushin plane in R^3, Ann. SNS Pisa (5) 14 (2015), p. 642,
DOI 10.2422/2036-2145.201208_008. The bounds below are proved directly
from the previously checked metric derivative and three-segment path
estimates; no distance-comparison theorem from the paper is assumed.
The smooth-boundary completion and its embedding remain separate. -/
@[expose] public section
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin
noncomputable section

/-- The positive-radius coordinate expression in Wu's argument. -/
def coordinateQuasidistance (p q : PositiveSpace) : ℝ :=
  |(p.1 : ℝ)-(q.1 : ℝ)| +
    min (Real.sqrt |p.2-q.2|) (|p.2-q.2| / max (p.1 : ℝ) (q.1 : ℝ))

private theorem max_radial_path (r s : ℝ) :
    |r-max r s|+|s-max r s|=|r-s| := by
  rcases le_total r s with h | h
  · rw [max_eq_right h,sub_self,abs_zero,add_zero]
  · rw [max_eq_left h,sub_self,abs_zero,zero_add,abs_sub_comm]

/-- The coordinate expression is at most three times actual distance. -/
theorem coordinateQuasidistance_le (p q : PositiveSpace) :
    coordinateQuasidistance p q ≤ 3 * @dist PositiveSpace positiveMetricSpace.toDist p q := by
  let d := @dist PositiveSpace positiveMetricSpace.toDist p q
  let M := max (p.1 : ℝ) (q.1 : ℝ)
  let t := |p.2-q.2|
  have hd : 0 ≤ d := @dist_nonneg PositiveSpace positiveMetricSpace.toPseudoMetricSpace p q
  have hM : 0 < M := lt_of_lt_of_le p.1.property (le_max_left _ _)
  have ht : 0 ≤ t := abs_nonneg _
  have hc : t ≤ (M+d)*d := by
    have h := central_distance_bound p q
    have hpd : (p.1 : ℝ) ≤ M := le_max_left _ _
    have he : |q.2-p.2|=t := abs_sub_comm _ _
    rw [he] at h
    dsimp [d]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hm : min (Real.sqrt t) (t/M) ≤ 2*d := by
    by_cases hMd : M ≤ d
    · apply (min_le_left _ _).trans
      apply (Real.sqrt_le_iff).2
      constructor
      · positivity
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr hMd)]
    · apply (min_le_right _ _).trans
      apply (div_le_iff₀ hM).2
      nlinarith [mul_nonneg hd (sub_nonneg.mpr (le_of_not_ge hMd))]
  have hr := radial_dist_le p q
  change |(p.1 : ℝ)-(q.1 : ℝ)| + min (Real.sqrt t) (t/M) ≤ 3*d
  linarith

/-- Three explicit path segments give the matching global upper bound. -/
theorem dist_le_coordinateQuasidistance (p q : PositiveSpace) :
    @dist PositiveSpace positiveMetricSpace.toDist p q ≤ 3 * coordinateQuasidistance p q := by
  let M := max (p.1 : ℝ) (q.1 : ℝ)
  let t := |p.2-q.2|
  have hM : 0 < M := lt_of_lt_of_le p.1.property (le_max_left _ _)
  have ht : 0 ≤ t := abs_nonneg _
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt t)^2=t := Real.sq_sqrt ht
  have hr : 0 ≤ |(p.1 : ℝ)-(q.1 : ℝ)| := abs_nonneg _
  by_cases h : Real.sqrt t ≤ M
  · have hb := three_segment_distance_le p q (⟨M,hM⟩ : positiveRadii)
    have hmin : t/M ≤ Real.sqrt t := (div_le_iff₀ hM).2 (by nlinarith)
    change @dist PositiveSpace positiveMetricSpace.toDist p q ≤
      3*(|(p.1 : ℝ)-(q.1 : ℝ)|+min (Real.sqrt t) (t/M))
    rw [min_eq_right hmin]
    have hp := max_radial_path (p.1 : ℝ) (q.1 : ℝ)
    change |(p.1 : ℝ)-M|+|(q.1 : ℝ)-M|= _ at hp
    change @dist PositiveSpace positiveMetricSpace.toDist p q ≤
      |(p.1 : ℝ)-M|+|(q.1 : ℝ)-M|+t/M at hb
    rw [hp] at hb
    have hdiv : 0 ≤ t/M := div_nonneg ht hM.le
    linarith
  · have hMs : M ≤ Real.sqrt t := le_of_not_ge h
    have hs0 : 0 < Real.sqrt t := hM.trans_le hMs
    have hp : (p.1 : ℝ) ≤ Real.sqrt t := (le_max_left _ _).trans hMs
    have hq : (q.1 : ℝ) ≤ Real.sqrt t := (le_max_right _ _).trans hMs
    have hb := three_segment_distance_le p q (⟨Real.sqrt t,hs0⟩ : positiveRadii)
    have hmin : Real.sqrt t ≤ t/M := (le_div_iff₀ hM).2 (by nlinarith)
    have hdiv : t/Real.sqrt t=Real.sqrt t := (div_eq_iff hs0.ne').2 (by nlinarith)
    change @dist PositiveSpace positiveMetricSpace.toDist p q ≤
      |(p.1 : ℝ)-Real.sqrt t|+|(q.1 : ℝ)-Real.sqrt t|+t/Real.sqrt t at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr hq),hdiv] at hb
    change @dist PositiveSpace positiveMetricSpace.toDist p q ≤
      3*(|(p.1 : ℝ)-(q.1 : ℝ)|+min (Real.sqrt t) (t/M))
    rw [min_eq_left hmin]
    have hp0 : 0 < (p.1 : ℝ) := p.1.property
    have hq0 : 0 < (q.1 : ℝ) := q.1.property
    linarith

/-- A direct, uniformly quantitative version of the distance formula. -/
theorem coordinateQuasidistance_bounds (p q : PositiveSpace) :
    coordinateQuasidistance p q / 3 ≤ @dist PositiveSpace positiveMetricSpace.toDist p q ∧
    @dist PositiveSpace positiveMetricSpace.toDist p q ≤ 3*coordinateQuasidistance p q := by
  constructor
  · linarith [coordinateQuasidistance_le p q]
  · exact dist_le_coordinateQuasidistance p q

end
end RicciVerification.Grushin
