module

public import RicciVerification.SnowflakeSeries

/-! Absolute error of an actual two-sided convergent scalar series. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.Snowflake
noncomputable section

theorem two_sided_geometric_error (f : ℤ → ℝ) {q t A B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hplus : ∀ n : ℕ, |f ((n : ℤ)+1)| ≤ A*q^(n+1))
    (hminus : ∀ n : ℕ, |f (-((n : ℤ)+1))| ≤ B*t^(n+1)) :
    Summable f ∧ |(∑' j : ℤ, f j)-f 0| ≤ A*q/(1-q)+B*t/(1-t) := by
  have h := two_sided_geometric_control f hq0 hq1 ht0 ht1 hplus hminus
  have hn := two_sided_geometric_control (fun j => -f j) hq0 hq1 ht0 ht1
    (fun n => by simpa only [abs_neg] using hplus n)
    (fun n => by simpa only [abs_neg] using hminus n)
  have hlow := h.2.1
  have hhigh := hn.2.1
  simp only [tsum_neg] at hhigh
  refine ⟨h.1,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

end
end RicciVerification.Snowflake
