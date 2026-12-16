module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary kernel-checked discrete density growth. The proof uses
integer sixth powers only; no root rounding, asymptotic approximation or
native numerical execution is trusted. The actual source-cut recurrence
is discharged separately in L1MinimizerDensity. -/
@[expose] public section
set_option maxHeartbeats 1300000
namespace RicciVerification.L1Perimeter

lemma succ_sixth_power_le {n : ℕ} (hn : 1 ≤ n) :
    (n+1)^6 ≤ n^6+63*n^5 := by
  have hn0 : 0<n := by omega
  have h0 : 1 ≤ n^5 := by simpa using Nat.pow_le_pow_left hn 5
  have h1 : n ≤ n^5 := by simpa using Nat.pow_le_pow_right hn0 (show 1 ≤ 5 by decide)
  have h2 : n^2 ≤ n^5 := Nat.pow_le_pow_right hn0 (by decide)
  have h3 : n^3 ≤ n^5 := Nat.pow_le_pow_right hn0 (by decide)
  have h4 : n^4 ≤ n^5 := Nat.pow_le_pow_right hn0 (by decide)
  calc
    (n+1)^6 = n^6+6*n^5+15*n^4+20*n^3+15*n^2+6*n+1 := by ring
    _ ≤ _ := by nlinarith

/-- Genuine finite discrete ODE estimate. Positive initial volume and
v^5 <= C(delta v)^6 force sixth-power volume growth. The coefficient
condition is an explicit numerical inequality, discharged for the actual
source constants in the geometric application. -/
theorem discrete_sixth_power_growth (w : ℕ → ℕ) {N C M : ℕ}
    (hM : 1 ≤ M) (hCoeff : 63^6*C ≤ M^6) (hStart : 1 ≤ w 0)
    (hMono : ∀ n < N, w n ≤ w (n+1))
    (hRec : ∀ n < N, (w n)^5 ≤ C*(w (n+1)-w n)^6) :
    (N+1)^6 ≤ M^6*w N := by
  have hAll (n : ℕ) : n ≤ N → (n+1)^6 ≤ M^6*w n := by
    induction n with
    | zero =>
      intro hn
      have hM6 : 1 ≤ M^6 := by simpa using Nat.pow_le_pow_left hM 6
      simpa only [Nat.zero_add,one_pow,Nat.one_mul] using (Nat.mul_le_mul hM6 hStart)
    | succ n ih =>
      intro hn
      have hnN : n<N := by omega
      have hih := ih (by omega)
      let d := w (n+1)-w n
      have hd : w n+d=w (n+1) := by dsimp [d];have hh := hMono n hnN;omega
      have hRecN : (w n)^5 ≤ C*d^6 := hRec n hnN
      have hRoot : (63*(n+1)^5)^6 ≤ (M^6*d)^6 := by
        calc
          (63*(n+1)^5)^6 = 63^6*((n+1)^6)^5 := by ring
          _ ≤ 63^6*(M^6*w n)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hih 5)
          _ = M^30*63^6*(w n)^5 := by ring
          _ ≤ M^30*63^6*(C*d^6) := Nat.mul_le_mul_left _ hRecN
          _ = M^30*(63^6*C)*d^6 := by ring
          _ ≤ M^30*M^6*d^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCoeff)
          _ = _ := by ring
      have hGain : 63*(n+1)^5 ≤ M^6*d := (Nat.pow_le_pow_iff_left (by decide)).mp hRoot
      calc
        (n+1+1)^6 ≤ (n+1)^6+63*(n+1)^5 := succ_sixth_power_le (by omega)
        _ ≤ M^6*w n+M^6*d := Nat.add_le_add hih hGain
        _ = M^6*w (n+1) := by rw [←Nat.mul_add,hd]
  exact hAll N le_rfl

#print axioms succ_sixth_power_le
#print axioms discrete_sixth_power_growth

end RicciVerification.L1Perimeter
