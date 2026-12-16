module

public import RicciVerification.HilbertNonembedding
public import RicciVerification.LatticeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cardinality of the actual finite configurations in Theorem 1.3.
The orbit map is injective for every positive dilation parameter; hence
its image has exactly the cardinality of the source signed-generator
word ball, with the already proved uniform polynomial bounds. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.HilbertVertical
noncomputable section

open Lattice Cartesian Cartesian.Orbit

theorem heisenbergDilation_injective {m : ℕ} {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (heisenbergDilation (m := m) t) := by
  intro h k he
  apply HeisenbergPoint.ext
  · funext j
    have hj := congrArg (fun q : HeisenbergPoint m => q.x j) he
    exact mul_left_cancel₀ ht hj
  · funext j
    have hj := congrArg (fun q : HeisenbergPoint m => q.y j) he
    exact mul_left_cancel₀ ht hj
  · have hj := congrArg (fun q : HeisenbergPoint m => q.z) he
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) hj

theorem orbitPoint_injective (p m : ℕ) :
    Function.Injective (@point p m) := by
  intro h k he
  apply HeisenbergPoint.ext
  · exact congrArg (fun q : Space p m => q.2.1) he
  · exact congrArg (fun q : Space p m => q.2.2.1) he
  · exact congrArg (fun q : Space p m => q.2.2.2) he

theorem dilatedOrbit_injective {p m n : ℕ} (hn : 0 < n) :
    Function.Injective (fun h : Point m => (point (dilated n h) : Space p m)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  exact (orbitPoint_injective p m).comp ((heisenbergDilation_injective hnR).comp (realify_injective m))

theorem orbitConfiguration_eq_image (p m n : ℕ) :
    orbitConfiguration p m n = (fun h : Point m => (point (dilated n h) : Space p m)) '' wordBall m n := by
  ext q
  simp only [orbitConfiguration, Set.mem_setOf_eq, Set.mem_image]
  constructor <;> rintro ⟨h, hh, he⟩ <;> exact ⟨h, hh, he.symm⟩

theorem orbitConfiguration_card {p m n : ℕ} (hn : 0 < n) :
    Nat.card (orbitConfiguration p m n) = wordBallCard m n := by
  rw [orbitConfiguration_eq_image, Nat.card_image_of_injective (dilatedOrbit_injective hn)]
  rfl

theorem orbitConfiguration_card_growth {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 1 ≤ n) :
    n^(2*m+2) ≤ (2 * 32^6) * Nat.card (orbitConfiguration p m n) ∧
      Nat.card (orbitConfiguration p m n) ≤ 3^5 * n^(2*m+2) := by
  rw [orbitConfiguration_card (show 0 < n by omega)]
  exact wordBallCard_growth hm hn


/-- The actual finite configurations have cardinalities tending to infinity. -/
theorem orbitConfiguration_card_tendsto (p : ℕ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    Filter.Tendsto (fun n : ℕ => Nat.card (orbitConfiguration p m n)) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro K
  filter_upwards [Filter.eventually_ge_atTop ((2 * 32^6) * (K + 1))] with n hn
  have hn1 : 1 ≤ n := by omega
  have hg := (orbitConfiguration_card_growth (p := p) hm hn1).1
  have hpow : n ≤ n^(2*m+2) := le_self_pow₀ hn1 (by omega)
  have hbig : (2 * 32^6) * (K + 1) ≤ (2 * 32^6) * Nat.card (orbitConfiguration p m n) :=
    hn.trans (hpow.trans hg)
  have hpos : 0 < (2 * 32^6 : ℕ) := by norm_num
  have hcard : K + 1 ≤ Nat.card (orbitConfiguration p m n) := Nat.le_of_mul_le_mul_left hbig hpos
  omega

end
end RicciVerification.HilbertVertical
