module

public import RicciVerification.LatticeIntegerDilation
public import RicciVerification.L1WordBallPacking
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Separation and exact counting for the actual integer-dilated centers.
All statements use signed-horizontal source word balls, with arbitrary
rank and explicit scale/radius hypotheses. No coherent nesting or
compactness assumption enters. Primary GPT-6 assembly reuses the owned
coordinate bounds and disjoint-ball counting proofs, and pinned Mathlib
integer absolute-value arithmetic with original Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RicciVerification.Lattice
noncomputable section

theorem integer_mul_eq_zero_of_abs_lt {k a : ℤ} (hk : 0<k) (h : |k*a|<k) : a=0 := by
  by_contra ha
  have habs : 1≤|a| := Int.one_le_abs ha
  rw [abs_mul,abs_of_pos hk] at h
  nlinarith only [h,habs,hk]

theorem integerDilate_inv {m : ℕ} (k : ℤ) (p : Point m) :
    integerDilate k p⁻¹=(integerDilate k p)⁻¹ := by
  exact map_inv (integerDilationHom m k) p

theorem integerDilate_mem_wordBall_eq_one {m k R : ℕ} (hR : R<k) (p : Point m)
    (hp : integerDilate (k : ℤ) p∈wordBall m R) : p=1 := by
  have hk : (0 : ℤ)<k := by omega
  have hRZ : (R : ℤ)<k := by exact_mod_cast hR
  have hR0 : (0 : ℤ)≤R := by omega
  have hb := wordBall_coordinate_bounds hp
  have hx (j : Fin m) : p.x j=0 := by
    have hj := (hb.1 j).trans_lt hRZ
    exact integer_mul_eq_zero_of_abs_lt hk hj
  have hy (j : Fin m) : p.y j=0 := by
    have hj := (hb.2.1 j).trans_lt hRZ
    exact integer_mul_eq_zero_of_abs_lt hk hj
  have hz : p.z=0 := by
    have hkk : (0 : ℤ)<(k : ℤ)*(k : ℤ) := mul_pos hk hk
    have hsq : (R : ℤ)^2<(k : ℤ)*(k : ℤ) := by nlinarith only [hRZ,hR0,hk]
    have hj := hb.2.2.trans_lt hsq
    exact integer_mul_eq_zero_of_abs_lt hkk hj
  apply Point.ext
  · funext j;exact hx j
  · funext j;exact hy j
  · exact hz

theorem integerDilated_centers_wordSeparated {m k R : ℕ} (hR : 2*R<k)
    (S : Finset (Point m)) (hS : ∀g∈S,∃p : Point m,integerDilate (k : ℤ) p=g) :
    RicciVerification.L1Perimeter.WordSeparated R S := by
  intro g hg h hh hne hclose
  obtain ⟨p,hp⟩ := hS g hg
  obtain ⟨q,hq⟩ := hS h hh
  have hword : integerDilate (k : ℤ) (p⁻¹*q)∈wordBall m (2*R) := by
    rw [integerDilate_mul,integerDilate_inv,hp,hq]
    exact hclose
  have he := integerDilate_mem_wordBall_eq_one hR (p⁻¹*q) hword
  have hpq : p=q := inv_mul_eq_one.mp he
  apply hne
  rw [←hp,←hq,hpq]

theorem integerDilated_centers_packing {m k R L : ℕ} (hR : 2*R<k)
    (S : Finset (Point m)) (hS : ∀g∈S,∃p : Point m,integerDilate (k : ℤ) p=g)
    (hball : ∀g∈S,g∈wordBall m L) :
    S.card*wordBallCard m R≤wordBallCard m (L+R) := by
  exact RicciVerification.L1Perimeter.word_separated_packing_card S hball
    (integerDilated_centers_wordSeparated hR S hS)

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.integer_mul_eq_zero_of_abs_lt
#print axioms RicciVerification.Lattice.integerDilate_inv
#print axioms RicciVerification.Lattice.integerDilate_mem_wordBall_eq_one
#print axioms RicciVerification.Lattice.integerDilated_centers_wordSeparated
#print axioms RicciVerification.Lattice.integerDilated_centers_packing
