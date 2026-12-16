module

public import RicciVerification.L1CommonRegionCellGeometry
public import RicciVerification.L1RegularBoundaryPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual variable-radius boundary mass for the constructed resolution skeleton.
Author: primary Codex AI. Actual source gauge-to-word comparison, finite word
balls, regular crossing energy and disjoint finite sums retain their separately
credited owned authorship. Canonical finite unions/sums, group word triangle,
casts, powers and kernel order/ring APIs retain pinned Lean/Mathlib Apache 2.0
notices. No native-execution trust supports the constants.
For actual inside crossing starts whose ordered distinct pairs satisfy the
constructed skeleton gauge separation, balls of assigned radius+1 are proved
disjoint. Their actual local horizontal energies sum inside the parent budget.
Original regularity gives the fifth-power sum bound and its physical
stopping-distance corollary. Both the original radius cap and horizon are
explicit. No disjointness or mass conclusion is assumed. This pays resolution
balls only; graph approximation, angular packing and the final NY assembly
are separate obligations. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1WhitneyBoundaryMass
noncomputable section
open Lattice L1Perimeter L1CoherentStoppingDistance L1CommonRegionCellGeometry
open L1ResolvedBoundaryConeFree
attribute [local instance] Classical.propDecidable

theorem variable_balls_disjoint (S : Finset (Point 2)) (radius : Point 2 → ℕ)
    (hsep : ∀p∈S,∀q∈S,p≠q →
      ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    (S : Set (Point 2)).PairwiseDisjoint (fun p => leftWordBall p (radius p+1)) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro x hpx hqx
  have hd1 := (wordDistance_le_iff p x _).mpr hpx
  have hd2 := (wordDistance_le_iff q x _).mpr hqx
  have hd := wordDistance_triangle p x q
  rw [wordDistance_symm x q] at hd
  have hNat : wordDistance p q≤radius p+radius q+2 := by omega
  have hReal : (wordDistance p q : ℝ)≤((radius p+radius q+2 : ℕ) : ℝ) := by exact_mod_cast hNat
  have hg := (gauge_le_wordDistance p q).trans hReal
  have hs := hsep p hp q hq hpq
  push_cast at hs hg
  nlinarith [Nat.cast_nonneg (α:=ℝ) (radius p),Nat.cast_nonneg (α:=ℝ) (radius q)]

theorem variable_local_energy_sum (A S : Finset (Point 2)) (radius : Point 2 → ℕ)
    (a : Point 2) (R rho : ℕ)
    (hcenters : ∀p∈S,p∈leftWordBall a R)
    (hcap : ∀p∈S,radius p+1≤rho)
    (hsep : ∀p∈S,∀q∈S,p≠q →
      ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    (∑p∈S,leftHorizontalEnergy (cutIndicator A) p (radius p+1))≤
      leftHorizontalEnergy (cutIndicator A) a (R+rho) := by
  let e : Point 2 → ℝ := fun x => ∑step : Letter 2,‖cutIndicator A (x*step.value)-cutIndicator A x‖
  have hd := variable_balls_disjoint S radius hsep
  have hsub : S.biUnion (fun p => leftWordBall p (radius p+1))⊆leftWordBall a (R+rho) := by
    intro x hx
    obtain ⟨p,hp,hpx⟩ := Finset.mem_biUnion.mp hx
    apply (mem_leftWordBall a x).mpr
    have h := mul_mem_wordBall ((mem_leftWordBall a p).mp (hcenters p hp))
      ((mem_leftWordBall p x).mp hpx)
    exact wordBall_mono (show R+(radius p+1)≤R+rho from by have hc := hcap p hp;omega) (by simpa only [mul_assoc,mul_inv_cancel_left] using h)
  change (∑p∈S,∑x∈leftWordBall p (radius p+1),e x)≤∑x∈leftWordBall a (R+rho),e x
  rw [←Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem sourceRegularThrough_variable_boundary_mass
    {A S : Finset (Point 2)} {B N R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (radius : Point 2 → ℕ)
    (hR : 1≤R) (hN : R+rho≤N)
    (hcenters : ∀p∈S,p∈leftWordBall a R)
    (hcap : ∀p∈S,radius p+1≤rho)
    (hcross : ∀p∈S,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (hsep : ∀p∈S,∀q∈S,p≠q →
      ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    (∑p∈S,(radius p+1)^5)≤B^10*(R+rho)^5 := by
  have hlo : (∑p∈S,((radius p+1 : ℕ) : ℝ)^5)≤
      (B : ℝ)^5*(∑p∈S,leftHorizontalEnergy (cutIndicator A) p (radius p+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpA,step,hout⟩ := hcross p hp
    exact hreg.2.2.2 p step hpA hout (radius p+1) (by omega)
      (by have hc := hcap p hp;omega)
  have hsum := variable_local_energy_sum A S radius a R rho hcenters hcap hsep
  have hup := hreg.2.2.1 a (R+rho) (by omega) hN
  have hfinal : (∑p∈S,((radius p+1 : ℕ) : ℝ)^5)≤(B : ℝ)^10*((R+rho : ℕ) : ℝ)^5 := by
    calc
      _≤(B : ℝ)^5*(∑p∈S,leftHorizontalEnergy (cutIndicator A) p (radius p+1)) := hlo
      _≤(B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a (R+rho) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _≤(B : ℝ)^5*((B : ℝ)^5*((R+rho : ℕ) : ℝ)^5) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      _=(B : ℝ)^10*((R+rho : ℕ) : ℝ)^5 := by ring
  exact_mod_cast hfinal

theorem stopping_distance_mass
    {A S : Finset (Point 2)} {B N R rho kappa : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (nodes : Finset L1CoherentStoppingHierarchy.CellTag)
    (hR : 1≤R) (hkappa : 1≤kappa) (hN : R+rho≤N)
    (hcenters : ∀p∈S,p∈leftWordBall a R)
    (hcap : ∀p∈S,radiusKappa kappa nodes p+1≤rho)
    (hcross : ∀p∈S,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (hsep : ∀p∈S,∀q∈S,p≠q →
      ((64*(radiusKappa kappa nodes p+radiusKappa kappa nodes q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    (∑p∈S,(stoppingDistance nodes p)^5)≤kappa^5*B^10*(R+rho)^5 := by
  have hmass := sourceRegularThrough_variable_boundary_mass hreg a (radiusKappa kappa nodes)
    hR hN hcenters hcap hcross hsep
  have hp (p : Point 2) : stoppingDistance nodes p≤kappa*(radiusKappa kappa nodes p+1) := by
    unfold radiusKappa
    have h := Nat.mod_lt (stoppingDistance nodes p) (by omega : 0<kappa)
    have he := Nat.mod_add_div (stoppingDistance nodes p) kappa
    nlinarith only [h,he]
  calc
    _≤∑p∈S,(kappa*(radiusKappa kappa nodes p+1))^5 :=
      Finset.sum_le_sum (fun p _ => Nat.pow_le_pow_left (hp p) 5)
    _=kappa^5*(∑p∈S,(radiusKappa kappa nodes p+1)^5) := by simp only [mul_pow,Finset.mul_sum]
    _≤kappa^5*(B^10*(R+rho)^5) := Nat.mul_le_mul_left _ hmass
    _=kappa^5*B^10*(R+rho)^5 := by ring

end
end RicciVerification.L1WhitneyBoundaryMass

#print axioms RicciVerification.L1WhitneyBoundaryMass.variable_balls_disjoint
#print axioms RicciVerification.L1WhitneyBoundaryMass.variable_local_energy_sum
#print axioms RicciVerification.L1WhitneyBoundaryMass.sourceRegularThrough_variable_boundary_mass
#print axioms RicciVerification.L1WhitneyBoundaryMass.stopping_distance_mass
