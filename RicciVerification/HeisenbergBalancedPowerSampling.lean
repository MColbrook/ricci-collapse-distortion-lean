module

public import RicciVerification.HeisenbergBalancedFlowApproximation
public import RicciVerification.HeisenbergLatticeSamplingLimit
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Powers of ONE fixed balanced step approximate real horizontal times.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream balanced directions, exact exponentials,
sampled limits and integer-window counting planning, and is excluded
from independent complete-body reviews of this implementation. The
author ran no Lean, SSH, native checks, logs or Comparator.

The integer horizontal vectors u,v are fixed. Every time sample uses
the SAME source generator g=balancedStep u v and only changes its
integer exponent floor(r*t/2). No coordinate vector is independently
rounded at each time. The actual balancedStep_zpow formula retains the
central correction 2*n*n*sum(u_i*v_i), including signed n. Its normalized
realification is EXACTLY horizontalExp((2*n/r)*integerHorizontal(u,v)).
This algebraic equality uses total real division and includes r=0.
Approximation statements retain positive natural radii tending to
infinity, and every fixed signed real time, including zero.

The actual normalized parameters are inserted in the owned sampling
limit. The target is the ACTUAL coordinateRightFlow in the fixed real
integer-horizontal direction. Three fixed time samples have convergence
of their triangle-defect integrals, with all integrability and structural
map requirements paid by the owned sampling theorem. No vanishing
defect or bad-triple asymptotic is assumed or concluded.

Strictly ordered real times give eventually strictly ordered integer
exponents. A separate finite-time bound chooses ONE natural window
constant before every natural positive radius and all three times.
The H5 regular-cut wrapper chooses ONE subsequence and ONE measurable
global indicator limit before all integer directions and real times.
Each fixed choice has the displayed local L1 convergence; no simultaneous
pointwise or AE statement over real parameters is asserted.

Every rank, including zero, and zero integer directions are included.
Nonzero projection is not needed by these convergence statements; any
later finite-orbit counting application must separately retain it.
No raw HeisenbergPoint topology/measure instance, classification,
monotonicity, corona or Naor--Young endpoint is asserted.

The actual balanced subgroup and power formulas retain their owned
primary provenance. Exact symmetric-flow, floor approximation and
sampled limits retain separately recorded draft/primary provenance.
Canonical finite sums, integer casts and ring algebra retain the pinned
Lean/Mathlib contributors' Apache2 attribution. Ordered filter limits
retain Johannes Holzl's, Mario Carneiro's and Yury Kudryashov's
attribution. Floor/interval and natural-absolute-value proofs retain
Mario Carneiro's, Kevin Kappelmann's and the original contributors'
attribution through the explicit imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace RicciVerification.HeisenbergBalancedPowerSampling
noncomputable section
open L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergTileRightActionLimits
open HeisenbergSymmetricFlow HeisenbergBalancedFlowApproximation
open HeisenbergLatticeSamplingLimit TriangleDefectStability

def integerHorizontal {m : ℕ} (u v : Fin m→ℤ) : HorizontalSpace m :=
  (fun j => (u j : ℝ),fun j => (v j : ℝ))

theorem normalized_balancedPower {m : ℕ} (r : ℝ)
    (u v : Fin m→ℤ) (n : ℤ) :
    normalizedLatticePoint r ((Lattice.balancedStep u v)^n)=
      pointEquiv m (horizontalExp ((2*(n : ℝ)/r) • integerHorizontal u v)) := by
  rw [Lattice.balancedStep_zpow]
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change r⁻¹*((2*n*u j : ℤ) : ℝ)=(2*(n : ℝ)/r)*(u j : ℝ)
      push_cast
      simp only [div_eq_mul_inv]
      ring
    · funext j
      change r⁻¹*((2*n*v j : ℤ) : ℝ)=(2*(n : ℝ)/r)*(v j : ℝ)
      push_cast
      simp only [div_eq_mul_inv]
      ring
  · change (r⁻¹)^2*((2*n*n*(∑j : Fin m, u j*v j) : ℤ) : ℝ)=
      (∑j : Fin m,
        (((2*(n : ℝ)/r)*(u j : ℝ))*((2*(n : ℝ)/r)*(v j : ℝ))))/2
    push_cast
    calc
      _=∑j : Fin m,
          ((2*(n : ℝ)^2*(r⁻¹)^2)*((u j : ℝ)*(v j : ℝ))) := by
        rw [←Finset.mul_sum]
        ring
      _=_ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _hj
        simp only [div_eq_mul_inv]
        ring

theorem normalized_floor_balancedPower {m : ℕ} (r : ℝ)
    (u v : Fin m→ℤ) (t : ℝ) :
    normalizedLatticePoint r ((Lattice.balancedStep u v)^(floorCoord r t))=
      pointEquiv m (horizontalExp ((roundedCoord r t) • integerHorizontal u v)) :=
  normalized_balancedPower r u v (floorCoord r t)

theorem continuous_integerHorizontalExpLine {m : ℕ} (u v : Fin m→ℤ) :
    Continuous (fun t : ℝ => pointEquiv m (horizontalExp (t • integerHorizontal u v))) :=
  (continuous_coordinateHorizontalExp m).comp (continuous_id.smul continuous_const)

theorem normalized_floor_balancedPower_tendsto {m : ℕ}
    (r : ℕ→ℕ) (u v : Fin m→ℤ) (t : ℝ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop) :
    Tendsto (fun j => normalizedLatticePoint (r j : ℝ)
      ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) t)))
      atTop (𝓝 (pointEquiv m (horizontalExp (t • integerHorizontal u v)))) := by
  have h := ((continuous_integerHorizontalExpLine u v).tendsto t).comp
    (tendsto_roundedCoord r t hr hrTop)
  have he :
      (fun j => normalizedLatticePoint (r j : ℝ)
        ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) t)))=
      (fun j => pointEquiv m
        (horizontalExp ((roundedCoord (r j : ℝ) t) • integerHorizontal u v))) :=
    funext (fun j => normalized_floor_balancedPower (r j : ℝ) u v t)
  rw [he]
  exact h

theorem tendsto_balancedPower_latticeSample {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ) (t : ℝ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume) atTop (𝓝 0))
    (H : ℕ) :
    Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖latticeSample (r j : ℝ)
          ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) t)) (A j) x-
          f (coordinateRightFlow (integerHorizontal u v) t x)‖ ∂volume)
      atTop (𝓝 0) := by
  have h := tendsto_latticeSample A r
    (fun j => (Lattice.balancedStep u v)^(floorCoord (r j : ℝ) t))
    (pointEquiv m (horizontalExp (t • integerHorizontal u v))) hr hrTop
    (normalized_floor_balancedPower_tendsto r u v t hr hrTop) f hf hconv H
  simpa only [coordinateRightFlow,coordinateRightTranslation] using h

theorem tendsto_balancedPower_triangleDefect {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ)
    (t : Fin 3→ℝ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume) atTop (𝓝 0))
    (H : ℕ) :
    Tendsto
      (fun j => ∫x in coordinateBox m H,triangleDefect
        (latticeSample (r j : ℝ)
          ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) (t 0))) (A j) x)
        (latticeSample (r j : ℝ)
          ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) (t 1))) (A j) x)
        (latticeSample (r j : ℝ)
          ((Lattice.balancedStep u v)^(floorCoord (r j : ℝ) (t 2))) (A j) x) ∂volume)
      atTop
      (𝓝 (∫x in coordinateBox m H,triangleDefect
        (f (coordinateRightFlow (integerHorizontal u v) (t 0) x))
        (f (coordinateRightFlow (integerHorizontal u v) (t 1) x))
        (f (coordinateRightFlow (integerHorizontal u v) (t 2) x)) ∂volume)) := by
  let a : Fin 3→ℕ→Lattice.Point m :=
    fun i j => (Lattice.balancedStep u v)^(floorCoord (r j : ℝ) (t i))
  let b : Fin 3→CoordinateSpace m :=
    fun i => pointEquiv m (horizontalExp ((t i) • integerHorizontal u v))
  have hb (i : Fin 3) :
      Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a i j)) atTop (𝓝 (b i)) :=
    normalized_floor_balancedPower_tendsto r u v (t i) hr hrTop
  have h := tendsto_latticeSample_triangleDefect A r a b hr hrTop hb f hf hconv H
  simpa only [a,b,coordinateRightFlow,coordinateRightTranslation] using h

theorem roundedCoord_lt_iff_floorCoord_lt {r : ℝ} (hr : 0<r) (s t : ℝ) :
    roundedCoord r s<roundedCoord r t ↔ floorCoord r s<floorCoord r t := by
  unfold roundedCoord
  rw [div_lt_div_iff_of_pos_right hr]
  constructor
  · intro h
    have hc : (floorCoord r s : ℝ)<(floorCoord r t : ℝ) := by linarith only [h]
    exact_mod_cast hc
  · intro h
    have hc : (floorCoord r s : ℝ)<(floorCoord r t : ℝ) := by exact_mod_cast h
    linarith only [hc]

theorem eventually_floorCoord_lt (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (s t : ℝ) (hst : s<t) :
    ∀ᶠj in atTop,floorCoord (r j : ℝ) s<floorCoord (r j : ℝ) t := by
  have h := (tendsto_roundedCoord r s hr hrTop).eventually_lt
    (tendsto_roundedCoord r t hr hrTop) hst
  filter_upwards [h] with j hj
  have hrj : 0<(r j : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
  exact (roundedCoord_lt_iff_floorCoord_lt hrj s t).mp hj

theorem eventually_floorCoord_triple_lt (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (t0 t1 t2 : ℝ) (h01 : t0<t1) (h12 : t1<t2) :
    ∀ᶠj in atTop,
      floorCoord (r j : ℝ) t0<floorCoord (r j : ℝ) t1 ∧
      floorCoord (r j : ℝ) t1<floorCoord (r j : ℝ) t2 := by
  filter_upwards [eventually_floorCoord_lt r hr hrTop t0 t1 h01,
    eventually_floorCoord_lt r hr hrTop t1 t2 h12] with j hj01 hj12
  exact ⟨hj01,hj12⟩

/-- One integer window contains all three time exponents at every positive natural scale. -/
theorem exists_floorTime_window (t : Fin 3→ℝ) :
    ∃M : ℕ,1≤M ∧ ∀r : ℕ,1≤r→∀i : Fin 3,
      floorCoord (r : ℝ) (t i)∈
        Finset.Icc (-((M*r : ℕ) : ℤ)) ((M*r : ℕ) : ℤ) := by
  obtain ⟨M,hMlarge⟩ := exists_nat_ge (max (‖t‖/2+1) 1)
  have hMnorm : ‖t‖/2+1≤(M : ℝ) :=
    (le_max_left (‖t‖/2+1) 1).trans hMlarge
  have hMone : (1 : ℝ)≤(M : ℝ) :=
    (le_max_right (‖t‖/2+1) 1).trans hMlarge
  have hM : 1≤M := by exact_mod_cast hMone
  refine ⟨M,hM,?_⟩
  intro r hr i
  have hti : |t i|≤‖t‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i
  have hC : |t i|/2+1≤(M : ℝ) := by linarith only [hti,hMnorm]
  have hNat := floorCoord_natAbs_le_natScale hr (t i) hC
  have hInt : ((floorCoord (r : ℝ) (t i)).natAbs : ℤ)≤((M*r : ℕ) : ℤ) := by
    exact_mod_cast hNat
  rw [Int.natCast_natAbs] at hInt
  exact Finset.mem_Icc.mpr (abs_le.mp hInt)

/-- One extracted global set precedes every integer direction and every real time. -/
theorem regularCut_exists_balancedPower_sampling_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃φ : ℕ→ℕ,StrictMono φ ∧
      ∃E : Set (CoordinateSpace 2),MeasurableSet E ∧
        (∀H : ℕ,IntegrableOn (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
          (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2))) ∧
        (∀H : ℕ,Tendsto
          (fun j => ∫x in coordinateBox 2 H,
            ‖scaledCutFunction (r (φ j) : ℝ) (A (φ j)) x-
              E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
          atTop (𝓝 0)) ∧
        ∀(u v : Fin 2→ℤ) (t : ℝ) (H : ℕ),Tendsto
          (fun j => ∫x in coordinateBox 2 H,
            ‖latticeSample (r (φ j) : ℝ)
              ((Lattice.balancedStep u v)^(floorCoord (r (φ j) : ℝ) t)) (A (φ j)) x-
              E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))
                (coordinateRightFlow (integerHorizontal u v) t x)‖ ∂volume)
          atTop (𝓝 0) := by
  obtain ⟨φ,hφ,E,hE,hEi,hconv,hall⟩ :=
    regularCut_exists_sampling_indicator_subsequence A r N hr hrTop B hreg hcapacity
  have hrSub : ∀j,1≤r (φ j) := fun j => hr (φ j)
  have hrTopSub : Tendsto (fun j => r (φ j)) atTop atTop :=
    hrTop.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,E,hE,hEi,hconv,?_⟩
  intro u v t H
  have h := hall
    (fun j => (Lattice.balancedStep u v)^(floorCoord (r (φ j) : ℝ) t))
    (pointEquiv 2 (horizontalExp (t • integerHorizontal u v)))
    (normalized_floor_balancedPower_tendsto (fun j => r (φ j)) u v t hrSub hrTopSub) H
  simpa only [coordinateRightFlow,coordinateRightTranslation] using h

end
end RicciVerification.HeisenbergBalancedPowerSampling

#print axioms RicciVerification.HeisenbergBalancedPowerSampling.integerHorizontal
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.normalized_balancedPower
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.normalized_floor_balancedPower
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.continuous_integerHorizontalExpLine
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.normalized_floor_balancedPower_tendsto
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.tendsto_balancedPower_latticeSample
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.tendsto_balancedPower_triangleDefect
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.roundedCoord_lt_iff_floorCoord_lt
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.eventually_floorCoord_lt
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.eventually_floorCoord_triple_lt
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.exists_floorTime_window
#print axioms RicciVerification.HeisenbergBalancedPowerSampling.regularCut_exists_balancedPower_sampling_subsequence