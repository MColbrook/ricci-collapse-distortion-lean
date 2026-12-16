module

public import RicciVerification.L1UniformCoronaParameters
public import RicciVerification.L1ActualCoronaStoppingPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Uniform ACTUAL stopping-root mass from the constructed common parameters.

Author: mathematical_review Codex AI. This implements a separately credited
AI draft with primary elaboration fixes as recorded. The author wrote the
imported uniform parameter selection, adjacent coherence, vertical prevalence
and upstream model/hierarchy suppliers and participated in shared NY/CK
planning. These authored implementations and planning are excluded from
independent review counts. Reuse's actual complete-family stopping proof,
Source's actual hierarchy/model/word data and Root's source/profile suppliers
retain their separate provenance.

One fixed natural outer factor, selected from p BEFORE ANY CUT, pays every
original horizon needed for actual stopping. The same original global A is
used, with the ACTUAL hierarchy built on actualBoundaryStarts A parent(100R),
and actual root centers in parent word ball32R. The actual active-failure
mass at R'=100R,rho=innerRadius T,levels=T+1 is DERIVED from p's proved
vertical-prevalence budget. Original source capacity/outer and finite lag
conditions remain visible; no cutoff, prefix or horizon is silently small.

The adjacent supplier comes from the proved p.adjacentSupplier at the SAME
W/epsilon selection. The fixed palette M, eta=1, angular error cap and
microscopic cutoff instantiate Reuse's proved complete sibling-family
stopping theorem. The desired top-root mass is a conclusion, not a budget,
angle charge, graph/profile or stopping-cost premise.

The final existence theorem selects p from the ACTUAL uniform parameter
constructor before all A,N,centers,radii or finite heights. This is a uniform
geometric stopping-mass result. Region eligibility/model data and graph
profile assembly are separate; no final NY endpoint or original14R horizon
upgrade is asserted. Canonical finite sums, natural products/powers, choice,
casts and proof-producing arithmetic retain pinned Lean/Mathlib original
authorship and Apache2 notices. No accepted source or canonical source is
modified; no custom axiom/global instance is added.

Any focused native check is deferred until both imported changed leaves have
accepted cached objects, and is separately receipted. No ancestor rebuild,
successful-source replay, full AX audit or Comparator claim is made.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1UniformStoppingBudget
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells L1NestedMarkedPacking
open L1CoherentStoppingHierarchy L1ActualCoronaStoppingPacking
open L1UniformCoronaParameters L1VerticalModelPrevalence L1ActualTiltedPlaneCarleson
open L1FiniteTestPacking L1CountableGoodScale L1MacroscopicChargePacking
attribute [local instance] Classical.propDecidable
variable {C : ℕ}

/-- This factor depends only on the already constructed cut-independent p. -/
def uniformOuterFactor (p : UniformParameters C 1) : ℕ :=
  418+directionBudget+prefixChargeHorizon p.n+prefixSpatial p.n

theorem uniformOuterFactor_bounds (p : UniformParameters C 1) :
    418≤uniformOuterFactor p ∧
      101+directionBudget≤uniformOuterFactor p ∧
      101+prefixChargeHorizon p.n+prefixSpatial p.n≤uniformOuterFactor p := by
  unfold uniformOuterFactor
  omega

def uniformStoppingConstant (p : UniformParameters C 1) : ℝ :=
  stoppingPackingConstant C paletteScale p.cutoff p.failureConstant

theorem uniformStoppingConstant_pos (p : UniformParameters C 1) :
    0<uniformStoppingConstant p :=
  stoppingPackingConstant_pos C paletteScale p.cutoff p.failureConstant p.failureConstant_pos.le

/-- The actual generic adjacent implication is supplied by accepted24 through
the same common selection; no component/angle stopping hypothesis is assumed. -/
theorem uniform_adjacent_control (p : UniformParameters C 1) :
    AdjacentControl p.W C p.adjacentRadius p.adjacentTolerance :=
  p.adjacentSupplier p.W p.window_adjacent

theorem uniform_horizons (p : UniformParameters C 1) {R rho N : ℕ}
    (hR : 1≤R) (hcut : p.cutoff≤R) (hrho : rho≤R)
    (hN : uniformOuterFactor p*R≤N) :
    101*R≤N ∧ 41*R+directionBudget≤N ∧
      6*rho≤N ∧ prefixChargeHorizon p.n*rho≤N ∧
      100*R+prefixSpatial p.n*rho+(p.n+1)≤N ∧ p.n+1≤100*R := by
  obtain ⟨h418,hDirection,hPrefix⟩ := uniformOuterFactor_bounds p
  have hnR : p.n+1≤R := p.cutoff_prefix.trans hcut
  have h101 : 101≤uniformOuterFactor p := by omega
  have h6 : 6≤uniformOuterFactor p := by omega
  have hCharge : prefixChargeHorizon p.n≤uniformOuterFactor p := by omega
  have hSpatial : 101+prefixSpatial p.n≤uniformOuterFactor p := by omega
  have h101N : 101*R≤N := (Nat.mul_le_mul_right R h101).trans hN
  have hDirectionR : directionBudget≤directionBudget*R :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hEnergy : 41*R+directionBudget≤N := by
    calc
      _≤(101+directionBudget)*R := by nlinarith only [hDirectionR]
      _≤uniformOuterFactor p*R := Nat.mul_le_mul_right R hDirection
      _≤N := hN
  have hlocal : 6*rho≤N := (Nat.mul_le_mul h6 hrho).trans hN
  have hcapacity : prefixChargeHorizon p.n*rho≤N :=
    (Nat.mul_le_mul hCharge hrho).trans hN
  have houter : 100*R+prefixSpatial p.n*rho+(p.n+1)≤N := by
    have hs := Nat.mul_le_mul_left (prefixSpatial p.n) hrho
    calc
      _≤100*R+prefixSpatial p.n*R+R :=
        Nat.add_le_add (Nat.add_le_add (le_refl _) hs) hnR
      _=(101+prefixSpatial p.n)*R := by ring
      _≤uniformOuterFactor p*R := Nat.mul_le_mul_right R hSpatial
      _≤N := hN
  exact ⟨h101N,hEnergy,hlocal,hcapacity,houter,by omega⟩

/-- Literal failure budget on the SAME B100R and levels0..T, derived without
any failure-mass premise. Both n+1 bounds come from the actual cutoff. -/
theorem uniform_active_failure_bound (p : UniformParameters C 1)
    (A : Finset (Point 2)) (N : ℕ) (parent : Point 2) (R T : ℕ)
    (hreg : SourceRegularThrough A C N) (hR : 1≤R) (hcut : p.cutoff≤R)
    (hLag : p.lag≤T+1) (hT : innerRadius T≤R)
    (hN : uniformOuterFactor p*R≤N) :
    (∑j∈Finset.range (T+1),
      levelMass (actualBoundaryStarts A parent (100*R))
        (verticalFailureMark p.W p.epsilon p.cutoff A) j)≤
          p.failureConstant*((100*R : ℕ) : ℝ)^5 := by
  have hHorizons := uniform_horizons p hR hcut hT hN
  have hradii : ∀j∈Finset.range (T+1),innerRadius j≤ innerRadius T := by
    intro j hj
    exact L1CommonRegionCellGeometry.innerRadius_monotone
      (by have h:=Finset.mem_range.mp hj;omega)
  have hrho : innerRadius T≤100*R := by omega
  exact p.activeFailureBudget A N parent (100*R) (innerRadius T) (T+1)
    hreg (by omega) hLag hradii hHorizons.2.2.1 hHorizons.2.2.2.1
    hHorizons.2.2.2.2.1 hrho hHorizons.2.2.2.2.2

/-- Uniform top-root mass for the ACTUAL complete-child stopping mechanism.
The source regularity and one outer factor are the only quantitative inputs. -/
theorem uniform_top_mass_bound (p : UniformParameters C 1)
    (A : Finset (Point 2)) (N : ℕ) (parent : Point 2) (R T : ℕ)
    (hreg : SourceRegularThrough A C N) (hR : 1≤R) (hcut : p.cutoff≤R)
    (hLag : p.lag≤T+1) (hT : innerRadius T≤R)
    (hN : uniformOuterFactor p*R≤N) :
    (∑v∈rootNodes (actualBoundaryStarts A parent (100*R)) T
      (actualContinue (actualBoundaryStarts A parent (100*R)) A
        p.W p.cutoff p.epsilon 1) parent (32*R),radiusWeight v)≤
        stoppingPackingConstant C paletteScale p.cutoff p.failureConstant*(R : ℝ)^5 := by
  have hHorizons := uniform_horizons p hR hcut hT hN
  have hfailure := uniform_active_failure_bound p A N parent R T hreg hR hcut hLag hT hN
  have hW : 7≤p.W := by have h:=p.window_anchors;omega
  have hmacro : 4096*(156*paletteScale)≤p.cutoff := by
    simpa only [directionBudget] using p.cutoff_angular
  have hsmall : (C : ℝ)^6*p.epsilon*((4096*(156*paletteScale) : ℕ) : ℝ)^6<1 := by
    simpa only [directionBudget] using p.epsilon_angular
  have hscale : 16≤(paletteScale : ℝ)*((1 : ℝ)/16384) := by
    simpa only [ratioTheta] using fixed_constants.2.2.2.2.1
  have hEnergy : 41*R+156*paletteScale≤N := by
    simpa only [directionBudget] using hHorizons.2.1
  exact actual_top_mass_packing A C N T p.W p.cutoff paletteScale p.adjacentRadius
    p.epsilon 1 p.adjacentTolerance p.failureConstant parent R
    fixed_constants.1 (by norm_num) le_rfl hscale p.epsilon_pos p.epsilon_adjacent
    hW p.cutoff_adjacent hmacro hsmall hreg hR hT hHorizons.1 hEnergy
    (uniform_adjacent_control p) hfailure

/-- p and both uniform constants exist by actual proved selection before ANY
cut, horizon, point or finite height. No stopping budget is assumed. -/
theorem exists_uniform_top_mass_bound (C : ℕ) :
    ∃p : UniformParameters C 1,0<uniformStoppingConstant p ∧
      ∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R T : ℕ),
        SourceRegularThrough A C N → 1≤R → p.cutoff≤R → p.lag≤T+1 →
        innerRadius T≤R → uniformOuterFactor p*R≤N →
        (∑v∈rootNodes (actualBoundaryStarts A parent (100*R)) T
          (actualContinue (actualBoundaryStarts A parent (100*R)) A
            p.W p.cutoff p.epsilon 1) parent (32*R),radiusWeight v)≤
              uniformStoppingConstant p*(R : ℝ)^5 := by
  let p := parameters C 1 (by norm_num)
  refine ⟨p,uniformStoppingConstant_pos p,?_⟩
  intro A N parent R T hreg hR hcut hLag hT hN
  exact uniform_top_mass_bound p A N parent R T hreg hR hcut hLag hT hN

end
end RicciVerification.L1UniformStoppingBudget
end

#print axioms RicciVerification.L1UniformStoppingBudget.uniformOuterFactor
#print axioms RicciVerification.L1UniformStoppingBudget.uniformOuterFactor_bounds
#print axioms RicciVerification.L1UniformStoppingBudget.uniformStoppingConstant
#print axioms RicciVerification.L1UniformStoppingBudget.uniformStoppingConstant_pos
#print axioms RicciVerification.L1UniformStoppingBudget.uniform_adjacent_control
#print axioms RicciVerification.L1UniformStoppingBudget.uniform_horizons
#print axioms RicciVerification.L1UniformStoppingBudget.uniform_active_failure_bound
#print axioms RicciVerification.L1UniformStoppingBudget.uniform_top_mass_bound
#print axioms RicciVerification.L1UniformStoppingBudget.exists_uniform_top_mass_bound
