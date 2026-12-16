module

public import RicciVerification.HeisenbergFloorTimeDefectIntegral
public import RicciVerification.HeisenbergBalancedPowerSampling
public import RicciVerification.HeisenbergDirectionDefectContinuity
public import RicciVerification.L1MacroscopicChargeBands
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual continuous-time floor-defect limits and their explicit charge-smallness consequence.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author drafted
upstream floor-time cells, balanced-power sampling, local L1 parameter
continuity and fixed-direction charge interfaces, and participated in
NY/CK planning. The author is excluded from independent complete-body
reviews of this implementation and ran no Lean, SSH, native checks,
logs or Comparator.

The first part works in every rank, including rank zero and H=0.
It proves a pointwise norm bound 2 for actual binary sampled triangle
defects. Consequently their actual coordinate-box integrals have one
bound 2*volume.real(box), uniformly in the finite cut, scale, direction,
offsets and real times. Integrability/measurability of the floor-time
functions on the finite ordered time domain comes from the already
proved finite floor-cell representation, not an assumed Fubini theorem.

Balanced powers of ONE FIXED balancedStep u v converge to the actual
horizontalExp(t*integerHorizontal u v). The owned actual sampling
interface supplies pointwise-in-time convergence of the box integrals.
Canonical dominated convergence is then instantiated with the proved
constant domination and finite time-domain volume. Thus convergence of
the OUTER time integrals is proved here, not taken as a premise.

For H5, normalized ACTUAL macroscopicWeightedCharge / r^6 -> 0 is an
EXPLICIT geometric hypothesis for each required box and time window.
It is not derived here from regularity or fixed-direction packing.
The exact owned nat-cast bridge and constant 96*(2*M+3)^3 squeeze the
floor-time integrals to zero. DCT identifies the continuous-time
integral, and actual nonnegativity and integrability yield AE zero.
The proved time-parameter continuity and canonical positive-open-measure
interface upgrade this to EVERY ordered triple in the open time domain.
Archimedean choice of a natural M>=1 covers every finite ordered triple.

The final indicator wrapper derives local integrability on each finite
coordinate box from measurability of E. No global L1 integrability or
continuity of its indicator is assumed. Radii are positive natural
scales tending to infinity; directions and the original finite cuts in
all run charges retain their actual owned definitions. Nonzero projected
balancedStep is explicit exactly where its run-charge supplier needs it.

Paid here: genuine DCT for the actual floor-time quantities and the
analytic consequence of the explicit normalized-charge-smallness input.
Unpaid: obtaining that input, all-direction good-region/corona arguments,
linewise Fubini/no-alternation/classification, and the NY endpoint.
This module does not duplicate the separately authored horizontal-line
no-alternation supplier or assert zero without its stated hypotheses.

DominatedConvergence retains Zhouhang Zhou's, Yury Kudryashov's, Patrick
Massot's and Louis (Yiyang) Liu's pinned Mathlib Apache2 attribution.
Bochner integrals, constant integrability and integral-zero interfaces
retain their original contributors, including Zhouhang Zhou, Johannes
Holzl, Mario Carneiro, Sebastien Gouezel and Remy Degenne. The positive
open-measure continuity theorem retains Yury Kudryashov's attribution.
Owned coordinate boxes, sampling, floor cells and parameter-continuity
modules retain their separately recorded draft/primary provenance.
No raw HeisenbergPoint topology, measure or CC identification is added. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RicciVerification.HeisenbergFloorTimeDefectLimit
noncomputable section
open L1Perimeter TriangleDefectStability
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergLatticeSamplingLimit
open HeisenbergSampledDefectIntegral HeisenbergBalancedFlowApproximation
open HeisenbergBalancedPowerSampling HeisenbergSymmetricFlow
open HeisenbergFloorTimeDefectIntegral HeisenbergDirectionDefectContinuity
open L1MacroscopicChargeBands

def boxDefectBound (m H : ℕ) : ℝ :=
  2*(volume : Measure (CoordinateSpace m)).real (coordinateBox m H)

theorem boxDefectBound_nonneg (m H : ℕ) : 0≤boxDefectBound m H := by
  unfold boxDefectBound
  exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem sampledTriangleDefect_norm_le_two {m : ℕ}
    (r : ℝ) (A : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m)
    (x : CoordinateSpace m) :
    ‖triangleDefect (latticeSample r a0 A x) (latticeSample r a1 A x)
      (latticeSample r a2 A x)‖≤2 := by
  have hb0 : latticeSample r a0 A x=0 ∨ latticeSample r a0 A x=1 := by
    unfold latticeSample
    exact cutIndicator_binary A _
  have hb1 : latticeSample r a1 A x=0 ∨ latticeSample r a1 A x=1 := by
    unfold latticeSample
    exact cutIndicator_binary A _
  have hb2 : latticeSample r a2 A x=0 ∨ latticeSample r a2 A x=1 := by
    unfold latticeSample
    exact cutIndicator_binary A _
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
    rcases hb2 with h2 | h2 <;> norm_num [triangleDefect,h0,h1,h2]

theorem floorTimeDefect_nonneg {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Lattice.Point m)) (g : Lattice.Point m) (t : TimeTriple) :
    0≤floorTimeDefect r H A g t :=
  offsetDefectIntegral_nonneg r H A g (floorTimeIndex r t)

theorem floorTimeDefect_norm_le {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Lattice.Point m)) (g : Lattice.Point m) (t : TimeTriple) :
    ‖floorTimeDefect r H A g t‖≤boxDefectBound m H := by
  rw [floorTimeDefect_apply]
  have hi : IntegrableOn (fun _x : CoordinateSpace m => (2 : ℝ)) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (coordinateBox_volume_ne_top m H)
  have hnorm := norm_integral_le_of_norm_le
    (μ:=(volume : Measure (CoordinateSpace m)).restrict (coordinateBox m H))
    (f:=fun x => triangleDefect
      (latticeSample r (g^(floorCoord r t.1)) A x)
      (latticeSample r (g^(floorCoord r t.2.1)) A x)
      (latticeSample r (g^(floorCoord r t.2.2)) A x))
    hi (Eventually.of_forall (fun x => sampledTriangleDefect_norm_le_two r A _ _ _ x))
  calc
    _≤∫_x in coordinateBox m H,(2 : ℝ) ∂volume := hnorm
    _=boxDefectBound m H := by
      rw [setIntegral_const,smul_eq_mul]
      exact mul_comm _ _

theorem isOpen_timeDomain (M : ℕ) : IsOpen (timeDomain M) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)))

theorem floorTimeDefect_pointwise_tendsto {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H : ℕ) (t : TimeTriple) :
    Tendsto (fun j => floorTimeDefect (r j : ℝ) H (A j) (Lattice.balancedStep u v) t)
      atTop (𝓝 (horizontalDefectIntegral f H (integerHorizontal u v) t)) := by
  let times : Fin 3→ℝ := fun i => if i=0 then t.1 else if i=1 then t.2.1 else t.2.2
  have h := tendsto_balancedPower_triangleDefect A r u v times hr hrTop f hf hconv H
  simpa [times,floorTimeDefect_apply,horizontalDefectIntegral_apply] using h

theorem horizontalDefectIntegral_norm_le_of_cut_limit {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H : ℕ) (t : TimeTriple) :
    ‖horizontalDefectIntegral f H (integerHorizontal u v) t‖≤boxDefectBound m H := by
  apply le_of_tendsto (floorTimeDefect_pointwise_tendsto A r u v hr hrTop f hf hconv H t).norm
  exact Eventually.of_forall
    (fun j => floorTimeDefect_norm_le (r j : ℝ) H (A j) (Lattice.balancedStep u v) t)

theorem integrableOn_horizontalDefectIntegral_of_cut_limit {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H M : ℕ) :
    IntegrableOn (horizontalDefectIntegral f H (integerHorizontal u v)) (timeDomain M)
      (volume : Measure TimeTriple) := by
  have hc : IntegrableOn (fun _t : TimeTriple => boxDefectBound m H) (timeDomain M)
      (volume : Measure TimeTriple) :=
    integrableOn_const (timeDomain_volume_ne_top M)
  apply hc.mono' (continuous_timeDefectIntegral f hf H (integerHorizontal u v)).aestronglyMeasurable
  exact Eventually.of_forall
    (fun t => horizontalDefectIntegral_norm_le_of_cut_limit A r u v hr hrTop f hf hconv H t)

/-- Genuine dominated convergence for the ACTUAL outer time integrals. -/
theorem tendsto_integral_floorTimeDefect {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ) (u v : Fin m→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace m→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H M : ℕ) :
    Tendsto
      (fun j => ∫t in timeDomain M,
        floorTimeDefect (r j : ℝ) H (A j) (Lattice.balancedStep u v) t ∂volume)
      atTop (𝓝 (∫t in timeDomain M,
        horizontalDefectIntegral f H (integerHorizontal u v) t ∂volume)) := by
  apply tendsto_integral_of_dominated_convergence
    (μ:=(volume : Measure TimeTriple).restrict (timeDomain M))
    (fun _t : TimeTriple => boxDefectBound m H)
  · intro j
    exact (integrableOn_floorTimeDefect (hr j) H M (A j) (Lattice.balancedStep u v)).aestronglyMeasurable
  · exact integrableOn_const (timeDomain_volume_ne_top M)
  · intro j
    exact Eventually.of_forall
      (fun t => floorTimeDefect_norm_le (r j : ℝ) H (A j) (Lattice.balancedStep u v) t)
  · exact Eventually.of_forall
      (fun t => floorTimeDefect_pointwise_tendsto A r u v hr hrTop f hf hconv H t)

theorem integral_floorTimeDefect_le_macroscopicCharge {r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Lattice.Point 2)) (g : Lattice.Point 2)
    (hg : g.x≠0 ∨ g.y≠0) :
    (∫t in timeDomain M,floorTimeDefect (r : ℝ) H A g t ∂volume)≤
      96*(2*(M : ℝ)+3)^3*(macroscopicWeightedCharge A g hg H M r/(r : ℝ)^6) := by
  have h := integral_floorTimeDefect_H5_source_le hr H M A g hg
  rw [macroscopicWeightedCharge_eq_natCast]
  simpa only [div_eq_mul_inv,mul_assoc] using h

/-- Charge-smallness remains explicit and is not inferred from regularity. -/
theorem tendsto_integral_floorTimeDefect_zero_of_charge
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ) (hr : ∀j,1≤r j)
    (g : Lattice.Point 2) (hg : g.x≠0 ∨ g.y≠0) (H M : ℕ)
    (hcharge : Tendsto
      (fun j => macroscopicWeightedCharge (A j) g hg H M (r j)/(r j : ℝ)^6)
      atTop (𝓝 0)) :
    Tendsto
      (fun j => ∫t in timeDomain M,floorTimeDefect (r j : ℝ) H (A j) g t ∂volume)
      atTop (𝓝 0) := by
  have hmajor : Tendsto
      (fun j => 96*(2*(M : ℝ)+3)^3*
        (macroscopicWeightedCharge (A j) g hg H M (r j)/(r j : ℝ)^6))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hcharge
  exact squeeze_zero
    (fun j => integral_nonneg (fun t => floorTimeDefect_nonneg (r j : ℝ) H (A j) g t))
    (fun j => integral_floorTimeDefect_le_macroscopicCharge (hr j) H M (A j) g hg)
    hmajor

theorem integral_horizontalDefectIntegral_eq_zero_of_charge
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ) (u v : Fin 2→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
    (f : CoordinateSpace 2→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox 2 H)
      (volume : Measure (CoordinateSpace 2)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H M : ℕ)
    (hcharge : Tendsto
      (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
        (r j : ℝ)^6) atTop (𝓝 0)) :
    (∫t in timeDomain M,horizontalDefectIntegral f H (integerHorizontal u v) t ∂volume)=0 := by
  have hDCT := tendsto_integral_floorTimeDefect A r u v hr hrTop f hf hconv H M
  have hzero := tendsto_integral_floorTimeDefect_zero_of_charge
    A r hr (Lattice.balancedStep u v) hg H M hcharge
  exact tendsto_nhds_unique hDCT hzero

/-- Actual continuous time-parameter dependence upgrades AE zero to every
point of the OPEN ordered time domain, using actual product Lebesgue positivity. -/
theorem horizontalDefectIntegral_eq_zero_on_timeDomain
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ) (u v : Fin 2→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
    (f : CoordinateSpace 2→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox 2 H)
      (volume : Measure (CoordinateSpace 2)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0)) (H M : ℕ)
    (hcharge : Tendsto
      (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
        (r j : ℝ)^6) atTop (𝓝 0)) (t : TimeTriple) (ht : t∈timeDomain M) :
    horizontalDefectIntegral f H (integerHorizontal u v) t=0 := by
  have hzero := integral_horizontalDefectIntegral_eq_zero_of_charge
    A r u v hr hrTop hg f hf hconv H M hcharge
  have hint := integrableOn_horizontalDefectIntegral_of_cut_limit
    A r u v hr hrTop f hf hconv H M
  have hnonneg : ∀s : TimeTriple,0≤horizontalDefectIntegral f H (integerHorizontal u v) s :=
    fun s => translatedDefectIntegral_nonneg f H (horizontalParameters (integerHorizontal u v,s))
  have hAE :
      (horizontalDefectIntegral f H (integerHorizontal u v)) =ᵐ[
        (volume : Measure TimeTriple).restrict (timeDomain M)] (fun _s : TimeTriple => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero
  have hpoint : Set.EqOn
      (horizontalDefectIntegral f H (integerHorizontal u v))
      (fun _s : TimeTriple => (0 : ℝ)) (timeDomain M) :=
    Measure.eqOn_open_of_ae_eq (μ:=(volume : Measure TimeTriple)) hAE (isOpen_timeDomain M)
      (continuous_timeDefectIntegral f hf H (integerHorizontal u v)).continuousOn
      continuous_const.continuousOn
  exact hpoint ht

/-- One fixed balanced direction, every coordinate box and every finite sorted
real triple. Actual normalized-charge convergence for each natural window is explicit. -/
theorem horizontalDefectIntegral_zero_all_ordered
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ) (u v : Fin 2→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
    (f : CoordinateSpace 2→ℝ)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox 2 H)
      (volume : Measure (CoordinateSpace 2)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,‖scaledCutFunction (r j : ℝ) (A j) x-f x‖ ∂volume)
      atTop (𝓝 0))
    (hcharges : ∀H M : ℕ,1≤M→Tendsto
      (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
        (r j : ℝ)^6) atTop (𝓝 0)) :
    ∀(H : ℕ)(t : TimeTriple),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral f H (integerHorizontal u v) t=0 := by
  intro H t ht01 ht12
  obtain ⟨M,hMbig⟩ := exists_nat_gt (max (1 : ℝ) (max (-t.1) t.2.2))
  have hMreal : (1 : ℝ)≤(M : ℝ) :=
    (le_max_left (1 : ℝ) (max (-t.1) t.2.2)).trans hMbig.le
  have hM : 1≤M := by exact_mod_cast hMreal
  have hneg : -t.1<(M : ℝ) :=
    ((le_max_left (-t.1) t.2.2).trans
      (le_max_right (1 : ℝ) (max (-t.1) t.2.2))).trans_lt hMbig
  have hlast : t.2.2<(M : ℝ) :=
    ((le_max_right (-t.1) t.2.2).trans
      (le_max_right (1 : ℝ) (max (-t.1) t.2.2))).trans_lt hMbig
  have ht : t∈timeDomain M := ⟨by linarith only [hneg],ht01,ht12,hlast⟩
  exact horizontalDefectIntegral_eq_zero_on_timeDomain
    A r u v hr hrTop hg f hf hconv H M (hcharges H M hM) t ht

theorem integrableOn_indicator_one_boxes {m : ℕ} (E : Set (CoordinateSpace m))
    (hE : MeasurableSet E) :
    ∀H : ℕ,IntegrableOn (E.indicator (fun _x : CoordinateSpace m => (1 : ℝ)))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
  intro H
  have hconst : IntegrableOn (fun _x : CoordinateSpace m => (1 : ℝ))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (coordinateBox_volume_ne_top m H)
  exact Integrable.indicator hconst hE

/-- Concrete local cut-to-indicator application. No global integrability of the
indicator, linewise AE theorem, no-alternation or classification premise is added. -/
theorem indicator_horizontalDefectIntegral_zero_all_ordered
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ) (u v : Fin 2→ℤ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-
          E.indicator (fun _y : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0))
    (hcharges : ∀H M : ℕ,1≤M→Tendsto
      (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
        (r j : ℝ)^6) atTop (𝓝 0)) :
    ∀(H : ℕ)(t : TimeTriple),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral
        (E.indicator (fun _x : CoordinateSpace 2 => (1 : ℝ))) H (integerHorizontal u v) t=0 :=
  horizontalDefectIntegral_zero_all_ordered A r u v hr hrTop hg
    (E.indicator (fun _x : CoordinateSpace 2 => (1 : ℝ)))
    (integrableOn_indicator_one_boxes E hE) hconv hcharges

end
end RicciVerification.HeisenbergFloorTimeDefectLimit

#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.boxDefectBound
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.boxDefectBound_nonneg
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.sampledTriangleDefect_norm_le_two
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.floorTimeDefect_nonneg
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.floorTimeDefect_norm_le
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.isOpen_timeDomain
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.floorTimeDefect_pointwise_tendsto
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.horizontalDefectIntegral_norm_le_of_cut_limit
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.integrableOn_horizontalDefectIntegral_of_cut_limit
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.tendsto_integral_floorTimeDefect
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.integral_floorTimeDefect_le_macroscopicCharge
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.tendsto_integral_floorTimeDefect_zero_of_charge
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.integral_horizontalDefectIntegral_eq_zero_of_charge
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.horizontalDefectIntegral_eq_zero_on_timeDomain
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.horizontalDefectIntegral_zero_all_ordered
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.integrableOn_indicator_one_boxes
#print axioms RicciVerification.HeisenbergFloorTimeDefectLimit.indicator_horizontalDefectIntegral_zero_all_ordered