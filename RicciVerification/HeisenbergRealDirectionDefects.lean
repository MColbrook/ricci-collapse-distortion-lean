module

public import RicciVerification.HeisenbergFloorTimeDefectLimit
public import RicciVerification.HeisenbergHorizontalLineNoAlternation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Actual extension of vanishing horizontal defects to every real direction.
Primary GPT-6 assembly reuses the owned signed-floor direction approximation,
actual joint defect continuity, fixed-generator dominated-convergence result
and measurable horizontal-line classification. Their separately recorded
mathematical_review/source_inventory/primary authorship is retained.
Canonical scalar-action algebra, convergence and uniqueness of real limits
retain original Lean/Mathlib Apache2 attribution, including Jeremy Avigad,
Johannes Holzl, Patrick Massot, Yury Kudryashov and Mario Carneiro.

A positive scalar on the direction is absorbed into all three real times.
Every real horizontal vector is the limit of its actual rounded vectors,
each a positive scalar times a pair of integer vectors. This derives zero
defect in every real direction from zero in all integer directions, without
assuming a density or direction-extension conclusion. No common exceptional
set over the uncountable direction space is asserted.

The H5 application retains measurable E, local convergence of the actual
scaled finite cuts, positive divergent natural radii and the EXPLICIT
vanishing of each actual normalized macroscopic charge for every fixed
integer direction, box and positive natural time window. Zero integer
directions are paid algebraically. The charge premise is not derived here
from regularity or packing. The conclusion is zero spatial defect for all
real directions and ordered time triples, and hence for each fixed direction
an AE-basepoint AE empty/full/open-ray representative of the actual line cut.
No multidimensional halfspace classification, corona or NY endpoint is claimed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology
namespace RicciVerification.HeisenbergRealDirectionDefects
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergSymmetricCoordinates HeisenbergSymmetricFlow
open HeisenbergBalancedFlowApproximation HeisenbergBalancedPowerSampling
open HeisenbergDirectionDefectContinuity HeisenbergFloorTimeDefectLimit
open HeisenbergHorizontalLineNoAlternation L1MacroscopicChargeBands
open HeisenbergCoordinateBoxApproximation

abbrev TimeTriple := ℝ×(ℝ×ℝ)

def scaleTimes (c : ℝ) (t : TimeTriple) : TimeTriple :=
  (c*t.1,(c*t.2.1,c*t.2.2))

theorem horizontalParameters_smul {m : ℕ} (v : HorizontalSpace m)
    (c : ℝ) (t : TimeTriple) :
    horizontalParameters (c • v,t)=horizontalParameters (v,scaleTimes c t) := by
  have hs (s : ℝ) : s • (c • v)=(c*s) • v := by rw [smul_smul,mul_comm]
  simp only [horizontalParameters,scaleTimes,hs]

theorem horizontalDefectIntegral_smul {m : ℕ} (f : CoordinateSpace m→ℝ)
    (H : ℕ) (v : HorizontalSpace m) (c : ℝ) (t : TimeTriple) :
    horizontalDefectIntegral f H (c • v) t=
      horizontalDefectIntegral f H v (scaleTimes c t) := by
  unfold horizontalDefectIntegral
  rw [horizontalParameters_smul]

theorem roundedHorizontal_eq_smul_integer {m : ℕ} (r : ℝ) (v : HorizontalSpace m) :
    roundedHorizontal r v=(2/r) • integerHorizontal
      (fun j => floorCoord r (v.1 j)) (fun j => floorCoord r (v.2 j)) := by
  apply Prod.ext
  · funext j
    change 2*(floorCoord r (v.1 j) : ℝ)/r=(2/r)*(floorCoord r (v.1 j) : ℝ)
    ring
  · funext j
    change 2*(floorCoord r (v.2 j) : ℝ)/r=(2/r)*(floorCoord r (v.2 j) : ℝ)
    ring

theorem horizontalDefectIntegral_zero_of_integer_directions {m : ℕ}
    (f : CoordinateSpace m→ℝ)
    (hf : ∀K : ℕ,IntegrableOn f (coordinateBox m K)
      (volume : Measure (CoordinateSpace m))) (H : ℕ)
    (hz : ∀(u v : Fin m→ℤ) (t : TimeTriple),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral f H (integerHorizontal u v) t=0)
    (w : HorizontalSpace m) (t : TimeTriple) (h01 : t.1<t.2.1) (h12 : t.2.1<t.2.2) :
    horizontalDefectIntegral f H w t=0 := by
  let r : ℕ→ℕ := fun n => n+1
  have hr (n : ℕ) : 1≤r n := by dsimp [r]; omega
  have hrMono : StrictMono r := by intro a b hab; dsimp [r]; omega
  have hv : Tendsto (fun n => roundedHorizontal (r n : ℝ) w) atTop (𝓝 w) :=
    tendsto_roundedHorizontal r w hr hrMono.tendsto_atTop
  have hseq (n : ℕ) : horizontalDefectIntegral f H (roundedHorizontal (r n : ℝ) w) t=0 := by
    have hrR : 0<(r n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr n))
    have hc : 0<2/(r n : ℝ) := div_pos (by norm_num) hrR
    rw [roundedHorizontal_eq_smul_integer,horizontalDefectIntegral_smul]
    exact hz _ _ _ (mul_lt_mul_of_pos_left h01 hc) (mul_lt_mul_of_pos_left h12 hc)
  have hlimit : Tendsto
      (fun n => horizontalDefectIntegral f H (roundedHorizontal (r n : ℝ) w) t)
      atTop (𝓝 (horizontalDefectIntegral f H w t)) :=
    ((continuous_directionDefectIntegral f hf H t.1 t.2.1 t.2.2).tendsto w).comp hv
  have heq : (fun n => horizontalDefectIntegral f H (roundedHorizontal (r n : ℝ) w) t)=
      (fun _ : ℕ => (0 : ℝ)) := funext hseq
  have hzero : Tendsto
      (fun n => horizontalDefectIntegral f H (roundedHorizontal (r n : ℝ) w) t)
      atTop (𝓝 0) := by rw [heq]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlimit hzero

theorem coordinateRightFlow_zero_direction {m : ℕ} (t : ℝ) (x : CoordinateSpace m) :
    coordinateRightFlow (0 : HorizontalSpace m) t x=x := by
  simp [coordinateRightFlow,horizontalExp,horizontalPairing,pointEquiv,coordinateMul]

theorem horizontalDefectIntegral_zero_direction {m : ℕ} (f : CoordinateSpace m→ℝ)
    (H : ℕ) (t : TimeTriple) :
    horizontalDefectIntegral f H (0 : HorizontalSpace m) t=0 := by
  rw [horizontalDefectIntegral_apply]
  simp only [coordinateRightFlow_zero_direction,TriangleDefectStability.triangleDefect,
    sub_self,norm_zero,zero_add,integral_zero]

theorem all_integer_defect_zero_of_charge
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-
          E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0))
    (hcharges : ∀(u v : Fin 2→ℤ)
      (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
      (H M : ℕ),1≤M→Tendsto
        (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
          (r j : ℝ)^6) atTop (𝓝 0)) :
    ∀(H : ℕ)(u v : Fin 2→ℤ)(t : TimeTriple),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H (integerHorizontal u v) t=0 := by
  intro H u v t h01 h12
  by_cases hu : u=0
  · by_cases hv : v=0
    · subst u; subst v
      have hz : integerHorizontal (0 : Fin 2→ℤ) (0 : Fin 2→ℤ)=(0 : HorizontalSpace 2) := by
        apply Prod.ext <;> funext j <;> norm_num [integerHorizontal]
      rw [hz]
      exact horizontalDefectIntegral_zero_direction _ H t
    · have hg := Lattice.balancedStep_projection_nonzero u v (Or.inr hv)
      exact indicator_horizontalDefectIntegral_zero_all_ordered A r u v hr hrTop hg E hE
        hconv (hcharges u v hg) H t h01 h12
  · have hg := Lattice.balancedStep_projection_nonzero u v (Or.inl hu)
    exact indicator_horizontalDefectIntegral_zero_all_ordered A r u v hr hrTop hg E hE
      hconv (hcharges u v hg) H t h01 h12

theorem all_real_defect_zero_of_charge
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-
          E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0))
    (hcharges : ∀(u v : Fin 2→ℤ)
      (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
      (H M : ℕ),1≤M→Tendsto
        (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
          (r j : ℝ)^6) atTop (𝓝 0)) :
    ∀(H : ℕ)(w : HorizontalSpace 2)(t : TimeTriple),t.1<t.2.1→t.2.1<t.2.2→
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H w t=0 := by
  intro H w t h01 h12
  exact horizontalDefectIntegral_zero_of_integer_directions _
    (HeisenbergHorizontalLineNoAlternation.integrableOn_indicator_coordinateBox E hE) H
    (fun u v t ht01 ht12 => all_integer_defect_zero_of_charge A r hr hrTop E hE
      hconv hcharges H u v t ht01 ht12) w t h01 h12

theorem ae_lineCut_classification_of_integer_charge_small
    (A : ℕ→Finset (Lattice.Point 2)) (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E)
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-
          E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0))
    (hcharges : ∀(u v : Fin 2→ℤ)
      (hg : (Lattice.balancedStep u v).x≠0 ∨ (Lattice.balancedStep u v).y≠0)
      (H M : ℕ),1≤M→Tendsto
        (fun j => macroscopicWeightedCharge (A j) (Lattice.balancedStep u v) hg H M (r j)/
          (r j : ℝ)^6) atTop (𝓝 0)) (w : HorizontalSpace 2) :
    ∀ᵐ x ∂(volume : Measure (CoordinateSpace 2)),
      lineCut E w x =ᵐ[volume] (∅ : Set ℝ) ∨
      lineCut E w x =ᵐ[volume] (univ : Set ℝ) ∨
      ∃s : ℝ,lineCut E w x =ᵐ[volume] Iio s ∨ lineCut E w x =ᵐ[volume] Ioi s :=
  ae_lineCut_empty_univ_or_open_ray E hE w
    (fun H t h01 h12 => all_real_defect_zero_of_charge A r hr hrTop E hE
      hconv hcharges H w t h01 h12)

end
end RicciVerification.HeisenbergRealDirectionDefects

#print axioms RicciVerification.HeisenbergRealDirectionDefects.TimeTriple
#print axioms RicciVerification.HeisenbergRealDirectionDefects.scaleTimes
#print axioms RicciVerification.HeisenbergRealDirectionDefects.horizontalParameters_smul
#print axioms RicciVerification.HeisenbergRealDirectionDefects.horizontalDefectIntegral_smul
#print axioms RicciVerification.HeisenbergRealDirectionDefects.roundedHorizontal_eq_smul_integer
#print axioms RicciVerification.HeisenbergRealDirectionDefects.horizontalDefectIntegral_zero_of_integer_directions
#print axioms RicciVerification.HeisenbergRealDirectionDefects.coordinateRightFlow_zero_direction
#print axioms RicciVerification.HeisenbergRealDirectionDefects.horizontalDefectIntegral_zero_direction
#print axioms RicciVerification.HeisenbergRealDirectionDefects.all_integer_defect_zero_of_charge
#print axioms RicciVerification.HeisenbergRealDirectionDefects.all_real_defect_zero_of_charge
#print axioms RicciVerification.HeisenbergRealDirectionDefects.ae_lineCut_classification_of_integer_charge_small
