module

public import RicciVerification.L1AnchoredChargeLimit
public import RicciVerification.L1RegularCutTranslations
public import RicciVerification.HeisenbergGlobalCutCompactness
public import RicciVerification.HeisenbergRealDirectionDefects
public import RicciVerification.HeisenbergPointedLineGoodFlags
public import RicciVerification.HeisenbergPhaseHorizontalConvexity
public import RicciVerification.LatticeBalancedWordBounds
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! An actual global monotone indicator limit from selected good scales.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review author drafted the
upstream source-run, good-scale, anchored-charge and global compactness
suppliers and participated in CK/NY planning. The author is excluded from
independent complete-body reviews of this implementation. No Lean, SSH,
native checks, native logs or Comparator were run by this author.

The actual geometric schedule k_n,a_n is chosen FIRST from the common
regularity data and actual parent crossings, using universal prefix
horizons. Anchored weighted charges tend to zero by the proved selection,
fixed-window comparison and endpoint band bounds, NOT by an added
charge-vanishing premise.

The cut is then genuinely LEFT recentered to a_n inverse times A_n.
The separate Source_inventory translation module preserves ALL FOUR
SourceRegularThrough clauses with the SAME B,N and identifies the
origin macroscopic charge with the ORIGINAL global A_n charge at a_n.
That module's separately authored translation proofs are reused, not
duplicated or assumed as theorem hypotheses. At initial drafting those
wrappers were being saved separately; this draft awaits their actual
import/elaboration alongside the preceding schedule modules.

Actual global regular-cut compactness chooses ONE StrictMono phi and ONE
global measurable E. ALL fixed charge limits are subsequently composed
with phi.tendsto_atTop. The actual balanced-step word bound supplies finite
cost for each integer direction. The existing actual floor-time/DCT and
direction-continuity theorem then derives zero defect in EVERY real
direction. AE line no-alternation, AE empty/full/open-ray representatives,
joint AE four actual/relative-phase flags, and horizontal segment closure
of BOTH actual essential phases are actually instantiated.

One schedule, one subsequence and one E precede all fixed directions,
spatial boxes and time windows. No extra subsequence is chosen per
direction. No common AE exceptional set over every real direction, or
fixed-start one-leg null pullback, is claimed. Every topology and volume
is the actual finite-Pi/ordinary-product coordinate structure.

This proves neither nontriviality of E nor ambient phase coverage,
ordinary-coordinate convexity, a multidimensional halfspace classifier,
preservation of a bad vertical profile, a corona or the NY endpoint.
The large supporting prefix horizons are not substituted for the
original fixed 14r endpoint hypothesis.

Owned translated-cut/run-charge, actual global compactness, real-direction
defect, pointed-flag and phase-convexity suppliers retain their separate
source_inventory/mathematical_review/primary provenance. Canonical group
actions, finite sums, StrictMono cofinality, subsequence limits and measure
interfaces retain the pinned Lean/Mathlib original Apache2 attribution,
including Mario Carneiro, Jeremy Avigad, Johannes Hoelzl, Floris van Doorn,
Yury Kudryashov, Patrick Massot and Sebastien Gouezel. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology Pointwise BigOperators
namespace RicciVerification.HeisenbergGoodScaleMonotoneLimit
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1CountableGoodScale
open RicciVerification.L1AnchoredChargeLimit RicciVerification.L1MacroscopicChargeBands
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergGlobalCutCompactness
open HeisenbergDirectionDefectContinuity HeisenbergHorizontalLineNoAlternation
open HeisenbergRealDirectionDefects HeisenbergPointedLineGoodFlags
open HeisenbergPhaseHorizontalConvexity EssentialPhase

/-- Every actual balanced integer direction has a genuine finite word cost,
including signed coordinates and the zero vector. -/
theorem balancedStep_has_word_cost (u v : Fin 2→ℤ) :
    ∃d : ℕ,balancedStep u v∈wordBall 2 d := by
  let R : ℕ := 1+(u 0).natAbs+(u 1).natAbs+(v 0).natAbs+(v 1).natAbs
  have hR : 1≤R := by dsimp only [R];omega
  have hu : ∀j : Fin 2,(u j).natAbs≤R := by
    intro j
    fin_cases j
    · change (u 0).natAbs≤R
      dsimp only [R]
      omega
    · change (u 1).natAbs≤R
      dsimp only [R]
      omega
  have hv : ∀j : Fin 2,(v j).natAbs≤R := by
    intro j
    fin_cases j
    · change (v 0).natAbs≤R
      dsimp only [R]
      omega
    · change (v 1).natAbs≤R
      dsimp only [R]
      omega
  exact ⟨26*R,balancedStep_mem_wordBall u v hR hu hv⟩

/-- The actual translation identity is consumed with its original global-cut
and right-generator order; no smallness premise occurs in this equation. -/
theorem recentered_weighted_charge (A : Finset (Point 2)) (a g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    macroscopicWeightedCharge (a⁻¹ • A) g hg H M r=
      anchoredWeightedCharge A g hg a H M r :=
  L1RegularCutTranslations.macroscopicWeightedCharge_left_recenter A a g hg H M r

/-- Actual geometric selection, recentering, one global compactness extraction
and StrictMono transfer DERIVE the real defects and relative line conclusions.
There is no vanishing-defect, vanishing-charge or monotonicity premise. -/
theorem exists_global_good_scale_monotone_limit
    (B : ℕ) (hB : 1≤B)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ)
    (parent : ℕ→Point 2) (s : ℕ→Letter 2)
    (hreg : ∀n,SourceRegularThrough (A n) B (N n))
    (hN : ∀n,prefixHorizon B n≤N n)
    (ha : ∀n,parent n∈A n) (has : ∀n,parent n*(s n).value∉A n) :
    ∃(k : ℕ→ℕ) (a : ℕ→Point 2) (phi : ℕ→ℕ) (E : Set (CoordinateSpace 2)),
      (∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n)) ∧
        Tendsto (fun n => (2 : ℕ)^(k n)) atTop atTop ∧
          (∀L : ℕ,∀ᶠ n : ℕ in atTop,L*2^(k n)≤N n) ∧
            StrictMono phi ∧ MeasurableSet E ∧
              (∀H : ℕ,IntegrableOn
                (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
                (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2))) ∧
              (∀H : ℕ,Tendsto
                (fun j : ℕ => ∫x in coordinateBox 2 H,
                  ‖scaledCutFunction (((2^(k (phi j)) : ℕ) : ℝ))
                      ((a (phi j))⁻¹ • A (phi j)) x-
                    E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
                atTop (𝓝 0)) ∧
              (∀(H : ℕ)(v : HorizontalSpace 2)(t : ℝ×(ℝ×ℝ)),
                t.1<t.2.1 → t.2.1<t.2.2 →
                  horizontalDefectIntegral
                    (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0) ∧
              (∀v : HorizontalSpace 2,∀ᵐ x ∂(volume : Measure (CoordinateSpace 2)),
                RealAENoAlternation.AENoAlternation (lineCut E v x)) ∧
              (∀v : HorizontalSpace 2,∀ᵐ x ∂(volume : Measure (CoordinateSpace 2)),
                lineCut E v x =ᵐ[volume] (∅ : Set ℝ) ∨
                  lineCut E v x =ᵐ[volume] (univ : Set ℝ) ∨
                    ∃c : ℝ,lineCut E v x =ᵐ[volume] Iio c ∨
                      lineCut E v x =ᵐ[volume] Ioi c) ∧
              (∀ᵐ q : CoordinateSpace 2×(HorizontalSpace 2×HorizontalSpace 2) ∂volume,
                fourGoodFlags E q.1 q.2.1 q.2.2) ∧
              (HorizontalSegmentConvex (phaseInterior (volume : Measure (CoordinateSpace 2)) E) ∧
                HorizontalSegmentConvex
                  (phaseInterior (volume : Measure (CoordinateSpace 2)) (Eᶜ))) := by
  obtain ⟨k,a,hgood,hrTop,hcapacity,hanchored⟩ :=
    exists_schedule_with_all_anchored_charge_limits B hB A N parent s hreg hN ha has
  let r : ℕ→ℕ := fun n => 2^(k n)
  let C : ℕ→Finset (Point 2) := fun n => (a n)⁻¹ • A n
  have hr (n : ℕ) : 1≤r n := by
    have hp : 0<(2 : ℕ)^(k n) := pow_pos (by decide) (k n)
    dsimp only [r]
    omega
  have hCreg (n : ℕ) : SourceRegularThrough (C n) B (N n) :=
    L1RegularCutTranslations.sourceRegularThrough_left_smul
      (A n) ((a n)⁻¹) B (N n) (hreg n)
  have hCcharges (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
      (d : ℕ) (hword : g∈wordBall 2 d) (H M : ℕ) (hM : 1≤M) :
      Tendsto (fun n => macroscopicWeightedCharge (C n) g hg H M (r n)/
        (r n : ℝ)^6) atTop (𝓝 0) := by
    have heq :
        (fun n => macroscopicWeightedCharge (C n) g hg H M (r n)/(r n : ℝ)^6)=
          (fun n => anchoredWeightedCharge (A n) g hg (a n) H M (r n)/(r n : ℝ)^6) := by
      funext n
      change macroscopicWeightedCharge ((a n)⁻¹ • A n) g hg H M (r n)/
        (r n : ℝ)^6=_
      rw [recentered_weighted_charge]
    rw [heq]
    exact hanchored g hg d hword H M hM
  obtain ⟨phi,hphi,E,hE,hIntegrable,hconv⟩ :=
    regularCut_exists_global_indicator_subsequence C r N hr hrTop B hCreg hcapacity
  have hrSubTop : Tendsto (fun j => r (phi j)) atTop atTop :=
    hrTop.comp hphi.tendsto_atTop
  have hbalanced :
      ∀(u v : Fin 2→ℤ)
        (hg : (balancedStep u v).x≠0 ∨ (balancedStep u v).y≠0)
        (H M : ℕ),1≤M →
          Tendsto (fun j => macroscopicWeightedCharge (C (phi j))
            (balancedStep u v) hg H M (r (phi j))/(r (phi j) : ℝ)^6)
            atTop (𝓝 0) := by
    intro u v hg H M hM
    obtain ⟨d,hword⟩ := balancedStep_has_word_cost u v
    exact (hCcharges (balancedStep u v) hg d hword H M hM).comp hphi.tendsto_atTop
  have hzero :
      ∀(H : ℕ)(v : HorizontalSpace 2)(t : ℝ×(ℝ×ℝ)),
        t.1<t.2.1 → t.2.1<t.2.2 →
          horizontalDefectIntegral
            (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0 :=
    all_real_defect_zero_of_charge
      (fun j => C (phi j)) (fun j => r (phi j)) (fun j => hr (phi j)) hrSubTop
      E hE hconv hbalanced
  refine ⟨k,a,phi,E,hgood,hrTop,hcapacity,hphi,hE,hIntegrable,hconv,hzero,?_,?_,?_,?_⟩
  · intro v
    exact ae_lineCut_noAlternation E hE v (fun H t h01 h12 => hzero H v t h01 h12)
  · intro v
    exact ae_lineCut_empty_univ_or_open_ray E hE v
      (fun H t h01 h12 => hzero H v t h01 h12)
  · apply ae_joint_fourGoodFlags_of_zero_defects E hE
    exact Filter.Eventually.of_forall
      (fun v H t h01 h12 => hzero H v t h01 h12)
  · exact both_phaseInteriors_horizontalSegmentConvex E hE
      (fun v H t h01 h12 => hzero H v t h01 h12)

end
end RicciVerification.HeisenbergGoodScaleMonotoneLimit

#print axioms RicciVerification.HeisenbergGoodScaleMonotoneLimit.balancedStep_has_word_cost
#print axioms RicciVerification.HeisenbergGoodScaleMonotoneLimit.recentered_weighted_charge
#print axioms RicciVerification.HeisenbergGoodScaleMonotoneLimit.exists_global_good_scale_monotone_limit
