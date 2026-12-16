module

public import RicciVerification.L1PeriodizedJets

/-! Genuine continuous torus descents of the actual periodic intrinsic
and vertical graph derivatives. Canonical translation differentiation
proves periodicity, and the actual quotient lift supplies continuity.
No torus derivative or perimeter estimate is postulated. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Topology
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma fderiv_eq_of_add_period (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ)
    (hp : ∀ q, f (q+v) = f q) (q : ℝ × ℝ) : fderiv ℝ f (q+v) = fderiv ℝ f q := by
  have he : (fun w => f (w+v)) = f := funext hp
  have hh := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := q) v
  rw [he] at hh
  exact hh.symm

lemma plane_add_x_unit (q : ℝ × ℝ) : q+(((1 : ℝ),0) : ℝ × ℝ) = (q.1+1,q.2) := by
  apply Prod.ext
  · rfl
  · change q.2+0 = q.2
    ring
lemma plane_add_z_unit (q : ℝ × ℝ) : q+(((0 : ℝ),1) : ℝ × ℝ) = (q.1,q.2+1) := by
  apply Prod.ext
  · change q.1+0 = q.1
    ring
  · rfl

lemma graphPeriodize_fderiv_x_period (ψ : CompactGraph) (q : ℝ × ℝ) :
    fderiv ℝ (graphPeriodize ψ) (q.1+1,q.2) = fderiv ℝ (graphPeriodize ψ) q := by
  have hh := fderiv_eq_of_add_period (graphPeriodize ψ) (((1 : ℝ),0) : ℝ × ℝ)
    (fun w => by rw [plane_add_x_unit];exact graphPeriodize_periodic_x ψ w.2 w.1) q
  rwa [plane_add_x_unit] at hh
lemma graphPeriodize_fderiv_z_period (ψ : CompactGraph) (q : ℝ × ℝ) :
    fderiv ℝ (graphPeriodize ψ) (q.1,q.2+1) = fderiv ℝ (graphPeriodize ψ) q := by
  have hh := fderiv_eq_of_add_period (graphPeriodize ψ) (((0 : ℝ),1) : ℝ × ℝ)
    (fun w => by rw [plane_add_z_unit];exact graphPeriodize_periodic_z ψ w.1 w.2) q
  rwa [plane_add_z_unit] at hh

lemma graphPeriodize_intrinsic_periodic_x (ψ : CompactGraph) (z : ℝ) :
    Function.Periodic (fun x => graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) (x,z)) 1 := by
  intro x
  change (fderiv ℝ (graphPeriodize ψ) (x+1,z)) ((1 : ℝ),-graphPeriodize ψ (x+1,z)) =
    (fderiv ℝ (graphPeriodize ψ) (x,z)) ((1 : ℝ),-graphPeriodize ψ (x,z))
  have hd : fderiv ℝ (graphPeriodize ψ) (x+1,z) = fderiv ℝ (graphPeriodize ψ) (x,z) :=
    graphPeriodize_fderiv_x_period ψ (x,z)
  have hp : graphPeriodize ψ (x+1,z) = graphPeriodize ψ (x,z) := graphPeriodize_periodic_x ψ z x
  rw [hd,hp]
lemma graphPeriodize_intrinsic_periodic_z (ψ : CompactGraph) (x : ℝ) :
    Function.Periodic (fun z => graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) (x,z)) 1 := by
  intro z
  change (fderiv ℝ (graphPeriodize ψ) (x,z+1)) ((1 : ℝ),-graphPeriodize ψ (x,z+1)) =
    (fderiv ℝ (graphPeriodize ψ) (x,z)) ((1 : ℝ),-graphPeriodize ψ (x,z))
  have hd : fderiv ℝ (graphPeriodize ψ) (x,z+1) = fderiv ℝ (graphPeriodize ψ) (x,z) :=
    graphPeriodize_fderiv_z_period ψ (x,z)
  have hp : graphPeriodize ψ (x,z+1) = graphPeriodize ψ (x,z) := graphPeriodize_periodic_z ψ x z
  rw [hd,hp]
lemma graphPeriodize_vertical_periodic_x (ψ : CompactGraph) (z : ℝ) :
    Function.Periodic (fun x => graphVerticalDerivative (graphPeriodize ψ) (x,z)) 1 := by
  intro x
  change (fderiv ℝ (graphPeriodize ψ) (x+1,z)) ((0 : ℝ),1) = (fderiv ℝ (graphPeriodize ψ) (x,z)) ((0 : ℝ),1)
  have hd : fderiv ℝ (graphPeriodize ψ) (x+1,z) = fderiv ℝ (graphPeriodize ψ) (x,z) :=
    graphPeriodize_fderiv_x_period ψ (x,z)
  rw [hd]
lemma graphPeriodize_vertical_periodic_z (ψ : CompactGraph) (x : ℝ) :
    Function.Periodic (fun z => graphVerticalDerivative (graphPeriodize ψ) (x,z)) 1 := by
  intro z
  change (fderiv ℝ (graphPeriodize ψ) (x,z+1)) ((0 : ℝ),1) = (fderiv ℝ (graphPeriodize ψ) (x,z)) ((0 : ℝ),1)
  have hd : fderiv ℝ (graphPeriodize ψ) (x,z+1) = fderiv ℝ (graphPeriodize ψ) (x,z) :=
    graphPeriodize_fderiv_z_period ψ (x,z)
  rw [hd]

def planeCentralLift (f : ℝ × ℝ → ℝ) (hz : ∀ x, Function.Periodic (fun z => f (x,z)) 1)
    (c : PeriodCircle) (x : ℝ) : ℝ := (hz x).lift c
lemma planeCentralLift_periodic (f : ℝ × ℝ → ℝ)
    (hx : ∀ z, Function.Periodic (fun x => f (x,z)) 1)
    (hz : ∀ x, Function.Periodic (fun z => f (x,z)) 1) (c : PeriodCircle) :
    Function.Periodic (planeCentralLift f hz c) 1 := by
  refine Quotient.inductionOn' c ?_
  intro z x
  simpa only [planeCentralLift,Function.Periodic.lift_coe] using hx z x

def planeTorusLift (f : ℝ × ℝ → ℝ)
    (hx : ∀ z, Function.Periodic (fun x => f (x,z)) 1)
    (hz : ∀ x, Function.Periodic (fun z => f (x,z)) 1) (q : PeriodCircle × PeriodCircle) : ℝ :=
  (planeCentralLift_periodic f hx hz q.2).lift q.1
@[simp] lemma planeTorusLift_coe (f : ℝ × ℝ → ℝ)
    (hx : ∀ z, Function.Periodic (fun x => f (x,z)) 1)
    (hz : ∀ x, Function.Periodic (fun z => f (x,z)) 1) (x z : ℝ) :
    planeTorusLift f hx hz ((x : PeriodCircle),(z : PeriodCircle)) = f (x,z) := rfl

lemma planeTorusLift_continuous (f : ℝ × ℝ → ℝ)
    (hx : ∀ z, Function.Periodic (fun x => f (x,z)) 1)
    (hz : ∀ x, Function.Periodic (fun z => f (x,z)) 1) (hf : Continuous f) :
    Continuous (planeTorusLift f hx hz) := by
  have hQ : IsQuotientMap (Prod.map ((↑) : ℝ → PeriodCircle) ((↑) : ℝ → PeriodCircle)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  apply hQ.continuous_iff.2
  have he : planeTorusLift f hx hz ∘ Prod.map ((↑) : ℝ → PeriodCircle) ((↑) : ℝ → PeriodCircle) = f := by
    funext q
    exact planeTorusLift_coe f hx hz q.1 q.2
  rw [he]
  exact hf

def torusIntrinsicDerivative (ψ : CompactGraph) : PeriodCircle × PeriodCircle → ℝ :=
  planeTorusLift (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ))
    (graphPeriodize_intrinsic_periodic_x ψ) (graphPeriodize_intrinsic_periodic_z ψ)
def torusVerticalDerivative (ψ : CompactGraph) : PeriodCircle × PeriodCircle → ℝ :=
  planeTorusLift (graphVerticalDerivative (graphPeriodize ψ))
    (graphPeriodize_vertical_periodic_x ψ) (graphPeriodize_vertical_periodic_z ψ)

@[simp] lemma torusIntrinsicDerivative_coe (ψ : CompactGraph) (x z : ℝ) :
    torusIntrinsicDerivative ψ ((x : PeriodCircle),(z : PeriodCircle)) =
      graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) (x,z) := rfl
@[simp] lemma torusVerticalDerivative_coe (ψ : CompactGraph) (x z : ℝ) :
    torusVerticalDerivative ψ ((x : PeriodCircle),(z : PeriodCircle)) =
      graphVerticalDerivative (graphPeriodize ψ) (x,z) := rfl

lemma torusIntrinsicDerivative_continuous (ψ : CompactGraph) : Continuous (torusIntrinsicDerivative ψ) := by
  have hI : ContDiff ℝ ∞ (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ)) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ (graphPeriodize ψ) q ((1 : ℝ),-graphPeriodize ψ q))
    exact ((graphPeriodize_contDiff ψ).contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const.prodMk (graphPeriodize_contDiff ψ).neg))
  exact planeTorusLift_continuous _ _ _ hI.continuous
lemma torusVerticalDerivative_continuous (ψ : CompactGraph) : Continuous (torusVerticalDerivative ψ) := by
  have hZ : ContDiff ℝ ∞ (graphVerticalDerivative (graphPeriodize ψ)) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ (graphPeriodize ψ) q ((0 : ℝ),1))
    exact ((graphPeriodize_contDiff ψ).contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  exact planeTorusLift_continuous _ _ _ hZ.continuous

#print axioms graphPeriodize_fderiv_x_period
#print axioms planeTorusLift_continuous
#print axioms torusIntrinsicDerivative_coe
#print axioms torusVerticalDerivative_coe
#print axioms torusIntrinsicDerivative_continuous
#print axioms torusVerticalDerivative_continuous

end
end RicciVerification.L1Endpoint
