module

public import RicciVerification.L1CompactGraph
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.Calculus.ContDiff.Periodization

/-! Genuine smooth doubly periodic extensions of the actual compact
source graphs. Reuse: Tau Ceti contributors' locally finite smooth
periodizeSnd, and Mathlib's periodic quotient lift and open product
quotient map (Apache-2.0). The extension agrees exactly on the closed
unit square, including the seam, and descends to an actual continuous
function on the unit torus. No oscillation or energy estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Topology
open scoped ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

abbrev PeriodCircle := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Actual integer periodization in the central graph coordinate. -/
def graphPeriodizeZ (ψ : CompactGraph) : ℝ × ℝ → ℝ := TauCeti.periodizeSnd ψ

lemma graphPeriodizeZ_contDiff (ψ : CompactGraph) : ContDiff ℝ ∞ (graphPeriodizeZ ψ) :=
  TauCeti.contDiff_periodizeSnd ψ.smooth (fun q hq => (ψ.support_unit hq).2)

lemma graphPeriodizeZ_zero_of_x (ψ : CompactGraph) {x : ℝ}
    (hx : x ∉ Ioo (0 : ℝ) 1) (z : ℝ) : graphPeriodizeZ ψ (x,z) = 0 := by
  have hz (k : ℤ) : ψ (x,z+k) = 0 := by
    by_contra hh
    exact hx (ψ.support_unit hh).1
  change TauCeti.periodizeSnd ψ (x,z) = 0
  rw [TauCeti.periodizeSnd_apply]
  simp only [hz,tsum_zero]

lemma graphPeriodizeZ_band (ψ : CompactGraph) (q : ℝ × ℝ)
    (hq : graphPeriodizeZ ψ q ≠ 0) : q.1 ∈ Ioo (0 : ℝ) 1 := by
  by_contra hh
  exact hq (graphPeriodizeZ_zero_of_x ψ hh q.2)

lemma graphPeriodizeZ_periodic (ψ : CompactGraph) (x : ℝ) :
    Function.Periodic (fun z => graphPeriodizeZ ψ (x,z)) 1 :=
  TauCeti.periodizeSnd_add_one ψ x

lemma graphPeriodizeZ_eq_unit (ψ : CompactGraph) (x : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : graphPeriodizeZ ψ (x,z) = ψ (x,z) := by
  have hb (q : ℝ × ℝ) (hq : ψ q ≠ 0) : q.2 ∈ Ioo (-1 : ℝ) 2 := by
    have hh := (ψ.support_unit hq).2
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hp : ψ (x,z+1) = 0 := by
    by_contra hh
    have hh' := (ψ.support_unit hh).2.2
    linarith [hz.1]
  have hm : ψ (x,z-1) = 0 := by
    by_contra hh
    have hh' := (ψ.support_unit hh).2.1
    linarith [hz.2]
  change TauCeti.periodizeSnd ψ (x,z) = _
  rw [TauCeti.periodizeSnd_eq_of_mem_Icc hb hz,hp,hm,zero_add,add_zero]

/-- Actual smooth periodization in both real graph coordinates. -/
def graphPeriodize (ψ : CompactGraph) (q : ℝ × ℝ) : ℝ :=
  TauCeti.periodizeSnd (fun w : ℝ × ℝ => graphPeriodizeZ ψ (w.2,w.1)) (q.2,q.1)

lemma graphPeriodize_contDiff (ψ : CompactGraph) : ContDiff ℝ ∞ (graphPeriodize ψ) := by
  have hc : ContDiff ℝ ∞ (fun w : ℝ × ℝ => graphPeriodizeZ ψ (w.2,w.1)) :=
    (graphPeriodizeZ_contDiff ψ).comp (contDiff_snd.prodMk contDiff_fst)
  have hb (w : ℝ × ℝ) (hw : graphPeriodizeZ ψ (w.2,w.1) ≠ 0) :
      w.2 ∈ Ioo (0 : ℝ) 1 := graphPeriodizeZ_band ψ (w.2,w.1) hw
  exact (TauCeti.contDiff_periodizeSnd hc hb).comp (contDiff_snd.prodMk contDiff_fst)

lemma graphPeriodize_periodic_x (ψ : CompactGraph) (z : ℝ) :
    Function.Periodic (fun x => graphPeriodize ψ (x,z)) 1 :=
  TauCeti.periodizeSnd_add_one _ z

lemma graphPeriodize_periodic_z (ψ : CompactGraph) (x : ℝ) :
    Function.Periodic (fun z => graphPeriodize ψ (x,z)) 1 := by
  intro z
  change TauCeti.periodizeSnd (fun w : ℝ × ℝ => graphPeriodizeZ ψ (w.2,w.1)) (z+1,x) =
    TauCeti.periodizeSnd (fun w : ℝ × ℝ => graphPeriodizeZ ψ (w.2,w.1)) (z,x)
  rw [TauCeti.periodizeSnd_apply,TauCeti.periodizeSnd_apply]
  apply tsum_congr
  intro k
  exact graphPeriodizeZ_periodic ψ (x+k) z

/-- Exact agreement with the actual graph on its full fundamental square. -/
theorem graphPeriodize_eq_unit (ψ : CompactGraph) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : graphPeriodize ψ q = ψ q := by
  have hb (w : ℝ × ℝ) (hw : graphPeriodizeZ ψ (w.2,w.1) ≠ 0) :
      w.2 ∈ Ioo (-1 : ℝ) 2 := by
    have hh := graphPeriodizeZ_band ψ (w.2,w.1) hw
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hp : graphPeriodizeZ ψ (q.1+1,q.2) = 0 :=
    graphPeriodizeZ_zero_of_x ψ (by intro h;linarith [hq.1.1,h.2]) q.2
  have hm : graphPeriodizeZ ψ (q.1-1,q.2) = 0 :=
    graphPeriodizeZ_zero_of_x ψ (by intro h;linarith [hq.1.2,h.1]) q.2
  unfold graphPeriodize
  rw [TauCeti.periodizeSnd_eq_of_mem_Icc hb hq.1]
  change graphPeriodizeZ ψ (q.1+1,q.2)+graphPeriodizeZ ψ (q.1,q.2)+
    graphPeriodizeZ ψ (q.1-1,q.2) = ψ q
  rw [hp,hm,zero_add,add_zero]
  exact graphPeriodizeZ_eq_unit ψ q.1 hq.2

/-- A real periodic function is descended successively in its two genuine
circle variables; no measurable choice of representatives is used. -/
def graphCentralLift (ψ : CompactGraph) (c : PeriodCircle) (x : ℝ) : ℝ :=
  (graphPeriodize_periodic_z ψ x).lift c

lemma graphCentralLift_periodic (ψ : CompactGraph) (c : PeriodCircle) :
    Function.Periodic (graphCentralLift ψ c) 1 := by
  refine Quotient.inductionOn' c ?_
  intro z x
  simpa only [graphCentralLift,Function.Periodic.lift_coe] using graphPeriodize_periodic_x ψ z x

def torusGraph (ψ : CompactGraph) (q : PeriodCircle × PeriodCircle) : ℝ :=
  (graphCentralLift_periodic ψ q.2).lift q.1

@[simp] theorem torusGraph_coe (ψ : CompactGraph) (x z : ℝ) :
    torusGraph ψ ((x : PeriodCircle),(z : PeriodCircle)) = graphPeriodize ψ (x,z) := rfl

/-- The descended graph is an actual continuous bounded measurable torus
function, proved through the canonical open product quotient map. -/
theorem torusGraph_continuous (ψ : CompactGraph) : Continuous (torusGraph ψ) := by
  have hQ : IsQuotientMap (Prod.map ((↑) : ℝ → PeriodCircle) ((↑) : ℝ → PeriodCircle)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  apply hQ.continuous_iff.2
  have he : torusGraph ψ ∘ Prod.map ((↑) : ℝ → PeriodCircle) ((↑) : ℝ → PeriodCircle) =
      graphPeriodize ψ := by
    funext q
    exact torusGraph_coe ψ q.1 q.2
  rw [he]
  exact (graphPeriodize_contDiff ψ).continuous

/-- The actual real lift of the torus graph is C∞. -/
theorem torusGraph_realLift_contDiff (ψ : CompactGraph) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => torusGraph ψ ((q.1 : PeriodCircle),(q.2 : PeriodCircle))) := by
  simpa only [torusGraph_coe] using graphPeriodize_contDiff ψ

#print axioms graphPeriodize_contDiff
#print axioms graphPeriodize_eq_unit
#print axioms torusGraph_continuous
#print axioms torusGraph_realLift_contDiff

end
end RicciVerification.L1Endpoint
