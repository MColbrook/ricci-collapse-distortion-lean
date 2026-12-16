module

public import RicciVerification.IntegerRunHull
public import RicciVerification.L1IntrinsicGraphSlices
public import RicciVerification.L1RealGraphSlicing
public import RicciVerification.L1BoundaryTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual cut/graph disagreement is localized through an inside crossing.

Author: primary Codex AI. This reuses the separately credited finite integer
crossing/run theorem, actual H5 slice factorization and X1 generator formula,
source word balls and boundaryStarts. Canonical finite integer intervals,
filters, Boolean logic, casts, absolute values and proof-producing arithmetic
retain their pinned Lean/Mathlib Apache 2.0 original notices.

For any actual integer column with known opposite phase anchors, disagreement
with either orientation of the real graph forces an ACTUAL inside unit-edge
crossing on the same column. That crossing has at least the disagreement
point's height gap from the graph, and its distance in height from the point
is no larger than its own graph gap. A finite interval is used only to FIND
the crossing; both crossing endpoints remain in that interval, so no artificial
clipping boundary is introduced. Both orientations, equality with the graph,
and arbitrary finite cut support are retained.

If these actual boundary crossings have graph tracking in balls of radii D(q)
and height errors E(q), actual cut/graph disagreement lies in the genuine
source word balls of radius D(q)+E(q). With the previously constructed
skeleton values 3584(r_q+1),25088(r_q+1), this is 28672(r_q+1).

Opposite phase anchors and the boundary-tracking domain remain explicit
hypotheses, to be supplied by actual model margins/coherent-region geometry.
No desired cut/graph agreement, profile or corona bound is assumed or asserted.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1GraphPhaseLocalization
noncomputable section
open Lattice L1Perimeter L1Perimeter.IntegerRuns
attribute [local instance] Classical.propDecidable

theorem interval_predicate_crossing (P : ℤ → Prop) (a b : ℤ)
    (hab : a≤b) (hphase : ¬(P a ↔ P b)) :
    ∃t : ℤ,a≤t ∧ t≤b ∧ P t ∧ (¬P (t+1) ∨ ¬P (t-1)) := by
  classical
  let S : Finset ℤ := (Finset.Icc a b).filter P
  have hm (n : ℤ) (ha : a≤n) (hb : n≤b) : n∈S ↔ P n := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => h.2,fun h => ⟨⟨ha,hb⟩,h⟩⟩
  have hs : ¬(a∈S ↔ b∈S) := by
    simpa only [hm a le_rfl hab,hm b hab le_rfl] using hphase
  obtain ⟨n,hn,han,hnb⟩ := exists_crossing_of_phase_difference S a b hab hs
  have hpn : ¬(P n ↔ P (n+1)) := by
    have h := (mem_crossingStarts S n).mp hn
    simpa only [hm n han (by omega),hm (n+1) (by omega) (by omega)] using h
  by_cases hp : P n
  · have hnext : ¬P (n+1) := fun h => hpn (iff_of_true hp h)
    exact ⟨n,han,by omega,hp,Or.inl hnext⟩
  · have hnext : P (n+1) := by
      by_contra h
      exact hpn (iff_of_false hp h)
    refine ⟨n+1,by omega,by omega,hnext,Or.inr ?_⟩
    simpa only [add_sub_cancel_right] using hp

theorem below_graph_gap {t x f : ℝ} (htx : t≤x) (hxf : x≤f) :
    |x-f|≤|t-f| ∧ |x-t|≤|t-f| := by
  have hx : x-f≤0 := sub_nonpos.mpr hxf
  have ht : t-f≤0 := sub_nonpos.mpr (htx.trans hxf)
  have hxt : 0≤x-t := sub_nonneg.mpr htx
  constructor
  · rw [abs_of_nonpos hx,abs_of_nonpos ht]
    linarith only [htx]
  · rw [abs_of_nonneg hxt,abs_of_nonpos ht]
    linarith only [hxf]

theorem above_graph_gap {t x f : ℝ} (hfx : f≤x) (hxt : x≤t) :
    |x-f|≤|t-f| ∧ |x-t|≤|t-f| := by
  have hx : 0≤x-f := sub_nonneg.mpr hfx
  have ht : 0≤t-f := sub_nonneg.mpr (hfx.trans hxt)
  have hxt' : x-t≤0 := sub_nonpos.mpr hxt
  constructor
  · rw [abs_of_nonneg hx,abs_of_nonneg ht]
    linarith only [hxt]
  · rw [abs_of_nonpos hxt',abs_of_nonneg ht]
    linarith only [hfx]

/-- Both orientations return an INSIDE crossing of the original predicate. -/
theorem oriented_disagreement_crossing (P : ℤ → Prop) (upper : Bool)
    (lo hi x : ℤ) (f : ℝ) (hxlo : lo≤x) (hxhi : x≤hi)
    (hlo : P lo ↔ upper=false) (hhi : P hi ↔ upper=true)
    (hbad : ¬(P x ↔ if upper then f<(x : ℝ) else ¬f<(x : ℝ))) :
    ∃t : ℤ,lo≤t ∧ t≤hi ∧ P t ∧ (¬P (t+1) ∨ ¬P (t-1)) ∧
      |(x : ℝ)-f|≤|(t : ℝ)-f| ∧ |(x : ℝ)-(t : ℝ)|≤|(t : ℝ)-f| := by
  cases upper with
  | true =>
      have hl : ¬P lo := by simpa using hlo
      have hh : P hi := by simpa using hhi
      change ¬(P x ↔ f<(x : ℝ)) at hbad
      by_cases hp : P x
      · have hxf : (x : ℝ)≤f := by
          apply le_of_not_gt
          intro h
          exact hbad (iff_of_true hp h)
        obtain ⟨t,hlt,htx,ht,hedge⟩ := interval_predicate_crossing P lo x hxlo
          (fun he => hl (he.mpr hp))
        have htxR : (t : ℝ)≤(x : ℝ) := by exact_mod_cast htx
        have hg := below_graph_gap htxR hxf
        exact ⟨t,hlt,htx.trans hxhi,ht,hedge,hg.1,hg.2⟩
      · have hfx : f<(x : ℝ) := by
          by_contra h
          exact hbad (iff_of_false hp h)
        obtain ⟨t,hxt,hth,ht,hedge⟩ := interval_predicate_crossing P x hi hxhi
          (fun he => hp (he.mpr hh))
        have hxtR : (x : ℝ)≤(t : ℝ) := by exact_mod_cast hxt
        have hg := above_graph_gap hfx.le hxtR
        exact ⟨t,hxlo.trans hxt,hth,ht,hedge,hg.1,hg.2⟩
  | false =>
      have hl : P lo := by simpa using hlo
      have hh : ¬P hi := by simpa using hhi
      change ¬(P x ↔ ¬f<(x : ℝ)) at hbad
      by_cases hp : P x
      · have hfx : f<(x : ℝ) := by
          by_contra h
          exact hbad (iff_of_true hp h)
        obtain ⟨t,hxt,hth,ht,hedge⟩ := interval_predicate_crossing P x hi hxhi
          (fun he => hh (he.mp hp))
        have hxtR : (x : ℝ)≤(t : ℝ) := by exact_mod_cast hxt
        have hg := above_graph_gap hfx.le hxtR
        exact ⟨t,hxlo.trans hxt,hth,ht,hedge,hg.1,hg.2⟩
      · have hxf : (x : ℝ)≤f := by
          apply le_of_not_gt
          intro h
          exact hbad (iff_of_false hp (fun hn => hn h))
        obtain ⟨t,hlt,htx,ht,hedge⟩ := interval_predicate_crossing P lo x hxlo
          (fun he => hp (he.mp hl))
        have htxR : (t : ℝ)≤(x : ℝ) := by exact_mod_cast htx
        have hg := below_graph_gap htxR hxf
        exact ⟨t,hlt,htx.trans hxhi,ht,hedge,hg.1,hg.2⟩

def orientedGraphPhase (upper : Bool) (f : Point 1 → ℤ → ℝ) (p : Point 2) : Prop :=
  if upper then p∈realHeightEpigraph f else p∉realHeightEpigraph f

theorem cut_graph_crossing (A : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (p : Point 2) (lo hi : ℤ) (hxlo : lo≤p.x 1) (hxhi : p.x 1≤hi)
    (hlo : slicePoint (sliceBase p) (p.y 1) lo∈A ↔ upper=false)
    (hhi : slicePoint (sliceBase p) (p.y 1) hi∈A ↔ upper=true)
    (hbad : ¬(p∈A ↔ orientedGraphPhase upper f p)) :
    ∃b∈boundaryStarts A,sliceBase b=sliceBase p ∧ b.y 1=p.y 1 ∧
      lo≤b.x 1 ∧ b.x 1≤hi ∧
      |(p.x 1 : ℝ)-f (sliceBase p) (p.y 1)|≤|(b.x 1 : ℝ)-f (sliceBase p) (p.y 1)| ∧
      |(p.x 1 : ℝ)-(b.x 1 : ℝ)|≤|(b.x 1 : ℝ)-f (sliceBase p) (p.y 1)| := by
  let P : ℤ → Prop := fun t => slicePoint (sliceBase p) (p.y 1) t∈A
  have hpx : P (p.x 1) ↔ p∈A := by
    dsimp only [P]
    rw [slicePoint_reconstruct]
  have hbad' : ¬(P (p.x 1) ↔
      if upper then f (sliceBase p) (p.y 1)<(p.x 1 : ℝ)
      else ¬f (sliceBase p) (p.y 1)<(p.x 1 : ℝ)) := by
    rw [hpx]
    exact hbad
  obtain ⟨t,hlt,hth,ht,hedge,hgap,hdist⟩ := oriented_disagreement_crossing
    P upper lo hi (p.x 1) (f (sliceBase p) (p.y 1)) hxlo hxhi hlo hhi hbad'
  let b : Point 2 := slicePoint (sliceBase p) (p.y 1) t
  have hbA : b∈A := ht
  have hbCross : ∃step : Letter 2,b*step.value∉A := by
    rcases hedge with hpos | hneg
    · refine ⟨Letter.xPos (1 : Fin 2),?_⟩
      change b*xAxis (1 : Fin 2) 1∉A
      dsimp only [b]
      rw [slicePoint_mul_xAxis]
      exact hpos
    · refine ⟨Letter.xNeg (1 : Fin 2),?_⟩
      change b*xAxis (1 : Fin 2) (-1)∉A
      dsimp only [b]
      rw [slicePoint_mul_xAxis]
      simpa only [sub_eq_add_neg] using hneg
  refine ⟨b,Finset.mem_filter.mpr ⟨hbA,hbCross⟩,sliceBase_slicePoint _ _ _,rfl,hlt,hth,?_,?_⟩
  · exact hgap
  · exact hdist

/-- Same-projection source motion is exactly one signed X1 word. -/
theorem same_fiber_word_ball (b p : Point 2) (hbase : sliceBase b=sliceBase p)
    (hy : b.y 1=p.y 1) (D : ℕ) (hd : |(p.x 1 : ℝ)-(b.x 1 : ℝ)|≤(D : ℝ)) :
    p∈leftWordBall b D := by
  have he : b*xAxis (1 : Fin 2) (p.x 1-b.x 1)=p := by
    calc
      _=slicePoint (sliceBase b) (b.y 1) (b.x 1)*xAxis (1 : Fin 2) (p.x 1-b.x 1) := by
        rw [slicePoint_reconstruct]
      _=slicePoint (sliceBase b) (b.y 1) (p.x 1) := by
        rw [slicePoint_mul_xAxis]
        congr 1
        ring
      _=p := by rw [hbase,hy,slicePoint_reconstruct]
  have hrel : b⁻¹*p=xAxis (1 : Fin 2) (p.x 1-b.x 1) := by
    have h := congrArg (fun z => b⁻¹*z) he
    simpa only [inv_mul_cancel_left] using h.symm
  have hZ : |p.x 1-b.x 1|≤(D : ℤ) := by exact_mod_cast hd
  have hn : (p.x 1-b.x 1).natAbs≤D := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hZ
  apply (mem_leftWordBall b p).mpr
  rw [hrel]
  exact wordBall_mono hn (xAxis_mem_wordBall (1 : Fin 2) (p.x 1-b.x 1))

theorem disagreement_ball_cover (A T : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (lo hi : Point 2 → ℤ) (S : Finset (Point 2)) (D E : Point 2 → ℕ)
    (hanchors : ∀p∈T,lo p≤p.x 1 ∧ p.x 1≤hi p ∧
      (slicePoint (sliceBase p) (p.y 1) (lo p)∈A ↔ upper=false) ∧
      (slicePoint (sliceBase p) (p.y 1) (hi p)∈A ↔ upper=true))
    (htracking : ∀p∈T,∀b∈boundaryStarts A,sliceBase b=sliceBase p → b.y 1=p.y 1 →
      lo p≤b.x 1 → b.x 1≤hi p →
        ∃q∈S,b∈leftWordBall q (D q) ∧
          |(b.x 1 : ℝ)-f (sliceBase b) (b.y 1)|≤(E q : ℝ)) :
    ∀p∈T,¬(p∈A ↔ orientedGraphPhase upper f p) →
      ∃q∈S,p∈leftWordBall q (D q+E q) := by
  intro p hp hbad
  obtain ⟨hl,hh,hlo,hhi⟩ := hanchors p hp
  obtain ⟨b,hb,hbase,hy,hlt,hth,_hgap,hdist⟩ :=
    cut_graph_crossing A f upper p (lo p) (hi p) hl hh hlo hhi hbad
  obtain ⟨q,hq,hball,hgap⟩ := htracking p hp b hb hbase hy hlt hth
  have hgap' : |(b.x 1 : ℝ)-f (sliceBase p) (p.y 1)|≤(E q : ℝ) := by
    simpa only [hbase,hy] using hgap
  have hpball := same_fiber_word_ball b p hbase hy (E q) (hdist.trans hgap')
  refine ⟨q,hq,(mem_leftWordBall q p).mpr ?_⟩
  have h := mul_mem_wordBall ((mem_leftWordBall q b).mp hball)
    ((mem_leftWordBall b p).mp hpball)
  simpa only [mul_assoc,mul_inv_cancel_left] using h

theorem disagreement_card_cover (A T : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (S : Finset (Point 2)) (R : Point 2 → ℕ)
    (hcover : ∀p∈T,¬(p∈A ↔ orientedGraphPhase upper f p) →∃q∈S,p∈leftWordBall q (R q)) :
    (T.filter (fun p => ¬(p∈A ↔ orientedGraphPhase upper f p))).card≤
      ∑q∈S,wordBallCard 2 (R q) := by
  have hsub : T.filter (fun p => ¬(p∈A ↔ orientedGraphPhase upper f p))⊆
      S.biUnion (fun q => leftWordBall q (R q)) := by
    intro p hp
    obtain ⟨hp,hbad⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr (hcover p hp hbad)
  calc
    _≤(S.biUnion (fun q => leftWordBall q (R q))).card := Finset.card_le_card hsub
    _≤∑q∈S,(leftWordBall q (R q)).card := Finset.card_biUnion_le
    _=∑q∈S,wordBallCard 2 (R q) := by simp only [leftWordBall_card]

end
end RicciVerification.L1GraphPhaseLocalization

#print axioms RicciVerification.L1GraphPhaseLocalization.interval_predicate_crossing
#print axioms RicciVerification.L1GraphPhaseLocalization.below_graph_gap
#print axioms RicciVerification.L1GraphPhaseLocalization.above_graph_gap
#print axioms RicciVerification.L1GraphPhaseLocalization.oriented_disagreement_crossing
#print axioms RicciVerification.L1GraphPhaseLocalization.orientedGraphPhase
#print axioms RicciVerification.L1GraphPhaseLocalization.cut_graph_crossing
#print axioms RicciVerification.L1GraphPhaseLocalization.same_fiber_word_ball
#print axioms RicciVerification.L1GraphPhaseLocalization.disagreement_ball_cover
#print axioms RicciVerification.L1GraphPhaseLocalization.disagreement_card_cover
