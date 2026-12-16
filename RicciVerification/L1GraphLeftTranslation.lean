module

public import RicciVerification.L1ResolvedBoundaryGraph
public import RicciVerification.L1RealGraphSlicing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact left translation of actual intrinsic graphs.
Author: primary Codex AI. Actual graph/slice/group and polygon objects retain
their separately recorded owned attribution; canonical finite cases, casts and
kernel ring/order proofs retain pinned Lean/Mathlib Apache 2.0 notices.
The translated base retains the nonsymmetric central shear a.x1*y. The graph
height is shifted by a.x1. Actual polygon slope is preserved by LEFT group
translation and actual relative-point cancellation, without a presumed metric
isometry or covariance of classically chosen nets. On lattice points the
STRICT real-height epigraph membership is exact. This is the profile-transport
supplier for a regional graph; no graph/corona/NY existence is asserted here. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1GraphLeftTranslation
noncomputable section
open Lattice L1Perimeter L1ResolvedBoundaryGraph L1PolygonConeGraphExtension
attribute [local instance] Classical.propDecidable

def baseShift (a : HeisenbergPoint 2) (h : HeisenbergPoint 1) (y : ℝ) : HeisenbergPoint 1 :=
  ⟨fun _ => a.x 0+h.x 0,fun _ => a.y 0+h.y 0,a.z+h.z+a.x 0*h.y 0+a.x 1*y⟩

theorem left_mul_slice (a : HeisenbergPoint 2) (h : HeisenbergPoint 1) (y x : ℝ) :
    heisenbergMul a (realSlicePoint h y x)=
      realSlicePoint (baseShift a h y) (a.y 1+y) (a.x 1+x) := by
  apply HeisenbergPoint.ext
  · funext j;fin_cases j <;> simp [heisenbergMul,realSlicePoint,baseShift]
  · funext j;fin_cases j <;> simp [heisenbergMul,realSlicePoint,baseShift]
  · simp only [heisenbergMul,realSlicePoint,baseShift,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

def translatedGraph (a : HeisenbergPoint 2) (f : HeisenbergPoint 1 → ℝ → ℝ)
    (h : HeisenbergPoint 1) (y : ℝ) : ℝ := f (baseShift a h y) (a.y 1+y)-a.x 1

theorem left_mul_graph (a : HeisenbergPoint 2) (f : HeisenbergPoint 1 → ℝ → ℝ)
    (h : HeisenbergPoint 1) (y : ℝ) :
    heisenbergMul a (realSlicePoint h y (translatedGraph a f h y))=
      realSlicePoint (baseShift a h y) (a.y 1+y) (f (baseShift a h y) (a.y 1+y)) := by
  rw [left_mul_slice]
  unfold translatedGraph
  rw [add_sub_cancel]

theorem relative_left_cancel (a p q : HeisenbergPoint 2) :
    relativePoint (heisenbergMul a p) (heisenbergMul a q)=relativePoint p q := by
  apply relativePoint_of_mul
  rw [heisenbergMul_assoc,point_mul_relative]

theorem fullPolygonSlope_translated {lam : ℝ} (f : HeisenbergPoint 1 → ℝ → ℝ)
    (hf : FullPolygonSlope lam f) (a : HeisenbergPoint 2) :
    FullPolygonSlope lam (translatedGraph a f) := by
  intro h k y v w hw
  have hw' : realHorizontalEvaluate w=
      relativePoint
        (realSlicePoint (baseShift a h y) (a.y 1+y) (f (baseShift a h y) (a.y 1+y)))
        (realSlicePoint (baseShift a k v) (a.y 1+v) (f (baseShift a k v) (a.y 1+v))) := by
    rw [←left_mul_graph a f h y,←left_mul_graph a f k v,relative_left_cancel]
    exact hw
  have hs := hf (baseShift a h y) (baseShift a k v) (a.y 1+y) (a.y 1+v) w hw'
  have he : translatedGraph a f k v-translatedGraph a f h y=
      f (baseShift a k v) (a.y 1+v)-f (baseShift a h y) (a.y 1+y) := by
    unfold translatedGraph
    ring
  rw [he]
  exact hs

def latticeGraph (f : HeisenbergPoint 1 → ℝ → ℝ) (h : Point 1) (y : ℤ) : ℝ :=
  f (realify h) (y : ℝ)

theorem hasRealPolygonSlope_lattice {lam : ℝ} (f : HeisenbergPoint 1 → ℝ → ℝ)
    (hf : FullPolygonSlope lam f) : HasRealPolygonSlope lam (latticeGraph f) := by
  intro h k y v w hw
  exact hf (realify h) (realify k) (y : ℝ) (v : ℝ) w hw

theorem translated_base_lattice (a q : Point 2) :
    baseShift (realify a) (realify (sliceBase q)) (q.y 1 : ℝ)=realify (sliceBase (a*q)) := by
  apply HeisenbergPoint.ext
  · funext j;fin_cases j;simp [baseShift,realify,sliceBase,mul_x]
  · funext j;fin_cases j;simp [baseShift,realify,sliceBase,mul_y]
  · simp only [baseShift,realify,sliceBase,mul_z,Fin.sum_univ_two]
    push_cast
    ring

/-- Exact STRICT lattice epigraph transport, including points on graph heights. -/
theorem translated_epigraph (a q : Point 2) (f : HeisenbergPoint 1 → ℝ → ℝ) :
    q∈realHeightEpigraph (latticeGraph (translatedGraph (realify a) f)) ↔
      a*q∈realHeightEpigraph (latticeGraph f) := by
  change translatedGraph (realify a) f (realify (sliceBase q)) (q.y 1 : ℝ)<(q.x 1 : ℝ) ↔
    f (realify (sliceBase (a*q))) ((a*q).y 1 : ℝ)<((a*q).x 1 : ℝ)
  unfold translatedGraph
  rw [translated_base_lattice]
  simp only [realify,mul_x,mul_y,Int.cast_add]
  constructor <;> intro h <;> linarith only [h]

end
end RicciVerification.L1GraphLeftTranslation

#print axioms RicciVerification.L1GraphLeftTranslation.baseShift
#print axioms RicciVerification.L1GraphLeftTranslation.left_mul_slice
#print axioms RicciVerification.L1GraphLeftTranslation.translatedGraph
#print axioms RicciVerification.L1GraphLeftTranslation.left_mul_graph
#print axioms RicciVerification.L1GraphLeftTranslation.relative_left_cancel
#print axioms RicciVerification.L1GraphLeftTranslation.fullPolygonSlope_translated
#print axioms RicciVerification.L1GraphLeftTranslation.latticeGraph
#print axioms RicciVerification.L1GraphLeftTranslation.hasRealPolygonSlope_lattice
#print axioms RicciVerification.L1GraphLeftTranslation.translated_base_lattice
#print axioms RicciVerification.L1GraphLeftTranslation.translated_epigraph
