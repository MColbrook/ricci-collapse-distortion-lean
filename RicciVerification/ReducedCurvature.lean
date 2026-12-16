module

public import RicciVerification.ReducedConnection
public import RicciVerification.HeisenbergCurvatureAlgebra
public import RicciVerification.SecondDerivatives
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import Mathlib.Tactic.Abel

/-!
Actual curvature and Ricci tensor of the constructed radial--Heisenberg
base metric. Tau Ceti's curvature operator/tensor and basis-independent
Ricci trace are reused from the exact pinned dependency, under Apache-2.0
(authors: The Tau Ceti contributors). Their conventions are
`R(X,Y)W = ∇_X ∇_Y W - ∇_Y ∇_X W - ∇_[X,Y] W` and
`Ric(u,v) = trace (w ↦ R(w,u)v)`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Bundle Manifold VectorField
open scoped BigOperators ContDiff Manifold Topology

namespace RicciVerification.Reduced

noncomputable section

attribute [local instance] connectionRiemannianBundle

local instance curvatureMetricSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) :=
  Bundle.instIsContMDiffRiemannianBundle (Cartesian.riemannianMetric 0 m)

local instance curvatureMetricSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) 1 (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) := by
  haveI := curvatureMetricSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

abbrev baseConnection (m : ℕ) :=
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Space m) (Space m)

def tangentBasis {m : ℕ} (q : Space m) :
    Module.Basis (WarpedHeisenberg.CoeffIndex m) ℝ (TangentSpace 𝓘(ℝ, Space m) q) :=
  (WarpedHeisenberg.coefficientBasis m).map (tangentFrame q)

def frameSection {m : ℕ} (i : WarpedHeisenberg.CoeffIndex m) (q : Space m) :
    TangentSpace 𝓘(ℝ, Space m) q :=
  tangentBasis q i

theorem contMDiff_tangentFrame {m : ℕ} (u : Coeff m) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent n
      (fun p ↦ (⟨p, tangentFrame p u⟩ : TangentBundle 𝓘(ℝ, Space m) (Space m))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_rawFrame u n)

theorem tangentLocalFrame (n : ℕ∞ω) (m : ℕ) :
    IsLocalFrameOn 𝓘(ℝ, Space m) (Space m) n (@frameSection m) Set.univ where
  linearIndependent {q} _ := by
    exact (tangentBasis q).linearIndependent
  generating {q} _ := by
    exact (tangentBasis q).span_eq.ge
  contMDiffOn i := by
    simpa only [frameSection, tangentBasis, Module.Basis.map_apply] using
      (contMDiff_tangentFrame (WarpedHeisenberg.coefficientBasis m i) n).contMDiffOn

theorem tangentLocalFrame_toBasis (n : ℕ∞ω) {m : ℕ} (q : Space m) :
    (tangentLocalFrame n m).toBasisAt (Set.mem_univ q) = tangentBasis q := by
  ext i
  simp [tangentBasis, frameSection]

theorem tangentLocalFrame_coeff (n : ℕ∞ω) {m : ℕ}
    (i : WarpedHeisenberg.CoeffIndex m) (q : Space m) (v : Coeff m) :
    (tangentLocalFrame n m).coeff i q (tangentFrame q v) =
      (WarpedHeisenberg.coefficientBasis m).repr v i := by
  simp only [IsLocalFrameOn.coeff, dite_eq_left (Set.mem_univ q)]
  change ((tangentLocalFrame n m).toBasisAt (Set.mem_univ q)).repr (tangentFrame q v) i = _
  rw [tangentLocalFrame_toBasis]
  simp [tangentBasis]

def coefficientLinear {m : ℕ} (i : WarpedHeisenberg.CoeffIndex m) : Coeff m →L[ℝ] ℝ :=
  ((WarpedHeisenberg.coefficientBasis m).coord i).toContinuousLinearMap

@[simp] theorem coefficientLinear_apply {m : ℕ}
    (i : WarpedHeisenberg.CoeffIndex m) (v : Coeff m) :
    coefficientLinear i v = (WarpedHeisenberg.coefficientBasis m).repr v i := rfl

def radialFrameSection {m : ℕ} (v : ℝ → Coeff m) (q : Space m) :
    TangentSpace 𝓘(ℝ, Space m) q := tangentFrame q (v (radial q))

theorem hasFDerivAt_frameCoefficient {m : ℕ} {v : ℝ → Coeff m} {v' : Coeff m}
    (q : Space m) (hv : HasDerivAt v v' (radial q))
    (i : WarpedHeisenberg.CoeffIndex m) :
    HasFDerivAt
      (fun p ↦ (tangentLocalFrame 2 m).coeff i p (radialFrameSection v p))
      ((coefficientLinear i v') • radialLinear m) q := by
  have hc := (coefficientLinear i).hasFDerivAt.comp_hasDerivAt (radial q) hv
  have hrad : HasFDerivAt (@radial m) (radialLinear m) q := (radialLinear m).hasFDerivAt
  apply (hc.comp_hasFDerivAt q hrad).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun p ↦ by
    simp [radialFrameSection, tangentLocalFrame_coeff, Function.comp_apply]

theorem leviCivitaConnection_radialFrameSection {m : ℕ} {v : ℝ → Coeff m} {v' : Coeff m}
    (q : Space m) (hv : HasDerivAt v v' (radial q)) (u : Coeff m) :
    baseConnection m (radialFrameSection v) q (tangentFrame q u) =
      tangentFrame q
        (WarpedHeisenberg.gamma (paperA (radial q)) (deriv paperA (radial q))
          (paperB (radial q)) (deriv paperB (radial q)) u (v (radial q)) + u.1 • v') := by
  classical
  let b := WarpedHeisenberg.coefficientBasis m
  let G := WarpedHeisenberg.gammaRight (paperA (radial q)) (deriv paperA (radial q))
    (paperB (radial q)) (deriv paperB (radial q)) u
  have hG : (∑ i, b.repr (v (radial q)) i • G (b i)) = G (v (radial q)) := by
    simpa only [map_sum, map_smul] using congrArg G (b.sum_repr (v (radial q)))
  have hD : (∑ i, ((coefficientLinear i v') * u.1) • b i) = u.1 • v' := by
    simpa only [coefficientLinear_apply, Finset.smul_sum, smul_smul, mul_comm, b] using
      congrArg (fun w : Coeff m ↦ u.1 • w) (b.sum_repr v')
  have hTG : (∑ i, b.repr (v (radial q)) i • tangentFrame q (G (b i))) =
      tangentFrame q (G (v (radial q))) := by
    simpa only [map_sum, map_smul] using congrArg (tangentFrame q) hG
  have hTD : (∑ i, ((coefficientLinear i v') * u.1) • tangentFrame q (b i)) =
      tangentFrame q (u.1 • v') := by
    simpa only [map_sum, map_smul] using congrArg (tangentFrame q) hD
  have hd (i : WarpedHeisenberg.CoeffIndex m) :
      mvfderiv 𝓘(ℝ, Space m)
        (fun p ↦ (tangentLocalFrame 2 m).coeff i p (radialFrameSection v p)) q
          (tangentFrame q u) = (coefficientLinear i v') * u.1 := by
    rw [mvfderiv_eq_fderiv, (hasFDerivAt_frameCoefficient q hv i).fderiv]
    rfl
  have hsection (i : WarpedHeisenberg.CoeffIndex m) :
      frameSection i = fun p ↦ tangentFrame p (b i) := by
    funext p
    simp [frameSection, tangentBasis, b]
  have hsum := (tangentLocalFrame 2 m).covariantDerivative_eq_sum
    (by norm_num : (1 : ℕ∞ω) ≤ 2) (by simp : Set.univ ∈ 𝓝 q)
    (baseConnection m).isCovariantDerivativeOn
    (fun i ↦ (hasFDerivAt_frameCoefficient q hv i).differentiableAt.mdifferentiableAt)
  rw [hsum]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  simp only [hd]
  simp only [radialFrameSection, tangentLocalFrame_coeff, hsection, baseConnection,
    leviCivitaConnection_tangentFrame]
  change
    (∑ i, (b.repr (v (radial q)) i • tangentFrame q (G (b i)) +
      ((coefficientLinear i v') * u.1) • tangentFrame q (b i))) = _
  rw [Finset.sum_add_distrib, hTG, hTD]
  exact (tangentFrame q).map_add _ _ |>.symm

def gammaRadial {m : ℕ} (u v : Coeff m) (r : ℝ) : Coeff m :=
  WarpedHeisenberg.gamma (paperA r) (deriv paperA r) (paperB r) (deriv paperB r) u v

def gammaDotRadial {m : ℕ} (r : ℝ) (u v : Coeff m) : Coeff m :=
  WarpedHeisenberg.gammaDot (paperA r) (deriv paperA r) (deriv (deriv paperA) r)
    (paperB r) (deriv paperB r) (deriv (deriv paperB) r) u v

theorem hasDerivAt_gammaRadial {m : ℕ} (r : ℝ) (u v : Coeff m) :
    HasDerivAt (gammaRadial u v) (gammaDotRadial r u v) r := by
  exact WarpedHeisenberg.hasDerivAt_gamma
    (paperA_hasDerivAt r).differentiableAt.hasDerivAt
    (paperA_deriv_hasDerivAt r).differentiableAt.hasDerivAt
    (paperB_hasDerivAt r).differentiableAt.hasDerivAt
    (paperB_deriv_hasDerivAt r).differentiableAt.hasDerivAt
    (paperA_pos r).ne' (paperB_pos r).ne' u v

theorem curvatureOperator_tangentFrame {m : ℕ} (q : Space m) (u v w : Coeff m) :
    (baseConnection m).curvatureOperator
      (fun p ↦ tangentFrame p u) (fun p ↦ tangentFrame p v) (fun p ↦ tangentFrame p w) q =
      tangentFrame q
        (WarpedHeisenberg.curvatureCoeff (paperA (radial q)) (deriv paperA (radial q))
          (deriv (deriv paperA) (radial q)) (paperB (radial q)) (deriv paperB (radial q))
            (deriv (deriv paperB) (radial q)) u v w) := by
  have hvw : (fun p : Space m ↦ baseConnection m (fun y ↦ tangentFrame y w) p
      (tangentFrame p v)) = radialFrameSection (gammaRadial v w) := by
    funext p
    exact leviCivitaConnection_tangentFrame p v w
  have huw : (fun p : Space m ↦ baseConnection m (fun y ↦ tangentFrame y w) p
      (tangentFrame p u)) = radialFrameSection (gammaRadial u w) := by
    funext p
    exact leviCivitaConnection_tangentFrame p u w
  rw [CovariantDerivative.curvatureOperator_apply, hvw, huw,
    leviCivitaConnection_radialFrameSection q (hasDerivAt_gammaRadial (radial q) v w) u,
    leviCivitaConnection_radialFrameSection q (hasDerivAt_gammaRadial (radial q) u w) v,
    mlieBracket_tangentFrame, leviCivitaConnection_tangentFrame]
  simp only [WarpedHeisenberg.curvatureCoeff, map_add, map_sub, map_smul,
    gammaRadial, gammaDotRadial]
  abel

theorem curvatureTensor_tangentFrame {m : ℕ} (q : Space m) (u v w : Coeff m) :
    (baseConnection m).curvatureTensor q (tangentFrame q u) (tangentFrame q v)
      (tangentFrame q w) =
      tangentFrame q
        (WarpedHeisenberg.curvatureCoeff (paperA (radial q)) (deriv paperA (radial q))
          (deriv (deriv paperA) (radial q)) (paperB (radial q)) (deriv paperB (radial q))
            (deriv (deriv paperB) (radial q)) u v w) := by
  rw [(baseConnection m).curvatureTensor_apply q
    (contMDiff_tangentFrame u ∞) (contMDiff_tangentFrame v ∞) (contMDiff_tangentFrame w ∞)]
  exact curvatureOperator_tangentFrame q u v w

theorem ricciTensor_eq_traceCoeff {m : ℕ} (q : Space m) (u v : Coeff m) :
    (baseConnection m).ricciTensor q (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.ricciTraceCoeff m
        (paperA (radial q)) (deriv paperA (radial q)) (deriv (deriv paperA) (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) (deriv (deriv paperB) (radial q)) u v := by
  rw [(baseConnection m).ricciTensor_eq_sum q (tangentBasis q)]
  unfold WarpedHeisenberg.ricciTraceCoeff
  apply Finset.sum_congr rfl
  intro i _
  simp [tangentBasis, curvatureTensor_tangentFrame]

/-- Full actual Ricci tensor of the four-dimensional radial--Heisenberg
base, including the vanishing mixed entries. -/
theorem ricciTensor_one (q : Space 1) (u v : Coeff 1) :
    (baseConnection 1).ricciTensor q (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.ricciForm
        (paperA (radial q)) (deriv paperA (radial q)) (deriv (deriv paperA) (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) (deriv (deriv paperB) (radial q)) u v := by
  rw [ricciTensor_eq_traceCoeff]
  exact WarpedHeisenberg.ricciTraceCoeff_one
    (paperA_pos (radial q)).ne' (paperB_pos (radial q)).ne' _ _ _ _ u v

/-- Full actual Ricci tensor of the six-dimensional radial--Heisenberg
base, including the vanishing mixed entries. -/
theorem ricciTensor_two (q : Space 2) (u v : Coeff 2) :
    (baseConnection 2).ricciTensor q (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.ricciForm
        (paperA (radial q)) (deriv paperA (radial q)) (deriv (deriv paperA) (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) (deriv (deriv paperB) (radial q)) u v := by
  rw [ricciTensor_eq_traceCoeff]
  exact WarpedHeisenberg.ricciTraceCoeff_two
    (paperA_pos (radial q)).ne' (paperB_pos (radial q)).ne' _ _ _ _ u v

theorem ricciTensor_eq_ricciForm {m : ℕ} (hm : m = 1 ∨ m = 2)
    (q : Space m) (u v : Coeff m) :
    (baseConnection m).ricciTensor q (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.ricciForm
        (paperA (radial q)) (deriv paperA (radial q)) (deriv (deriv paperA) (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) (deriv (deriv paperB) (radial q)) u v := by
  rcases hm with rfl | rfl
  · exact ricciTensor_one q u v
  · exact ricciTensor_two q u v

/-- The same full tensor formula, stated directly for the constructed
smooth metric object rather than through an implicit installed metric. -/
theorem riemannianMetric_ricciTensor_eq_ricciForm {m : ℕ} (hm : m = 1 ∨ m = 2)
    (q : Space m) (u v : Coeff m) :
    (Cartesian.riemannianMetric 0 m).ricciTensor q (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.ricciForm
        (paperA (radial q)) (deriv paperA (radial q)) (deriv (deriv paperA) (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) (deriv (deriv paperB) (radial q)) u v := by
  rw [(Cartesian.riemannianMetric 0 m).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl) q]
  exact ricciTensor_eq_ricciForm hm q u v

#print axioms curvatureTensor_tangentFrame
#print axioms ricciTensor_eq_ricciForm
#print axioms riemannianMetric_ricciTensor_eq_ricciForm

end
end RicciVerification.Reduced
