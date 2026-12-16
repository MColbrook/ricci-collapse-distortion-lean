module

public import RicciVerification.L1CompactGraph
public import RicciVerification.L1FlowJacobian
public import RicciVerification.L1CharacteristicBump

/-! Independence of all actual flow/bump/Jacobian objects from the
chosen proved Lipschitz bound. The source recursion uses a canonical
existence witness; quantitative arguments may use a sharper proved bound
for the same graph without changing any constructed function. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicChart_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (q : ℝ × ℝ) :
    intrinsicChartHomeomorph ψ hψ q = intrinsicChartHomeomorph ψ hψ' q := by
  apply Homeomorph.ext
  intro st
  change intrinsicFlow ψ hψ (q.1,q.2+st.2) st.1 = intrinsicFlow ψ hψ' (q.1,q.2+st.2) st.1
  exact congrFun (intrinsicFlow_witness_independent ψ hψ hψ' (q.1,q.2+st.2)) st.1

lemma characteristicBump_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (q : ℝ × ℝ)
    (A W H : ℝ) (β : ℝ × ℝ → ℝ) :
    characteristicBump ψ hψ q A W H β = characteristicBump ψ hψ' q A W H β := by
  funext w
  unfold characteristicBump
  rw [intrinsicChart_witness_independent ψ hψ hψ' q]

lemma verticalFlow_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (x s : ℝ) :
    verticalFlow ψ hψ x s = verticalFlow ψ hψ' x s := by
  funext z
  unfold verticalFlow
  rw [intrinsicFlow_witness_independent ψ hψ hψ' (x,z)]

lemma verticalJacobian_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (x s z : ℝ) :
    verticalJacobian ψ hψ x s z = verticalJacobian ψ hψ' x s z :=
  congrArg (fun f : ℝ → ℝ => deriv f z) (verticalFlow_witness_independent ψ hψ hψ' x s)

/-- Small-time bounds for the actual source graph's canonical-witness
Jacobian, discharged with any valid sharper quantitative witness. -/
theorem CompactGraph.verticalJacobian_small_time (ψ : CompactGraph) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z : ℝ) (hsize : (K : ℝ)*|s| ≤ Real.log 2) :
    (1 : ℝ)/2 ≤ verticalJacobian ψ ψ.lipschitz x s z ∧
      verticalJacobian ψ ψ.lipschitz x s z ≤ 2 := by
  rw [verticalJacobian_witness_independent ψ ψ.lipschitz hψ]
  exact RicciVerification.L1Endpoint.verticalJacobian_small_time ψ hψ
    (ψ.smooth.of_le (by simp)) x s z hsize

#print axioms characteristicBump_witness_independent
#print axioms verticalJacobian_witness_independent
#print axioms CompactGraph.verticalJacobian_small_time

end
end RicciVerification.L1Endpoint
