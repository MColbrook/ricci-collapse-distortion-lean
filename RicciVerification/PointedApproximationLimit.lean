module

public import RicciVerification.ProperIsometryCoverage
public import RicciVerification.PointedSharedSource
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

/-! Arbitrarily fine pointed approximations between two proper spaces
produce a genuine marked isometry equivalence. Growing-radius maps are
constructed from the given approximations, clipped at their source ball,
and shown to have global pointwise bounds, local uniformly vanishing
distortion and bounded preimages. No isometric map is assumed. -/
@[expose] public section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace RicciVerification.Geometry
noncomputable section

 theorem exists_exhausting_pointed_maps {A B : Type*} [MetricSpace A] [MetricSpace B]
    (a : A) (b : B)
    (h : ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∃f : A → B,
      IsPointedMetricApproximation inferInstance inferInstance a b f T ε) :
    ∃f : ℕ → A → B,(∀n,f n a=b) ∧
      (∀n x,dist b (f n x)≤dist a x+1) ∧
      (∀R : ℝ,0≤R →
        TendstoUniformly (fun n (q : Metric.closedBall a R × Metric.closedBall a R) =>
          dist (f n q.1) (f n q.2)) (fun q => dist (q.1 : A) (q.2 : A)) atTop) ∧
      (∀z : B,∃R : ℝ,0≤R ∧ ∀ε : ℝ,0<ε →
        ∀ᶠ n : ℕ in atTop,∃x : A,x ∈ Metric.closedBall a R ∧ dist (f n x) z<ε) := by
  classical
  let T (n : ℕ) : ℝ := (n : ℝ)+2
  let δ (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hT (n : ℕ) : 0<T n := by dsimp only [T];positivity
  have hδ (n : ℕ) : 0<δ n := by dsimp only [δ];positivity
  have hδle (n : ℕ) : δ n≤1 := by
    dsimp only [δ]
    apply (div_le_iff₀ (by positivity : 0<(n : ℝ)+1)).2
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hlarge (R : ℝ) : ∀ᶠ n : ℕ in atTop,R<T n := by
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop R)] with n hn
    dsimp only [T]
    linarith only [hn]
  let raw (n : ℕ) : A → B := Classical.choose (h (T n) (hT n) (δ n) (hδ n))
  have hraw (n : ℕ) :
      IsPointedMetricApproximation inferInstance inferInstance a b (raw n) (T n) (δ n) :=
    Classical.choose_spec (h (T n) (hT n) (δ n) (hδ n))
  let f (n : ℕ) (x : A) : B := if dist a x<T n then raw n x else b
  refine ⟨f,?_,?_,?_,?_⟩
  · intro n
    have ha : dist a a<T n := by simpa only [dist_self] using hT n
    simpa only [f,ite_eq_left ha] using (hraw n).1
  · intro n x
    by_cases hx : dist a x<T n
    · have hr := abs_lt.mp (pointedApproximation_radius_error (hT n) (hraw n) x hx)
      dsimp only [f]
      rw [ite_eq_left hx]
      linarith only [hr.2,hδle n]
    · dsimp only [f]
      rw [ite_eq_right hx,dist_self]
      linarith only [dist_nonneg (x:=a) (y:=x)]
  · intro R _hR
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlarge R,hδlim.eventually_lt_const hε] with n hRn hn
    intro q
    have hx : dist a (q.1 : A)<T n :=
      ((dist_comm a (q.1 : A)).trans_le q.1.property).trans_lt hRn
    have hy : dist a (q.2 : A)<T n :=
      ((dist_comm a (q.2 : A)).trans_le q.2.property).trans_lt hRn
    have hd := (hraw n).2.1 (q.1 : A) (q.2 : A) hx hy
    rw [Real.dist_eq,abs_sub_comm]
    have hs : |dist (f n q.1) (f n q.2)-dist (q.1 : A) (q.2 : A)|<δ n := by
      simpa only [f,ite_eq_left hx,ite_eq_left hy] using hd
    exact lt_trans hs hn
  · intro z
    let R := dist b z+3
    have hR : 0≤R := by dsimp only [R];linarith only [dist_nonneg (x:=b) (y:=z)]
    refine ⟨R,hR,?_⟩
    intro ε hε
    filter_upwards [hlarge (dist b z+2),hδlim.eventually_lt_const hε] with n hTz hn
    have hz : dist b z<T n-δ n := by linarith only [hTz,hδle n]
    obtain ⟨x,hx,hclose⟩ := (hraw n).2.2 z hz
    have hr := abs_lt.mp (pointedApproximation_radius_error (hT n) (hraw n) x hx)
    have ht := dist_triangle b z (raw n x)
    rw [dist_comm z (raw n x)] at ht
    have hxR : dist a x<R := by dsimp only [R];linarith only [hr.1,ht,hclose,hδle n]
    refine ⟨x,?_,?_⟩
    · simpa only [Metric.mem_closedBall,dist_comm] using hxR.le
    · simpa only [f,ite_eq_left hx] using lt_trans hclose hn

 theorem marked_isometry_equiv_of_pointed_approximations {A B : Type*}
    [MetricSpace A] [ProperSpace A] [MetricSpace B] [ProperSpace B]
    (a : A) (b : B)
    (h : ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∃f : A → B,
      IsPointedMetricApproximation inferInstance inferInstance a b f T ε) :
    ∃e : A ≃ᵢ B,e a=b := by
  obtain ⟨f,hmark,hbound,hdist,hcover⟩ := exists_exhausting_pointed_maps a b h
  exact exists_marked_isometry_equiv_of_local_approximations f a b
    (fun x => dist a x+1) hmark hbound hdist hcover

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.exists_exhausting_pointed_maps
#print axioms RicciVerification.Geometry.marked_isometry_equiv_of_pointed_approximations
