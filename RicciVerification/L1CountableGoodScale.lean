module

public import RicciVerification.L1GoodScaleHorizon
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Actual finite-prefix good scales with a universal horizon schedule.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author authored
the upstream packing, abundance, simultaneous selection and finite-horizon
drafts and participated in NY planning. The author is excluded from
independent complete-body reviews of this implementation and ran no Lean,
SSH, native checks, native logs or Comparator.

For n>=0, G_n is the ACTUAL source wordBallFinset 2 (n+1), filtered by
nonzero horizontal projection. H_n=M_n=d_n=n+1, L_n=n and
eta_n=1/(n+1)^2. Universal interval lengths, radii and horizons depend
only on B and n, BEFORE every cut, regularity horizon, parent or crossing.
The same original GLOBAL A_n is used at every selected anchor and run
scale. No source cut is truncated before run scales are computed.

An actual natural interval length is constructed from the radius-free
finite-horizon level budget. The actual good-scale theorem then chooses
one level k_n>=n and one actual boundary-net center a_n. Both individual
prefix-band charges and the ENTIRE unweighted prefix-band endpoint
total are small for every direction in G_n. The explicit radius formula
also pays (n+1)*2^k_n<=N_n. Therefore r_n=2^k_n tends to infinity and,
for EACH fixed natural L, eventually L*r_n<=N_n. Every fixed projected
direction of finite actual word cost eventually belongs to G_n.

This is the bounded first schedule supplier. Smallness for FIXED H,M
windows still requires comparison with the growing prefix regions and
band filters. That comparison, the actual normalized WEIGHTED charge
limit, exact left translation to origin-centered cuts, countable
compactness/flow applications and preservation of a bad vertical profile
are NOT asserted here. Neither eta_n->0 nor prefix total smallness alone
is called a proof of weighted-charge vanishing. No corona, classification,
NY endpoint or replacement of the original 14r endpoint hypothesis is
claimed. The capacity conclusion is derived from the explicit horizon,
not supplied as an assumption.

Owned source word balls, global run charges, regularity and geometric
selection retain their separately recorded draft/primary authorship.
Canonical Archimedean choices retain Mario Carneiro's attribution; finite
intervals retain Yael Dillies'; filters, inverse-natural limits, powers,
finite filters and casts retain the pinned Lean/Mathlib original Apache2
notices, including Johannes Hoelzl, Yury Kudryashov, Jeremy Avigad,
Floris van Doorn and Robert Y. Lewis. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open Filter
open scoped Topology BigOperators
namespace RicciVerification.L1CountableGoodScale
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargePacking
open RicciVerification.L1MacroscopicChargeBands
open RicciVerification.L1SimultaneousGoodScale
open RicciVerification.L1GoodScaleHorizon
attribute [local instance] Classical.propDecidable

def prefixDirections (n : ℕ) : Finset (Point 2) :=
  (wordBallFinset 2 (n+1)).filter (fun g => g.x≠0 ∨ g.y≠0)

theorem prefixDirections_proj (n : ℕ) :
    ∀g∈prefixDirections n,g.x≠0 ∨ g.y≠0 := by
  intro g hg
  exact (Finset.mem_filter.mp hg).2

theorem prefixDirections_word (n : ℕ) :
    ∀g∈prefixDirections n,g∈wordBall 2 (n+1) := by
  intro g hg
  exact (mem_wordBallFinset g).mp (Finset.mem_filter.mp hg).1

theorem prefixDirections_mono {n m : ℕ} (hnm : n≤m) :
    prefixDirections n⊆prefixDirections m := by
  intro g hg
  exact Finset.mem_filter.mpr
    ⟨(mem_wordBallFinset g).mpr (wordBall_mono (by omega : n+1≤m+1)
      (prefixDirections_word n g hg)),prefixDirections_proj n g hg⟩

theorem eventually_mem_prefixDirections (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (d : ℕ) (hword : g∈wordBall 2 d) :
    ∀ᶠ n : ℕ in atTop,g∈prefixDirections n := by
  filter_upwards [eventually_ge_atTop d] with n hn
  exact Finset.mem_filter.mpr
    ⟨(mem_wordBallFinset g).mpr (wordBall_mono (by omega : d≤n+1) hword),hg⟩

def prefixEta (n : ℕ) : ℝ :=
  1/(((n+1 : ℕ) : ℝ)^2)

theorem prefixEta_pos (n : ℕ) : 0<prefixEta n := by
  unfold prefixEta
  positivity

theorem prefixEta_tendsto_zero :
    Tendsto prefixEta atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hbase :
      Tendsto (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hshift
  change Tendsto (fun n : ℕ => 1/(((n+1 : ℕ) : ℝ)^2)) atTop (𝓝 0)
  simpa only [one_div_pow,zero_pow (by decide : (2 : ℕ)≠0)] using hbase.pow 2

/-- Universal length chosen before any cut, parent or regularity horizon. -/
def prefixLength (B n : ℕ) : ℕ :=
  Classical.choose (exists_nat_gt
    (levelCountBudget B (n+1) (n+1) (n+1) n (prefixDirections n).card (prefixEta n)+1))

theorem prefixLength_spec (B n : ℕ) :
    levelCountBudget B (n+1) (n+1) (n+1) n (prefixDirections n).card (prefixEta n)+1<
      (prefixLength B n : ℝ) :=
  Classical.choose_spec (exists_nat_gt
    (levelCountBudget B (n+1) (n+1) (n+1) n (prefixDirections n).card (prefixEta n)+1))

theorem prefixLength_pos (B n : ℕ) : 1≤prefixLength B n := by
  have hzero := levelCountBudget_nonneg B (n+1) (n+1) (n+1) n
    (prefixDirections n).card (prefixEta_pos n)
  have hlarge := prefixLength_spec B n
  have hreal : (0 : ℝ)<prefixLength B n := by linarith only [hzero,hlarge]
  have hnat : 0<prefixLength B n := by exact_mod_cast hreal
  omega

theorem prefixLength_budget (B n : ℕ) :
    levelCountBudget B (n+1) (n+1) (n+1) n (prefixDirections n).card (prefixEta n)<
      (prefixLength B n : ℝ) := by
  have h := prefixLength_spec B n
  linarith only [h]

def prefixRho (B n : ℕ) : ℕ := 2^(n+prefixLength B n)

def prefixRadius (B n : ℕ) : ℕ :=
  goodParentRadius (n+1) (n+1) (n+1) (prefixRho B n)

def prefixHorizon (B n : ℕ) : ℕ := 2*prefixRadius B n

theorem prefixHorizon_bounds (B n : ℕ) :
    1≤prefixHorizon B n ∧ 1≤prefixRadius B n ∧
      3*prefixRho B n≤prefixHorizon B n ∧
        (n+1)*prefixRho B n≤prefixHorizon B n := by
  have hrho : 1≤prefixRho B n := by
    have hp : 0<prefixRho B n := by unfold prefixRho;positivity
    omega
  have hgeom := goodParentRadius_bounds (n+1) (n+1) (n+1) hrho
  have hR : 1≤prefixRadius B n := hgeom.1
  have hRF : prefixRadius B n≤prefixHorizon B n := by unfold prefixHorizon;omega
  have hthree : 3*prefixRho B n≤prefixHorizon B n := hgeom.2.1.trans hRF
  have hcoef :
      n+1≤spatialCoefficient (n+1) (n+1) (n+1)+(n+1)+3 := by omega
  have hcap : (n+1)*prefixRho B n≤prefixRadius B n := by
    exact Nat.mul_le_mul_right (prefixRho B n) hcoef
  exact ⟨hR.trans hRF,hR,hthree,hcap.trans hRF⟩

theorem prefix_scale_capacity (B n k : ℕ) (hk : k<n+prefixLength B n) :
    (n+1)*2^k≤prefixHorizon B n := by
  have hpow : (2 : ℕ)^k≤prefixRho B n := by
    unfold prefixRho
    exact pow_le_pow_right₀ (by decide : (1 : ℕ)≤2) hk.le
  exact (Nat.mul_le_mul_left (n+1) hpow).trans (prefixHorizon_bounds B n).2.2.2

/-- Actual pointwise selected data; no limit or weighted-charge premise is hidden. -/
def PrefixGoodAt (B n : ℕ) (A : Finset (Point 2)) (parent : Point 2)
    (k : ℕ) (a : Point 2) : Prop :=
  n≤k ∧ k<n+prefixLength B n ∧
    a∈boundaryNet A parent (prefixRadius B n) k ∧ a∈A ∧
      a∈leftWordBall parent (prefixRadius B n) ∧ (∃s : Letter 2,a*s.value∉A) ∧
        simultaneouslyGood A (prefixDirections n) (prefixDirections_proj n)
          a (n+1) (n+1) n k (prefixEta n) ∧
            ∀(g : Point 2) (hg : g∈prefixDirections n),
              ((topRunTags A g (prefixDirections_proj n g hg) a
                (n+1) (n+1) (2^k) n).card : ℝ)<
                  prefixEta n*(((2^k : ℕ) : ℝ)^5)

theorem exists_prefix_good
    (B n N : ℕ) (A : Finset (Point 2)) (hreg : SourceRegularThrough A B N)
    (hN : prefixHorizon B n≤N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) :
    ∃k : ℕ,∃a : Point 2,PrefixGoodAt B n A parent k a := by
  have hfinite : 2*goodParentRadius (n+1) (n+1) (n+1)
      (2^(n+prefixLength B n))≤N := hN
  obtain ⟨k,hk,a,haNet,hcut,hball,hcross,hindividual,htotal⟩ :=
    good_scale_from_long_interval
      (H:=n+1) (M:=n+1) (L:=n) (d:=n+1) (kmin:=n) (J:=prefixLength B n)
      hreg (prefixDirections_proj n) (prefixDirections_word n) (by omega)
      (prefixLength_pos B n) (prefixEta_pos n) (prefixLength_budget B n)
      parent s ha has hfinite
  have hb := Finset.mem_Ico.mp hk
  exact ⟨k,a,hb.1,hb.2,haNet,hcut,hball,hcross,hindividual,htotal⟩

/-- A universal schedule of horizons was defined BEFORE these cut sequences. -/
theorem exists_countable_good_schedule
    (B : ℕ) (_hB : 1≤B)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ)
    (parent : ℕ→Point 2) (s : ℕ→Letter 2)
    (hreg : ∀n,SourceRegularThrough (A n) B (N n))
    (hN : ∀n,prefixHorizon B n≤N n)
    (ha : ∀n,parent n∈A n) (has : ∀n,parent n*(s n).value∉A n) :
    ∃(k : ℕ→ℕ) (a : ℕ→Point 2),
      ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n) := by
  have hp : ∀n,∃q : ℕ×Point 2,
      PrefixGoodAt B n (A n) (parent n) q.1 q.2 := by
    intro n
    obtain ⟨k,a,hgood⟩ := exists_prefix_good B n (N n) (A n) (hreg n) (hN n)
      (parent n) (s n) (ha n) (has n)
    exact ⟨(k,a),hgood⟩
  let q : ℕ→ℕ×Point 2 := fun n => Classical.choose (hp n)
  exact ⟨fun n => (q n).1,fun n => (q n).2,
    fun n => Classical.choose_spec (hp n)⟩

theorem level_radii_tendsto_atTop (k : ℕ→ℕ) (hk : ∀n,n≤k n) :
    Tendsto (fun n => (2 : ℕ)^(k n)) atTop atTop := by
  have hpower (n : ℕ) : n≤(2 : ℕ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        have hpos : 0<(2 : ℕ)^n := pow_pos (by decide) n
        omega
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [eventually_ge_atTop R] with n hn
  exact hn.trans ((hpower n).trans
    (pow_le_pow_right₀ (by decide : (1 : ℕ)≤2) (hk n)))

theorem schedule_capacity (B : ℕ)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ) (parent a : ℕ→Point 2) (k : ℕ→ℕ)
    (hgood : ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n))
    (hN : ∀n,prefixHorizon B n≤N n) (n : ℕ) :
    (n+1)*2^(k n)≤N n :=
  (prefix_scale_capacity B n (k n) (hgood n).2.1).trans (hN n)

theorem schedule_eventual_capacity (B : ℕ)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ) (parent a : ℕ→Point 2) (k : ℕ→ℕ)
    (hgood : ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n))
    (hN : ∀n,prefixHorizon B n≤N n) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop,L*2^(k n)≤N n := by
  filter_upwards [eventually_ge_atTop L] with n hn
  exact (Nat.mul_le_mul_right (2^(k n)) (by omega : L≤n+1)).trans
    (schedule_capacity B A N parent a k hgood hN n)

/-- Every fixed finite-cost projected direction receives the actual PREFIX
total bound eventually. FIXED-H/M window comparison is not asserted here. -/
theorem schedule_eventual_fixed_direction_total (B : ℕ)
    (A : ℕ→Finset (Point 2)) (parent a : ℕ→Point 2) (k : ℕ→ℕ)
    (hgood : ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n))
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (d : ℕ) (hword : g∈wordBall 2 d) :
    ∀ᶠ n : ℕ in atTop,
      ((topRunTags (A n) g hg (a n) (n+1) (n+1) (2^(k n)) n).card : ℝ)<
        prefixEta n*(((2^(k n) : ℕ) : ℝ)^5) := by
  filter_upwards [eventually_mem_prefixDirections g hg d hword] with n hgn
  rcases hgood n with ⟨_hmin,_hmax,_hnet,_hcut,_hball,_hcross,_hind,htotal⟩
  exact htotal g hgn

/-- Actual escaping good scales and arbitrary fixed capacity are constructed,
not hypotheses of the selected sequence. All prefix smallness is retained. -/
theorem exists_countable_good_schedule_with_capacity
    (B : ℕ) (hB : 1≤B)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ)
    (parent : ℕ→Point 2) (s : ℕ→Letter 2)
    (hreg : ∀n,SourceRegularThrough (A n) B (N n))
    (hN : ∀n,prefixHorizon B n≤N n)
    (ha : ∀n,parent n∈A n) (has : ∀n,parent n*(s n).value∉A n) :
    ∃(k : ℕ→ℕ) (a : ℕ→Point 2),
      (∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n)) ∧
        Tendsto (fun n => (2 : ℕ)^(k n)) atTop atTop ∧
          ∀L : ℕ,∀ᶠ n : ℕ in atTop,L*2^(k n)≤N n := by
  obtain ⟨k,a,hgood⟩ := exists_countable_good_schedule B hB A N parent s
    hreg hN ha has
  refine ⟨k,a,hgood,level_radii_tendsto_atTop k (fun n => (hgood n).1),?_⟩
  exact fun L => schedule_eventual_capacity B A N parent a k hgood hN L

end
end RicciVerification.L1CountableGoodScale

#print axioms RicciVerification.L1CountableGoodScale.prefixDirections
#print axioms RicciVerification.L1CountableGoodScale.prefixDirections_proj
#print axioms RicciVerification.L1CountableGoodScale.prefixDirections_word
#print axioms RicciVerification.L1CountableGoodScale.prefixDirections_mono
#print axioms RicciVerification.L1CountableGoodScale.eventually_mem_prefixDirections
#print axioms RicciVerification.L1CountableGoodScale.prefixEta
#print axioms RicciVerification.L1CountableGoodScale.prefixEta_pos
#print axioms RicciVerification.L1CountableGoodScale.prefixEta_tendsto_zero
#print axioms RicciVerification.L1CountableGoodScale.prefixLength
#print axioms RicciVerification.L1CountableGoodScale.prefixLength_spec
#print axioms RicciVerification.L1CountableGoodScale.prefixLength_pos
#print axioms RicciVerification.L1CountableGoodScale.prefixLength_budget
#print axioms RicciVerification.L1CountableGoodScale.prefixRho
#print axioms RicciVerification.L1CountableGoodScale.prefixRadius
#print axioms RicciVerification.L1CountableGoodScale.prefixHorizon
#print axioms RicciVerification.L1CountableGoodScale.prefixHorizon_bounds
#print axioms RicciVerification.L1CountableGoodScale.prefix_scale_capacity
#print axioms RicciVerification.L1CountableGoodScale.PrefixGoodAt
#print axioms RicciVerification.L1CountableGoodScale.exists_prefix_good
#print axioms RicciVerification.L1CountableGoodScale.exists_countable_good_schedule
#print axioms RicciVerification.L1CountableGoodScale.level_radii_tendsto_atTop
#print axioms RicciVerification.L1CountableGoodScale.schedule_capacity
#print axioms RicciVerification.L1CountableGoodScale.schedule_eventual_capacity
#print axioms RicciVerification.L1CountableGoodScale.schedule_eventual_fixed_direction_total
#print axioms RicciVerification.L1CountableGoodScale.exists_countable_good_schedule_with_capacity
