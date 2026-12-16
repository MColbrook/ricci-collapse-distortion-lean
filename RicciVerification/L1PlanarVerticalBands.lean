module

public import RicciVerification.L1VerticalBandStability
public import RicciVerification.L1CoordinateSlabs
public import RicciVerification.LatticeSymmetricCoordinates
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite central bands for actual interval-fibre and planar cuts.

Author: Codex AI agent lean_reuse_review, exclusively authorized to author this
NEW unexecuted mathematical module. Earlier read-only reviews, CK incidence
research, and the separately credited transverse/intersection/band drafts are
prior participation. The author is excluded from independent review of this
module and those authored drafts. No Lean, SSH, native check, native log,
helper, kernel or Comparator was run by the author for this draft.

The existing L1IntrinsicGraphSlices/L1HeisenbergGraph suppliers concern a
different horizontal epigraph slicing direction and do not supply the central
fibre count needed here. The genuinely new counting step is elementary:
an actual finite cut with order-connected CENTRAL fibres has at most two
central-one crossings for each horizontal coordinate. A crossing is encoded
injectively by its horizontal coordinate and its actual membership Bool.
The already proved rightBoundaryCard_pow_le supplies every natural central
power, and actual local perimeter is bounded by actual global perimeter.

A planar cut is constructed by filtering a literal integer box with an affine
inequality in the ACTUAL symmetric coordinates (x,y,z-sum(x*y)/2), then LEFT
translating. All coefficients are arbitrary real numbers, including a nonzero
central coefficient (tilted planes), a zero central coefficient (vertical
planes), and the degenerate constant cases. Along a fixed central fibre the
affine expression is a constant plus c*z, so its intersection with the box is
order connected. No vertical-plane restriction or fibre premise for a planar
cut is assumed.

For a halfspace clipped to a*integerBox(2r), the conservative exact H5 bound is
2*(4r+1)^4*k, at EVERY natural k. For r>=1 this is at most 1250*r^4*k.
Its finite squared band is at most 1562500*r^8*K, and at most
1562500*r^10 when K<=r^2. The exact (4r+1) expressions also retain r=0.

For a genuine finite cut A, the comparison cut B is that actual filtered,
translated halfspace. The error e is card((A symmetricDifference B) inter
(a*integerBox(2r))), and is separately identified with the actual finite L1
indicator difference. L1VerticalBandStability then gives the retained error
16*e^2/(L+1) in the squared A-band. No smallness or vanishing of e is assumed,
and no uniform fine-band estimate, corona, compactness, classification,
continuum sampling assertion or Naor--Young endpoint is concluded.

Owned reuse: literal source group/central-power identities, actual box products,
global right-boundary inverse/left-translation invariance, and the finite local
modification theorem are used under their original interfaces. Symmetric
coordinates reuse LatticeSymmetricCoordinates.doubledSymmetricZ with its actual
factor 2 and nonsymmetric source multiplication. Canonical finite-cardinality
injections, ordered integer intervals, finite sums and ordered infinite sums
retain their pinned Mathlib Apache 2.0 notices, including Johannes Hoelzl,
Jeremy Avigad, Mario Carneiro and the original contributors. The inverse-square
constant in the imported modification theorem retains Yury Kudryashov's
Mathlib.Analysis.PSeries notice. No literature theorem is introduced as an axiom.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option Elab.async false
open Finset
open scoped Pointwise symmDiff BigOperators

namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice
attribute [local instance] Classical.propDecidable

def centralSection {m : ℕ} (x y : Fin m→ℤ) (z : ℤ) : Point m := ⟨x,y,z⟩

theorem centralSection_reconstruct {m : ℕ} (p : Point m) :
    centralSection p.x p.y p.z=p := rfl

theorem centralSection_mul_central {m : ℕ} (x y : Fin m→ℤ) (z t : ℤ) :
    centralSection x y z*central m t=centralSection x y (z+t) := by
  apply Point.ext
  · funext i
    simp [centralSection,central]
  · funext i
    simp [centralSection,central]
  · simp [centralSection,central]

/-- An explicit premise on every actual central fibre of a finite cut.
Empty fibres and every finite integer interval are permitted. -/
def HasCentralIntervalFibers {m : ℕ} (A : Finset (Point m)) : Prop :=
  ∀x y : Fin m→ℤ,Set.OrdConnected {z : ℤ | centralSection x y z∈A}

theorem integer_interval_exit_unique {S : Set ℤ} (hS : Set.OrdConnected S)
    {z w : ℤ} (hz : z∈S) (hw : w∈S) (hz1 : z+1∉S) (hw1 : w+1∉S) : z=w := by
  have hzw : z≤w := by
    by_contra h
    exact hw1 (hS.out hw hz ⟨by omega,by omega⟩)
  have hwz : w≤z := by
    by_contra h
    exact hz1 (hS.out hz hw ⟨by omega,by omega⟩)
  exact le_antisymm hzw hwz

theorem integer_interval_entry_unique {S : Set ℤ} (hS : Set.OrdConnected S)
    {z w : ℤ} (hz : z∉S) (hw : w∉S) (hz1 : z+1∈S) (hw1 : w+1∈S) : z=w := by
  have hzw : z≤w := by
    by_contra h
    exact hz (hS.out hw1 hz1 ⟨by omega,by omega⟩)
  have hwz : w≤z := by
    by_contra h
    exact hw (hS.out hz1 hw1 ⟨by omega,by omega⟩)
  exact le_antisymm hzw hwz

/-- Two true unit-step crossings per actual horizontal coordinate suffice.
The proof encodes crossings, rather than assuming an endpoint-count estimate. -/
theorem central_interval_boundary_one_le {m : ℕ} (A : Finset (Point m))
    (hA : HasCentralIntervalFibers A)
    (H : Finset ((Fin m→ℤ)×(Fin m→ℤ)))
    (hH : ∀q∈A,(q.x,q.y)∈H) :
    rightBoundaryCard A (central m 1)≤2*H.card := by
  classical
  let D : Finset (Point m) := (MulOpposite.op ((central m 1)⁻¹) • A)∆A
  let encode : Point m→((Fin m→ℤ)×(Fin m→ℤ))×Bool :=
    fun q => ((q.x,q.y),decide (q∈A))
  have hchange (q : Point m) (hq : q∈D) :
      ¬(q*central m 1∈A ↔ q∈A) :=
    (mem_right_cut_support A (central m 1) q).mp hq
  have hmaps : Set.MapsTo encode D (H.product (Finset.univ : Finset Bool)) := by
    intro q hq
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    by_cases hqA : q∈A
    · exact hH q hqA
    · have hs : q*central m 1∈A := by
        by_contra hn
        exact hchange q hq (iff_of_false hn hqA)
      have hh := hH (q*central m 1) hs
      have he : ((q*central m 1).x,(q*central m 1).y)=(q.x,q.y) := by
        apply Prod.ext <;> funext i <;> simp [central]
      simpa only [he] using hh
  have hinj : Set.InjOn encode D := by
    intro p hp q hq he
    have hxy : (p.x,p.y)=(q.x,q.y) := congrArg Prod.fst he
    have hx : p.x=q.x := congrArg Prod.fst hxy
    have hy : p.y=q.y := congrArg Prod.snd hxy
    have hb : decide (p∈A)=decide (q∈A) := congrArg Prod.snd he
    have hpstep : p*central m 1=centralSection p.x p.y (p.z+1) :=
      centralSection_mul_central p.x p.y p.z 1
    have hqstep : q*central m 1=centralSection p.x p.y (q.z+1) := by
      have h := centralSection_mul_central q.x q.y q.z 1
      change q*central m 1=centralSection q.x q.y (q.z+1) at h
      simpa only [←hx,←hy] using h
    have hS := hA p.x p.y
    have hz : p.z=q.z := by
      by_cases hpA : p∈A
      · have hqA : q∈A := by simpa [hpA] using hb.symm
        have hpn : p*central m 1∉A :=
          fun hs => hchange p hp (iff_of_true hs hpA)
        have hqn : q*central m 1∉A :=
          fun hs => hchange q hq (iff_of_true hs hqA)
        apply integer_interval_exit_unique hS
        · exact hpA
        · change centralSection p.x p.y q.z∈A
          simpa only [hx,hy,centralSection_reconstruct] using hqA
        · intro hs
          apply hpn
          rw [hpstep]
          exact hs
        · intro hs
          apply hqn
          rw [hqstep]
          exact hs
      · have hqA : q∉A := by simpa [hpA] using hb.symm
        have hps : p*central m 1∈A := by
          by_contra hn
          exact hchange p hp (iff_of_false hn hpA)
        have hqs : q*central m 1∈A := by
          by_contra hn
          exact hchange q hq (iff_of_false hn hqA)
        apply integer_interval_entry_unique hS
        · exact hpA
        · change centralSection p.x p.y q.z∉A
          simpa only [hx,hy,centralSection_reconstruct] using hqA
        · change centralSection p.x p.y (p.z+1)∈A
          rw [←hpstep]
          exact hps
        · change centralSection p.x p.y (q.z+1)∈A
          rw [←hqstep]
          exact hqs
    exact Point.ext hx hy hz
  have hc := Finset.card_le_card_of_injOn encode hmaps hinj
  have hDcard : D.card=rightBoundaryCard A (central m 1) :=
    rightBoundaryCard_inv A (central m 1)
  rw [hDcard] at hc
  have hcard : (H.product (Finset.univ : Finset Bool)).card=H.card*2 := by
    calc
      _ = H.card*(Finset.univ : Finset Bool).card :=
        Finset.card_product H (Finset.univ : Finset Bool)
      _ = _ := by norm_num
  rw [hcard] at hc
  exact hc.trans_eq (Nat.mul_comm H.card 2)

def centralHorizontalWindow (m R : ℕ) : Finset ((Fin m→ℤ)×(Fin m→ℤ)) :=
  (Fintype.piFinset (fun _ : Fin m => signedInterval R)).product
    (Fintype.piFinset (fun _ : Fin m => signedInterval R))

theorem mem_centralHorizontalWindow {m R : ℕ} (x y : Fin m→ℤ) :
    (x,y)∈centralHorizontalWindow m R ↔
      (∀i,|x i|≤(R : ℤ)) ∧ (∀i,|y i|≤(R : ℤ)) := by
  simp [centralHorizontalWindow,Fintype.mem_piFinset,signedInterval,abs_le]

theorem centralHorizontalWindow_card (m R : ℕ) :
    (centralHorizontalWindow m R).card=(2*R+1)^(2*m) := by
  calc
    _ = (2*R+1)^m*(2*R+1)^m := by
      simp [centralHorizontalWindow,Fintype.card_piFinset]
    _ = _ := by rw [←pow_add];congr 1;omega

theorem central_interval_box_boundary_one_le {m R : ℕ} (A : Finset (Point m))
    (hA : HasCentralIntervalFibers A) (hbox : A⊆integerBox m R) :
    rightBoundaryCard A (central m 1)≤2*(2*R+1)^(2*m) := by
  have hh : ∀q∈A,(q.x,q.y)∈centralHorizontalWindow m R := by
    intro q hq
    have hb := (mem_integerBox q).mp (hbox hq)
    exact (mem_centralHorizontalWindow q.x q.y).mpr ⟨hb.1,hb.2.1⟩
  simpa only [centralHorizontalWindow_card] using
    central_interval_boundary_one_le A hA (centralHorizontalWindow m R) hh

theorem central_interval_box_boundary_pow_le {m R : ℕ} (A : Finset (Point m))
    (hA : HasCentralIntervalFibers A) (hbox : A⊆integerBox m R) (k : ℕ) :
    rightBoundaryCard A (central m (k : ℤ))≤2*(2*R+1)^(2*m)*k := by
  have hp : (central m 1)^k=central m (k : ℤ) := by
    change (HilbertVertical.Z m 1)^k=HilbertVertical.Z m (k : ℤ)
    simpa only [mul_one] using HilbertVertical.Z_pow m 1 k
  rw [←hp]
  have hpow := rightBoundaryCard_pow_le A (central m 1) k
  have hbase := Nat.mul_le_mul_left k (central_interval_box_boundary_one_le A hA hbox)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hpow.trans hbase

theorem rightLocalCutPerimeter_le_boundary {G : Type*} [Group G] [DecidableEq G]
    (A T : Finset G) (g : G) :
    rightLocalCutPerimeter A T g≤(rightBoundaryCard A g : ℝ) := by
  calc
    _ ≤ ∑' x : G,|cutIndicator A (x*g)-cutIndicator A x| :=
      Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (right_cut_distance_summable A g)
    _ = _ := right_cut_distance_eq_boundary A g

theorem local_left_interval_box_perimeter_le {m R : ℕ} (A : Finset (Point m))
    (hA : HasCentralIntervalFibers A) (hbox : A⊆integerBox m R)
    (a : Point m) (T : Finset (Point m)) (k : ℕ) :
    rightLocalCutPerimeter (a • A) T (central m (k : ℤ))≤
      ((2*(2*R+1)^(2*m)*k : ℕ) : ℝ) := by
  have hb : (rightBoundaryCard A (central m (k : ℤ)) : ℝ)≤
      ((2*(2*R+1)^(2*m)*k : ℕ) : ℝ) := by
    exact_mod_cast central_interval_box_boundary_pow_le A hA hbox k
  exact (rightLocalCutPerimeter_le_boundary (a • A) T _).trans
    (by simpa only [rightBoundaryCard_left_smul] using hb)

/-- A finite band of any genuine nonnegative profile with linear growth. -/
theorem finite_band_of_linear_profile (p : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (hp0 : ∀k,0≤p k) (hp : ∀k,p k≤C*(k : ℝ)) (L K : ℕ) :
    (∑k∈Ioc L K,(p k)^2/(k : ℝ)^2)≤C^2*(K : ℝ) := by
  have hterm : ∀k∈Ioc L K,(p k)^2/(k : ℝ)^2≤C^2 := by
    intro k hk
    have hkpos : (0 : ℝ)<(k : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp hk).1)
    have hq0 : 0≤p k/(k : ℝ) := div_nonneg (hp0 k) hkpos.le
    have hq : p k/(k : ℝ)≤C := (div_le_iff₀ hkpos).mpr (hp k)
    rw [←div_pow]
    exact (sq_le_sq₀ hq0 hC).mpr hq
  have hsub : Ioc L K⊆Ioc 0 K := by
    intro k hk
    exact Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp hk).1,(Finset.mem_Ioc.mp hk).2⟩
  calc
    _ ≤ ∑_k∈Ioc L K,C^2 := Finset.sum_le_sum hterm
    _ ≤ ∑_k∈Ioc 0 K,C^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg C)
    _ = _ := by simp [mul_comm]

/-- The value of an affine functional in the ACTUAL symmetric source chart. -/
def symmetricAffineValue {m : ℕ} (alpha beta : Fin m→ℝ) (c d : ℝ) (p : Point m) : ℝ :=
  (∑i,alpha i*(p.x i : ℝ))+(∑i,beta i*(p.y i : ℝ))+
    c*((doubledSymmetricZ p : ℝ)/2)+d

theorem symmetricAffineValue_mul_central {m : ℕ}
    (alpha beta : Fin m→ℝ) (c d : ℝ) (p : Point m) (t : ℤ) :
    symmetricAffineValue alpha beta c d (p*central m t)=
      symmetricAffineValue alpha beta c d p+c*(t : ℝ) := by
  unfold symmetricAffineValue doubledSymmetricZ
  simp only [mul_x,mul_y,mul_z,central,Pi.zero_apply,add_zero,mul_zero,
    Finset.sum_const_zero]
  push_cast
  ring

theorem symmetricAffineValue_translated_section {m : ℕ}
    (alpha beta : Fin m→ℝ) (c d : ℝ) (a : Point m) (x y : Fin m→ℤ) (z : ℤ) :
    symmetricAffineValue alpha beta c d (a*centralSection x y z)=
      symmetricAffineValue alpha beta c d (a*centralSection x y 0)+c*(z : ℝ) := by
  have hsection : centralSection x y z=centralSection x y 0*central m z := by
    rw [centralSection_mul_central,zero_add]
  rw [hsection,←mul_assoc,symmetricAffineValue_mul_central]

/-- Actual finite restriction of an affine symmetric-coordinate halfspace to
the actual LEFT translated box. No assumption c=0 is made. -/
def symmetricPlanarBoxCut {m : ℕ} (alpha beta : Fin m→ℝ) (c d : ℝ)
    (a : Point m) (R : ℕ) : Finset (Point m) :=
  a • ((integerBox m R).filter (fun q => 0<symmetricAffineValue alpha beta c d (a*q)))

theorem mem_symmetricPlanarBoxCut {m : ℕ}
    (alpha beta : Fin m→ℝ) (c d : ℝ) (a p : Point m) (R : ℕ) :
    p∈symmetricPlanarBoxCut alpha beta c d a R ↔
      p∈a • integerBox m R ∧ 0<symmetricAffineValue alpha beta c d p := by
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_smul_finset.mp hp
    have hf := Finset.mem_filter.mp hq
    refine ⟨Finset.mem_smul_finset.mpr ⟨q,hf.1,rfl⟩,?_⟩
    simpa only [smul_eq_mul] using hf.2
  · rintro ⟨hp,hvalue⟩
    obtain ⟨q,hq,heq⟩ := Finset.mem_smul_finset.mp hp
    apply Finset.mem_smul_finset.mpr
    refine ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,heq⟩
    rw [←heq] at hvalue
    simpa only [smul_eq_mul] using hvalue

theorem symmetricPlanarBoxCut_interval_fibers {m R : ℕ}
    (alpha beta : Fin m→ℝ) (c d : ℝ) (a : Point m) :
    HasCentralIntervalFibers
      ((integerBox m R).filter (fun q => 0<symmetricAffineValue alpha beta c d (a*q))) := by
  intro x y
  apply Set.ordConnected_def.mpr
  intro z hz w hw u hu
  have hz' := Finset.mem_filter.mp hz
  have hw' := Finset.mem_filter.mp hw
  have hzb := (mem_integerBox (centralSection x y z)).mp hz'.1
  have hwb := (mem_integerBox (centralSection x y w)).mp hw'.1
  apply Finset.mem_filter.mpr
  refine ⟨?_,?_⟩
  · apply (mem_integerBox (centralSection x y u)).mpr
    refine ⟨hzb.1,hzb.2.1,?_⟩
    change |u|≤(R : ℤ)^2
    have hzlo := (abs_le.mp hzb.2.2).1
    have hwhi := (abs_le.mp hwb.2.2).2
    exact abs_le.mpr ⟨le_trans hzlo hu.1,le_trans hu.2 hwhi⟩
  · have hzv := hz'.2
    have hwv := hw'.2
    rw [symmetricAffineValue_translated_section] at hzv hwv ⊢
    have hzu : (z : ℝ)≤(u : ℝ) := by exact_mod_cast hu.1
    have huw : (u : ℝ)≤(w : ℝ) := by exact_mod_cast hu.2
    by_cases hc : 0≤c
    · have hm := mul_le_mul_of_nonneg_left hzu hc
      linarith only [hzv,hm]
    · have hm := mul_le_mul_of_nonpos_left huw (le_of_not_ge hc)
      linarith only [hwv,hm]

theorem symmetricPlanarBoxCut_local_perimeter_le {m : ℕ}
    (alpha beta : Fin m→ℝ) (c d : ℝ) (a : Point m) (R : ℕ)
    (T : Finset (Point m)) (k : ℕ) :
    rightLocalCutPerimeter (symmetricPlanarBoxCut alpha beta c d a R) T
      (central m (k : ℤ))≤((2*(2*R+1)^(2*m)*k : ℕ) : ℝ) := by
  exact local_left_interval_box_perimeter_le _
    (symmetricPlanarBoxCut_interval_fibers alpha beta c d a)
    (Finset.filter_subset _ _) a T k

theorem symmetricPlanarBoxCut_h5_perimeter_le
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2) (r k : ℕ)
    (T : Finset (Point 2)) :
    rightLocalCutPerimeter (symmetricPlanarBoxCut alpha beta c d a (2*r)) T
      (central 2 (k : ℤ))≤2*(4*(r : ℝ)+1)^4*(k : ℝ) := by
  have h := symmetricPlanarBoxCut_local_perimeter_le alpha beta c d a (2*r) T k
  norm_num only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
  convert h using 1 <;> ring

theorem symmetricPlanarBoxCut_h5_perimeter_r4
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (k : ℕ) (T : Finset (Point 2)) :
    rightLocalCutPerimeter (symmetricPlanarBoxCut alpha beta c d a (2*r)) T
      (central 2 (k : ℤ))≤1250*(r : ℝ)^4*(k : ℝ) := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hb : 4*(r : ℝ)+1≤5*(r : ℝ) := by linarith only [hrR]
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤4*(r : ℝ)+1) hb 4
  have hc : 2*(4*(r : ℝ)+1)^4≤1250*(r : ℝ)^4 := by nlinarith only [hp]
  exact (symmetricPlanarBoxCut_h5_perimeter_le alpha beta c d a r k T).trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k))

theorem symmetricPlanarBoxCut_h5_band_le
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2) (r L K : ℕ)
    (T : Finset (Point 2)) :
    (∑k∈Ioc L K,
      (rightLocalCutPerimeter (symmetricPlanarBoxCut alpha beta c d a (2*r)) T
        (central 2 (k : ℤ)))^2/(k : ℝ)^2)≤4*(4*(r : ℝ)+1)^8*(K : ℝ) := by
  have h := finite_band_of_linear_profile
    (fun k => rightLocalCutPerimeter
      (symmetricPlanarBoxCut alpha beta c d a (2*r)) T (central 2 (k : ℤ)))
    (2*(4*(r : ℝ)+1)^4) (by positivity)
    (fun k => rightLocalCutPerimeter_nonneg _ _ _)
    (fun k => symmetricPlanarBoxCut_h5_perimeter_le alpha beta c d a r k T) L K
  convert h using 1 <;> ring

theorem h5_planar_band_constant {r : ℕ} (hr : 1≤r) :
    4*(4*(r : ℝ)+1)^8≤1562500*(r : ℝ)^8 := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hb : 4*(r : ℝ)+1≤5*(r : ℝ) := by linarith only [hrR]
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤4*(r : ℝ)+1) hb 8
  nlinarith only [hp]

theorem symmetricPlanarBoxCut_h5_band_r10
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (L K : ℕ) (hK : K≤r^2) (T : Finset (Point 2)) :
    (∑k∈Ioc L K,
      (rightLocalCutPerimeter (symmetricPlanarBoxCut alpha beta c d a (2*r)) T
        (central 2 (k : ℤ)))^2/(k : ℝ)^2)≤1562500*(r : ℝ)^10 := by
  have hb := symmetricPlanarBoxCut_h5_band_le alpha beta c d a r L K T
  have hc := mul_le_mul_of_nonneg_right (h5_planar_band_constant hr)
    (Nat.cast_nonneg K : (0 : ℝ)≤(K : ℝ))
  have hkR : (K : ℝ)≤(r : ℝ)^2 := by exact_mod_cast hK
  have hk := mul_le_mul_of_nonneg_left hkR
    (by positivity : (0 : ℝ)≤1562500*(r : ℝ)^8)
  calc
    _ ≤ 4*(4*(r : ℝ)+1)^8*(K : ℝ) := hb
    _ ≤ 1562500*(r : ℝ)^8*(K : ℝ) := hc
    _ ≤ 1562500*(r : ℝ)^8*(r : ℝ)^2 := hk
    _ = _ := by ring

theorem cut_l1_on_eq_disagreement_card {G : Type*} [Group G] [DecidableEq G]
    (A B U : Finset G) :
    (∑x∈U,|cutIndicator A x-cutIndicator B x|)=(((A∆B)∩U).card : ℝ) := by
  have hpoint (x : G) : |cutIndicator A x-cutIndicator B x|=cutIndicator (A∆B) x := by
    by_cases hxA : x∈A <;> by_cases hxB : x∈B <;>
      norm_num [cutIndicator,Finset.mem_symmDiff,hxA,hxB]
  calc
    _ = ∑x∈U,cutIndicator (A∆B) x := Finset.sum_congr rfl (fun x _ => hpoint x)
    _ = _ := sum_cutIndicator_eq_inter_card (A∆B) U

theorem finite_band_sq_comparison (p q : ℕ→ℝ) (L K : ℕ) :
    (∑k∈Ioc L K,(p k)^2/(k : ℝ)^2)≤
      2*(∑k∈Ioc L K,(q k)^2/(k : ℝ)^2)+
        2*(∑k∈Ioc L K,(p k-q k)^2/(k : ℝ)^2) := by
  calc
    _ ≤ ∑k∈Ioc L K,(2*(q k)^2+2*(p k-q k)^2)/(k : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply div_le_div_of_nonneg_right _ (sq_nonneg (k : ℝ))
      nlinarith only [sq_nonneg (p k-2*q k)]
    _ = _ := by
      simp only [add_div,mul_div_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- Finite L1 closeness to an ACTUAL tilted planar box cut controls a finite
macroscopic band. The exact lower-cutoff error is retained. -/
theorem planar_approximation_band_le (A : Finset (Point 2))
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2)
    (r L K : ℕ) (hK : K≤r^2) :
    let B := symmetricPlanarBoxCut alpha beta c d a (2*r)
    let e : ℝ := (((A∆B)∩(a • integerBox 2 (2*r))).card : ℝ)
    (∑k∈Ioc L K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/
        (k : ℝ)^2)≤8*(4*(r : ℝ)+1)^8*(K : ℝ)+16*e^2/((L : ℝ)+1) := by
  let B := symmetricPlanarBoxCut alpha beta c d a (2*r)
  let e : ℝ := (((A∆B)∩(a • integerBox 2 (2*r))).card : ℝ)
  have hb := symmetricPlanarBoxCut_h5_band_le alpha beta c d a r L K
    (a • integerBox 2 r)
  have he : (∑k∈Ioc L K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ))-
        rightLocalCutPerimeter B (a • integerBox 2 r) (central 2 (k : ℤ)))^2/
          (k : ℝ)^2)≤8*e^2/((L : ℝ)+1) :=
    (local_vertical_band_left_box_stability A B a r L K hK).2
  have hc := finite_band_sq_comparison
    (fun k => rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))
    (fun k => rightLocalCutPerimeter B (a • integerBox 2 r) (central 2 (k : ℤ))) L K
  have hb2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ)≤2)
  have he2 := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤2)
  have hsum := hc.trans (add_le_add hb2 he2)
  convert hsum using 1 <;> ring

theorem planar_approximation_band_r10 (A : Finset (Point 2))
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (L K : ℕ) (hK : K≤r^2) :
    let B := symmetricPlanarBoxCut alpha beta c d a (2*r)
    let e : ℝ := (((A∆B)∩(a • integerBox 2 (2*r))).card : ℝ)
    (∑k∈Ioc L K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/
        (k : ℝ)^2)≤3125000*(r : ℝ)^10+16*e^2/((L : ℝ)+1) := by
  let B := symmetricPlanarBoxCut alpha beta c d a (2*r)
  let e : ℝ := (((A∆B)∩(a • integerBox 2 (2*r))).card : ℝ)
  have hb := symmetricPlanarBoxCut_h5_band_r10 alpha beta c d a hr L K hK
    (a • integerBox 2 r)
  have he : (∑k∈Ioc L K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ))-
        rightLocalCutPerimeter B (a • integerBox 2 r) (central 2 (k : ℤ)))^2/
          (k : ℝ)^2)≤8*e^2/((L : ℝ)+1) :=
    (local_vertical_band_left_box_stability A B a r L K hK).2
  have hc := finite_band_sq_comparison
    (fun k => rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))
    (fun k => rightLocalCutPerimeter B (a • integerBox 2 r) (central 2 (k : ℤ))) L K
  have hb2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ)≤2)
  have he2 := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤2)
  have hsum := hc.trans (add_le_add hb2 he2)
  convert hsum using 1 <;> ring

end
end RicciVerification.L1Perimeter
end

#print axioms RicciVerification.L1Perimeter.centralSection
#print axioms RicciVerification.L1Perimeter.centralSection_reconstruct
#print axioms RicciVerification.L1Perimeter.centralSection_mul_central
#print axioms RicciVerification.L1Perimeter.HasCentralIntervalFibers
#print axioms RicciVerification.L1Perimeter.integer_interval_exit_unique
#print axioms RicciVerification.L1Perimeter.integer_interval_entry_unique
#print axioms RicciVerification.L1Perimeter.central_interval_boundary_one_le
#print axioms RicciVerification.L1Perimeter.centralHorizontalWindow
#print axioms RicciVerification.L1Perimeter.mem_centralHorizontalWindow
#print axioms RicciVerification.L1Perimeter.centralHorizontalWindow_card
#print axioms RicciVerification.L1Perimeter.central_interval_box_boundary_one_le
#print axioms RicciVerification.L1Perimeter.central_interval_box_boundary_pow_le
#print axioms RicciVerification.L1Perimeter.rightLocalCutPerimeter_le_boundary
#print axioms RicciVerification.L1Perimeter.local_left_interval_box_perimeter_le
#print axioms RicciVerification.L1Perimeter.finite_band_of_linear_profile
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_mul_central
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_translated_section
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut
#print axioms RicciVerification.L1Perimeter.mem_symmetricPlanarBoxCut
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_interval_fibers
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_local_perimeter_le
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_h5_perimeter_le
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_h5_perimeter_r4
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_h5_band_le
#print axioms RicciVerification.L1Perimeter.h5_planar_band_constant
#print axioms RicciVerification.L1Perimeter.symmetricPlanarBoxCut_h5_band_r10
#print axioms RicciVerification.L1Perimeter.cut_l1_on_eq_disagreement_card
#print axioms RicciVerification.L1Perimeter.finite_band_sq_comparison
#print axioms RicciVerification.L1Perimeter.planar_approximation_band_le
#print axioms RicciVerification.L1Perimeter.planar_approximation_band_r10

