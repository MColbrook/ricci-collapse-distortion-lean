module

public import RicciVerification.L1AffineBoundaryLocalization
public import RicciVerification.L1SourceBadTriples
public import RicciVerification.L1NearbyBoundary
public import RicciVerification.L1CoarseScaleChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual opposing vertical models force localized occupied-run charges.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new mathematical leaf. Earlier NY/CK, run, phase, finite-direction and
cone-graph strategy and supplier participation is disclosed. The author is
excluded from independent implementation review. Focused native development
evidence, when present, is recorded separately.

Mathematical source: Assaf Naor and Robert Young, Vertical perimeter versus
horizontal perimeter, Annals of Mathematics 188 (2018), section 9.5,
Lemma 78 p.255 and Lemma 79 pp.256-257,
https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n1-p04-p.pdf .
The local mechanism is opposing model orientations, an occupied interval,
and charging its left endpoint at its actual run-length scale. The present
finite source proof retains EVERY intervening bin, not a fixed-lag band.

Reuse: source_inventory's actual affine phase stability and primary's
crossing localization derive phases from literal regularity/model errors.
The separately credited actual finite integer runs, run translations,
source tag covariance, and seed/offset injection in L1SourceBadTriples are
used unchanged. Primary's actual first-word predicate crossing is used to
select an inside signed-letter crossing. No endpoint conclusion is a model
hypothesis. Canonical finite sets, integer intervals, logarithms, choice,
sums, natural division and ordered algebra retain their pinned Mathlib
Apache 2.0 notices, including Johannes Hölzl, Jeremy Avigad, Leonardo de
Moura, Mario Carneiro, Yaël Dillies, Yury Kudryashov, Patrick Stevens and
original contributors.

For physical r>=4096*d and R>=16*r, q=r/(64*d), Q=R/(64*d),
e=q/64, s=q/16, S=Q/16. The seed set is the ACTUAL a*integerBox_2(e).
Two L1-normalized vertical models with opposing directional slopes and
literal errors B^6*err_child<s^6 and B^6*err_root<S^6 imply the needed
outside/inside/outside pattern on each actual right orbit x*g^n.
The resulting occupied tag lies at offset [-q,q), has length in (q,2Q),
and lies near the child center. Seed/offset multiplicity is exactly at
most 2q. A fixed word for g selects an actual inside horizontal crossing
as a function of (A,word,tag) only, independent of the region or seed.
Its location is within r/8. The coarse explicit physical lower bound is
r^5 <=2*128^11*d^5 times the actual endpoint count.

All phase horizons are EXACTLY s and S. The larger containing balls pay
only geometry. This is a local angular configuration, conditional on the
displayed actual model and signed-slope data. It does not construct the
finite direction palette or prove regional band disjointness, a Carleson
estimate, micro-scale control, a corona decomposition or the NY endpoint.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1AngularRunCharge
noncomputable section
open RicciVerification.Lattice L1Perimeter L1Perimeter.IntegerRuns
attribute [local instance] Classical.propDecidable

def directionalValue (alpha beta : Fin 2 → ℝ) (g : Point 2) : ℝ :=
  (∑j,alpha j*(g.x j : ℝ))+(∑j,beta j*(g.y j : ℝ))

theorem projection_nonzero_of_directionalValue
    (alpha beta : Fin 2 → ℝ) (g : Point 2)
    (hg : 1≤directionalValue alpha beta g) : g.x≠0 ∨ g.y≠0 := by
  by_contra h
  push_neg at h
  have hz : directionalValue alpha beta g=0 := by
    simp [directionalValue,h.1,h.2]
  linarith only [hg,hz]

theorem verticalValue_zpow (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (x g : Point 2) (n : ℤ) :
    symmetricAffineValue alpha beta 0 d (x*g^n)=
      symmetricAffineValue alpha beta 0 d x+(n : ℝ)*directionalValue alpha beta g := by
  simp only [symmetricAffineValue,directionalValue,mul_x,mul_y,
    sourcePoint_x_zpow,sourcePoint_y_zpow,Fin.sum_univ_two,zero_mul,add_zero]
  push_cast
  ring

theorem vertical_positive_phase {A T : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (hs : 1≤s) (hsN : s≤N)
    (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (hmass : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (x g : Point 2) (n : ℤ)
    (hcontain : leftWordBall (x*g^n) s⊆T)
    (hsmall : B^6*(affineDisagreement A T alpha beta 0 d).card<s^6)
    (hmargin : (s : ℝ)+|symmetricAffineValue alpha beta 0 d x|<
      (n : ℝ)*directionalValue alpha beta g) :
    x*g^n∈A := by
  have hval := verticalValue_zpow alpha beta d x g n
  have hlow := neg_abs_le (symmetricAffineValue alpha beta 0 d x)
  have hs0 : (0 : ℝ)≤s := Nat.cast_nonneg s
  have hpos : 0<symmetricAffineValue alpha beta 0 d (x*g^n) := by
    linarith only [hmargin,hval,hlow,hs0]
  have hvar : affineWordVariation alpha beta 0 (x*g^n) s<
      |symmetricAffineValue alpha beta 0 d (x*g^n)| := by
    rw [affineWordVariation_central_zero,hmass,mul_one,abs_of_pos hpos]
    linarith only [hmargin,hval,hlow]
  exact (sourceRegularThrough_affine_phase_agreement hreg (x*g^n) hs hsN
    alpha beta 0 d hcontain hvar hsmall).mpr hpos

theorem vertical_negative_phase {A T : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (hs : 1≤s) (hsN : s≤N)
    (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (hmass : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (x g : Point 2) (n : ℤ)
    (hcontain : leftWordBall (x*g^n) s⊆T)
    (hsmall : B^6*(affineDisagreement A T alpha beta 0 d).card<s^6)
    (hmargin : (n : ℝ)*directionalValue alpha beta g<
      -((s : ℝ)+|symmetricAffineValue alpha beta 0 d x|)) :
    x*g^n∉A := by
  have hval := verticalValue_zpow alpha beta d x g n
  have hupp := le_abs_self (symmetricAffineValue alpha beta 0 d x)
  have hs0 : (0 : ℝ)≤s := Nat.cast_nonneg s
  have hneg : symmetricAffineValue alpha beta 0 d (x*g^n)<0 := by
    linarith only [hmargin,hval,hupp,hs0]
  have hvar : affineWordVariation alpha beta 0 (x*g^n) s<
      |symmetricAffineValue alpha beta 0 d (x*g^n)| := by
    rw [affineWordVariation_central_zero,hmass,mul_one,abs_of_neg hneg]
    linarith only [hmargin,hval,hupp]
  intro hin
  have hp := (sourceRegularThrough_affine_phase_agreement hreg (x*g^n) hs hsN
    alpha beta 0 d hcontain hvar hsmall).mp hin
  linarith only [hneg,hp]

def tagWindow (q : ℕ) : Finset ℤ := Finset.Ico (-(q : ℤ)) (q : ℤ)

theorem tagWindow_card (q : ℕ) : (tagWindow q).card=2*q := by
  simp only [tagWindow,Int.card_Ico]
  omega

def runBins (q Q : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log2 (2*Q)+1)).filter (fun j => q<2^(j+1))

/-- An actual occupied run, with no monotonicity or endpoint premise. -/
theorem occupied_window_run (S : Finset ℤ) {q Q : ℕ}
    (hq : 1≤q) (hQ : 2*q<Q)
    (hleft : -(q : ℤ)∉S)
    (hblock : ∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),n∈S)
    (hright : (Q : ℤ)∉S) :
    ∃k∈runTags S,k∈tagWindow q ∧
      q<runLength S k ∧ runLength S k<2*Q ∧
      k∉S ∧ k+1∈S := by
  have hqS : (q : ℤ)∈S := hblock _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨k,hk,hqrun,hoccupied⟩ := exists_run_cover_cut S (q : ℤ) hqS
  have hki := Finset.mem_Ioc.mp hqrun
  have hlow : -(q : ℤ)≤k := by
    by_contra h
    have hm : -(q : ℤ)∈run S k := Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    exact hleft ((run_phase hk hm).mpr hoccupied)
  have hnextLow : 2*(q : ℤ)≤nextCrossing S k := by
    by_contra h
    have hnS := hblock (nextCrossing S k)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have hn1S := hblock (nextCrossing S k+1)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    exact (mem_crossingStarts S _).mp (nextCrossing_spec hk).2.1
      ⟨fun _ => hn1S,fun _ => hnS⟩
  have hnextHigh : nextCrossing S k<(Q : ℤ) := by
    by_contra h
    have hm : (Q : ℤ)∈run S k := Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    exact hright ((run_phase hk hm).mpr hoccupied)
  have hkout : k∉S := by
    intro hkin
    exact (mem_crossingStarts S k).mp (Finset.mem_filter.mp hk).1
      ⟨fun _ => hoccupied,fun _ => hkin⟩
  refine ⟨k,hk,Finset.mem_Ico.mpr ⟨hlow,hki.1⟩,?_,?_,hkout,hoccupied⟩
  · unfold runLength
    omega
  · unfold runLength
    omega

theorem runScale_mem_bins {S : Finset ℤ} {k : ℤ} {q Q : ℕ}
    (hk : k∈runTags S) (hlo : q<runLength S k) (hhi : runLength S k<2*Q) :
    runScale S k∈runBins q Q := by
  have hlog : runScale S k≤Nat.log2 (2*Q) := by
    simp only [runScale,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hhi.le
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),hlo.trans (runScale_bounds hk).2⟩

/-- Reuses the actual seed/offset injection; no quotient representatives. -/
theorem occupied_window_charge {m : ℕ} (A P : Finset (Point m))
    (g : Point m) (hg : g.x≠0 ∨ g.y≠0) {q Q : ℕ}
    (hq : 1≤q) (hQ : 2*q<Q)
    (hleft : ∀x∈P,x*g^(-(q : ℤ))∉A)
    (hblock : ∀x∈P,∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),x*g^n∈A)
    (hright : ∀x∈P,x*g^(Q : ℤ)∉A) :
    P.card≤2*q*(∑j∈runBins q Q,
      localSourceRunCharge A g hg (orbitEndpointRegion P g (tagWindow q)) j) := by
  have hone (x : Point m) (hx : x∈P) :
      1≤∑j∈runBins q Q,localRunCharge (projectedOrbitSlice A x g hg) (tagWindow q) j := by
    let S := projectedOrbitSlice A x g hg
    have hl : -(q : ℤ)∉S := by simpa only [S,mem_projectedOrbitSlice] using hleft x hx
    have hb : ∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),n∈S := by
      intro n hn
      exact (mem_projectedOrbitSlice A x g hg n).mpr (hblock x hx n hn)
    have hr : (Q : ℤ)∉S := by simpa only [S,mem_projectedOrbitSlice] using hright x hx
    obtain ⟨k,hk,hkw,hlo,hhi,_hko,_hki⟩ := occupied_window_run S hq hQ hl hb hr
    have hj := runScale_mem_bins hk hlo hhi
    have hcard : 1≤localRunCharge S (tagWindow q) (runScale S k) := by
      exact Finset.one_le_card.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,rfl,hkw⟩⟩
    exact hcard.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
  calc
    _=∑_x∈P,1 := by simp
    _≤∑x∈P,∑j∈runBins q Q,
        localRunCharge (projectedOrbitSlice A x g hg) (tagWindow q) j :=
      Finset.sum_le_sum hone
    _=∑j∈runBins q Q,∑x∈P,
        localRunCharge (projectedOrbitSlice A x g hg) (tagWindow q) j := Finset.sum_comm
    _≤∑j∈runBins q Q,(tagWindow q).card*
        localSourceRunCharge A g hg (orbitEndpointRegion P g (tagWindow q)) j :=
      Finset.sum_le_sum (fun j _ => sum_slice_localRunCharge_le A P g hg (tagWindow q) j)
    _=_ := by rw [tagWindow_card,Finset.mul_sum]

theorem exists_inside_word_crossing (A : Finset (Point 2))
    (w : List (Letter 2)) (p : Point 2)
    (hp : p∉A) (hend : p*evaluate w∈A) :
    ∃z : Point 2×Letter 2,z.1∈A ∧ z.1*z.2.value∉A ∧
      z.1∈leftWordBall p w.length := by
  obtain ⟨y,t,hy,hyt,hY,hYt⟩ := exists_word_predicate_crossing
    (fun x : Point 2 => x∉A) w p hp (by simpa using hend)
  refine ⟨(y*t.value,t.reverse),not_not.mp hyt,?_,(mem_leftWordBall p _).mpr hYt⟩
  simpa only [Letter.value_reverse,mul_inv_cancel_right] using hy

/-- Fixed from A, word and tag only; it never depends on a stopping region. -/
def insideWordCrossing (A : Finset (Point 2)) (w : List (Letter 2))
    (p : Point 2) : Point 2×Letter 2 :=
  if h : p∉A ∧ p*evaluate w∈A then
    Classical.choose (exists_inside_word_crossing A w p h.1 h.2)
  else (p,Letter.xPos 0)

theorem insideWordCrossing_spec (A : Finset (Point 2)) (w : List (Letter 2))
    (p : Point 2) (hp : p∉A) (hend : p*evaluate w∈A) :
    (insideWordCrossing A w p).1∈A ∧
      (insideWordCrossing A w p).1*(insideWordCrossing A w p).2.value∉A ∧
      (insideWordCrossing A w p).1∈leftWordBall p w.length := by
  rw [insideWordCrossing,dif_pos ⟨hp,hend⟩]
  exact Classical.choose_spec (exists_inside_word_crossing A w p hp hend)

def angleTime (d r : ℕ) : ℕ := r/(64*d)
def angleSeed (d r : ℕ) : ℕ := angleTime d r/64
def anglePhase (d r : ℕ) : ℕ := angleTime d r/16

theorem angle_scale_bounds {d r R : ℕ} (hd : 1≤d)
    (hr : 4096*d≤r) (hR : 16*r≤R) :
    64≤angleTime d r ∧ 16*angleTime d r≤angleTime d R ∧
      1≤angleSeed d r ∧ 1≤anglePhase d r ∧ 1≤anglePhase d R ∧
      r≤128*d*angleTime d r ∧ 64*d*angleTime d r≤r := by
  have hden : 0<64*d := by omega
  have hq : 64≤r/(64*d) := (Nat.le_div_iff_mul_le hden).mpr (by nlinarith only [hr])
  have hmul : 64*d*(r/(64*d))≤r := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self r (64*d)
  have hQ : 16*(r/(64*d))≤R/(64*d) :=
    (Nat.le_div_iff_mul_le hden).mpr (by nlinarith only [hmul,hR])
  have hdouble := L1CoarseScaleChoice.radius_le_double_M_scale
    (show 1≤64*d by omega) (show 64*d≤r by nlinarith only [hr,hd])
  change r≤2*(64*d)*(r/(64*d)) at hdouble
  refine ⟨hq,hQ,?_,?_,?_,?_,hmul⟩
  · dsimp only [angleSeed,angleTime]
    omega
  · dsimp only [anglePhase,angleTime]
    omega
  · dsimp only [anglePhase,angleTime]
    omega
  · change r≤128*d*(r/(64*d))
    nlinarith only [hdouble]

theorem phase_seed_margin {q Q : ℕ} (hq : 64≤q) (hQ : 16*q≤Q) :
    2*(q/16)+1+14*(q/64)<q ∧
      2*(Q/16)+1+14*(q/64)<Q := by omega

theorem endpoint_inner_radius {d r : ℕ} (hd : 1≤d) (hr : 4096*d≤r) :
    14*angleSeed d r+d*angleTime d r+d≤r/8 := by
  obtain ⟨hq,_,_,_,_,_,hmul⟩ := angle_scale_bounds hd hr (le_refl (16*r))
  have he : 64*angleSeed d r≤angleTime d r := by
    unfold angleSeed
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (angleTime d r) 64
  have hprod : angleTime d r≤d*angleTime d r := by
    simpa only [one_mul] using Nat.mul_le_mul_right (angleTime d r) hd
  have hdq : d≤d*angleTime d r := by
    simpa only [mul_one] using Nat.mul_le_mul_left d (show 1≤angleTime d r by omega)
  apply (Nat.le_div_iff_mul_le (by norm_num : 0<8)).mpr
  nlinarith only [he,hprod,hmul,hdq]

theorem leftBall_mono {m u v : ℕ} (a : Point m) (huv : u≤v) :
    leftWordBall a u⊆leftWordBall a v := by
  intro x hx
  exact (mem_leftWordBall a x).mpr (wordBall_mono huv ((mem_leftWordBall a x).mp hx))

theorem offset_ball_subset {m E L s d : ℕ} {a x g : Point m}
    (hx : x∈leftWordBall a E) (hg : g∈wordBall m d)
    (n : ℤ) (hn : n.natAbs≤L) :
    leftWordBall (x*g^n) s⊆leftWordBall a (E+L*d+s) := by
  have hp := wordBall_mono (Nat.mul_le_mul_right d hn) (source_zpow_mem_wordBall hg n)
  have hmid : x*g^n∈leftWordBall a (E+L*d) := by
    apply (mem_leftWordBall a _).mpr
    simpa only [mul_assoc] using mul_mem_wordBall ((mem_leftWordBall a x).mp hx) hp
  intro y hy
  apply (mem_leftWordBall a y).mpr
  have hh := mul_mem_wordBall ((mem_leftWordBall a _).mp hmid)
    ((mem_leftWordBall (x*g^n) y).mp hy)
  simpa only [mul_assoc,mul_inv_cancel_left] using hh

theorem seed_subset_ball (a : Point 2) {e : ℕ} (he : 1≤e) :
    a • integerBox 2 e⊆leftWordBall a (14*e) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
  apply (mem_leftWordBall a _).mpr
  simpa only [smul_eq_mul,inv_mul_cancel_left] using integerBox_mem_wordBall he hy

theorem seed_card_lower (a : Point 2) (e : ℕ) :
    e^6≤(a • integerBox 2 e).card := by
  rw [Finset.card_smul_finset,integerBox_card]
  have h1 := Nat.pow_le_pow_left (show e≤2*e+1 by omega) 4
  have h2 : e^2≤2*e^2+1 := by omega
  calc
    e^6=e^4*e^2 := by ring
    _≤(2*e+1)^4*(2*e^2+1) := Nat.mul_le_mul h1 h2
    _=_ := by norm_num


theorem vertical_seed_bound {A T : Finset (Point 2)} {B N s E : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (step : Letter 2)
    (ha : a∈A) (hstep : a*step.value∉A) (hs : 1≤s) (hsN : s≤N)
    (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (hmass : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (hcontain : leftWordBall a (s+1)⊆T)
    (hsmall : B^6*(affineDisagreement A T alpha beta 0 d).card<s^6)
    {x : Point 2} (hx : x∈leftWordBall a E) :
    |symmetricAffineValue alpha beta 0 d x|≤(s : ℝ)+1+(E : ℝ) := by
  have haF := L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_localization
    hreg a step ha hstep hs hsN alpha beta 0 d hcontain hsmall
  have hvar := symmetricAffineValue_variation_leftWordBall_le alpha beta 0 d a hx
  rw [affineWordVariation_central_zero,hmass,mul_one] at haF hvar
  have htri := abs_add_le
    (symmetricAffineValue alpha beta 0 d x-symmetricAffineValue alpha beta 0 d a)
    (symmetricAffineValue alpha beta 0 d a)
  rw [sub_add_cancel] at htri
  push_cast at haF
  linarith only [htri,haF,hvar]

theorem two_model_phases {A Tc Tr : Finset (Point 2)} {B N q Q e s S d : ℕ}
    (hreg : SourceRegularThrough A B N) (a g : Point 2) (step : Letter 2)
    (ha : a∈A) (hstep : a*step.value∉A)
    (hs : 1≤s) (hS : 1≤S) (hsN : s≤N) (hSN : S≤N)
    (alpha beta alphaR betaR : Fin 2 → ℝ) (c cR : ℝ)
    (hmass : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (hmassR : (∑j,|alphaR j|)+(∑j,|betaR j|)=1)
    (hplus : 1≤directionalValue alpha beta g)
    (hminus : directionalValue alphaR betaR g≤-1)
    (hword : g∈wordBall 2 d)
    (hTc : leftWordBall a (14*e+2*q*d+s+1)⊆Tc)
    (hTr : leftWordBall a (14*e+Q*d+S+1)⊆Tr)
    (hsmall : B^6*(affineDisagreement A Tc alpha beta 0 c).card<s^6)
    (hsmallR : B^6*(affineDisagreement A Tr alphaR betaR 0 cR).card<S^6)
    (he : 1≤e)
    (hmargin : 2*s+1+14*e<q) (hmarginR : 2*S+1+14*e<Q) :
    (∀x∈a • integerBox 2 e,x*g^(-(q : ℤ))∉A) ∧
      (∀x∈a • integerBox 2 e,∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),x*g^n∈A) ∧
      (∀x∈a • integerBox 2 e,x*g^(Q : ℤ)∉A) := by
  have hP := seed_subset_ball a he
  have hcenterC : leftWordBall a (s+1)⊆Tc :=
    fun _ hx => hTc (leftBall_mono a (by omega) hx)
  have hcenterR : leftWordBall a (S+1)⊆Tr :=
    fun _ hx => hTr (leftBall_mono a (by omega) hx)
  have hboundC (x : Point 2) (hx : x∈a • integerBox 2 e) :
      (s : ℝ)+|symmetricAffineValue alpha beta 0 c x|<(q : ℝ) := by
    have hb := vertical_seed_bound hreg a step ha hstep hs hsN
      alpha beta c hmass hcenterC hsmall (hP hx)
    have hm : 2*(s : ℝ)+1+14*(e : ℝ)<(q : ℝ) := by exact_mod_cast hmargin
    push_cast at hb
    linarith only [hb,hm]
  have hboundR (x : Point 2) (hx : x∈a • integerBox 2 e) :
      (S : ℝ)+|symmetricAffineValue alphaR betaR 0 cR x|<(Q : ℝ) := by
    have hb := vertical_seed_bound hreg a step ha hstep hS hSN
      alphaR betaR cR hmassR hcenterR hsmallR (hP hx)
    have hm : 2*(S : ℝ)+1+14*(e : ℝ)<(Q : ℝ) := by exact_mod_cast hmarginR
    push_cast at hb
    linarith only [hb,hm]
  have hcontC (x : Point 2) (hx : x∈a • integerBox 2 e) (n : ℤ)
      (hn : n.natAbs≤2*q) : leftWordBall (x*g^n) s⊆Tc := by
    intro y hy
    exact hTc (leftBall_mono a (by omega)
      ((offset_ball_subset (hP hx) hword n hn) hy))
  have hcontR (x : Point 2) (hx : x∈a • integerBox 2 e) :
      leftWordBall (x*g^(Q : ℤ)) S⊆Tr := by
    intro y hy
    exact hTr (leftBall_mono a (by omega)
      ((offset_ball_subset (L:=Q) (hP hx) hword (Q : ℤ) (by simp)) hy))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply vertical_negative_phase hreg hs hsN alpha beta c hmass x g (-(q : ℤ))
      (hcontC x hx _ (by simp; omega)) hsmall
    have hb := hboundC x hx
    have hm := mul_le_mul_of_nonneg_left hplus (Nat.cast_nonneg q : (0 : ℝ)≤q)
    push_cast
    nlinarith only [hb,hm]
  · intro x hx n hn
    have hni := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ)≤(n : ℝ) := by exact_mod_cast (show (0 : ℤ)≤n by omega)
    have hnat : n.natAbs≤2*q := by
      have hh : |n|≤(2*(q : ℤ)) := abs_le.mpr ⟨by omega,hni.2⟩
      have hh' : (n.natAbs : ℤ)≤(2*q : ℕ) := by
        simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_ofNat] using hh
      exact_mod_cast hh'
    apply vertical_positive_phase hreg hs hsN alpha beta c hmass x g n
      (hcontC x hx n hnat) hsmall
    have hb := hboundC x hx
    have hm := mul_le_mul_of_nonneg_left hplus hn0
    have hqn : (q : ℝ)≤(n : ℝ) := by exact_mod_cast hni.1
    nlinarith only [hb,hm,hqn]
  · intro x hx
    apply vertical_negative_phase hreg hS hSN alphaR betaR cR hmassR x g (Q : ℤ)
      (hcontR x hx) hsmallR
    have hb := hboundR x hx
    have hm := mul_le_mul_of_nonneg_left hminus (Nat.cast_nonneg Q : (0 : ℝ)≤Q)
    push_cast
    nlinarith only [hb,hm]

theorem source_window_witness {m : ℕ} (A : Finset (Point m))
    (x g : Point m) (hg : g.x≠0 ∨ g.y≠0) {q Q : ℕ}
    (hq : 1≤q) (hQ : 2*q<Q)
    (hleft : x*g^(-(q : ℤ))∉A)
    (hblock : ∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),x*g^n∈A)
    (hright : x*g^(Q : ℤ)∉A) :
    ∃k∈tagWindow q,
      x*g^k∈sourceOrbitRunTags A g hg ∧
      sourceRunScale A g hg (x*g^k)∈runBins q Q ∧
      q<runLength (projectedOrbitSlice A (x*g^k) g hg) 0 ∧
      runLength (projectedOrbitSlice A (x*g^k) g hg) 0<2*Q ∧
      x*g^k∉A ∧ (x*g^k)*g∈A := by
  let S := projectedOrbitSlice A x g hg
  have hl : -(q : ℤ)∉S := by simpa only [S,mem_projectedOrbitSlice] using hleft
  have hb : ∀n∈Finset.Icc (q : ℤ) (2*(q : ℤ)),n∈S := by
    intro n hn
    exact (mem_projectedOrbitSlice A x g hg n).mpr (hblock n hn)
  have hr : (Q : ℤ)∉S := by simpa only [S,mem_projectedOrbitSlice] using hright
  obtain ⟨k,hk,hkw,hlo,hhi,hko,hki⟩ := occupied_window_run S hq hQ hl hb hr
  have htag := (sourceOrbitRunTag_iff_slice_tag A x g hg k).mpr hk
  have hbin := runScale_mem_bins hk hlo hhi
  rw [←sourceRunScale_at_slice_tag A x g hg k hk] at hbin
  have hlen : runLength (projectedOrbitSlice A (x*g^k) g hg) 0=runLength S k := by
    rw [projectedOrbitSlice_translate]
    simpa only [zero_add] using
      (runLength_translate (p:=0) (k:=k) (show 0+k∈runTags S by simpa using hk))
  refine ⟨k,hkw,htag,hbin,?_,?_,?_,?_⟩
  · rwa [hlen]
  · rwa [hlen]
  · simpa only [S,mem_projectedOrbitSlice] using hko
  · have hin : x*g^(k+1)∈A := (mem_projectedOrbitSlice A x g hg (k+1)).mp hki
    simpa only [zpow_add,zpow_one,←mul_assoc] using hin

theorem physical_charge_bound {r d q e Pcard charge : ℕ}
    (hq : 1≤q) (hr : r≤128*d*q) (he : q≤128*e)
    (hP : e^6≤Pcard) (hcharge : Pcard≤2*q*charge) :
    r^5≤2*128^11*d^5*charge := by
  have hqpow : q^6≤128^6*Pcard := by
    calc
      _≤(128*e)^6 := Nat.pow_le_pow_left he 6
      _=128^6*e^6 := by ring
      _≤_ := Nat.mul_le_mul_left _ hP
  have hqcancel : q*q^5≤q*(2*128^6*charge) := by
    calc
      _=q^6 := by ring
      _≤128^6*Pcard := hqpow
      _≤128^6*(2*q*charge) := Nat.mul_le_mul_left _ hcharge
      _=_ := by ring
  have hq5 : q^5≤2*128^6*charge :=
    le_of_mul_le_mul_left hqcancel (show 0<q by omega)
  calc
    _≤(128*d*q)^5 := Nat.pow_le_pow_left hr 5
    _=(128^5*d^5)*q^5 := by ring
    _≤(128^5*d^5)*(2*128^6*charge) := Nat.mul_le_mul_left _ hq5
    _=_ := by ring

/-- Actual global-cut charge and actual inside-edge location from two literal
models. No phases, run endpoints or charge lower bound are assumed. -/
theorem opposed_models_run_charge
    (A Tc Tr : Finset (Point 2)) (B N d r R : ℕ)
    (a g : Point 2) (step : Letter 2) (w : List (Letter 2))
    (hreg : SourceRegularThrough A B N)
    (ha : a∈A) (hstep : a*step.value∉A)
    (hd : 1≤d) (hr : 4096*d≤r) (hR : 16*r≤R)
    (hw : evaluate w=g) (hwlen : w.length≤d)
    (alpha beta alphaR betaR : Fin 2 → ℝ) (c cR : ℝ)
    (hmass : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (hmassR : (∑j,|alphaR j|)+(∑j,|betaR j|)=1)
    (hplus : 1≤directionalValue alpha beta g)
    (hminus : directionalValue alphaR betaR g≤-1)
    (hsN : anglePhase d r≤N) (hSN : anglePhase d R≤N)
    (hTc : leftWordBall a
      (14*angleSeed d r+2*angleTime d r*d+anglePhase d r+1)⊆Tc)
    (hTr : leftWordBall a
      (14*angleSeed d r+angleTime d R*d+anglePhase d R+1)⊆Tr)
    (hsmall : B^6*(affineDisagreement A Tc alpha beta 0 c).card<(anglePhase d r)^6)
    (hsmallR : B^6*(affineDisagreement A Tr alphaR betaR 0 cR).card<(anglePhase d R)^6) :
    ∃hg : g.x≠0 ∨ g.y≠0,
      (a • integerBox 2 (angleSeed d r)).card≤
        2*angleTime d r*(∑j∈runBins (angleTime d r) (angleTime d R),
          localSourceRunCharge A g hg
            (orbitEndpointRegion (a • integerBox 2 (angleSeed d r)) g
              (tagWindow (angleTime d r))) j) ∧
      r^5≤2*128^11*d^5*(∑j∈runBins (angleTime d r) (angleTime d R),
          localSourceRunCharge A g hg
            (orbitEndpointRegion (a • integerBox 2 (angleSeed d r)) g
              (tagWindow (angleTime d r))) j) ∧
      ∀x∈a • integerBox 2 (angleSeed d r),∃k∈tagWindow (angleTime d r),
        x*g^k∈sourceOrbitRunTags A g hg ∧
        sourceRunScale A g hg (x*g^k)∈runBins (angleTime d r) (angleTime d R) ∧
        angleTime d r<runLength (projectedOrbitSlice A (x*g^k) g hg) 0 ∧
        runLength (projectedOrbitSlice A (x*g^k) g hg) 0<2*angleTime d R ∧
        x*g^k∉A ∧ (x*g^k)*g∈A ∧
        x*g^k∈leftWordBall a (14*angleSeed d r+d*angleTime d r) ∧
        (insideWordCrossing A w (x*g^k)).1∈A ∧
        (insideWordCrossing A w (x*g^k)).1*
          (insideWordCrossing A w (x*g^k)).2.value∉A ∧
        (insideWordCrossing A w (x*g^k)).1∈leftWordBall a (r/8) := by
  let q := angleTime d r
  let Q := angleTime d R
  let e := angleSeed d r
  let s := anglePhase d r
  let S := anglePhase d R
  let P := a • integerBox 2 e
  have hg := projection_nonzero_of_directionalValue alpha beta g hplus
  have hword : g∈wordBall 2 d := ⟨w,hwlen,hw⟩
  obtain ⟨hq,hQ,he,hs,hS,hrq,hqr⟩ := angle_scale_bounds hd hr hR
  have hq1 : 1≤q := by dsimp only [q];omega
  have h2q : 2*q<Q := by change 2*angleTime d r<angleTime d R;omega
  have hmargin := phase_seed_margin hq hQ
  obtain ⟨hleft,hblock,hright⟩ := two_model_phases hreg a g step ha hstep hs hS hsN hSN
    alpha beta alphaR betaR c cR hmass hmassR hplus hminus hword hTc hTr hsmall hsmallR
    he hmargin.1 hmargin.2
  have hcharge := occupied_window_charge A P g hg hq1 h2q hleft hblock hright
  have hqe : q≤128*e := by
    have h := L1CoarseScaleChoice.radius_le_double_M_scale
      (by norm_num : 1≤64) hq
    exact h
  have hphysical := physical_charge_bound hq1 hrq hqe (seed_card_lower a e) hcharge
  refine ⟨hg,hcharge,hphysical,?_⟩
  intro x hx
  obtain ⟨k,hkw,htag,hbin,hlo,hhi,hout,hin⟩ :=
    source_window_witness A x g hg hq1 h2q (hleft x hx) (hblock x hx) (hright x hx)
  have hPball : P⊆leftWordBall a (14*e) := seed_subset_ball a he
  have hnat : k.natAbs≤q := by
    have hkI := Finset.mem_Ico.mp hkw
    have habs : |k|≤(q : ℤ) := abs_le.mpr ⟨hkI.1,hkI.2.le⟩
    have hn : (k.natAbs : ℤ)≤(q : ℤ) := by
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast hn
  have htagball : x*g^k∈leftWordBall a (14*e+q*d) := by
    apply (mem_leftWordBall a _).mpr
    have hpow := wordBall_mono (Nat.mul_le_mul_right d hnat)
      (source_zpow_mem_wordBall hword k)
    simpa only [mul_assoc] using mul_mem_wordBall ((mem_leftWordBall a x).mp (hPball hx)) hpow
  have hinside := insideWordCrossing_spec A w (x*g^k) hout (by simpa only [hw] using hin)
  have hnear : (insideWordCrossing A w (x*g^k)).1∈leftWordBall a (14*e+q*d+d) := by
    apply (mem_leftWordBall a _).mpr
    have hz := (mem_leftWordBall (x*g^k) _).mp hinside.2.2
    have hmul := mul_mem_wordBall ((mem_leftWordBall a _).mp htagball) (wordBall_mono hwlen hz)
    simpa only [mul_assoc,mul_inv_cancel_left] using hmul
  refine ⟨k,hkw,htag,hbin,hlo,hhi,hout,hin,?_,hinside.1,hinside.2.1,?_⟩
  · simpa only [Nat.mul_comm q d] using htagball
  · have hrad : 14*e+q*d+d≤r/8 := by
      simpa only [e,q,Nat.mul_comm (angleTime d r) d] using endpoint_inner_radius hd hr
    exact leftBall_mono a hrad hnear

end
end RicciVerification.L1AngularRunCharge
end

#print axioms RicciVerification.L1AngularRunCharge.directionalValue
#print axioms RicciVerification.L1AngularRunCharge.projection_nonzero_of_directionalValue
#print axioms RicciVerification.L1AngularRunCharge.verticalValue_zpow
#print axioms RicciVerification.L1AngularRunCharge.vertical_positive_phase
#print axioms RicciVerification.L1AngularRunCharge.vertical_negative_phase
#print axioms RicciVerification.L1AngularRunCharge.tagWindow
#print axioms RicciVerification.L1AngularRunCharge.tagWindow_card
#print axioms RicciVerification.L1AngularRunCharge.runBins
#print axioms RicciVerification.L1AngularRunCharge.occupied_window_run
#print axioms RicciVerification.L1AngularRunCharge.runScale_mem_bins
#print axioms RicciVerification.L1AngularRunCharge.occupied_window_charge
#print axioms RicciVerification.L1AngularRunCharge.exists_inside_word_crossing
#print axioms RicciVerification.L1AngularRunCharge.insideWordCrossing
#print axioms RicciVerification.L1AngularRunCharge.insideWordCrossing_spec
#print axioms RicciVerification.L1AngularRunCharge.angleTime
#print axioms RicciVerification.L1AngularRunCharge.angleSeed
#print axioms RicciVerification.L1AngularRunCharge.anglePhase
#print axioms RicciVerification.L1AngularRunCharge.angle_scale_bounds
#print axioms RicciVerification.L1AngularRunCharge.phase_seed_margin
#print axioms RicciVerification.L1AngularRunCharge.endpoint_inner_radius
#print axioms RicciVerification.L1AngularRunCharge.leftBall_mono
#print axioms RicciVerification.L1AngularRunCharge.offset_ball_subset
#print axioms RicciVerification.L1AngularRunCharge.seed_subset_ball
#print axioms RicciVerification.L1AngularRunCharge.seed_card_lower
#print axioms RicciVerification.L1AngularRunCharge.vertical_seed_bound
#print axioms RicciVerification.L1AngularRunCharge.two_model_phases
#print axioms RicciVerification.L1AngularRunCharge.source_window_witness
#print axioms RicciVerification.L1AngularRunCharge.physical_charge_bound
#print axioms RicciVerification.L1AngularRunCharge.opposed_models_run_charge
