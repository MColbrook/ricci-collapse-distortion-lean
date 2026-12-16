# Direct audit of statement fidelity

AI-authored review recorded on 16 December 2026. Reviewer: the primary OpenAI
Codex assistant, which has prior involvement in the implementation and packaging.
This is a new direct statement reading, not an additional independent reviewer,
not a new human review, and not a rerun of kernel verification.

**Finding:** no missing mathematical clause, weakened hypothesis/quantifier, or
changed conclusion was identified in the 13 numbered results, under the
conventions explained below. The 32 supporting targets retain their narrower
roles. Minor source-line locators in the inventory were corrected; no Lean
statement or proof was changed.

## What was read and compared

The supplied paper has SHA256
`2992b868b41e95474a958685ad99224b18cb6a794be3421d73e5311ae0625249`.
It remains outside this repository. Source line numbers below refer to that
exact revision. The review directly read all 984 lines of
[Challenge.lean](../Challenge.lean), the readable definitions behind its result
aliases, all 13 source theorem environments and the surrounding conventions,
model definitions and relevant displayed formulas. The Solution exports and
existing accepted Comparator record bind the proofs to this same Challenge.
The complete 1,297-file proof implementation was not rereviewed.

The corresponding exact source hashes, individual result assessments and
supporting-target coverage are in
[statement-fidelity-review.json](../evidence/statement-fidelity-review.json).

## Shared definitions and conventions

1. **The actual source metric.** The Cartesian tensor uses the exact
   `U=1+r^2`, `L=100+log U`, `f=r U^(-1/4)`, `a=L^(-1/8)` and
   `b=(1/2) U^(-1/2) L^(-3/4)`. Its central covector is `dz-sum x_i dy_i`.
   In the radial block, writing `s=|u|^2`, the coefficient of `dr^2` is
   `1/sqrt(1+s) + s/(sqrt(1+s)*(1+sqrt(1+s))) = 1`.
   The angular coefficient is `f(r)^2`. At the axis the Cartesian formula
   has no singular division by `r`. Thus this is the paper's tensor, not a
   substitute conformal or orbit metric. `IsPaperMetric` fixes its tensor,
   intrinsic path distance, original topology and completeness. The selected
   Lemma 2.1 statement supplies existence and genuine Ricci positivity.
2. **Ambient distances.** Orbit and finite-set distances explicitly use the
   whole supplied Riemannian metric. Paths are not restricted to a fibre.
   Word balls use both signs of each horizontal generator, the nonsymmetric
   group law `z+z'+x.y'`, the corresponding inverse, and dilation
   `(x,y,z) -> (nx,ny,n^2 z)`. Horizontal norms are Euclidean sums of squares.
3. **Distortion and infima.** `PairBounds` uses one positive scale for all
   pairs, exactly as in paper lines 34-39. Lower bounds quantify over every
   admissible map and scale. Upper bounds provide an actual scalar-Ls target,
   measure, map and scale. These imply the stated infimum bounds without
   assuming an infimum is attained. For comparisons up to constants an actual
   upper witness is an allowed strengthening. On a nontrivial source,
   the pair inequalities imply `D>=1`; that explicit hypothesis in several
   lower-bound predicates therefore loses no embedding.
4. **Target classes.** Hilbert lower bounds and nonembedding statements cover
   arbitrary dimension and both real and complex inner-product targets;
   omitting completeness there strengthens the statement. Scalar Ls means
   real scalar `Lp`, with arbitrary measurable spaces and measures. No
   probability, finite-measure, atomicity or sigma-finiteness assumption is
   introduced. This uses the usual real-scalar Ls convention of the metric
   embedding statements; a separately packaged complex-Ls reformulation is
   not one of the declared results.
5. **Asymptotic notation.** Positive constants and their allowed dependencies
   are explicit. Global constants precede the dimension, index, target and
   map variables where required. Eventual assertions use `atTop`, and
   sufficiently small positive volumes use a positive threshold fixed before
   the volume. Explicit absolute constants, or a sufficient threshold such
   as `S>=16`, strengthen or instantiate the source's asymptotic claims.

For Theorem 1.2, the lower distortion bounds are expressed eventually in
the sequence index. If the source is read as requiring them at every index,
one common tail of the metric, projection and finite-set sequences supplies
that existence statement. All shared witnesses, curvature bounds, meridians,
GH limits and the little-o assertion survive this reindexing; no independent
sequence is selected for each clause.

These are semantic explanations of the definitions, not new Lean lemmas.

## The 13 numbered results

The final column names the actual exposed predicate or statement; its
quantifiers were unfolded during the reading.

| Paper result and source lines | Clauses checked | Lean location and assessment |
|---|---|---|
| Theorem 1.1, 50-54 | Literal `R^d`, every `d>=13`, smooth complete positive-Ricci metric, no quasi-isometric Hilbert embedding, simultaneous arbitrary-measure L1 obstruction for `d>=15`, every proper moving-basepoint limit, one absolute Euclidean distortion bound, and a whole-sequence fixed-basepoint limit. | [MainExample / FullMainResult](../RicciVerification/MainSubmissionData.lean#L181), exported at [Challenge 969](../Challenge.lean#L969). Matches, using the pointed-convergence convention below. |
| Theorem 1.2, 66-78 | Exact sphere products in both dimension branches; the same two metric families have diameter one and Ricci at least `pi^2/2`; the literal normalized meridian works for both; actual positive GH distances tend to zero and are comparable; the same finite sets lie in the zero fibre, have diameter `o(delta_j)`, and give the applicable Hilbert/L1 lower bounds. The comparison metrics have nonnegative sectional curvature and distortion at most three into precisely `R^(d+2)`. | [ClosedFamiliesResult / FullClosedResult](../RicciVerification/ClosedMainSubmissionData.lean#L90), exported at [Challenge 971](../Challenge.lean#L971). Matches. |
| Theorem 1.3, 86-93 | The same selected metric as the open example carries the finite sets; they are finite, their cardinality and minimum separation diverge, and both lower and actual upper quarter-logarithmic bounds use that same family, including the L1 branch. | [OpenAndFiniteExample / FullOpenAndFiniteResult](../RicciVerification/MainSubmissionData.lean#L190), exported at [Challenge 973](../Challenge.lean#L973). Matches the constructed-example reading discussed below. |
| Lemma 2.1, 148-152 | `m=1 or 2`, every integer `p>=9`, exact tensor, global smoothness, genuine complete path metric, and strictly positive actual Ricci at every point and nonzero tangent vector, including the polar axis. Existence prevents vacuous use of the exact-metric predicate. | [Challenge 729](../Challenge.lean#L729), with [IsPaperMetric / HasPositiveRicci](../RicciVerification/SubmissionData.lean#L265). Matches. |
| Proposition 3.1, 251-257 | Every real `t>=2`, every coordinate, actual ambient horizontal and central distances, and the exact powers of `L(t)` and `L(sqrt(t))`. The fixed comparison constants are independent of `p,m,t`. | [OrbitDistanceBounds](../RicciVerification/SubmissionData.lean#L282), exported at [Challenge 721](../Challenge.lean#L721). Matches, with explicit constants. |
| Lemma 3.2, 296-303 | Every integer `n>=2`, all pairs in the signed-generator word ball, exact relative displacement and dilation, `A_n`, `epsilon_n`, Euclidean horizontal norms, zero displacement, and constants uniform in `n,p,m`. The quantifier `n>=2` is inherited from the source's definition of `E_(m,n)`, lines 285-294. | [LatticeDistanceBounds](../RicciVerification/SubmissionData.lean#L304), exported at [Challenge 737](../Challenge.lean#L737). Matches. |
| Proposition 4.1, 358-364 | `2<=q<4`, `kappa>0`, original unit-sphere power modulus, Banach completeness, the exponent `1/q-1/4`, both Heisenberg dimensions, and the separate unconditional `m=2` arbitrary-measure L1 quarter-power bound. Constants precede every target/source/index/map choice. | [FullLowerDistortionResult](../RicciVerification/ObstructionSubmissionData.lean#L56), exported at [Challenge 975](../Challenge.lean#L975). Matches; no vertical-inequality conclusion is assumed as a premise. |
| Proposition 5.1, 391-404 | One actual compact family on the exact sphere product, curvature and both diameter bounds, the fixed pole, all derivative orders of smooth pullbacks on compact sets with eventual local inverse charts, uniform ambient distance convergence on bounded limit balls, finite pole images at `S=n^32` with distortion tending to one, and actual normalized volume/GH collapse. All clauses share the same family and charts. | [FullCompactResult and its fields](../RicciVerification/SubmissionData.lean#L541), exported at [Challenge 924](../Challenge.lean#L924). Matches; `S>=16` is an explicit sufficient large-scale threshold. |
| Proposition 5.2, 543-551 | The exact comparison tensor with round second sphere; actual nonnegative sectional curvature, normalized Ricci bound, distortion-three maps into `R^(d+2)`, and upper and lower bounds for the actual normalized GH distances of both source and comparison metrics. | [Challenge 883](../Challenge.lean#L883), using [ComparisonSubmission](../RicciVerification/SubmissionData.lean#L430). Matches on the sufficiently-large-S domain of the surrounding construction. |
| Corollary 5.3, 605-607 | Each fixed `d>=13`; constants and a positive threshold before every sufficiently small `v>0`; a closed diameter-one metric with the stated Ricci bound; the strict `Vol(B_1(o))>v` inequality for every centre; and the applicable Hilbert/L1 lower bounds for the same chosen metric. | [VolumeExample / FullVolumeResult](../RicciVerification/ClosedMainSubmissionData.lean#L123), exported at [Challenge 977](../Challenge.lean#L977). Matches. An upper-volume bound is not substituted for this lower-volume conclusion. |
| Proposition 6.1, 637-661 | Actual completed Grushin half-plane, correct boundary mark, L2 product with `R^(2m)`, exact fixed-origin limit and target dimension `2m+3`; finite radial ratio and all three escaping-radial regimes; whole-sequence conclusions when ratios converge; one strict subsequence before all radii/errors in the general case; and one absolute embedding constant before dimensions and sphere radii. | [FullResult and SourceConvergence](../RicciVerification/BlowdownSubmissionData.lean#L128), exported at [Challenge 949](../Challenge.lean#L949). Matches under the displayed common-ambient formulation. |
| Proposition 7.1, 788-799 | Every finite real exponent `1<s<infinity`, exact exponent `max(0,1/max(2,s)-1/4)`, constants depending only on `s`, actual upper and arbitrary-measure lower bounds, and distinct bounded `m=1,L1` and quarter-logarithmic `m=2,L1` endpoints. | [FullFiniteProfileResult](../RicciVerification/MainSubmissionData.lean#L224), exported at [Challenge 979](../Challenge.lean#L979). Matches. |
| Corollary 7.2, 945-952 | Every `1/2<=alpha<1`, the whole source metric raised to `alpha`, Hilbert targets for both `m` and arbitrary-measure L1 targets for `m=2`, with positive constants before `p,m,alpha` and every map/scale. | [FullSnowflakeResult](../RicciVerification/ObstructionSubmissionData.lean#L76), exported at [Challenge 981](../Challenge.lean#L981). Matches; it is not confined to finite subsets. |

## Pointed convergence and the word "every"

`CommonAmbient` puts both entire spaces isometrically in a metric on their
disjoint union. Basepoints are within epsilon. Every point in either radius-T
ball is within epsilon of the other space in radius `T+epsilon`.
`SequenceConverges` requires this for every positive radius and error,
eventually along the same sequence. Pairwise distance errors are at most
`2*epsilon` by the triangle inequality. Conversely, the customary small
ball-correspondence description gives such ambient metrics by gluing with
positive cross-bridges and adjusting the error/radius allowance. This is the
usual proper pointed-GH ball formulation; the radius allowance avoids a
spurious failure at a ball boundary.

The general classification selects one strictly increasing subsequence
before the radius/error tests. The convergent-ratio cases concern the whole
original sequence. The main theorem quantifies over every supplied proper
limit target, not merely the selected model targets. Subsequential limits
are covered by applying that universal statement to the extracted scale and
basepoint sequences themselves. Its fixed-basepoint existence predicate
requires a proper target along every whole divergent positive scale sequence.

**Formal interface boundary:** no separate Lean theorem identifies this
predicate with an external library's pointed-GH API. The mathematical
interpretation above is part of this AI statement review. This boundary is
already disclosed in the submission and is not silently replaced by a claim
of a new kernel-checked equivalence.

For Theorem 1.3, "each complete example" refers to the examples constructed
for Theorem 1.1, as in the paper's proof at lines 918-928. The combined Lean
statement binds one metric and its finite sets while retaining every open
conclusion. It does not claim the finite conclusion for an arbitrary unrelated
metric merely satisfying the existential properties of Theorem 1.1. The
universal exact-source-metric statements additionally cover every compatible
presentation of the actual constructed model.

## Supporting targets and explicit constants

The 32 supporting declarations were read in Challenge and checked against
their stated narrower source role. Their individual mapping is retained in
the JSON review record. The groups are:

- 10 scalar/curvature estimates: exact warps and derivatives, logarithmic
  ratios, parameter bounds, radial loss, group lower estimate, horizontal
  and central positivity expressions, and radial margins. The polynomial
  estimates are not themselves advertised as geometric Ricci identifications.
- Three group statements: the actual group laws, dilation homomorphism and
  rectangle commutator with the correct sign.
- Three QI statements: absorbing the additive error, one common distortion
  scale and the abstract separation obstruction, later instantiated for the
  genuine examples.
- The appendix Hilbert vertical inequality, including summability rather
  than an unguarded infinite sum.
- Hilbert finite lower and no-QI components; cardinality growth, divergence
  and logarithm comparison; and a finite scalar-Ls upper construction.
- The compact geometry/volume component; Banach finite lower and no-QI
  components; the Hilbert snowflake lower component; scalar-Ls finite lower
  and no-QI components; the bounded `m=1,L1` upper construction; whole-source
  snowflake embedding existence; and the displayed volume upper bounds.

Source decimals and asymptotic constants are instantiated by valid exact
values: the scalar parameter bounds use `1/400`, `203/200`, `41/40`,
`1/20000` and `3/10000`; radial loss is at most `8223/4000<2.06` and the
radial margin is `777/4000>0`. The horizontal comparison constants are
`[1,4]`, central `[1/100,4]`, lattice `[1/30000,8]`, and the sharp normalized
GH bounds are `1/(150*pi*sqrt(S))` and `4/sqrt(S)`. Stronger uniform constants
in some clauses do not lose any source conclusion.

The source's auxiliary volume statements are upper Big-O estimates, not
matching asymptotics: raw exponent `(p+m+3)/2` and normalized exponent
`-(p+3*m+1)/2` in dimension `p+2*m+2`. The formal statement has precisely
that direction and includes actual compatible metric existence. A helper
name containing "sharp" does not add an optimality or lower-bound claim.

## Locator corrections, trust and limits

The inventory's theorem-environment line ranges were normalized to the exact
source delimiters. In particular Proposition 6.1 ends at line 661, so its
last absolute-constant sentence is included. Its Lean statement already
contained that conclusion. The hypothesis and conclusion columns were
preserved unchanged. The exact locator corrections are in the JSON record.

This audit is a semantic comparison of statements. It does not replace the
recorded kernel checks, supply a new proof axiom, certify every informal
intermediate sentence or cited theorem, or claim an independent human peer
review. The paper author's separately recorded statement review is unchanged.
All 1,301 checked Lean/configuration input hashes remain identical. No proof,
Comparator or axiom-report replay was performed for this documentation audit.
