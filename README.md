# Positive Ricci curvature, collapse, and Euclidean distortion: a Lean formalization

**Author: Matthew J. Colbrook**

This repository formalizes the 13 numbered results of Matthew J. Colbrook's
*Positive Ricci curvature, collapse, and Euclidean distortion*, together with
32 supporting targets. It includes complete positive-Ricci examples with no
quasi-isometric embedding into Hilbert space, closed collapsing families,
sharp finite distortion estimates, and the corresponding stated L1 results.

The volume-dependent examples show that any distortion bound in
Eriksson-Bique's Conjecture 1.11 must grow at least as
`c_d (log(1/v))^(1/4)` as `v` tends to zero, for `d >= 13`.
This necessary lower growth bound does not resolve the conjecture.

The final local standard Lean Comparator run accepted all **45 targets**
with the **Lean default kernel, NanoDa and con-ron**. Con-ron accepted
102,567 declarations. The 8,027 actual `#print axioms` reports use only
`propext`, `Classical.choice` and `Quot.sound`, or a subset. A separate
changed-constant control was rejected as expected.

Matthew J. Colbrook confirms that he checked the final Lean statements for
all 13 numbered results against the paper. This is an author statement
review. Material proof development and documentation used GPT-6 assistance;
separate bounded AI reviews are explicitly identified in [REVIEW.md](REVIEW.md).

## Reading the formalization

- [Challenge.lean](Challenge.lean) is the separately reviewed statement of record.
  Its concrete definitions are fixed; its 45 deliberate theorem placeholders
  are the Comparator interface.
- [Solution.lean](Solution.lean) provides matching proofs using the supporting
  development in [RicciVerification](RicciVerification). Solution and its proof
  dependencies contain no missing proofs or unproved custom axioms.
- [Source inventory](audit/source_inventory.md) records the claims, assumptions,
  domains, constants and conclusions, including informal and cited claims whose
  status must be distinguished from the selected formal results.
- [Direct statement audit](audit/statement_fidelity.md) compares all 13 numbered
  results with the literal Challenge definitions and records the interpretation
  of pointed convergence and the constructed examples.
- [VERIFICATION.md](VERIFICATION.md) records exact versions, actual commands and
  output, proof-input hashes and the limits of verification.
- [formalization.yaml](formalization.yaml) supplies the submission metadata and
  the mapping of all 45 targets. [ATTRIBUTION.md](ATTRIBUTION.md) credits reused
  proofs and adapted code. [REFERENCES.md](REFERENCES.md) identifies the sources.

## Reproducing the checks

Install Elan, Python 3.11 or later, and the external checkers identified in
[the verification account](VERIFICATION.md). The repository selects the exact
Lean release and all ten Git dependency revisions; do not run `lake update`
or replace the manifest.

```sh
python3 scripts/check_repository.py
lake exe cache get
python3 scripts/verify.py build
python3 scripts/verify.py axioms
python3 scripts/verify.py comparator --nanoda /path/to/nanoda_bin --con-ron /path/to/con-ron
```

The first command checks the distributed files and recorded evidence without
compiling proofs. The optional Mathlib cache command retrieves dependency
artifacts; `lake build` still checks the owned development. The other commands
record fresh output under `.verification/`, leaving the distributed evidence
unchanged. For the optional metadata schema check:

```sh
python3 -m pip install -r requirements-checks.txt
python3 scripts/check_repository.py --schema
```

## Verified scope

The 13 numbered results and 32 supporting targets are verified with their
formal hypotheses and conclusions. Cited background and every informal
intermediate assertion are not each additional formalized theorems.
Pointed convergence uses the explicit common-ambient radius-slack relation
in Challenge; a separate equivalence with an external GHSpace API is outside
the asserted scope. Sharp volume upper bounds do not assert a matching
lower asymptotic.

This is a source-only submission repository. The paper, dependency checkouts,
compiled objects, raw exports and development checkpoints are excluded.
The `evidence/` directory contains current verification records, not build
products. Hosted Palomar verification, rendering, editorial review and
registration have not been performed. See [SUBMISSION.md](SUBMISSION.md) for
the remaining publication steps.

New code and documentation are MIT licensed. Adapted code and dependencies
retain their original notices; the retained Apache-2.0 text is in
[LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).
