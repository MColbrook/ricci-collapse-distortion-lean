# Verification record

The final local standard Comparator accepted all **45 selected targets**:
the paper's **13 numbered results** and **32 supporting targets**. The
exported solution was accepted by the Lean default kernel, NanoDa and con-ron.
Con-ron accepted **102,567 declarations**. The altered-constant comparison
was rejected as expected. This is local evidence, not a hosted Palomar result.

## Exact environment and inputs

| Component | Exact version or revision |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc2` |
| Lean commit | `97c12b4b3a30da846df0acb6ea9bedffa21428ea` |
| Lake | `5.0.0-src+97c12b4` |
| Mathlib | `a7bad5ae42e320dcf36ebf887120108d5239c727` |
| Tau Ceti | `c7c4564a2d2b8569c6b0b754ab2de02515355909` |

[lake-manifest.json](lake-manifest.json) fixes all ten Git dependency
revisions. [evidence/environment.json](evidence/environment.json) records
the actual version output, dependency checkout revisions, six executable
SHA256 hashes and Comparator implementation hashes. The project, Mathlib
and Tau Ceti toolchain files agreed exactly.

[evidence/proof-inputs.json](evidence/proof-inputs.json) records the SHA256
of every one of the **1,297 owned Lean sources** and the four project and
Comparator configuration inputs used for the accepted verification. The
distributed bytes match all **1,301** recorded inputs. Packaging changed
documentation, metadata and evidence selection; it did not change those
proof inputs or repeat unchanged proof executions.

The actual runs occurred on the authorized VT_Gauss Linux server, within
`/home/mjc249/ricci_palomar_verification_2026_12_12`. Their working directory
and expanded executable paths remain in the original logs. Logs retain their
original bytes; references inside a log identify its execution environment,
not paths required in this upload repository.

## Actual checking commands and output

The recorded wrappers expanded to the following commands in the pinned
environment. All used the final source/pin set, or the explicitly guarded
unchanged Solution/AX inputs described below.

| Actual expanded command | Exit | Recorded command seconds | Evidence |
|---|---:|---:|---|
| `lake build Challenge` | 0 | 56.948 | [Challenge build](evidence/challenge-build.log) |
| `lake env lean Axioms.lean` | 0 | 31.482 | [Axiom output](evidence/axioms.log) |
| `lake comparator --config <recorded comparator-runtime.json>` | 0 | 1006.260 | [Comparator output](evidence/comparator.log) |
| Negative-control wrapper, expanded commands in its log | 0 | 336.078 | [Control output](evidence/negative-control.log) |

The Comparator wrapper recorded 1006.346 seconds; its inner command log
recorded 1006.260 seconds. The exact runtime configuration, including both
external kernels, is retained in
[evidence/comparator-config.json](evidence/comparator-config.json).
The ordinary [comparator.json](comparator.json) selects all 45 targets,
zero definition exceptions and only the three permitted axioms.

The final standard Comparator used its default sandbox and built the
Challenge and Solution as needed. Its actual concluding output is:

```text
con-ron: accepted 102567 declarations (--verified)
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!

EXIT CODE: 0
ELAPSED SECONDS: 1006.260
```

The negative control copied the Challenge and changed the additive constant
in `paperL` from 100 to 99. The altered comparison exited **1**, naming a
definition mismatch; the wrapper exited **0** because that rejection was
expected. The original Challenge remained unchanged. The actual expanded
compilation, export and comparison commands are retained in its log, with
the result in [evidence/negative-control.json](evidence/negative-control.json).

The final Challenge-only repair cleared Lean's nonpersistent auxiliary-lemma
cache at three copied module boundaries, without changing mathematical
definitions or supplying assumptions. Unchanged Solution/AX sources and
successfully built proof objects were reused under exact guards. The actual
8,027-report AX execution was likewise reused with its exact source/log
hashes; it was not rerun after that Challenge-only edit. The final Comparator
then accepted the final pair. [The verification receipt](evidence/verification.json)
records these distinctions, command outcomes and original snapshot hash.
No compiled objects, old source versions or raw exports are distributed.

## Axioms and numerical bounds

[Axioms.lean](Axioms.lean) contains **8,027 explicit `#print axioms` requests**,
including all selected theorem roots and the named concrete data. Each
requested declaration appears exactly once in the actual output; every
reported axiom set is a subset of:

```text
propext
Classical.choice
Quot.sound
```

The [count validation](evidence/axiom-report-validation.json) and complete
actual output are retained. This explicit-report count is not a count of
every generated private declaration. The theorem-root audits and independent
kernel replays cover the proof dependencies used by the selected results.
Solution and its owned proof dependencies have no `sorry`, unproved custom
axioms, `sorryAx`, `Lean.ofReduceBool` or native-execution proof oracle.
The 45 deliberate theorem holes in Challenge are statement placeholders;
Comparator checks their supplied Solution proofs.

Exact numerical and algebraic bounds use the pinned Mathlib proof-producing
`norm_num`, `ring`, `field_simp`, `linarith`, `nlinarith` and related tactics.
Their proof terms are kernel checked. Floating-point experiments and
`native_decide` do not support the solution. The source inventory records
the constants, their domains and permitted parameter dependencies.

## Reproducing from this repository

With Elan and the pinned toolchain selected by `lean-toolchain`:

```sh
python3 scripts/check_repository.py
lake exe cache get
python3 scripts/verify.py build
python3 scripts/verify.py axioms
python3 scripts/verify.py comparator --nanoda /path/to/nanoda_bin --con-ron /path/to/con-ron
python3 scripts/verify.py negative-control
```

`verify.py` records the fully expanded command, UTC timestamp, output,
duration and exit code in `.verification/`. It uses the repository's pinned
`lake` environment. Both external kernels must be provided or discoverable
for its positive Comparator mode; an ordinary comparison alone is not
advertised as a three-kernel replay. The negative control uses a separate
generated module and never edits Challenge. Outputs go to ignored paths
and do not replace the distributed evidence.

The external checker binaries are not vendored. To reproduce the exact native
run, use the versions and binary hashes in `evidence/environment.json`;
Palomar's hosted verifier independently selects and records its own pinned
verification tools. The proof and dependency pins in this repository must
remain unchanged when relying on this recorded evidence.

The optional metadata check uses the pinned Python packages in
`requirements-checks.txt` and the retained v0.4 schema, SHA256
`25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`:

```sh
python3 -m pip install -r requirements-checks.txt
python3 scripts/check_repository.py --schema
```

The repository checker verifies proof/evidence hashes, module and line
limits, the selected owned import closure, allowed axioms, report counts,
authorship/review metadata and documentation links. It is a preparation
check, separate from kernel checking or official Palomar validation.

## Scope and review limits

All 13 numbered results and 32 supporting targets are included. The exact
hypotheses, domains, constants, quantifiers, same-example requirements and
conclusions are in [Challenge.lean](Challenge.lean), the source inventory and
the target mapping in `formalization.yaml`.

The formal statements retain actual smooth Riemannian metrics and ambient
path distances; positive Ricci curvature; the joint Hilbert/L1 examples and
finite configurations; arbitrary-measure L1 targets; actual compact GH
distances and strict all-centre unit-ball volume bounds; and the stated
fixed- and moving-basepoint limit quantifiers. The Grushin intrinsic metric,
completion, boundary mark and genuine L2/spherical products remain explicit.

Pointed convergence is the displayed common-ambient radius-slack relation.
A separate equivalence with an external GHSpace API is not asserted.
Sharp volume upper bounds retain their stated exponents and actual metric
existence; no matching lower asymptotic is asserted. Cited background,
historical prose and every informal intermediate assertion are not each
additional independently formalized theorems.

The paper author has confirmed that he checked the final Lean statements
against the paper. Separate AI fidelity, mathematical and clarity reviews
have the exclusions described in [REVIEW.md](REVIEW.md). No independent
human peer review or complete transitive AI implementation audit is claimed.
Hosted Palomar intake, rendering, editorial review and registration remain
outside this local verification.
