# Upload and Palomar submission

This folder is intended to become the root of the public GitHub repository
**`ricci-collapse-distortion-lean`**. Upload its contents, including
`.gitignore` and `.gitattributes`; do not upload a parent folder containing
the development workspace. No Git repository or hosted submission was
created during this preparation.

Keep `.gitattributes`: it preserves the exact checked source and evidence
bytes, including line endings, when Git runs on different platforms.

Use this submission title:

> Positive Ricci curvature, collapse, and Euclidean distortion: a Lean formalization

The concise mathematical description is `project.description` in
[formalization.yaml](formalization.yaml). The author and responsible
maintainer are **Matthew J. Colbrook**, matching the paper. The human
statement-review declaration is in [REVIEW.md](REVIEW.md) and the structured
metadata; AI assistance and separate AI reviews are disclosed alongside it.

## Before uploading

```sh
python3 scripts/check_repository.py
```

The retained verification evidence applies to the exact source and
configuration hashes in `evidence/proof-inputs.json`. Proof or dependency
changes require appropriate new checking; documentation-only changes do
not imply that a new kernel run occurred.

The folder excludes the paper, `.lake`, dependency sources, compiled objects,
raw exports, temporary files, earlier source versions and development
checkpoints. Keep the current `evidence/` records: they contain the requested
actual commands, output, axiom reports and review provenance.

## After the public repository exists

1. Record the full 40-character commit SHA of the uploaded snapshot.
2. In Palomar's submission form, provide the repository `owner/name`, that
   exact commit SHA, and the repository-relative configuration path
   **`comparator.json`**. The Lean project root is **`.`**.
3. Review the hosted mechanical, rendering and editorial results before
   proceeding with registration.

The repository has not been submitted to or registered with Palomar.
Palomar will run its own checks against the public commit.

The official [submission guidance](https://palomar-registry.org/how-to-submit)
describes the public repository and immutable commit requirements.
