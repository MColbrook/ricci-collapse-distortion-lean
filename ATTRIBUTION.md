# Authorship, provenance and reused proofs

The mathematical paper and this repository have the same author:
**Matthew J. Colbrook**. The paper is *Positive Ricci curvature, collapse,
and Euclidean distortion*, manuscript dated 1 December 2026.

The source revision used for the correspondence inventory has these SHA256
fingerprints:

- Supplied TeX: `2992b868b41e95474a958685ad99224b18cb6a794be3421d73e5311ae0625249`.
- Supplied PDF: `3d5c80bb0a7e53d379a80767af94430731adaf38d2a48b11b4d4689d3bb5c491`.

Neither document is distributed here. The supplied manuscript identifies
DOI `10.5281/zenodo.24730549`; that identifier was transcribed, not used to
authenticate or retrieve the supplied revision. Its bibliography is recorded
in [REFERENCES.md](REFERENCES.md).

Material formal proof development, scripts, documentation and bounded reviews
were generated with OpenAI Codex GPT-6 assistance. The author's confirmation
that he checked the final Lean statements is recorded separately in
[REVIEW.md](REVIEW.md). AI work is disclosed under automation and review in
`formalization.yaml`, rather than being listed as human authorship.

## Existing formal libraries

The development reuses proofs from canonical Mathlib revision
`a7bad5ae42e320dcf36ebf887120108d5239c727` and Tau Ceti revision
`c7c4564a2d2b8569c6b0b754ab2de02515355909`. Both select Lean v4.37.0-rc2.
All ten Git revisions are fixed in [lake-manifest.json](lake-manifest.json).
The dependency sources retain their own authorship and Apache-2.0 notices;
the dependency checkouts are not vendored here.

Reused infrastructure includes real logarithms and powers; exact arithmetic;
smooth manifolds and Riemannian distances; Levi-Civita connection, curvature,
Ricci tensors and pullbacks; sphere and warped-product geometry; measure and
integration; finite-dimensional and Hilbert linear algebra; Fourier and
spectral arguments; metric completion; and compactness, topology and
bi-Lipschitz constructions. The actual Lean imports and uses identify the
precise checked suppliers. Source-file notices take precedence for individual
authorship and licensing.

In particular, the reuse includes the following existing work:

- Logarithm and real-power derivative APIs credited to Chris Hughes,
  Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sønne, Sébastien Gouëzel and
  Rémy Degenne.
- The Levi-Civita inner-product formula credited to Patrick Massot,
  Michael Rothgang and Heather Macbeth; Riemannian and smoothness
  infrastructure including work of Sébastien Gouëzel and Floris van Doorn.
- Tau Ceti's frame connection, curvature, Ricci, Hessian, local-isometry,
  sphere and warped-product proofs; its Hermite ground state and Schrödinger
  matrix coefficient; and its Gaussian Hilbert-to-scalar-Ls isometry,
  credited to the Tau Ceti contributors.
- Convex gauge APIs credited to Yaël Dillies and Bhavik Mehta, and gauge
  rescaling credited to Yury Kudryashov; Euclidean PiL2 APIs credited to
  Joseph Myers, Sébastien Gouëzel and Heather Macbeth.
- Equivalence, homeomorphism, set, compactness and affine APIs including
  work of Leonardo de Moura, Mario Carneiro, Jeremy Avigad, Johannes Hölzl,
  Patrick Massot, Reid Barton, Yury Kudryashov, Joseph Myers, Chris Hughes,
  Sébastien Gouëzel and Zhouhang Zhou.
- Normalization credited to Ilmārs Cīrulis and Alex Meiburg; Lipschitz and
  metric APIs including work of Rohan Mitta, Kevin Buzzard, Alistair Tucker,
  Johannes Hölzl, Yury Kudryashov and Winston Yin; intermediate value APIs
  including work of Yury Kudryashov, Alistair Tucker and Wen Yang.
- Natural-square-root APIs credited to Floris van Doorn, Leonardo de Moura,
  Jeremy Avigad and Mario Carneiro, and Riemannian sphere-volume work
  credited to Axel Delaval, Zhiyuan Zhang and Leheng Chen.

## Adapted code and mathematical arguments

[MetricTensor.lean](RicciVerification/MetricTensor.lean) adapts the coercive
metric constructor and tangent trivialization helper from Tau Ceti revision
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2`. That is the provenance of the
adaptation, distinct from the pinned dependency revision used for checking.
The original copyright, author and Apache-2.0 notices are retained in the
file. The adapted constructor is checked in the pinned environment.

The source's Fourier/vertical arguments, finite embedding constructions,
L1 endpoint arguments, Wu coordinates and Grushin construction, and Assouad
snowflake construction are credited to the paper and the mathematical
references identified in [REFERENCES.md](REFERENCES.md) and the module
documentation. Existing Lean proof suppliers are reused where available;
the additional arguments are proved in the owned development. No cited
literature theorem is inserted as an unproved custom axiom.

Lean, Lake, Comparator, lean4export/leanchecker, NanoDa and con-ron are
credited to their upstream authors. The exact tool versions and executable
hashes used for the recorded checks are retained in
[evidence/environment.json](evidence/environment.json).

New code, scripts and documentation are MIT licensed under [LICENSE](LICENSE).
Adapted material retains its original notices and Apache-2.0 terms, whose
text is retained in [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).
The repository licence does not relicense external libraries or the paper.
