# Sources and attribution

[Contents](../README.md) · [Citing the formalization](#formalization) · [Mathematical references](#mathematical-references) · [Dependencies](#dependencies) · [Permission to reuse the code](#permission-to-reuse-the-code)

## Manuscript

Jacob McNamara and Zhencheng Wang, *Wormholes as red herrings:
reflection positivity and the reconstruction of unitary quantum field
theories*, [arXiv:2607.01322v1](https://arxiv.org/abs/2607.01322v1)
[hep-th], 1 July 2026. Theorem and equation numbers refer to v1.
See [Theorem 1.1 in the PDF](https://arxiv.org/pdf/2607.01322v1#page=7) and the
[Pin⁺ convention](../docs/Statement.md#the-pin-convention) used in Lean.
The [source archive](https://arxiv.org/src/2607.01322v1) contains
`main.tex`. The formalization is a separate work.

The PDF and source archive used for the comparison match
[the recorded SHA-256 digests](SHA256SUMS). To check copies downloaded
from arXiv, run the following commands from `references/` with curl
and `sha256sum` installed.

```sh
curl -fL https://arxiv.org/pdf/2607.01322v1 -o arxiv-2607.01322v1.pdf
curl -fL https://arxiv.org/src/2607.01322v1 -o arxiv-2607.01322v1-source.tar.gz
sha256sum -c SHA256SUMS
```

## Formalization

Cite McNamara and Wang for the paper. For the formalization, cite
Jacob McNamara, *Wormholes as red herrings: Lean 4 formalization of
Theorem 1.1(a)–(c)*, [GitHub](https://github.com/JacobMcNamara/wormholes-as-red-herrings),
with the exact Git commit. The command `git rev-parse HEAD` gives the
identifier in a [local checkout](../verification/README.md#obtaining-the-project).
[`CITATION.cff`](../CITATION.cff) gives the machine-readable citation.

OpenAI Codex assisted with Lean code, mathematical review, exposition
and verification. Lean checks the formal implications of the stated
hypotheses. Their correspondence with the paper, particularly the
interpretation of the fermionic conventions, requires human judgment.
Authorship of the paper does not imply endorsement of the formalization.

## Mathematical references

The numbers below refer to the [bibliography of v1](https://arxiv.org/pdf/2607.01322v1#page=119).

| Subject | References in the paper |
| --- | --- |
| Trace inequality, operator algebras and sectors | Colafranceschi, Marolf and Wang [61], Colafranceschi, Dong, Marolf and Wang [62], Marolf and Zhang [63] |
| W*-categories and completion | Ghez, Lima and Roberts [175], Henriques, Nivedita and Penneys [75] |
| Operator algebras, Hilbert algebras and C*-categories | Takesaki [176–177], Ambrose [178], Bunke and Engel [174] |
| Categorical dimension and unitary duality | Longo and Roberts [181], Penneys [127] |
| Reconstruction | Doplicher and Roberts [76], Müger [77], Tannaka [183], Krein [184] |

For [Hermitian objects](../Wormholes/SourceHermitianObject.lean) see
[Ferrer et al. [118], §§2 and 7](https://arxiv.org/abs/2403.01651v3).
The [signed interval example](../Wormholes/IntervalNormalConjugation.lean#L8-L27)
compares conventions for conjugation and duality. See
[Freed and Hopkins [66], (3.33)–(3.34) and §4.1](https://arxiv.org/pdf/1604.06527#page=25),
Stehouwer's thesis [116], [Proposition 4.5.10](https://bonndoc.ulb.uni-bonn.de/xmlui/bitstream/20.500.11811/11374/2/7500.pdf#page=124)
and [Corollary 5.2.10](https://bonndoc.ulb.uni-bonn.de/xmlui/bitstream/20.500.11811/11374/2/7500.pdf#page=150),
and [Stehouwer [117], Appendix B](https://arxiv.org/pdf/2403.02282#page=38).

## Dependencies

The [toolchain](../lean-toolchain) pins
[Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0).
The [Lake configuration](../lakefile.toml) specifies two direct dependencies by commit.

| Library | Revision | Uses in this project |
| --- | --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e5` | Category theory, Hilbert spaces, analysis, topology and tactics |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) | `aa3cfad1` | Positive kernels, Hilbert sums, operator ideals, tensor products and dagger categories |

Tau Ceti is itself an AI-assisted mathematics library. Its
[manifest at this revision](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/lake-manifest.json)
selects the same Mathlib commit. The
[project manifest](../lake-manifest.json) fixes the full set of Git
revisions. The `rev` fields give the resolved commits even where
`inputRev` names a branch. No dependency source or build artifact is
vendored here.

See the [version checks](../verification/README.md#dependencies-and-source-checks)
and the [note on Tau Ceti](../docs/TauCeti.md) for the declarations
used here and the scope of the checks.

## Permission to reuse the code

The code and documentation in this repository are licensed under
the [Apache License, Version 2.0](../LICENSE). Contact the rights holders about reuse. A dependency's license governs
that dependency. At the pinned revisions Mathlib, Tau Ceti, Batteries,
Aesop, Qq, ProofWidgets, LeanSearchClient, import-graph and Plausible
carry Apache-2.0 licenses. lean4-cli carries an MIT license. Consult
the upstream license and notice files before redistributing dependencies
or built artifacts. The manuscript is distributed separately through arXiv.
