# Wormholes as red herrings

A Lean 4 proof of [Theorem 1.1(a)–(c)](https://arxiv.org/pdf/2607.01322v1#page=7)
in Jacob McNamara and Zhencheng Wang, *Wormholes as red herrings*
([arXiv:2607.01322v1](https://arxiv.org/abs/2607.01322v1)).

This repository contains the formal proof, a mathematical account of its
relation to the paper and instructions for checking it independently.
Eight of the mathematical libraries used in the proof can also be imported
separately.

**Reading alongside the paper.** Start with the [outline of the proof](docs/README.md).
To compare the precise assumptions and conclusions, turn to the
[statement and hypotheses](docs/Statement.md). You can read the entire
account in your browser. Links to Lean open the definitions and proofs
themselves. You need Lean only if you want to run the checks or use the code.

[Find a result in Lean](Wormholes/README.md) · [Check the proof](verification/README.md) · [Reusable libraries](Examples/README.md) · [Files and directories](#files-and-directories)

## Theorem 1.1

Fix the sheaf $\mathcal X$ of local source data on smooth $d$-manifolds
with the [topologies and geometry](docs/Statement.md#data-and-hypotheses)
of the formal statement. Let $\zeta$ be a Euclidean partition function on
closed $\mathcal X$-manifolds satisfying [Axioms 4.1–4.5](docs/Statement.md#axioms-for-the-partition-function).
The [Pin⁺ convention](docs/Statement.md#the-pin-convention) entails
corrections to (3.19) and Appendix A of v1. Lean makes
[continuity of descent and continuity of time translations](docs/Statement.md#continuity-of-descent-and-of-time-translations)
explicit. The proof constructs the [bordism category and cylinders](docs/Bordisms.md)
from these data.

**[(a)](docs/Reconstruction.md#existence)** There exists a
[unitary functorial QFT](docs/Statement.md#definition-46), defined on
the same class of $d$-manifolds, with partition function $\zeta$.

**[(b)](docs/Reconstruction.md#unitary-isomorphism)** Any two such QFTs
are unitarily isomorphic. The isomorphism need not be unique.

**[(c)](docs/Reconstruction.md#invariant-states)** For any such QFT,
let $G$ be the compact Hausdorff group implementing the maximal unitary
symmetry under which all sources in $\mathcal X$ are neutral. For every
spatial manifold $B$, the closed span of the states prepared by Euclidean
$\mathcal X$-manifolds with boundary $B$ is precisely the $G$-invariant
subspace of the full Hilbert space on $B$.

$$
\overline{\mathrm{span}}_{\mathbb C}
  \bigl\lbrace \widehat M(1) \mid M\colon\varnothing\to B\bigr\rbrace
  = \widetilde{\mathcal H}_B^G .
$$

On a [disjoint union](docs/Reconstruction.md#disconnected-spatial-manifolds)
this means invariance under the diagonal action of $G$, as in
[(9.19)](https://arxiv.org/pdf/2607.01322v1#page=83).

**In Lean.** The [statement](Wormholes/SourceTheorem.lean#L62-L67)
refers to [the three assertions](Wormholes/SourceConclusion.lean#L129-L146).
The [proof](Wormholes/SourceConclusion.lean#L169-L177) brings them together.
See [where each assertion is proved](Wormholes/README.md#theorem-11).

## Mathematical account

The [outline](docs/README.md) follows the argument on
[p. 10 of the paper](https://arxiv.org/pdf/2607.01322v1#page=12).
The four chapters below explain how Lean implements the argument and
where the proofs differ. Read them in order for the details, or turn
directly to the part of the paper that interests you.

| Chapter | What it explains | Paper |
| --- | --- | --- |
| [Statement and hypotheses](docs/Statement.md) | The precise inputs, the three conclusions and the meaning of a [unitary functorial QFT](docs/Statement.md#definition-46) | Theorem 1.1, §§3–4, Appendix A |
| [Bordisms and cylinders](docs/Bordisms.md) | How the geometry gives the bordism category and cylinders, and where the two continuity assumptions enter | §3, Appendix B |
| [The baby universe category](docs/BabyUniverse.md) | Universal Hilbert spaces, the double commutant, W*-Cauchy completion, sectors, fusion and rigidity | §§5, 7–8, Appendix B |
| [Reconstruction](docs/Reconstruction.md) | [Existence](docs/Reconstruction.md#existence), [unitary isomorphism](docs/Reconstruction.md#unitary-isomorphism) and [invariant states](docs/Reconstruction.md#invariant-states) | Theorems [9.3](https://arxiv.org/pdf/2607.01322v1#page=78), [9.5](https://arxiv.org/pdf/2607.01322v1#page=80), [9.7](https://arxiv.org/pdf/2607.01322v1#page=83), Appendix C |

## For reference

These sections can be used independently.

* [From the paper to Lean](Wormholes/README.md) locates definitions and proofs by subject and by number in the paper. It also identifies [further results and variants](Wormholes/README.md#further-results-and-variants).
* [Checking the proof](verification/README.md) explains how to reproduce the checks, the results and their limitations.
* [Reusable libraries and examples](Examples/README.md) describes the eight libraries, how to import each and where it is used.
* [Sources and attribution](references/README.md) gives the references, dependency versions and how to cite the paper and the formalization.

## Files and directories

GitHub lists the folders and files above this introduction. Each top-level
folder has its own introduction. The links below take you there directly.
Files ending in `.lean` contain Lean source. You can skip the project files
when reading the proof.

| What you see | How to use it |
| --- | --- |
| [`docs/`](docs/README.md) | The mathematical account, with a separate [note on Tau Ceti](docs/TauCeti.md). |
| [`Wormholes/`](Wormholes/README.md) and [`Wormholes.lean`](Wormholes.lean) | The folder contains the proof and related results. The file imports every module in the folder. Start with the [index](Wormholes/README.md#index-by-section-of-the-paper). |
| [Eight library folders and their matching files](Examples/README.md) | For instance, [`WStar/`](WStar/README.md) explains the library, [`WStar.lean`](WStar.lean) imports its components and [`Examples/WStar.lean`](Examples/WStar.lean) illustrates its use. |
| [`Examples/`](Examples/README.md) | One Lean example file per library. For the examples of QFTs in §6, see [the paper](https://arxiv.org/pdf/2607.01322v1#page=44). |
| [`verification/`](verification/README.md) and [`scripts/`](scripts/README.md) | The procedure and the programs used to check the proof. [`AxiomAudit.lean`](AxiomAudit.lean) checks public declarations. [`SetupCheck.lean`](SetupCheck.lean) tests the installation. |
| Lean and Lake project files | [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json) specify the versions and build targets. [`lakew`](lakew) runs Lake. |
| [`references/`](references/README.md) and [`CITATION.cff`](CITATION.cff) | Sources and citation information. |

## Citation and credit

Cite McNamara and Wang for the paper. For the Lean formalization, credit
Jacob McNamara and identify the Git commit used. OpenAI Codex assisted
with the formalization. See [sources and attribution](references/README.md#formalization).
