# Checking the proof

[Contents](../README.md) · [Statement and hypotheses](../docs/Statement.md) · [Theorem 1.1 in Lean](../Wormholes/SourceTheorem.lean#L62-L67) · [Checking programs](../scripts/README.md)

To check Theorem 1.1 from source, run the commands below in order.
The full build checks the proofs. Two further checks report the axioms
on which they depend. To check only the main theorem and its imports,
follow the instructions through [dependencies and source checks](#dependencies-and-source-checks),
then go to the [shorter build](#checking-theorem-11-alone) and the
[standalone application](#standalone-application).

You can [read the results](#results-and-limitations) without installing
Lean. For the comparison of the hypotheses with the paper, see the
[mathematical account](../docs/README.md).

## Obtaining the project

Use Git, [Elan](https://github.com/leanprover/elan) and Python 3.11 or
later. The commands assume a Unix shell. Start with a fresh clone so
that there are no local build products from a different revision.

```sh
git clone https://github.com/JacobMcNamara/wormholes-as-red-herrings.git
cd wormholes-as-red-herrings
git rev-parse HEAD
```

The last command prints the commit to record when citing or comparing
results. To reproduce an earlier checkout, use `git switch --detach COMMIT`
in the fresh clone, replacing `COMMIT` by the recorded identifier, then
check `git rev-parse HEAD` again. Use the instructions at that revision.

Run all remaining commands from the repository root. Elan selects
Lean 4.36.0 from [`lean-toolchain`](../lean-toolchain). Lake, the build
tool supplied with Lean, reads the targets and direct dependencies from
[`lakefile.toml`](../lakefile.toml) and the resolved commits from
[`lake-manifest.json`](../lake-manifest.json). The optional [`lakew`](../lakew)
script runs the same `lake` from the repository root.

## Dependencies and source checks

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
python3 scripts/check_pins.py
python3 scripts/import_graph.py
python3 verification/source/scan.py
```

The first line limits parallelism. The second obtains the dependencies
and downloads compiled Mathlib files. Allow time and disk space for
this and for the full build. Stop if a command fails.

* [Dependency versions](../scripts/check_pins.py) checks the Lean version,
  the two direct Git specifications, all ten package revisions and their
  working trees, and agreement with the manifests of Mathlib and Tau Ceti.
  It prints the versions. It does not authenticate downloaded binaries
  or inspect ignored build products.
* [Imports](../scripts/import_graph.py) checks the local modules, the eight
  libraries and their examples. In the table, the `Wormholes` row should
  show 2,977 modules and 2,977 reached. This includes [`Wormholes.lean`](../Wormholes.lean)
  itself. See [import queries](../scripts/README.md#imports).
* The [supplementary scan](source/scan.py) looks for selected expressions
  in tracked Lean source, including `sorry`, `admit` and local axiom
  declarations. Expect `Matching code lines: 0`. This text search cannot
  establish that a proof is complete.

## Building the formalization

```sh
lake --rehash --wfail build WStar HilbertSum Bosonization EuclideanSemigroup \
  SpectralMoments UnitaryDuality HilbertKernel SuperHilbert Examples Wormholes SetupCheck
```

This builds the libraries, their examples, the formalization and
[`SetupCheck`](../SetupCheck.lean), a small test of the installation.
Lean checks proofs during compilation. The default target of `lake build`
alone is `Wormholes`. The explicit list also covers library modules
outside its imports. `--wfail` makes warnings fatal. `--rehash` asks
Lake to recompute file hashes when deciding what to build. Up-to-date
compiled dependencies can still be used.

### Checking Theorem 1.1 alone

For the [main theorem](../Wormholes/SourceTheorem.lean#L62-L67) and its
imports, the following command suffices. Skip it if you have already
run the full build.

```sh
lake --rehash --wfail build Wormholes.SourceTheorem
```

You can now run the [standalone application](#standalone-application).
The two checks below require the full build.

## Axiom dependencies

```sh
lake env lean -DwarningAsError=true AxiomAudit.lean
lake env lean -DwarningAsError=true --run scripts/CheckProofs.lean
```

Both checks cover `Wormholes` and the eight libraries. They permit
only `propext` (propositional extensionality), `Classical.choice` and
`Quot.sound` (soundness of quotients).

1. [`AxiomAudit.lean`](../AxiomAudit.lean#L19-L39) checks public declarations
   by the module that defines them. It prints totals and individual reports,
   including one for `Wormholes.Source.theorem_1_1`.
2. [`CheckProofs.lean`](../scripts/CheckProofs.lean#L40-L75) reads the
   compiled declarations, including private proofs. It rejects local
   axioms and recomputes axiom dependencies from types and bodies
   without using stored axiom lists. The last line reports the combined
   dependencies.

## Standalone application

```sh
example_dir=$(mktemp -d)
cp verification/source/check-statement.txt "$example_dir/CheckStatement.lean"
lake env lean -DwarningAsError=true "$example_dir/CheckStatement.lean"
```

[The example](source/check-statement.txt) imports only
`Wormholes.SourceTheorem`. It prints the theorem with its universe
parameters, reports its axioms and applies it at the stated type.
It also prints the definitions needed to interpret the statement.
Here `T` and `G` stand for `topologies` and `geometry`. In part (c)
of the paper $G$ denotes the symmetry group.

## Results and limitations

For version `1.0.0`, the dependency and import checks passed. The source
scan found no matches in 3,143 tracked Lean files.

The full build, both checks of axiom dependencies and the standalone
application passed on an earlier revision. Since then, the only changes
to the Lean files have been two documentation comments. The Lean version,
dependency revisions, build targets and checking programs are unchanged.
Theorem 1.1 depends on `propext`, `Classical.choice` and `Quot.sound`.

These results concern the [formal statement](../docs/Statement.md).
Judging whether it expresses the intended mathematics requires comparing
the definitions, hypotheses and conventions with the paper.

The separate replay of the proofs and their dependencies from an empty
Lean kernel remains **deferred**. It is an optional mode of
[`CheckProofs.lean`](../scripts/CheckProofs.lean#L76-L112) invoked by
appending `--fresh --verbose` to the second axiom check above.

[Contents](../README.md) · [From the paper to Lean](../Wormholes/README.md) · [Sources and attribution](../references/README.md)
