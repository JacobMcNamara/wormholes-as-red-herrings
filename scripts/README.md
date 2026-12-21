# Programs for checking the formalization

Follow [Checking the proof](../verification/README.md) for the commands
in order and the interpretation of the results.

| Program | Purpose |
| --- | --- |
| [`check_pins.py`](check_pins.py) | Compare Lean and the ten dependency checkouts with the specified versions. |
| [`import_graph.py`](import_graph.py) | Check and query imports between local modules and libraries. |
| [`CheckProofs.lean`](CheckProofs.lean) | Check axiom dependencies from declaration bodies, including private proofs, after the build. |
| [`TestTauCeti.lean`](TestTauCeti.lean) | Test selected declarations in a dependency. See the [separate check](../docs/TauCeti.md#checking-the-dependency). |

The [scan of tracked Lean source](../verification/source/scan.py) and
[standalone application](../verification/source/check-statement.txt) are
in `verification/source/`. The [public axiom check](../AxiomAudit.lean)
and [installation test](../SetupCheck.lean) are at the project root.

## Imports

To inspect local module dependencies, run the following
from the repository root with Python. These queries require no Lean build.

```sh
python3 scripts/import_graph.py
python3 scripts/import_graph.py --module Wormholes.SourceTheorem
python3 scripts/import_graph.py --path Wormholes.SourceTheorem Wormholes.SourceThermal
python3 scripts/import_graph.py --json
```

The arrows point from each module to the modules it imports.
The first command counts modules by library, including each top-level
import file. The second lists direct imports and importers and counts
all modules reachable in each direction. It excludes the starting
module from those counts. For `Wormholes.SourceTheorem`, the 1,777
imports consist of 1,673 modules in `Wormholes/` and 104 in the
eight libraries. The third command prints a shortest path, if one
exists. The last prints the full list of direct local imports as JSON.

The program reads the working tree, including new files. It expects
one import per line in Lean headers and ignores external packages.
It checks for missing and duplicate local imports and cycles among
modules or libraries. It also checks that

* [`Wormholes.lean`](../Wormholes.lean) imports every module in its folder,
* each library imports all its components directly or indirectly,
  independently of `Wormholes`,
* `Wormholes` reaches at least one module of each library,
* each [example](../Examples/README.md) imports just the matching library
  among local modules, and
* `AxiomAudit` imports `Wormholes` and all eight libraries.

The graph counts both `import` and `public import`. It does not show
which declarations a module re-exports. To see which results enter a
particular argument, follow the [proof](../Wormholes/README.md).
For its axiom dependencies, see the [Lean checks](../verification/README.md#axiom-dependencies).
