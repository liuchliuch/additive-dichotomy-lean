# Building the Lean formalization

The compiled CFSG dependency alone can occupy about 184 GB. Allow
additional space for the other dependencies, the project itself and
temporary files.

## Package versions

The [toolchain](lean-toolchain) selects Lean 4.35.0. The
[Lake configuration](lakefile.toml) and [manifest](lake-manifest.json)
select Axiom Math’s [CFSG revision 965a0775](https://github.com/AxiomMath/CFSG/tree/965a0775e82217494217503621b843e1b0e1e337)
and the exact versions of Tau Ceti, Mathlib and their dependencies from
[that revision’s manifest](https://github.com/AxiomMath/CFSG/blob/965a0775e82217494217503621b843e1b0e1e337/lake-manifest.json).
The [Tau Ceti standard representation module](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/RepresentationTheory/Symmetric/Standard.lean)
is also required. A cache limited to CFSG’s transitive imports can omit it.

## Checking the two main theorems

With the matching dependencies available, the following commands target the
two main theorems and run the [type and axiom checks](verification/AuditEndpoints.lean).
Run them from the repository root.

```sh
lake build AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue
lake env lean verification/AuditEndpoints.lean
```

If dependency objects are unavailable, Lake may start a very large build.
Check the available cache, disk space, memory and file descriptor limits
before running it. The [upstream project’s cache notes](https://github.com/AxiomMath/CFSGCorollary#build)
describe a related Linux x86-64 setup. That example tracks its own versions.
Use the commits in this repository’s manifest.

The first command builds the [final module](AdditiveDichotomyRebuild/NativeFiniteTowerAxiomCatalogue.lean)
and its dependencies. The second checks that the two theorem declarations
have the expected types and lists their transitive axioms. It rejects
axioms outside `propext`, `Classical.choice` and `Quot.sound`.

The [proof guide](SCOPE.md) describes the mathematical scope of each theorem.
