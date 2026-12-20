# Third-party code and dependencies

## Proofs from Axiom Math

The Lean files listed below incorporate or share proof fragments with
[Axiom Math’s classification of finite simple groups](https://github.com/AxiomMath/CFSG/tree/69cb972f587a3ecc035e092253167ff2e303c962).
The project uses its own namespaces, imports and specializations. The
[Apache License, Version 2.0](LICENSE) applies to
the upstream material.

| Project module | Corresponding CFSG proofs |
| --- | --- |
| [NativePauliRankThreeCoreDyadicOuterOrderFormulas](AdditiveDichotomyRebuild/NativePauliRankThreeCoreDyadicOuterOrderFormulas.lean) | [CatLeafProofLieOrderArith](https://github.com/AxiomMath/CFSG/blob/69cb972f587a3ecc035e092253167ff2e303c962/CFSG/LocalAnalysis/ComponentClassification/CatLeafProofLieOrderArith.lean), [CatLeafProofLieOrder](https://github.com/AxiomMath/CFSG/blob/69cb972f587a3ecc035e092253167ff2e303c962/CFSG/LocalAnalysis/ComponentClassification/CatLeafProofLieOrder.lean) |
| [NativePauliRankThreeCoreLowerOmega](AdditiveDichotomyRebuild/NativePauliRankThreeCoreLowerOmega.lean) | [OrthogonalTailMaxBorel](https://github.com/AxiomMath/CFSG/blob/69cb972f587a3ecc035e092253167ff2e303c962/CFSG/LocalAnalysis/ComponentInitial/OrthogonalTailMaxBorel.lean) |
| [NativePauliRankThreeCoreDyadicOuterExceptional](AdditiveDichotomyRebuild/NativePauliRankThreeCoreDyadicOuterExceptional.lean) | [GraphTwistedOuterTwoPart](https://github.com/AxiomMath/CFSG/blob/69cb972f587a3ecc035e092253167ff2e303c962/CFSG/LieType/Chevalley/GraphTwistedOuterTwoPart.lean) |
| [NativeAlternatingDefiningDimension](AdditiveDichotomyRebuild/NativeAlternatingDefiningDimension.lean) | [CommonEigenbasis](https://github.com/AxiomMath/CFSG/blob/69cb972f587a3ecc035e092253167ff2e303c962/CFSG/RankThree/PartOne/KC/CommonEigenbasis.lean) |

## Lean dependencies

The [Lake manifest](lake-manifest.json) fixes the dependency versions.
The project imports the following packages directly.

| Package | Source |
| --- | --- |
| CFSG by Axiom Math | [965a0775](https://github.com/AxiomMath/CFSG/tree/965a0775e82217494217503621b843e1b0e1e337) |
| Tau Ceti | [1f9b4414](https://github.com/TauCetiProject/TauCeti/tree/1f9b4414105d86e487a4ac4c3d3397076a44d0d2) |
| Mathlib | [07406378](https://github.com/leanprover-community/mathlib4/tree/074063781836922cb02701cd12943c9f51731afa) |

The proof comparisons use CFSG commit `69cb972f`. The build uses the
revisions listed in the second table.
