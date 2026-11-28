# A saturated frontier for the residual 243 balance

For the registered H1 of reduction #40581, `RankTwo.one_prime_of_certificate` proves that any valid finite frontier certificate implies that the odd binary exponent has at most one distinct prime divisor. The certificate generator completed with 528,161 nodes and maximum threshold 36,024,261,533,433,849. This snapshot includes the structural proof and deterministic generator. Kernel checking of the complete numerical certificate is in progress.

In the saturated case, the injection of three distinct charged sources onto the available successor or frontier slots is onto. Every open residue-two prime is either a source or divides the successor of an external source. Every counted open residue-one prime must be a source. The set of external sources used by residue-two slots has cardinality at most the number of those slots. Erasing those sources and the occupied open slots gives the sharper tail bound in `SaturatedTail.lean`.

The structural files were checked with Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Lake environment with this mathlib, run the following commands in this directory.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"; for m in PrimePowerResidue ChargedIndices FrontierNumbers IntervalSearch Certificate ResidueBounds CheckFrontierTail FiveRoots FiveArithmetic FiveSmall FiveCapacity Saturation SaturatedTail SatNumbers SatCert SatCounts SatAbundancy SatRules SatReduction; do lean -j1 -o "$m.olean" "$m.lean"; done'
python3 make_tree.py
```

The generator uses GNU coreutils `factor` for obtaining compositeness witnesses. Jump, split, capacity, excess and deficit semantics are defined in `SatNumbers.lean` and justified in `SatCert.lean`. The construction uses the cyclotomic order argument of @witeg4 (board note 199581) and the upstream disjoint-path bound.
