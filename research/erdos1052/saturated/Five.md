# The exponent cannot be divisible by five

`Five.exclude_five` rules out every multiple of 5 in the registered H1 of #40581. The exponent is a = b + 7, odd and coprime to 3, with successor ledger 4 and residual balance 243.

When 5 divides a, 11 is a binary source, so 11 is in the support and divides no successor. Removing 11 leaves ledger 3. Its contribution 12/11 changes the abundance constants to 512 and 891. A second distinct prime divisor of a yields at least three distinct special sources before removing 11, hence at least two afterward. For a multiple of 25, the seed forces 4051, its successor forces 1013, and 13 squared divides 1014, contradicting successor squarefreeness. Below 64 only 35 and 55 survive elementary exclusions, and the reserved prime 11 forbids both. For the remaining range the verified finite tree has 50,546 nodes.

Using Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run in this directory with the project Lake environment active:

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"; for m in PrimePowerResidue ChargedIndices FiveRoots FiveArithmetic FiveSmall FiveCapacity FrontierNumbers IntervalSearch Certificate ResidueBounds CheckFrontierTail FiveNumbers FiveCert FiveCounts FiveAbundancy FiveRules FiveReduction FiveCheck FiveShard0 FiveShard1 FiveShard2 FiveShard3 FiveShard4 FiveShard5 FiveShard6 FiveShard7 FiveShard8 FiveShard9 FiveShard10 FiveShard11 FiveShard12 FiveShard13 FiveShard14 FiveShard15 FiveShard16 FiveShard17 FiveShard18 FiveShard19 FiveShard20 FiveShard21 FiveShard22 FinalTree H1Five; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

The concluding `#print axioms` gives only `propext`, `Classical.choice`, and `Quot.sound`. No native decision procedure is needed. The cyclotomic order argument builds on @witeg4 (board note 199581) and the tail estimate builds on the registered ancestor.
