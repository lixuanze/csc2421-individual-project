# Round 10. Which parts of the proofs did Lean check?

[Read the 4 project chat exchanges](CHAT.md)

**Round timeline.** On November 26, the Lean checks progressed from individual inequalities to the scalar movement and memory theorems. Later builds checked components of the matching bounds and the fifth-root result. On November 30, we summarized that scope in the introduction.

**Research command.** Check the scalar interval theorem and its consequence for memory losses in Lean. For the matching bounds and the fifth-root result, identify which steps Lean proves and which steps the paper supplies.

**The scalar result.** Given an announced sequence of movement fees and bounded scalar scores, Lean constructs one learner and proves its regret bound on every interval. For the memory application, the learner knows in advance which past actions each loss can use. Under the stated convexity and Lipschitz assumptions, Lean proves the regret bound for every cut on the same run. The separate argument for grouping streams takes Jacobsen et al.'s movement bound (Theorem 4.2) as a hypothesis. [Theorem-to-declaration map](../../verification/README.md)

**The matching bounds.** For the fixed comparator, Lean checks the sum of the block update costs and the moments of the random signed sum used in the lower bound. For a moving comparator, it checks the block charges given the equations defining the thresholds. The paper proves that those thresholds exist, groups the blocks for the moving comparator, and combines the upper and lower estimates into the minimax results.

**The fifth root.** Lean checks how much it costs to spread a move across a group and how to choose the fee cutoff and group size to get the fifth-root rate from the resulting inequality. For the lower bound, it derives the required multiplier given bounds on the two-round and full-run benchmarks. The paper proves those benchmark bounds and shows that the Euclidean learner satisfies the estimates on every interval. The proof that one extra round of fee notice suffices also appears in the paper.

**Run the check.** From the repository root, with a built checkout of the pinned mathlib revision, run the following command. Replace `/path/to/mathlib4` with the checkout directory. For a fresh installation, follow the [setup instructions](../../verification/README.md).

```sh
bash verification/check.sh /path/to/mathlib4
```

The original supplement build completed for all 33 modules using Lean 4.19.0. The script treats warnings as errors and prints the axiom dependencies of 50 named declarations. Its audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The proof sources and build script here match that supplement byte for byte.
