# Round 02. Why later losses matter to a memoryless interval

[Read the 4 project chat exchanges](CHAT.md)

**Round timeline.** The first counterexample appeared on November 23. We wrote out the argument on November 24. On November 25, we found positive results for structured schedules and revised the contribution after checking prior work.

**Research command.** Test the proposal on a fixed sequence where an action looks good today and becomes costly when it is used again. If the proposed bound fails, identify a condition under which the square-root guarantee survives.

Take $K$ blocks of $2m$ rounds. In the first half of each block, choosing $x$ costs $(1-x)/4$. In the second half, a loss looks back exactly $m$ rounds and charges $(1+x)/2$ for that same action. The best constant for each first half is $+1$. The best constant for the full run is $-1$.

**Check one action.** Choosing $x=1$ incurs zero regret in the first half and $1/2$ regret for the pair on the full run. Choosing $x=-1$ reverses the two numbers. For every intermediate $x$, the two regret contributions are $(1-x)/4$ and $(1+x)/4$. They always sum to $1/2$. Writing $J_k$ for the first half of block $k$ gives the identity

$$
R_{[1,T]}+\sum_{k=1}^K R_{J_k}=Km/2.
$$

With $K=m^2$, the proposal would bound the left side by order $m^{5/2}$ up to logarithms, while the identity gives $m^3/2$. This rules out the conjecture. The proof appears in the manuscript appendix *A lower bound with a declared memory schedule*. To locate the two corresponding statements in the supplied proof source, run the following from the repository root.

```sh
git grep -nE '^theorem (regret_tradeoff|no_proposed_rate) ' -- verification/LowerBound.lean
```

The literature check also narrowed the contribution. The simpler scalar square-root bound for a constant movement price already followed from Zhang, Jiang, Yi, and Yang. We turned to the information supplied by the memory schedule. [Smoothed Online Convex Optimization Based on Discounted-Normal-Predictor](https://proceedings.neurips.cc/paper_files/paper/2022/file/1fc6c343d8dbb4c369ab6e04225f5a65-Paper-Conference.pdf)

The first positive result counted the actions of a memoryless interval that later losses reuse. With none, the usual square-root rate holds. Another construction split at boundaries crossed by no memory window and used the appropriate movement ceiling for each component. The next question was whether the learner could benefit from a different choice of boundaries on each interval. [Round 03](../round_03/README.md)
