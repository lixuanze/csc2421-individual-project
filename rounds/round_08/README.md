# Round 08. When does one run do better than the fifth root?

[Read the 4 project chat exchanges](CHAT.md)

**Round timeline.** On the evening of November 26, the schedule-sensitive refinement counted expensive block boundaries. The constant-fee example then led to a change in the policy. On November 30, we revisited the cheap-boundary example for the talk.

**Research command.** Revisit the upper bound using the actual fees for moving between consecutive blocks. Check whether it improves on schedules with cheap trades and whether it still gives the worst-case fifth-root rate.

Two long blocks can have an expensive fee every day inside them and a free trade between them. The length of a block alone tells us very little about the price of that trade. Algorithm 2 can use the announced fees to decide where to move.

For each block let $p_i$ be the fee at its outgoing boundary divided by the gradient bound $G$. Set the last outgoing fee to zero. For a cutoff $r$, let $N_r$ count the boundaries with $p_i>r$. Write $L=1+\log(2T)$. The proof bounds the multiplier, up to a universal constant, by the smallest value of

$$
\sqrt{N_r}+L\sqrt K+r/K .
$$

The terms pay for three things. The first term covers loss regret on the blocks we skip. We pay nothing to move at their outgoing boundaries. We learn a target using feedback from groups of up to $K$ retained blocks. We spread a target change over those boundaries, so each move pays at most a $1/K$ share of the retained fee cap.

**Check the two extremes.** If all boundary fees are at most $G$, choose $r=1$ and $K=1$ (or round the cutoff down to the nearest available value). There are no expensive boundaries and the expression is $O(\log(2T))$. On an arbitrary schedule, a block with $p_i>r$ contains more than $r$ rounds, so $N_r\le T/r$ for $r>0$. Equating $\sqrt{T/r}=r/K=L\sqrt K=A$ gives $r=T/A^2$, $K=T/A^3$, and $A^5=TL^2$. Rounding the parameters as in the proof preserves the rate. For constant fees, Algorithm 2's direct-update branch gives the sharper $O(\sqrt{\log(2T)})$ factor.

To locate the three steps in the formal tuning calculation, run the following from the repository root.

```sh
git grep -nE '^theorem (expensive_count_le|tuned_candidate_factor|constant_price_fallback) ' -- verification/SimultaneousScheduleSensitive.lean
```

The manuscript develops these cases in *Recovering the fifth-root rate*, *Schedules with cheap exits*, and *Direct learning under a price cap*. The next question was how much notice a learner needs for a guarantee stated in terms of the observed slopes. [Round 09](../round_09/README.md)
