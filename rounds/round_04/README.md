# Round 04. Charge for future exposure

[Read the 2 project chat exchanges](CHAT.md)

**Round timeline.** Later on November 26, we added a charge for actions that future losses reuse. The first argument covered memoryless intervals. The interval-local movement theorem extended the comparison to every interval that afternoon.

**Research command.** Use the declared memory schedule to identify which actions can affect a loss after the interval. Prove a bound that competes with the best cut on the same run and charges for those actions.

For $I=[a,b]$, let $E(I)$ contain each $t\in I$ whose action lies in a declared memory window ending after $b$. Let $h_t$ be a supporting slope of the diagonal loss $u\mapsto f_t(u,\ldots,u)$ at the action the learner played. These slopes can be computed after feedback.

**Check the exposure term.** Suppose $I=[2,5]$. Day 6 has memory two, and all subsequent days have zero memory. Day 6 can use actions from days 4 and 5, so $E(I)=\{4,5\}$. If their slopes are $-1/4$ and $1/2$, their contribution to the bound is $1/4+1/2=3/4$.

The proof first assigns a price to each move by counting how many historical action positions charge that move across the declared schedule. A scalar movement learner can bound regret on any interval using its internal prices and observed slopes. Apply this result to the prefix of $I$ outside $E(I)$. On the remaining suffix, group the rounds by the size of the contribution from later losses and bound movement within each group. This yields

$$
R_I^{\mathrm{mem}}\le\widetilde O\!\left(\min_F Q_F(I)+\sum_{t\in E(I)}|h_t|\right).
$$

The learner runs once. Every cut is evaluated on the slopes from that run, and the inequality holds on every interval. The manuscript gives the argument in *Application to online convex optimization with memory* and *Proof of the exposure-sensitive memory bound*. The scalar policy and its exposure comparison are in [IntervalMemory.lean](../../verification/IntervalMemory.lean). This reduction brought the movement problem itself into focus. What is the best possible regret for a given sequence of prices? [Round 05](../round_05/README.md)
