# Round 03. Can we take the best cut on each interval?

[Read the 2 project chat exchanges](CHAT.md)

**Round timeline.** On November 26, we asked whether one learner could compete with the best cut rule on every interval. The same day, a two-rule construction showed why that benchmark can be too small.

**Research command.** Give the learner two cut rules before play. After play, score each interval against whichever rule gives the smaller bound. Test whether one sequence of actions can match that benchmark up to logarithmic factors.

A cut splits the schedule before a round. The working benchmark $Q_F(I)$ for a set of cuts $F$ accounts for the movement weights it keeps, the memory costs of cuts inside $I$, and the history entering $I$. On a memoryless interval the internal cut cost is zero. This lets one rule cut aggressively on a short interval and another keep almost every transition on the full run.

The counterexample uses $K$ blocks of $m+1$ rounds. In each block the first $q$ losses favor $+1$, the next $q$ favor $-1$, and the last loss uses both sets of past actions. For a pair of actions $y,z$ in those two stretches, their short-interval regrets sum to $1/2-(y-z)/4$. Their contribution to full-run regret is $(y-z)/4$. For example, $y=1,z=-1$ gives zero local regret and $1/2$ on the full run. Adding over all pairs gives exactly $Kq/2$ for every trajectory.

Set $m=4q$ and $K=q$ for powers of two $q\ge4$. One threshold gives a benchmark of $1+\sqrt q/4$ on each short interval. The zero threshold gives order $q^{3/2}$ on the full run. Summing these benchmarks gives order $q^{3/2}$, but the regret identity gives $q^2/2$. Some interval therefore needs a factor of order at least $\sqrt q$, or $T^{1/4}$. This was a lower bound for the working cut benchmark. It led us to charge for actions that losses beyond the interval could reuse. [Round 04](../round_04/README.md)
