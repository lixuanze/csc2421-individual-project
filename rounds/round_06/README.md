# Round 06. Let the comparison allocation move

[Read the 2 project chat exchanges](CHAT.md)

**Round timeline.** The November 26 movement-cost analysis also covered a comparator with a known path budget. On November 30, we revised the manuscript to explain the budget and the cost charged to a skipped block.

**Research command.** Give the comparison portfolio a known travel budget. Determine how that changes the regret a learner can guarantee from a declared starting day.

The budget $P$ bounds the total distance between successive comparison allocations in the interval. Suppose the decision is the stock fraction in $[0,1]$. Moving from 30% to 70% stocks uses 0.4 units of budget. Returning to 30% uses another 0.4. At $P=0$ the comparison allocation stays fixed. The learner still pays the announced fee for each unit it moves.

Write $p=1+\lfloor P/D\rfloor$, where $D$ is the diameter of the decision set. The matching regret scale is

$$
DG\min_{H\subseteq\{1,\ldots,k\}}
\left(\sum_{j\in H}L_j+\sqrt{p\sum_{j\notin H}L_j^2}\right).
$$

The learner can use the lengths of the blocks already completed to decide whether to update. When a block exceeds its current threshold, it keeps its allocation at that boundary and pays zero to move. Even if the comparison portfolio changes every day in that block, the learner loses at most $DG$ more per day, or $DGL_j$ altogether. This explains the first term. On shorter blocks, it takes a projected step using the summed gradients. The proof compares its total charge with every choice of $H$.

**Check the endpoints.** With $P=0$, choosing $H$ empty gives the fixed-portfolio scale from Round 05. At $P=D$, the comparison portfolio can switch all the way between the endpoints once. In the lower-bound construction it can divide the blocks into two consecutive groups and choose the better endpoint separately for each. More generally, $p$ groups need at most $p-1$ such switches.

The [path-budget module](../../verification/SchedulePathBudget.lean) checks the block-charge inequalities used in this comparison.

[Round 07 scores one trading history on every interval.](../round_07/README.md)
