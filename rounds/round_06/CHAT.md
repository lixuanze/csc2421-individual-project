# Round 06 · Let the comparison allocation move

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** The November 26 movement-cost analysis also covered a comparator with a known path budget. On November 30, we revised the manuscript to explain the budget and the cost charged to a skipped block.

## What the moving-comparator extension establishes

November 26, 2026

**User prompt**

> How strong is the paper in its current form, and where is there room to improve it?

**ChatGPT’s answer**

**Yes for the course project. The paper also has enough substance to circulate as a research preprint.** For a selective theory venue, I’d make one more push on the simultaneous-interval result.

The strongest contribution is the matching minimax bound **for each price schedule**, including moving comparators with a known path budget. The example with alternating versus consecutive expensive transitions makes the result concrete. The two schedules have the same maximum and total price, yet their optimal regret can differ by a factor of $\sqrt T$.

**The best next improvement is to close the gap for one learner serving every interval.** Our $\Theta(T^{1/5})$ result is sharp on the schedule family we constructed. The question is what happens over *all* schedules. That would connect the paper’s main theorem more directly to the simultaneous guarantees studied by Jacobsen et al. [Jacobsen et al., Sections 4 and 6](https://arxiv.org/html/2610.32740v2#S6)

We already have a concrete starting point. An independent check and my derivation give a universal $\widetilde O(T^{1/3})$ approximation factor for scalar decisions with announced prices. The idea is to freeze across transitions priced above a threshold and apply our existing interval learner to the resulting blocks. This gives a constructive upper bound to compare with the $\Omega(T^{1/5})$ lower bound. I’d pursue that gap before adding more memory corollaries or expanding the Lean coverage.

*Editorial note.* The response summarizes the known-budget extension and uses a fixed-comparator example to illustrate why the fee schedule matters.

## What the budget measures and how to charge a skipped block

November 30, 2026

**User prompt**

> What does the path budget $P$ measure? What does it mean for the proof to charge a block’s loss directly?

**ChatGPT’s answer**

Revised **“A comparator that can move”** in Overleaf. The paragraph now explains that $P$ limits the total distance the comparator travels during the interval. A move and its reversal both count toward $P$.

It also explains what “charging a block’s loss directly” means. When the learner skips an update, it keeps the same decision and pays zero movement cost at that boundary. The proof bounds its excess loss by $DG$ per round, so a block of $L_j$ rounds contributes at most $DGL_j$ to the regret bound.

I verified that only this paragraph changed and checked page 2 of the compiled PDF.
