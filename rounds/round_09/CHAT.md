# Round 09 · When must the next fee be announced?

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** The November 26 analysis compared learning the next fee before and after the current decision. On November 30, we revised the introduction to explain the difference between those two protocols.

## What extra fee notice could add to the earlier guarantee

November 26, 2026

**User prompt**

> What further contribution could we make beyond the results we already have?

**ChatGPT’s answer**

Yes. **We now have a matching upper and lower bound for online learning with time-varying movement costs.** I’d make that the main contribution.

**The positive result.** Fix the start of the evaluation interval. The order of the prices determines a partition into blocks. If their lengths are $L_1,\ldots,L_k$, the optimal worst-case regret against a fixed comparator is proportional to $\sqrt{\sum_j L_j^2}$, up to the domain diameter and gradient bound. The algorithm needs only the next price as it goes. The lower bound holds even if it knows the entire schedule. This distinction matters: alternating free and expensive transitions can give $\Theta(\sqrt T)$ regret, while putting the *same prices* in one consecutive run can give $\Theta(T)$. We also derived matching bounds for moving comparators with a known path budget.

**What this adds to Jacobsen et al.** Their theorem gives one learner a first-order bound on every interval, with an additive term tied to a global price ceiling. We found that matching the optimal fixed-interval rate on *every* interval with one trajectory can cost a factor of $\Theta(T^{1/5})$ on an explicit family, even with all prices announced. For the separate question of replacing the global ceiling with the largest price inside each interval, we showed that their feedback timing can make this impossible even in one dimension. Announcing the upcoming price before the current decision, one round earlier than in their protocol, is enough for our scalar interval-local bound. [Jacobsen et al., Sections 2, 4, and 6](https://arxiv.org/html/2610.32740v2#S6)

I wrote out the proofs and cross-checked them with the subagents. The targeted literature search found no equivalent schedule-by-schedule characterization. The new proofs have analytic and finite checks. Lean verification and a broader priority check are still pending. Read the proof note

*Editorial note.* The comparison in this reply is with Jacobsen et al.’s sequential-price theorem.

## Why the fee matters before choosing today’s action

November 30, 2026

**User prompt**

> Why does it matter whether we learn the next fee before or after choosing today’s action? What can we prove with one extra round of notice?

**ChatGPT’s answer**

Revised **“The timing of price announcements”** in Overleaf.

The paragraph now explains that tomorrow’s fee tells the learner what it will cost to move away from today’s decision. If the fee arrives after today’s choice, the learner has already committed. Seeing it one round earlier lets the learner account for that cost before choosing. For scalar linear losses, that extra notice is enough to bound regret against the best fixed decision on every interval using only that interval’s fees and observed loss slopes, up to logarithmic factors in $T$.

I verified that only this paragraph changed and checked page 2 of the compiled PDF.
