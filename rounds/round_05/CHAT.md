# Round 05 · How the order of the fees changes regret

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** On November 26, we derived matching bounds for a given fee schedule and starting day. On November 29, we worked through two seven-day schedules to explain the result in the presentation.

## A matching bound for each fee schedule

November 26, 2026

**User prompt**

> Can we sharpen the existing regret bounds for online learning with movement costs?

**ChatGPT’s answer**

Yes. **We now have a matching upper and lower bound for online learning with time-varying movement costs.** I’d make that the main contribution.

**The positive result.** Fix the start of the evaluation interval. The order of the prices determines a partition into blocks. If their lengths are $L_1,\ldots,L_k$, the optimal worst-case regret against a fixed comparator is proportional to $\sqrt{\sum_j L_j^2}$, up to the domain diameter and gradient bound. The algorithm needs only the next price as it goes. The lower bound holds even if it knows the entire schedule. This distinction matters: alternating free and expensive transitions can give $\Theta(\sqrt T)$ regret, while putting the *same prices* in one consecutive run can give $\Theta(T)$. We also derived matching bounds for moving comparators with a known path budget.

**What this adds to Jacobsen et al.** Their theorem gives one learner a first-order bound on every interval, with an additive term tied to a global price ceiling. We found that matching the optimal fixed-interval rate on *every* interval with one trajectory can cost a factor of $\Theta(T^{1/5})$ on an explicit family, even with all prices announced. For the separate question of replacing the global ceiling with the largest price inside each interval, we showed that their feedback timing can make this impossible even in one dimension. Announcing the upcoming price before the current decision, one round earlier than in their protocol, is enough for our scalar interval-local bound. [Jacobsen et al., Sections 2, 4, and 6](https://arxiv.org/html/2610.32740v2#S6)

I wrote out the proofs and cross-checked them with the subagents. The targeted literature search found no equivalent schedule-by-schedule characterization. The new proofs have analytic and finite checks. Lean verification and a broader priority check are still pending. Read the proof note

## Why the seven-day examples give different scales

November 29, 2026

**User prompt**

> On slide 6, what does it mean for the upper and lower bounds to match? Walk through how the two fee schedules give $\sqrt{13}$ and $\sqrt{19}$, and explain what those numbers tell us about regret.

**ChatGPT’s answer**

Slide 5 tells us **what the algorithm does**. Slide 6 asks **how much regret even the best algorithm must be prepared for**. Here, regret is the gap to the best fixed portfolio chosen in hindsight, including what the learner paid to trade.

**1. Where do $\sqrt{13}$ and $\sqrt{19}$ come from?**

Start on day 1. In these examples, the rate of 7 keeps the block open, and each rate of 0 closes the block before the next day. The last block ends on day 7.

| Schedule | Days in each block | Square the lengths, add, then take the square root |
|---|---|---|
| Alternating $7,0,7,0,7,0$ | Days 1–2, 3–4, 5–6, and 7 | $\sqrt{2^2+2^2+2^2+1^2}=\sqrt{13}\approx3.61$ |
| Clustered $7,7,7,0,0,0$ | Days 1–4, then days 5, 6, and 7 separately | $\sqrt{4^2+1^2+1^2+1^2}=\sqrt{19}\approx4.36$ |

Both schedules have seven days, three free trades, and four blocks. What changes is **how long you have to wait before you can act on what you’ve learned**. In the clustered schedule, you might learn on day 1 that you want more stock, yet the first free trade comes before day 5. That four-day block contributes $4^2=16$ to the sum by itself. The free trades on days 6 and 7 come too late to change what you held on days 2 through 4.

**2. What does “matching” mean?**

- **Upper bound.** Fix the trading-price schedule. Whatever losses occur, our algorithm guarantees regret at most a constant times the square-root quantity on the slide, with $D=G=1$.
- **Lower bound.** Keep that **same** schedule. For every online algorithm, there is an admissible loss sequence on which its regret is at least a constant times that same quantity. This holds even if the algorithm knows every trading price in advance.

The bounds **match** because both depend on the block lengths through exactly the same expression. That is the significance of the result: our algorithm achieves the best worst-case regret scale possible for each schedule, up to constant factors.

**3. What should you say about the two numbers?**
“Even though the prices add to 21 in both schedules, the clustered schedule has a larger regret scale because its expensive trades come in a row. The numbers 3.61 and 4.36 describe the scale of the worst-case guarantee. To calculate the regret my portfolio actually incurred, I’d also need the returns and the trades I made.”

The theorem leaves the constant factors open, so the two numbers alone do not establish an exact regret gap or an exact ranking of these two seven-day minimax values.
