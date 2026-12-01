# Round 07. Score one trading history on every interval

[Read the 4 project chat exchanges](CHAT.md)

**Round timeline.** On November 26, we moved from a hard family of schedules to an upper bound for every announced schedule. The November 29–30 discussion used overlapping portfolio windows to explain what the multiplier measures.

**Research command.** Run the learner once. For every interval, compare its regret on those days with the guarantee a learner could obtain by starting fresh on the first day of that interval.

An overlapping pair of windows shares the same trades. Each window has its own best fixed allocation in hindsight and its own fresh-start minimax benchmark. A two-day window charges the full fee for the move between its days. That can make an immediate rebalance look costly on the pair even if staying put would lose money over the next hundred days.

Algorithm 2 knows all the fees before trading starts. The losses still arrive one day at a time. It computes a guarantee for each of two plans and picks the one with the smaller bound. The first uses daily feedback with the largest fee as its cap. The second chooses a fee cutoff, groups blocks whose outgoing fees are at or below the cutoff, and uses earlier groups' gradients to choose a target. It spreads the move toward that target over the selected block boundaries. The plan and its parameters apply to the entire run.

**Result.** On every interval the algorithm's regret is at most a universal constant times $T^{1/5}(\log(2T))^{2/5}$ times that interval's own benchmark. The fifth root describes the multiplier. For example, multiplying the number of days by 32 doubles the $T^{1/5}$ part.

**Why a lower bound too?** For an integer $q\ge 2$, construct $q^2$ blocks of $2q^3$ days each, with expensive moves inside and lower fees between blocks. Then $T=2q^5$. Use a constant loss direction. If a pair of adjacent days has expected regret greater than $q/3$, its benchmark is at most four, so its ratio exceeds $q/12$. Otherwise the regret budget on each pair bounds the cost of the move between those days. Adding those limits bounds how far the learner can move in total. The full run then has expected regret at least $q/8$ times its benchmark. This applies even to randomized learners told the fees in advance. The two bounds determine the worst-case exponent, while a logarithmic gap remains.

[Round 08 identifies schedules with a smaller multiplier.](../round_08/README.md)
