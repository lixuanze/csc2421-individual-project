# Round 11 · Explain the results with one portfolio

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** We drafted the first report on November 24 and reorganized it around the matching bounds on November 26. On November 29–30, we developed the portfolio slides and speaking notes. On November 30, we also revised the abstract and introduction.

## What does the proposed 70/30 allocation mean?

November 29, 2026

**User prompt**

> On the opening slide, does the 70/30 allocation represent the portfolio model’s recommended target? Who decides how much to trade from the current 30/70 allocation?

**ChatGPT’s answer**

Yes, **70% stocks and 30% bonds is a proposed target**. Imagine you’re the portfolio manager. You currently hold 30% in stocks and 70% in bonds. Based on what you’ve seen so far, your portfolio model suggests increasing the stock weight to 70%. You still decide how much to trade today. You could go straight to 70%, move partway to 50%, or stay at 30% for now.

“Possible new allocation” is vague. I’d label the second bar **Proposed target allocation** and say this aloud:

> Suppose my portfolio model recommends 70% in stocks, and I currently hold 30%. Getting all the way there means shifting 40% of the portfolio from bonds into stocks. I know what that trade would cost today, but I don’t know how stocks and bonds will perform next. So how much of the trade should I make today?

The portfolio model is just a way to motivate the example. In the formal problem, the learner chooses the stock weight each round using past feedback and the current trading cost. There’s no requirement to reach 70%.

## What counts as regret in the portfolio example?

November 29, 2026

**User prompt**

> On slide 3, which portfolio are we comparing against? Use the same example to walk through the comparator, regret, and minimax regret.

**ChatGPT’s answer**

On slide 3, **we compare the portfolio manager with the best fixed allocation in hindsight**. The model’s proposed 70/30 target is one option. The comparator can be any stock weight from 0% to 100%, but it must use that same weight throughout the interval.

Start with the one-day example from slide 2. You chose **30% stocks and 70% bonds** before seeing the returns. Stocks then earned **3%** and bonds earned **1%**.

**1. Comparator. What would have been the best allocation for that day?**
Once we see the returns, the answer is 100% stocks. That portfolio earned 3%. We let the comparator use hindsight because we want a yardstick for evaluating the decision you had to make earlier.

**2. Regret. How far behind that comparator did you finish?**
Your portfolio earned $0.30(3\%)+0.70(1\%)=1.60\%$. The comparator earned 3%, so your regret was **1.40 percentage points**. Your portfolio made money. Regret measures how much more the best fixed allocation would have earned. A one-day interval has no move between rounds, so there’s no trading charge inside it.

**3. Minimax regret. Before seeing the returns, how small a gap could you guarantee?**
Suppose you know one asset will earn 3% and the other 1%, but you don’t know which will do better. Now compare the choices you could make *before* you find out.

| Your allocation | Regret if stocks earn 3% | Regret if bonds earn 3% | Worst-case regret |
|---|---:|---:|---:|
| 30% stocks, 70% bonds | 1.40 pp | 0.60 pp | 1.40 pp |
| 50% stocks, 50% bonds | 1.00 pp | 1.00 pp | 1.00 pp |
| 70% stocks, 30% bonds | 0.60 pp | 1.40 pp | 1.40 pp |

With 50/50, you earn 2% either way, while the hindsight comparator earns 3%. Any tilt away from 50/50 makes the gap larger than one point when the asset you favored does worse. So **one percentage point is the minimax regret in this two-outcome example**. “Max” means taking the worse outcome for each choice. “Min” means choosing the allocation with the smallest such gap.

Over several days, the comparator picks **one** stock weight for the whole interval, even if stocks win on Monday and bonds win on Tuesday. The manager can change the weight as feedback arrives and pays for trades inside the interval. That brings us to the project’s question: **How close can one trading rule come, on every interval, to what a rule designed for that interval could guarantee?**

## Why does the day-three stock allocation become 30.5%?

November 29, 2026

**User prompt**

> On slide 5, what is a block, and when do we update the portfolio? Use the alternating fee schedule to show how the gradients from the first two days determine the day 3 allocation.

**ChatGPT’s answer**

A **block** is a stretch of consecutive days when you keep the same portfolio allocation but continue learning from each day’s returns. The trading rate tells you **when** to update. The gradients you’ve collected tell you **how much** to change the allocation.

On slide 5, the rule is to close the block when the next trading rate is **strictly less than $G$ times the number of days in the current block**. The slide uses $G=1$. Here’s how that works starting with 30% in stocks.

1. **Day 1.** You hold 30% stocks. As in slide 2, stocks return 3% and bonds return 1%. Since loss is minus the portfolio return, the loss gradient is $h_1=0.01-0.03=-0.02$. The negative sign means that more stock would have helped that day. The rate to trade before day 2 is **7**. The block has lasted one day, and $7$ is above the threshold of $1$, so you keep the 30% allocation and save the gradient.

2. **Day 2.** Suppose stocks return 1% and bonds return 2%. Now $h_2=0.02-0.01=+0.01$. This time, less stock would have helped. The rate to trade before day 3 is **0**. The block has lasted two days, and $0<2$, so you close the first block. It consists of **days 1 and 2**.

3. **Choose the day 3 allocation.** Add the two gradients: $-0.02+0.01=-0.01$. Day 2 offsets half of day 1’s signal. For this first two-day block, the paper’s step size is $1/2$ when the stock weight ranges from 0 to 1 and $G=1$. The update gives
   $$
   x_3=0.30-\tfrac12(-0.01)=0.305.
   $$
   So you start day 3 with **30.5% in stocks and 69.5% in bonds**, and the trade is free. The zero rate lets you act on the feedback. The two gradients explain why you move only half a percentage point toward stocks.

Day 3 starts a new block, and you begin collecting gradients again. Across the full alternating schedule, the blocks are **days 1–2, 3–4, 5–6, and 7**.

## How do the two fee schedules explain the comparison with Jacobsen et al.?

November 30, 2026

**User prompt**

> Using the two fee schedules, explain what Jacobsen et al. proved and what our result adds. How would I say this in plain language on slide 11?

**ChatGPT’s answer**

**What I’d say on slide 11**

“Jacobsen and coauthors showed that I can run one trading strategy, learn the fees as I go, and still have a regret guarantee for any stretch of days you pick. Their result even lets the portfolio I compare myself with change over time. [Jacobsen et al., Theorem 4.2](https://arxiv.org/html/2610.32740v2#S4.Thmtheorem2)

“Now look at our two seven-day schedules. Both have three sevens and three zeros. Suppose the gap between stock and bond returns is the same size each day. Then the fee terms in their bound come out the same for the whole week. But look at day 3. In the first schedule I can already trade for free. In the second, I have to pay or wait until day 5.

“What we add is a way to calculate **the best worst-case guarantee for each schedule**, comparing against one fixed portfolio for the week. The first schedule gives a regret scale of $\sqrt{13}$. The second gives $\sqrt{19}$. Algorithm 1 achieves those scales, and we prove that every strategy can be forced to face regret of that size, up to a constant factor.

“Then we ask a second question. If I know the fees in advance, how close can one trading record come to each window’s own guarantee? That’s what the fifth-root result on slide 10 answers.”

## How are our blocks different from Qiao and Wu’s batches?

November 30, 2026

**User prompt**

> How should I explain the difference between Qiao and Wu’s batching model and ours?

**ChatGPT’s answer**

**What I’d say on slide 11:**

“Qiao and Wu already proved the formula on slide 6 for a setting where the rules tell you when you’re allowed to change your decision. Suppose the rules say I have to hold one portfolio for days 1 through 4. That’s a four-day batch. They showed how the lengths of those batches determine the worst-case regret. [Qiao and Wu, Appendix D](https://arxiv.org/html/2611.17500v1#A4)

“In our example, I’m **allowed** to trade on day 2, 3, or 4. I just have to pay 7 per unit if I do. What we added is a rule that takes the trading fees and works out the blocks. Alternating fees give lengths of 2, 2, 2, and 1. Putting the expensive days first gives 4, 1, 1, and 1. We proved that the same regret formula applies **even when a trader can pay to move early**.” Our comparison with Qiao and Wu

## Which result should lead the abstract?

November 30, 2026

**User prompt**

> Summarize the interval result first, then explain the fifth-root result. Make clear which guarantee requires knowing all the fees in advance.

**ChatGPT’s answer**

Updated the abstract in Overleaf and verified the compiled PDF.

The abstract now gives the **interval result first** and states that the learner needs only the fee for its next move. It then asks how closely one run can match every interval’s benchmark and makes clear that **the fifth-root result assumes the entire fee schedule is known before play**. The abstract closes with the improved guarantee for cheap block exits.
