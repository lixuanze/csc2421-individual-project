# Round 02 · Why later losses matter to a memoryless interval

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** The first counterexample appeared on November 23. We wrote out the argument on November 24. On November 25, we found positive results for structured schedules and revised the contribution after checking prior work.

## What the counterexample establishes

November 23, 2026

**User prompt**

> What exactly does the impossibility result rule out? What does it mean for the goal of the project?

**ChatGPT’s answer**

The **conjecture** failed. Proving why it fails is the first result of the project.

Your proposal asked whether **one sequence of decisions** could get low regret on every interval, with the guarantee depending only on the memory of losses inside that interval. Result 1 shows that this is impossible in general.

Here’s the intuition. In the first half of our example, the losses reward choosing $+1$. If you judge only that half, $+1$ is the best choice. But the losses in the second half reach back and charge you for **those same earlier decisions**. If you judge the whole run, $-1$ is the best constant choice. By repeating this pattern, we proved that every possible sequence of decisions must incur either large regret on some short interval or large regret on the whole run. A smarter algorithm cannot remove that trade-off.

So we keep the project. **Result 1 explains why memory inside the interval is insufficient. Result 2 gives a guarantee that also counts how many rounds in the interval later losses can reach back to.** That is the story for the report and talk.

## The four-round calculation

November 25, 2026

**User prompt**

> Which results have we proved so far? Which papers should I read to understand them, and what should we work on next?

**ChatGPT’s answer**

I suggest we start with **the four-round example**, then read the part of Jacobsen et al. that it speaks to. You should be able to explain the example without relying on the report. That will make it much easier to judge what the project actually proves.

##### What we proved

**Result 1 is an impossibility proof for your exact conjecture.** It gives one admissible loss sequence on which every sequence of actions faces the same trade-off. **Result 2 is an algorithmic reduction.** It uses Jacobsen et al.’s existing algorithm as a building block and proves that splitting the rounds in a particular way gives a sharper bound on memoryless intervals. I would lead with Result 1 because its proof is self-contained. [Jacobsen et al., Theorem 4.2](https://arxiv.org/html/2610.32740v2#S4.Thmtheorem2)

##### Start with four rounds

Take $m=2$. The losses in rounds 1 and 2 are $(1-x_1)/4$ and $(1-x_2)/4$. The losses in rounds 3 and 4 are $(1+x_1)/2$ and $(1+x_2)/2$. The last two losses charge for decisions you already made.

| First two actions | Loss on rounds 1–2 | Loss on rounds 3–4 | Regret on rounds 1–2 | Regret on all four rounds |
|---|---:|---:|---:|---:|
| $+1,+1$ | $0$ | $2$ | $0$ | $1$ |
| $-1,-1$ | $1$ | $0$ | $1$ | $0$ |
| $+1,-1$ | $1/2$ | $1$ | $1/2$ | $1/2$ |

The best constant for rounds 1–2 is $+1$, with loss $0$. The best constant for all four rounds is $-1$, with total loss $1$. For **any** earlier action $x\in[-1,1]$, its contribution to short-interval regret is $(1-x)/4$, and its contribution to full-run regret is $(1+x)/4$. They add to $1/2$ regardless of what the algorithm chooses. That is the proof’s central step. The rest repeats the block at a scale where the two proposed regret bounds add up to less than this identity requires.

##### What to read first

1. **Jacobsen et al., §5.2, opening paragraphs.** Translate their notation into yours. Their $w_t$ is your $x_t$, and their unary loss $\widehat f_t(u)=f_t(u,\ldots,u)$ is your diagonal loss $g_t(u)$. They allow a comparator sequence. Your project uses the special case where that sequence always plays the same constant $u$. [Section 5.2](https://arxiv.org/html/2610.32740v2#S5.SS2)
2. **In the same section, read Theorem 5.7 and then the last paragraph of §6.** Look for two quantities. $B_I$ is the maximum memory among losses *inside* the interval, and $B$ is the maximum over the whole run. The paper’s bound already uses $B_I$ in the leading term, while the additive allowance depends on $B$. Your conjecture tested a specific way to remove that global allowance. The four-round example explains why later losses matter to that question. [Theorem 5.7](https://arxiv.org/html/2610.32740v2#S5.Thmtheorem7) · [Section 6](https://arxiv.org/html/2610.32740v2#S6)
3. **Then read Lemma 5.6.** Its main idea is that if the learner moves very little, its recent actions are close to its current action, so the actual loss is close to the diagonal loss. That is the bridge to understanding Result 2. [Lemma 5.6](https://arxiv.org/html/2610.32740v2#S5.Thmtheorem6)

For the first pass, the goal is to be able to say **why rounds 1–2 have zero memory and why their actions still matter to regret over the full run**. Once you can derive both benchmark losses in the table yourself, you’ve understood the main argument of the project.

## A positive result for structured memory schedules

November 25, 2026

**User prompt**

> Please continue looking for a positive result. Have several agents explore possible approaches and check each other’s arguments.

**ChatGPT’s answer**

I used three subagents to develop and independently check a **stronger positive theorem**. We now have a deterministic algorithm for your original binary-memory model that gives both guarantees on the same run.

| Interval $I$ | Guaranteed regret |
|---|---:|
| All losses in $I$ have zero memory | $O\!\left(\sqrt{(\lvert I\rvert-h_I)\log(2T)}\right)+2h_I$ |
| At least one loss in $I$ has memory $m$ | $O\!\left((1+m)\sqrt{\lvert I\rvert\log(2T)}\right)$ |

Here $h_I$ counts rounds inside $I$ that later losses can reach back to. **The improvement over the current draft is that the additive $m^2$ term disappears on intervals containing memory.**

The algorithm learns a target action for each block and **moves toward it gradually**. A large jump would make the current action differ sharply from the past actions that a loss can use. The gradual move keeps that discrepancy bounded on each round, which controls short intervals. For longer intervals, the block learner’s regret bound pays for the gradual changes. The two estimates together remove the quadratic additive term.

We also proved a second positive result. **Your original proposed rate is achievable when the positive-memory rounds form one contiguous phase.** The proof extends to schedules with few long memoryless runs, even if there are many short ones. That gives the report a constructive answer to *when* the original goal can be achieved.

I saved the full proofs, prior-work comparison, and verification in the positive results note. The subagents checked the proofs independently, and the integrated implementation passed checks on 436,140 intervals across 360 runs. The literature check also found a published movement-cost algorithm that yields a related rate on a single memory timeline. The report should credit that result and foreground our schedule-based construction and its guarantees. [Zhang et al., Theorem 3](https://proceedings.neurips.cc/paper_files/paper/2022/file/1fc6c343d8dbb4c369ab6e04225f5a65-Paper-Conference.pdf#page=9)

## Why the literature check changed the positive claim

November 25, 2026

**User prompt**

> Please check the current literature for an equivalent result. Identify the closest existing bound and explain precisely where our result improves on it.

**ChatGPT’s answer**

**We have a proved positive result that improves the latest matching theorem I found.** Jacobsen et al.’s November 7, 2026 result uses the largest memory-related movement cost anywhere in the schedule to tune its learner. Our algorithm groups parts of the schedule by how strongly their memory windows overlap. This lets the additive regret term depend on the parts that touch the interval under evaluation, while preserving both of Jacobsen et al.’s data-dependent guarantees and allowing the comparator to change over time. [Jacobsen et al., Theorem 5.7 and proof](https://arxiv.org/html/2610.32740v2#A8.SS2)

On an explicit schedule with maximum memory $m$, the new guarantee is $\widetilde O(m^{5/4})$ versus $\widetilde O(m^2)$ from the November theorem under the same assumptions and loss gradients. Two agents independently checked the proof. A further extension achieves the same improvement on a schedule where memory windows connect the entire timeline.

**The novelty check changed what we should claim.** Our earlier additive-free $\widetilde O(m\sqrt{|I|})$ rate already follows from a 2022 result. The public search through November 25 found no equivalent theorem for the component-based improvement. The workflow now checks full proofs for results that imply our claim, compares all terms under matching assumptions, and requires an explicit example of strict improvement. [2022 theorem](https://proceedings.neurips.cc/paper_files/paper/2022/file/1fc6c343d8dbb4c369ab6e04225f5a65-Paper-Conference.pdf#page=9) · Step-by-step proof and novelty audit

*Editorial note.* The component bound was an intermediate result. The finished manuscript centers on schedule-specific minimax regret.
