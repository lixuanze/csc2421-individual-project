# Round 08 · When does one run do better than the fifth root?

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** On the evening of November 26, the schedule-sensitive refinement counted expensive block boundaries. The constant-fee example then led to a change in the policy. On November 30, we revisited the cheap-boundary example for the talk.

## Choosing the fee cutoff and group size

November 26, 2026

**User prompt**

> Please prove the schedule-sensitive refinement and show step by step why it preserves the fifth-root rate. Recheck the proof, compare the refinement with prior work, and verify the steps you can in Lean. Include the reference to Zhang et al. in the comparison.

**ChatGPT’s answer**

I strengthened **Theorem 4.1** in `arxiv.tex` on Overleaf and added the missing Zhang–Cutkosky–Paschalidis citation to the memory section. The 24-page draft compiled with zero errors or warnings. [Zhang et al., AISTATS 2022](https://proceedings.mlr.press/v151/zhang22f.html)

The refined proof chooses one exit-price cutoff $\rho$ and group size $K$ from the announced schedule. The same pair serves every interval. The three terms in the bound are $\sqrt{N_\rho}$ for ignored blocks, $\mathcal L\sqrt K$ for learning over groups, and $\rho/K$ for a paid exit from a truncated block, where $\mathcal L=1+\log(2T)$.

**Why the fifth-root rate survives.** A block’s normalized exit price is at most its length, so $N_\rho\le T/\rho$ for $\rho>0$. Taking $A=(T\mathcal L^2)^{1/5}$, a cutoff on the scale $T/A^2$, and a group size on the scale $T/A^3$ makes all three terms $O(A)$. The manuscript checks the rounding explicitly and gives a positive-price example where the refined factor is only $O(\log T)$.

The independent proof review found no substantive gap. The literature check found no equivalent outgoing-price bound in the sources reviewed. [Jacobsen et al.](https://arxiv.org/html/2610.32740v2#S4.Thmtheorem2) · [Qiao and Wu](https://arxiv.org/html/2611.17500v1)

The updated Lean artifact compiled all 33 modules and audited 141 declarations. The new module checks the exit count, the boundary movement charge, and the rounded tuning. The written proof supplies the Euclidean group-score bounds and the comparison with the interval minimax value.

## Testing the earlier policy on constant fees

November 26, 2026

**User prompt**

> Does the constant-fee example reveal a weakness in the grouped policy?

**ChatGPT’s answer**

**Yes. It’s a real weakness of the current algorithm. Theorem 4.1 remains valid.**

The reviewer’s constant-price example checks out. With $T=m^2$ and every movement price equal to $m$ in normalized units, the paper’s parameter rule groups about $(m/\log T)^{2/3}$ blocks together. The first group’s actions are fixed before its feedback is used. One constant-sign loss then forces an actual regret-to-benchmark ratio of $\Omega(T^{1/6}/\log^{1/3}T)$. So the polynomial loss shows up in the algorithm’s behavior as well as in the bound. Current grouping rule

**The proposed repair also checks out.** Run the Appendix B learner directly on the original rounds when the announced prices are constant. Its eligibility test gives a constant bound on the price paid per move, so the same run has both a linear regret bound for short intervals and the lemma’s sharper bound for long ones. Comparing the two with Theorem 3.1 gives an $O(\sqrt{\log(2T)})$ factor on **every** interval. The branch can be selected before play, preserving the fifth-root guarantee across arbitrary schedules. Appendix B

I’d fix it before submission. It’s a small change using machinery already in the paper, and it closes a concrete objection without requiring a new worst-case theorem.

*Editorial note.* The prompt referred to feedback on the constant-fee case of the earlier grouped policy.

## Repairing the bound when every fee is the same

November 26, 2026

**User prompt**

> Please revise the algorithm and its analysis to address the constant-fee case while preserving the guarantee for general fee schedules.

**ChatGPT’s answer**

Fixed Theorem 4.1 in arxiv.tex on Overleaf. When the announced movement price is constant, the algorithm now uses the round-by-round learner and achieves an $O(\sqrt{\log(2T)})$ factor over the fixed-comparator minimax benchmark on **every interval**. This removes the polynomial overhead in the constant-price example and preserves the general schedule-sensitive and fifth-root guarantees.

The revised proof shows how the per-round movement cap handles short intervals and Appendix B’s regret bound handles longer ones. Lean verified the numerical step that combines those two bounds. The manuscript proves how the algorithm obtains them. Lean source artifact

Overleaf compiled the revised 25-page paper with zero errors and warnings.

## Recognizing a cheap trade in the seven-day example

November 30, 2026

**User prompt**

> In the seven-day example, what makes a block boundary a cheap time to trade?

**ChatGPT’s answer**

On slide 10, **an “exit” is the end of a block of days when you’ve been holding the same portfolio.** A “cheap exit” means you can change your allocation at that point for a low fee.

Take the alternating fees from slide 4: **7, 0, 7, 0, 7, 0**. You hold through days 1 and 2. Going into day 3, the fee is **zero**. That’s the first cheap exit. You get another free opportunity going into day 5 and another going into day 7. Some days are expensive, but **every time a block ends, you can act on what you learned for free**.

Here’s how that fits with the rest of slide 10:

- **Left:** Whatever fee schedule you give Algorithm 2, it guarantees a limit on regret for **every window**. That limit is the window’s own fresh-start benchmark times the factor shown on the left.
- **Right:** There are **hard fee schedules** where every strategy needs at least a fifth-root factor on **some window**.
- **Cheap-exits example:** The alternating schedule is easier. For this schedule, we can prove a smaller multiplier, $O(\log(2T))$. Free exits qualify, and the result also holds when every exit fee is at most $G$.

So the bottom box answers one question: **Do we always have to pay the fifth-root factor? No. The hardest schedules require it. Regular opportunities to adjust cheaply can give us a better guarantee.**
