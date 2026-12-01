# Round 04 · Charge for future exposure

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** Later on November 26, we added a charge for actions that future losses reuse. The first argument covered memoryless intervals. The interval-local movement theorem extended the comparison to every interval that afternoon.

## An exposure charge on memoryless intervals

November 26, 2026

**User prompt**

> Can we prove a positive result for the best-cut benchmark once it accounts for future exposure? Have multiple agents check the literature and independently review the proof.

**ChatGPT’s answer**

**I proved a positive result for one deterministic run.** On every memoryless interval, the learner matches the best-cut bound up to logarithms plus a charge for the actions that later losses actually reuse.

Let $E(I)$ be the rounds in $I$ used by a declared memory window after $I$ ends, and let $h_t$ be the diagonal loss slope at the played action. For every memoryless $I$, the same run satisfies
$$
R_I\le
\widetilde O\!\left(1+\sqrt{\sum_{t\in I\setminus E(I)}h_t^2}\right)
+2\sum_{t\in E(I)}|h_t|.
$$
The first term is zero if every round is exposed. The extra charge is at most $2|E(I)|$. That matches the order forced by our earlier lower bound on its test intervals when we also keep full-horizon regret small.

**For intervals that contain memory**, the same learner competes with the best rule in a finite, predetermined bank and pays an additional, explicit cost for changing the mixture of rules. The price of changing the mixture depends on how much the rules disagreed about past actions that future windows can reuse. On the report’s connected sparse-tail example, the bound still gives $\widetilde O(m^{5/4})$ against Jacobsen et al.’s $\widetilde O(m^2)$ guarantee. A bound with only the exposure count as a surcharge on **all** intervals remains unresolved. I reduced that stronger goal to a precise interval-local movement-cost theorem.

Two agents independently checked the proof, and a third checked the literature. The write-up credits the existing movement-aware aggregation and shared-gradient ingredients and identifies where the proof preserves the exact cut costs. Full proof and verification · [Jacobsen et al., Theorem 3.3](https://arxiv.org/html/2610.32740v2#S3.Thmtheorem3) · [Zhao et al., Algorithm 1](https://jmlr.org/papers/volume24/22-0218/22-0218.pdf#page=12)

*Editorial note.* This exchange describes the intermediate finite-bank guarantee. The next exchange extends the exposure-only comparison to all intervals.

## An interval-local movement guarantee works on all intervals

November 26, 2026

**User prompt**

> Can we prove the interval-local movement-cost theorem and use it to derive the exposure-only bound on every interval? Have multiple agents check the literature and the proof. If the theorem fails, look for a lower bound that explains why.

**ChatGPT’s answer**

**I proved the interval-local movement theorem. It gives the exposure-only best-cut bound on every interval of one deterministic run.**

For a known scalar movement-price schedule, let $M_I$ be the largest price on a transition *inside* $I=[a,b]$. For every interval and every fixed comparator $u\in[-1,1]$, the learner satisfies
$$
\sum_{t=a}^{b} h_t(x_t-u)
+\sum_{t=a+1}^{b}\lambda_t|x_t-x_{t-1}|
\le
O\!\left((1+M_I)\log^2(2T)
+\log(2T)\sqrt{\sum_{t=a+1}^{b}(h_t^2+\lambda_t|h_t|)}\right).
$$
An expensive transition before, after, or into the interval cannot inflate the bound. The proof delays each gradient until a transition cheap enough to process it. The waiting gradients have strictly increasing dyadic price thresholds, so only $O(\log T)$ can accumulate. That controls both the movement caused by the delayed feedback and the feedback carried across interval boundaries.

For the memory problem, the same theorem gives
$$
R_I^{\mathrm{mem}}\le
\widetilde O\!\left(\min_F Q_F(I)+\sum_{t\in E(I)}|h_t|\right).
$$
Here $Q_F(I)$ is the previous cut benchmark evaluated on the learner’s realized slopes, and $E(I)$ contains the rounds reused by losses after $I$. The minimum can range over **all cut sets**, with no need to run or enumerate them. The surcharge is the sum of the exposed slope magnitudes, so it is at most the exposure count and vanishes when those slopes are zero.

The literature agent confirmed that Jacobsen et al. already obtain the gradient-dependent term, while their additive term uses a global movement ceiling. They identify localization as a direction for future work. We found no equivalent theorem in the sources checked. Two agents independently checked the construction and proof, including the interval endpoints and the transfer to the memory bound. The new proof is analytic and has not been formalized in Lean. [Jacobsen et al., Theorem 4.2](https://arxiv.org/html/2610.32740v2#S4.Thmtheorem2) · [Discussion](https://arxiv.org/html/2610.32740v2#S6)

Full step-by-step proof
