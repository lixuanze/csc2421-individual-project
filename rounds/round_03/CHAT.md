# Round 03 · Can we take the best cut on each interval?

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** On November 26, we asked whether one learner could compete with the best cut rule on every interval. The same day, a two-rule construction showed why that benchmark can be too small.

## From a prescribed cut to a hindsight choice

November 26, 2026

**User prompt**

> Is the result strong enough to publish in its current form?

**ChatGPT’s answer**

**Yes, potentially. I think it’s a credible short theory note or workshop paper after a rewrite. For a full paper at a selective theory venue, I’d want one stronger theorem.**

The strongest part is the combination of two results. The lower bound shows that memory lengths *inside* an interval can miss a cost that any single online algorithm must account for. The upper bound shows how much of the global penalty can be removed when the memory schedule has structure. That directly advances a question Jacobsen et al. raise in their discussion. [Jacobsen et al., Section 6](https://arxiv.org/html/2610.32740v2#S6)

The main limitation is that the $\widetilde O(m^2)$ versus $\widetilde O(m^{5/4})$ example separates **two upper bounds**. In the displayed example, always playing $-1$ actually minimizes every loss. A reviewer could reasonably ask how much of the improvement survives on harder loss sequences or against a baseline tuned to the coordinates the losses actually use.

**The follow-up I’d pursue** is to prove that one online algorithm can, on every interval, nearly match the best of several ways of cutting the timeline. Right now we choose the cuts before play, and different intervals can favor different cuts. A theorem that adapts to those choices, or a lower bound showing what that adaptation must cost, would give the paper a stronger central result.

## Two cut rules already force a gap

November 26, 2026

**User prompt**

> Can one online algorithm come close to the best cut rule on every interval? Have multiple agents review the literature and independently check the proof. If the guarantee is impossible, try to prove a lower bound.

**ChatGPT’s answer**

**I proved a lower bound. One online algorithm cannot match the best cut rule on every interval up to logarithmic factors**, even when it chooses between just two threshold rules. On an explicit family, some interval’s regret must exceed the best-cut bound by a factor of $\Omega(T^{1/4})$.

I used the cut bound from Result 3 as the benchmark. It charges a cut for its effect on the losses **scored inside the interval**. That charge is zero on a memoryless interval, even when a later loss reuses its actions.

The proof repeats $K$ blocks. In each block, the first $q$ rounds favor $+1$, the next $q$ favor $-1$, and one later loss penalizes the difference between the actions in those two groups. Write $J_k^+$ and $J_k^-$ for the two memoryless intervals. With the loss coefficients chosen explicitly, every action sequence satisfies
$$
R_{[1,T]}+\sum_{k=1}^{K}\bigl(R_{J_k^+}+R_{J_k^-}\bigr)=\frac{Kq}{2}.
$$
One threshold gives an $O(\sqrt q)$ bound on each of the short intervals. The other gives an $O(q^{3/2})$ bound on the full horizon when $K=q$ and the memory length is $4q$. Adding all those bounds gives $O(q^{3/2})$, while the identity requires $q^2/2$. The gap is polynomial, so logarithmic factors cannot close it.

Two agents independently checked the proof. I also included a version with every loss in $[0,1]$. The literature check found related methods that compare learners under a **shared movement cost**, and no equivalent statement of this lower bound in the sources checked. For a revised benchmark, the proof shows what’s missing: an allowance for later losses that reuse actions from the interval. Full proof and bounded-loss variant · [Jacobsen et al., Appendix C.1](https://arxiv.org/html/2610.32740v2#A3.SS1) · [Mhaisen and Iosifidis, §3](https://arxiv.org/html/2609.30556#S3)
