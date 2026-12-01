# Round 01 · Can a regret guarantee depend only on memory inside the interval?

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** On October 11–12, we considered small-loss regret with one-step memory and compared candidate problems. On October 26–27, the literature and proof review led to a four-page proposal on interval-local memory. We revisited its benchmark on November 23 and 25.

## Choosing a manageable problem with one-step memory

October 11, 2026

**User prompt**

> Can you identify a manageable open problem in online convex optimization with memory, check it against prior work, and explain how it would help me learn regret analysis while keeping my separate research private?

**ChatGPT’s answer**

**I recommend: “Small-loss policy regret for smooth OCO with one-step memory.”** It gives you a focused regret-proof project and can be presented entirely as abstract online learning, without describing your Chapter 2 application or mechanism.

**Novelty assessment:** I found no exact published theorem covering the formulation below after checking the foundational memory results, relevant proofs, and follow-up work through **October 11, 2026**. My confidence is **moderate**. Treat this as an apparently unresolved research extension—not a certified, longstanding open conjecture.

The specific question is:

> **Can loss-adaptive projected gradient descent achieve policy regret $O(1+\sqrt{L_T^*})$ for smooth losses with one-step memory, without knowing $L_T^*$ beforehand?**

Here $L_T^*$ is the cumulative loss of the best fixed decision. The improvement matters when some fixed decision performs very well: the usual $\sqrt T$ guarantee keeps growing with time, whereas this target depends on the difficulty of the loss sequence.

Use this precise, small model:

- Choose $x_t\in[-1,1]$, with $x_0=x_1=0$.
- An oblivious adversary fixes losses $f_t:\mathbb R^2\to[0,\infty)$. Each is jointly $1$-smooth and bounded by $1$ on $[-1,1]^2$.
- The diagonal loss $q_t(x)=f_t(x,x)$ is convex.
- You incur $f_t(x_{t-1},x_t)$, then observe the full function $f_t$.

Define
$$
L_T^*=\min_{u\in[-1,1]}\sum_{t=1}^T f_t(u,u),
\qquad
R_T=\sum_{t=1}^T f_t(x_{t-1},x_t)-L_T^*.
$$

The **proposed theorem target**, still to be proved, is
$$
R_T\le C\bigl(1+\sqrt{L_T^*}\bigr),
$$
with a universal constant $C$ and **no hidden factor depending on $T$**.

The closest literature does not appear to settle this exact question:

| Work checked | What it establishes | Remaining distinction |
|---|---|---|
| [Kumar, Dean & Kleinberg, NeurIPS 2023; revised 2024](https://arxiv.org/abs/2210.09903), Theorem 3.1 | Policy-regret bounds depending on horizon and memory capacity | Does not state this small-loss refinement |
| [Zhao et al., JMLR 2025](https://jmlr.org/papers/v26/23-1188.html) | Small-loss results for memoryless online learning | Those results do not directly bound the loss caused by previous decisions |
| [Qiu et al., ICML 2026](https://proceedings.mlr.press/v306/qiu26k.html), Theorem 5.7 | Parameter-free dynamic regret with memory | Its memory guarantee retains horizon dependence |
| [Gofer, COLT 2014](https://proceedings.mlr.press/v35/gofer14.html), Theorem 10 | Data-dependent bounds for experts with switching costs | Different model and algorithm; it prevents claiming that small-loss switching results broadly are new |

**Why this is a good project for learning regret bounds:** the central proof has a clean decomposition:
$$
R_T=
\underbrace{\sum_t q_t(x_t)-\min_u\sum_t q_t(u)}_{\text{ordinary OCO regret}}
+
\underbrace{\sum_t\bigl[f_t(x_{t-1},x_t)-q_t(x_t)\bigr]}_{\text{memory contribution}}.
$$

You would learn how projection inequalities control the first term, how algorithmic stability controls movement, and how smoothness plus nonnegativity lets gradient size shrink with loss. Combining those ingredients is the proposed contribution.

I would scope the work in three stages:

1. **Reproduce the standard $O(\sqrt T)$ proof.**
2. **Establish a small-loss bound with an oracle-tuned constant step size.**
3. **Remove knowledge of $L_T^*$** using a capped, loss-adaptive step size in
   $$
   x_{t+1}=\Pi_{[-1,1]}\!\left(x_t-\eta_t q_t'(x_t)\right).
   $$

That is substantially more manageable than adding dynamic comparators, bandit feedback, unknown dynamics, or arbitrary memory length. The feasibility argument is promising, but **I have not completed the theorem proof**.

For the professor, use this wording:

> *Building on the regret-minimization material in Volume 1, Chapter 6, I will investigate whether projected gradient descent admits a small-loss policy-regret guarantee for smooth online convex optimization with one-step memory. The project will analyze an abstract full-information model, beginning with a fixed-step bound and then studying adaptation to an unknown comparator loss.*

Keep the report’s motivation and examples within that abstract model. Your Chapter 2 application need not appear anywhere in the proposal, experiments, or submitted LLM diary.

The detailed search record and theorem comparisons are saved in the literature audit.

## Comparing candidate individual projects

October 12, 2026

**User prompt**

> Could you prepare a comparable list of candidate open problems for the individual project and recommend one to pursue?

**ChatGPT’s answer**

I recommend **#1 as your preferred individual project**; the others are more ambitious alternatives. #1 is a proposed extension, while #2–4 follow explicit open directions in the linked papers. The smaller cases are starting points whose status still needs checking.

**Subject: CSC2421 — individual project candidates on regret minimization**

Dear Professor Borodin,

For my individual project, I would like to investigate an open problem related to the online-learning material in Chapter 6. My main learning objective is to become more comfortable deriving regret bounds. I am considering the following four candidates:

1. **Small-loss policy regret for online convex optimization with one-step memory.**
   For scalar decisions on a bounded interval, consider losses $f_t(x_{t-1},x_t)$ chosen by an oblivious adversary, with full-function feedback afterward. Under normalized global nonnegativity and joint smoothness, and convex diagonal losses $f_t(x,x)$, can a loss-adaptive projected-gradient algorithm achieve policy regret
   $$
   R_T=O\!\left(1+\sqrt{L_T^*}\right),
   \qquad L_T^*=\min_u\sum_{t=1}^T f_t(u,u),
   $$
   without knowing $L_T^*$ in advance or introducing a horizon-dependent factor? This would be a proposed small-loss extension of existing [OCO-with-memory results](https://arxiv.org/abs/2210.09903), starting with memory length one.

2. **The sharp cost of an unknown mistake budget in expert prediction.**
   In binary prediction with $n$ experts, let $k$ be the best expert’s total mistakes. What additional expected loss is unavoidable when $k$ is unknown, relative to the optimal guarantee when $k$ is known? I would begin with two or three experts and seek an improved adaptation bound or a lower bound. This relates to Chapter 6, Open Question (1), and the adaptive-algorithm question in [Filmus et al., §10](https://arxiv.org/abs/2302.13849).

3. **Sharper logarithmic factors in switching regret for adversarial bandits.**
   A recent algorithm achieves expected regret $O(\sqrt{(S+1)KT}\log^4(KT))$ simultaneously for every unknown comparator switch count $S$, against an oblivious adversary. Can the logarithmic overhead be reduced while preserving this adaptation? I would initially examine the two-arm case and target one specific source of logarithmic loss in the analysis. Reducing these factors is an explicit future direction in [Zhang’s paper, §5](https://arxiv.org/abs/2609.13547).

4. **Separating gradient variation from small-loss terms in interval regret.**
   For smooth, nonnegative convex losses, can the gradient-variation branch of an interval-regret guarantee use variation-dependent logarithmic factors, without retaining factors tied to the comparator’s cumulative loss? I would start with one-dimensional quadratic losses and seek a partial result or an obstruction. This follows the open question in [Xie et al., Remark 1](https://arxiv.org/abs/2606.03831).

My preference is the first candidate. I would select one problem and aim for a rigorous partial result within a clearly specified model.

Would these be suitable candidates, and which would you recommend narrowing to an individual-project scope? I would also appreciate any references resolving the proposed restricted cases.

Best regards,
[Your name]

## Checking whether the proposed small-loss result was already known

October 26, 2026

**User prompt**

> Does the recent paper on online decision-focused learning already solve the small-loss problem we proposed?

**ChatGPT’s answer**

**The recent Online DFL paper does not solve our exact proposed problem—but I have not established that our proposal is new. I drafted it too early.**

If you mean Capitaine et al.’s [*Online Decision-Focused Learning*](https://arxiv.org/html/2505.13564v3#S2), the distinction is:

| | What is being studied? |
|---|---|
| **Their paper** | Learning a prediction model whose output determines the current downstream decision, with static and dynamic regret guarantees. |
| **Our proposal** | Decisions whose losses depend on both the previous and current actions, $f_t(x_{t-1},x_t)$, seeking $R_T=O(1+\sqrt{L_T^\star})$. |

Their theorems do not provide that memory-dependent small-loss guarantee. [Theorems 1–2](https://arxiv.org/html/2505.13564v3#Thmtheorem1).

**However, there are two substantive problems with our novelty claim:**

- A much closer paper exists: *First-Order Regret for Online Convex Optimization with Memory and Online Nonstochastic Control*, listed as NeurIPS 2026 on [Karan Singh’s website](https://i-am-karan-singh.github.io/). I verified the listing, but could not retrieve its manuscript, so exact overlap remains unchecked.
- Under the strong assumptions in our draft, we have now derived the proposed bound using standard adaptive gradient analysis plus a short argument controlling the memory term. That provides a proof to study; it does **not establish an original contribution**.

**We should not submit the current proposal as a verified open problem.** Its central research question needs revision after checking the closest paper. My earlier move from “no exact match found” to a proposal was premature.

## Checking the open question behind the revised proposal

October 27, 2026

**User prompt**

> Can you confirm that interval-local memory dependence is an open direction in the cited paper and clarify which part our proposal studies?

**ChatGPT’s answer**

**Yes—this is a specific version of an open direction explicitly identified in the paper.** I just rechecked [Section 6 of Jacobsen et al.](https://arxiv.org/html/2610.32740v1#S6), where the authors write:

> “Improving these global quantities to be strictly interval-local would be an interesting direction for future work.”

The preceding sentence explicitly includes the global memory bound $B$.

**The qualification:** their paper leaves the general direction open. Our exact scalar, two-memory-length version is **our proposed specialization**, whose status is *apparently open under the literature checked*. I cannot honestly guarantee that this precise special case has never been solved.

The essential requirement is **one algorithm guaranteeing the bound simultaneously for every interval**. A single interval announced in advance is already handled by the baseline.

For the proposal, this wording is accurate:

```latex
This project studies a restricted case of the open direction identified in Section~6 of \citet{jacobsen}: whether one online algorithm can guarantee low regret simultaneously on every interval, with the memory-dependent terms determined only by the memory within that interval.
```

## What the proposal asks

November 23, 2026

**User prompt**

> Could we revisit the proposal from the beginning? Please review the research question and the relevant literature, then recommend where to start.

**ChatGPT’s answer**

**Keep the project. Make the report about why the original bound is impossible and what guarantee we can recover.** I found a counterexample under your exact assumptions and a way to repair the guarantee. Those two results give the written report and talk a clear direction.

#### What your proposal asks

You choose one action $x_t\in[-1,1]$ each round. The loss can depend on the current action alone or on a window reaching back $m$ rounds. For each interval $I$, you compare the losses from **the same run** with the losses of the best constant action for that interval. Each interval gets to choose its own constant in hindsight.

Let $B_I$ be the largest memory length within $I$, and $B$ the largest anywhere in the run. The closest existing result gives a bound of order $\widetilde O((1+B_I)\sqrt{|I|}+B^2)$. Your proposal asks whether one algorithm can replace the final $B^2$ by $B_I^2$ on every interval. In particular, a memoryless interval would then have $\widetilde O(\sqrt{|I|})$ regret even if later losses refer back to its actions. I checked the November 7 revision of the paper. Its Theorem 5.7 retains the global term, and Section 6 raises the question of localizing it. [Jacobsen et al., Theorem 5.7](https://arxiv.org/html/2610.32740v2#S5.Thmtheorem7) · [Section 6](https://arxiv.org/html/2610.32740v2#S6)

#### Result 1. The proposed bound is impossible

Repeat the following block $K$ times. The entire schedule and all loss functions can be fixed before play.

| Phase | Length | Memory | Loss |
|---|---:|---:|---|
| First half | $m$ rounds | $0$ | $(1-x_t)/4$ |
| Second half | $m$ rounds | $m$ | $(1+x_{t-m})/2$ |

In the first half, low regret means choosing actions close to $+1$. In the second half, each loss charges for an action that was already taken in the first half. The $j$-th round of the second half charges the $j$-th action of the first half. All losses are affine, lie in $[0,1]$, and satisfy your Lipschitz and convexity assumptions.

Let $J_k$ denote the first half of block $k$. For any action $x$ in that half, its contribution to $R_{J_k}$ is $(1-x)/4$, because the best constant on $J_k$ is $+1$. Across the full run, that action contributes
$$
\frac{1-x}{4}+\frac{1+x}{2}=\frac{3+x}{4}.
$$
The best constant across the full run is therefore $-1$, with loss $1/2$ per pair. The same action contributes $(1+x)/4$ to full-run regret. Adding the two contributions gives the exact identity
$$
\boxed{R_{[1,T]}+\sum_{k=1}^K R_{J_k}=\frac{Km}{2}.}
$$

Now take $K=m^2$, so $T=2m^3$. Your proposed local bound would make the sum of the $K$ memoryless regrets $\widetilde O(m^{5/2})$. The proposed full-run bound is also $\widetilde O(m^{5/2})$. The identity requires their sum to equal $m^3/2$, which grows faster than either bound even with the allowed logarithms. This holds for **every action sequence**, including one chosen with advance knowledge of all the losses. The conflict is between the two regret requirements on a shared sequence of actions.

#### Result 2. A bound that accounts for future memory

For a memoryless interval $I$, let $h_I$ count its rounds that lie in the memory window of a later loss. In your binary schedule, $h_I\le \min(m,|I|)$. For example, if the first memory round after $I$ is more than $m$ steps beyond its end, then $h_I=0$.

We can run one deterministic algorithm with the following guarantees:
$$
R_I\le
\begin{cases}
\widetilde O(\sqrt{|I|})+2h_I, & B_I=0,\$$2mm]
\widetilde O((1+m)\sqrt{|I|}+m^2), & B_I=m.
\end{cases}
$$

The construction uses the known schedule. Put every memory round and all its referenced rounds into one stream, in chronological order. Put the remaining rounds into a second stream. Run the existing varying-memory algorithm on the first stream and ordinary strongly adaptive online convex optimization on the second. At each original round, play the action from its assigned stream.

Every memory window is kept intact, so the first learner sees exactly the history its loss uses. An original interval maps to a contiguous interval in each stream. Both regret bounds can be evaluated against the **same** constant comparator and added. On a memoryless interval, the first stream contributes at most $2h_I$, since each of those rounds has a 1-Lipschitz loss on an action domain of diameter 2. The second stream contributes $\widetilde O(\sqrt{|I|})$. The underlying linear-loss algorithm also accepts bounded subgradients of your convex diagonal losses. [Jacobsen et al., Theorem 4.2 and Lemma 5.6](https://arxiv.org/html/2610.32740v2)

This improves the worst-case additive allowance on memoryless intervals from order $m^2$ to order $m$, and eliminates it when $h_I=0$. The counterexample shows that order $m$ really is necessary on **some** length-$m$ memoryless interval if we retain the full-run rate. That gives the project both a negative result and a constructive answer.

#### What to do now

1. **Start the report with the two-phase example.** Explain the two hindsight comparators and derive the identity before introducing the general theorem. A diagram pairing the first-half actions with the later charges should also be the main slide in the talk.
2. **Use projected subgradient descent as the course connection.** Present your announced-interval baseline briefly, using Volume 2, §3.3.2. It shows why the proposed rate is attainable when the algorithm can tune itself to one specified interval. Then prove what changes when every interval is assessed on the same run.
3. **End with the two-stream algorithm.** State exactly where knowing the schedule is used, and explain why the relevant quantity on memoryless intervals is how far later losses reach back. Keep the claim scoped to the bounds proved here.
4. **Record the course of the investigation in the LLM diary.** Include the original conjecture, the switch from trying to prove it to testing it, and the derivation and checks of both results. Lecture 15 gives **Wednesday, December 2** as the report deadline and asks for the diary with the report. [Lecture 15, slide 3](https://www.cs.toronto.edu/~bor/2421f26/lectures/L15.pdf#page=3)

A working title is **“Limits of Interval-Local Regret in Online Convex Optimization with Memory.”** The core mathematical work for that report is now in place.

## Where the global term enters

November 25, 2026

**User prompt**

> What problem are we studying? Which parts have previous papers addressed, and which question is still open?

**ChatGPT’s answer**

We are working on **how the memory of losses outside an interval affects the regret we can guarantee inside it**. The original paper raised a broad research question. Your proposal turned it into a precise yes-or-no question, and the report answers that question.

##### What is the problem?

You choose an action $x_t$ each round before seeing that round’s loss. Some losses depend only on the current action. Others can look back $m$ rounds. The schedule of memory lengths is known in advance, and each loss function is revealed after you act.

After the run, pick an interval $I$. Its regret is the learner’s actual loss on $I$ minus the loss of the best constant action for $I$, chosen in hindsight. **The learner plays once.** We evaluate the same actions on every interval, even though different intervals can have different best constants.

##### What was already known?

Zhang et al. gave guarantees on every interval when the memory length is fixed. Jacobsen et al. extended this to a known, time-varying memory schedule. In our scalar setting with a fixed comparator, their bound specializes to
$$
R_I\le \widetilde O\!\left((1+B_I)\sqrt{|I|}+B^2\right),
$$
where $B_I$ is the maximum memory of losses **inside** $I$, and $B$ is the maximum memory anywhere in the run. The leading term already adapts to $B_I$. Section 6 asks whether global dependencies like the remaining $B^2$ can be replaced by quantities local to the interval. [Zhang et al.](https://proceedings.mlr.press/v151/zhang22f.html) · [Jacobsen et al., Theorem 5.7 and §6](https://arxiv.org/html/2610.32740v2#S5.Thmtheorem7)

##### What question did our proposal ask?

We restricted the schedule to two possible memory lengths, $0$ and $m$, and asked:

> Can one algorithm replace the global $B^2$ in that bound with $B_I^2$ simultaneously on every interval?

The important case is a **memoryless interval**, where $B_I=0$. The proposal asked whether every such interval could have roughly $\sqrt{|I|}$ regret, while the same run still achieves the known rate on intervals containing memory. For one interval announced in advance, projected subgradient descent gives the proposed rate. The hard part is requiring one run to work for all intervals.

##### What does the report answer?

**The exact replacement $B^2\mapsto B_I^2$ is impossible.** A loss after the interval can charge for an action taken inside it. Our example makes those later charges conflict with the actions needed for low regret on the memoryless interval. Repeating the example shows that if an algorithm retains the known full-run rate, some length-$m$ memoryless interval must have order-$m$ regret.

The report then proves a more precise guarantee for memoryless intervals,
$$
R_I\le \widetilde O(\sqrt{|I|})+2h_I,
$$
where $h_I$ counts the rounds inside $I$ that a later loss **can** look back to under the schedule. That gives us a concrete answer to what should replace the global term in this setting. The broader question of the sharp dependence for every interval length and memory schedule goes beyond what the report establishes.

For today, I’d focus on distinguishing **$B_I$, $B$, and $h_I$**. With schedule $(0,0,0,0,2)$ and interval $I=[1,4]$, we have $B_I=0$, $B=2$, and $h_I=2$, because round 5 can use actions 3 and 4. That example captures the entire question we set out to study.
