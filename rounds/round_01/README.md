# Round 01. Can a regret guarantee depend only on memory inside the interval?

[Read the 6 project chat exchanges](CHAT.md)

**Round timeline.** On October 11–12, we considered small-loss regret with one-step memory and compared candidate problems. On October 26–27, the literature and proof review led to a four-page proposal on interval-local memory. We revisited its benchmark on November 23 and 25.

**Research command.** Start with online convex optimization with memory. Define what the learner knows, how each interval is scored, and which term in the existing bound we want to improve.

The original proposal starts with a scalar action $x_t\in[-1,1]$. The learner knows in advance which rounds use memory and sees each loss after choosing its action. A round with memory $m$ can use any of the preceding $m$ actions together with the current action. On an interval $I$, we compare the learner's actual losses with the losses of the best constant action in hindsight. We score every interval on the same run.

**A check from the proposal.** Take three actions $(-1,-1,1)$ and targets $(-1,1,1)$. Charge one quarter of the absolute error each round. On day 3 also charge one quarter of the distance between the day 1 and day 3 actions. The learner pays $0+1/2+1/2=1$. Always choosing $1$ costs $1/2$, all on day 1. This is the best constant, so the three-day regret is $1/2$.

Write $B_I$ for the largest memory in the interval and $B$ for the largest memory anywhere in the run. Under the proposal's assumptions, Jacobsen et al.'s Theorem 5.7 gives a bound of order $(1+B_I)\sqrt{|I|}+B^2$, up to logarithms. The proposal asked whether $B_I^2$ could replace $B^2$. A memoryless interval would then get an ordinary square-root guarantee even if later losses reused its actions. [Jacobsen et al., Theorem 5.7](https://arxiv.org/abs/2610.32740v2)

The [announced-interval proof](../../verification/AnnouncedInterval.lean) records the simpler baseline when the interval is specified in advance.

[Round 02 tests that conjecture](../round_02/README.md).
