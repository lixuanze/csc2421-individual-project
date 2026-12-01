# Minimax regret with time-varying movement costs

CSC2421 individual project · Xuanze Li

I started with a question about memory. If today's loss depends only on today's action, can I score this week as if the rest of the year had no memory? A counterexample showed what that question missed. Next week's losses can still depend on what I do today. Counting where those decisions are used led to a second question. If changing a decision has a different price each day, what does the order of those prices tell us about regret?

## Three results to start with

- **Start on a given day.** The learner can wait through expensive transitions and use the gradients collected during that time to decide how far to move. The fees divide the interval into blocks. If their lengths are $L_1,\ldots,L_k$, the best possible worst-case regret against one fixed decision is of order $DG\sqrt{\sum_j L_j^2}$. Here $D$ is the diameter of the decision set and $G$ bounds the gradient norm. Algorithm 1 attains this rate as fees arrive. Two seven-day schedules with the same total fee give different regret scales. [Round 05](rounds/round_05/README.md)
- **Start once and score every interval.** Now the learner knows the fees for the whole run in advance, and still sees losses only after acting. Compare its regret on each interval with the guarantee it could obtain by starting fresh there. Algorithm 3 guarantees a factor of $O(T^{1/5})$ on every interval. For every $T\ge 64$, some announced schedule forces any randomized learner to incur a factor of at least $T^{1/5}/52$ on one interval. [Theorem 4.1 and its Lean proof](verification/sharp/README.md) · [Earlier Algorithm 2 bound](rounds/round_07/README.md)
- **Learn the next fee before choosing today’s allocation.** For vector decisions and convex losses, one run satisfies an interval bound in terms of the fees and gradients inside that interval. Lean checks the queue, the projected learner, and the bound in the original units. [Corollary G.1 and its Lean proof](verification/sharp/SharpNoticeG1.lean)

## Run the dyadic version of Algorithm 3

With $J$ groups, the dyadic learner uses fewer than $2J$ expert states and at most $J(1+\lfloor\log_2 J\rfloor)$ expert updates. The fee schedule is known at the start. The learner requests a gradient only after it chooses the current decision. [Python implementation](algorithm3.py) · [Lean proof, setup and source map](verification/sharp/README.md)

From the repository root, with Python 3 and NumPy installed, the example below starts with 30% in stocks. A zero fee permits a move on every round. The loss gradient is $-1$ at every decision, so each observation favors a larger stock allocation.

```python
import numpy as np
from algorithm3 import run_dyadic

def observe(t, allocation):
    print(t + 1, round(float(allocation[0]), 3))
    return np.array([-1.0])

stats = run_dyadic(fees=[0.0] * 7, start=[0.30], diameter=1.0, gradient_bound=1.0,
                   project=lambda y: np.clip(y, 0.0, 1.0), observe=observe)
print(stats)
```

For a different feasible set, pass a feasible starting point, its diameter, and its Euclidean projection. In Python, `fees[t]` is the per-unit fee between zero-based rounds `t` and `t+1`. `observe(t, x)` receives the decision in the original units and returns a supporting subgradient there. The implementation uses floating-point arithmetic. Run `python -m unittest test_algorithm3` for the numerical checks, or `bash verification/sharp/check-sharp.sh /path/to/mathlib4` for the exact Lean statements.

## How the project developed

| Date (2026, Toronto time) | What we worked on |
| --- | --- |
| October 11 | We started with a loss that depends on today's decision and yesterday's. Could regret stay small when the best fixed decision has small loss? [First question](rounds/round_01/CHAT.md#choosing-a-manageable-problem-with-one-step-memory) |
| October 12 | We compared four possible individual projects and kept the one-step memory problem as our first choice. [Candidate projects](rounds/round_01/CHAT.md#comparing-candidate-individual-projects) |
| October 26 | We checked the closest work on small-loss regret. The overlap was uncertain, and our proposed bound followed from an existing proof technique under our assumptions. We reconsidered the question. [Literature check](rounds/round_01/CHAT.md#checking-whether-the-proposed-small-loss-result-was-already-known) |
| October 27 | We narrowed the proposal to a question raised by Jacobsen et al. Can one learner guarantee low regret on every interval using only the memory inside that interval? [Revised proposal](rounds/round_01/CHAT.md#checking-the-open-question-behind-the-revised-proposal) |
| November 23–25 | We found a counterexample to the proposal. Even if this week's losses use no memory, next week's losses can still depend on this week's decisions. [Counterexample](rounds/round_02/CHAT.md) |
| November 26 | We worked out how to charge for that later use. We also derived matching bounds for a single interval and the fifth-root guarantee for one run scored on every interval. [Future exposure](rounds/round_04/CHAT.md) · [Single interval](rounds/round_05/CHAT.md) · [One run](rounds/round_07/CHAT.md) |
| November 29–30 | We worked through the seven-day portfolio example for the talk and revised the paper's explanation of the two guarantees. [Portfolio example and write-up](rounds/round_11/CHAT.md) |

## Research rounds by question

Each round follows one research question. Several questions came up on November 26, so their rounds share that date. A second date in the same row shows when we returned to the question.

The exchanges include ChatGPT’s replies. An unrelated comparison has been omitted. Prompts are edited for clarity and omit directions to edit files on Overleaf. Links to private files and Overleaf projects keep their visible labels, and formulas are formatted for GitHub. A reply that addressed two questions can appear in both rounds. Later clarifications are marked as editorial notes.

| Round | Dates in 2026 | Question | Outcome | Conversation |
| --- | --- | --- | --- | --- |
| [01 · Proposal](rounds/round_01/README.md) | Oct 11–12, 26–27 · Nov 23, 25 | Can an interval pay only for its own memory? | A conjecture about replacing the global memory term, with a three-day example. | [6 exchanges](rounds/round_01/CHAT.md) |
| [02 · First counterexample](rounds/round_02/README.md) | Nov 23–25 | Can a later loss undo what looked good on a memoryless interval? | An exact regret identity rules out the conjecture and points to future reuse. | [4 exchanges](rounds/round_02/CHAT.md) |
| [03 · Best cut](rounds/round_03/README.md) | Nov 26 | Can each interval pick its own best rule for cutting memory connections? | Two cut rules already force a polynomial gap for the proposed benchmark. | [2 exchanges](rounds/round_03/CHAT.md) |
| [04 · Future exposure](rounds/round_04/README.md) | Nov 26 | What extra charge makes the cut comparison possible? | A local movement bound gives an all-cuts guarantee with a charge for actions used later. | [2 exchanges](rounds/round_04/CHAT.md) |
| [05 · Fixed comparator](rounds/round_05/README.md) | Nov 26 · Nov 29 | What can we guarantee from a declared starting day? | Algorithm 1 and a matching lower bound give the squared-block-length formula. | [2 exchanges](rounds/round_05/CHAT.md) |
| [06 · Moving comparator](rounds/round_06/README.md) | Nov 26 · Nov 30 | What if the comparison portfolio can change? | Matching bounds depend on the blocks and the comparator's known travel budget. | [2 exchanges](rounds/round_06/CHAT.md) |
| [07 · One run](rounds/round_07/README.md) | Nov 26 · Nov 29–30 | How close can one run come to starting fresh on every interval? | With announced fees, the worst-case multiplier has exponent $1/5$. | [4 exchanges](rounds/round_07/CHAT.md) |
| [08 · Fee patterns](rounds/round_08/README.md) | Nov 26 · Nov 30 | Which announced schedules give a smaller multiplier? | Counting expensive block boundaries gives a logarithmic guarantee when almost all boundaries are cheap. | [4 exchanges](rounds/round_08/CHAT.md) |
| [09 · Price notice](rounds/round_09/README.md) | Nov 26 · Nov 30 | What changes if we learn tomorrow's fee before acting today? | One extra round of notice suffices for a scalar guarantee in terms of local fees and observed slopes. | [2 exchanges](rounds/round_09/CHAT.md) |
| [10 · Lean verification](rounds/round_10/README.md) | Nov 26 · Nov 30 | Which results can we check formally? | The declaration map records the scalar results and the steps checked in the Euclidean proofs. | [4 exchanges](rounds/round_10/CHAT.md) |
| [11 · Paper and talk](rounds/round_11/README.md) | Nov 24, 26, 29–30 | How do we explain the two algorithms using one portfolio? | The same trade illustrates a proposed target, an actual decision, a hindsight comparator, and a regret benchmark. | [6 exchanges](rounds/round_11/CHAT.md) |

## Reproduce the seven-day example

From the repository root, run the following with Python 3.

```sh
python3 rounds/round_05/check_example.py
```

```text
[2, 2, 2, 1] 13
[4, 1, 1, 1] 19
```

Each row gives the block lengths followed by the sum of their squares. Both schedules cost 21 in total per unit if one moves one unit at every transition. The first allows a free move into day 3, the second into day 5. With $D=G=1$, the theorem uses the square root of the last number as the regret scale.

## Check Algorithm 2, Theorem 4.1, Lemma B.1, and Corollary G.1 in Lean

From the repository root, with Lean 4.19.0 and a built mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, run

```sh
bash verification/sharp/check-sharp.sh /path/to/mathlib4
```

The [Lemma B.1 proof](verification/sharp/SharpLemmaB1.lean) allows the announced gradient cap to change each round. It bounds the sum of linear regret and outgoing movement fees on every interval of one run.

The [Algorithm 2 proof](verification/sharp/SharpAlgorithmTwo.lean) follows one run from the announced fees to regret on every interval. It proves both fee-dependent bounds, including the cost of trades made inside each window, and the resulting fifth-root guarantee with its logarithmic factor.

The last line should read `PASS: 93 modules; 363 public supplement theorems.` The [setup and model correspondence](verification/sharp/README.md) gives the commands for a fresh installation and matches the paper's assumptions to the Lean definitions. The [earlier proof guide](verification/README.md) covers the other results and the original Algorithm 2.
