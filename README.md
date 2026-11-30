# Minimax regret with time-varying movement costs

CSC2421 individual project · Xuanze Li

I started with a question about memory. If today's loss depends only on today's action, can I score this week as if the rest of the year had no memory? A counterexample showed what that question missed. Next week's losses can still depend on what I do today. Counting where those decisions are used led to a second question. If changing a decision has a different price each day, what does the order of those prices tell us about regret?

## Two results to start with

- **Start on a given day.** The learner can wait through expensive transitions and use the gradients collected during that time to decide how far to move. The fees divide the interval into blocks. If their lengths are $L_1,\ldots,L_k$, the best possible worst-case regret against one fixed decision is of order $DG\sqrt{\sum_j L_j^2}$. Here $D$ is the diameter of the decision set and $G$ bounds the gradient norm. Algorithm 1 attains this rate as fees arrive. Two seven-day schedules with the same total fee give different regret scales. [Round 05](rounds/round_05/README.md)
- **Start once and score every interval.** Now the learner knows the fees for the whole run in advance, and still sees losses only after acting. Compare its regret on each interval with the guarantee it could obtain by starting fresh there. Algorithm 2 stays within $O(T^{1/5}\log^{2/5}(2T))$ times that benchmark on every interval. Some schedules force a factor of $\Omega(T^{1/5})$ on one interval. The upper and lower bounds agree on the power of $T$. [Round 07](rounds/round_07/README.md)

## How the project developed

Each round opens with a **research command**, a short reconstruction of the task pursued at that stage. The rounds group related work by question. The examples and proof checks show what came out of each one.

| Round | Question | Outcome |
| --- | --- | --- |
| [01 · Proposal](rounds/round_01/README.md) | Can an interval pay only for its own memory? | A conjecture about replacing the global memory term, with a three-day example. |
| [02 · First counterexample](rounds/round_02/README.md) | Can a later loss undo what looked good on a memoryless interval? | An exact regret identity rules out the conjecture and points to future reuse. |
| [03 · Best cut](rounds/round_03/README.md) | Can each interval pick its own best rule for cutting memory connections? | Two cut rules already force a polynomial gap for the proposed benchmark. |
| [04 · Future exposure](rounds/round_04/README.md) | What extra charge makes the cut comparison possible? | A local movement bound gives an all-cuts guarantee with a charge for actions used later. |
| [05 · Fixed comparator](rounds/round_05/README.md) | What can we guarantee from a declared starting day? | Algorithm 1 and a matching lower bound give the squared-block-length formula. |
| [06 · Moving comparator](rounds/round_06/README.md) | What if the comparison portfolio can change? | Matching bounds depend on the blocks and the comparator's known travel budget. |
| [07 · One run](rounds/round_07/README.md) | How close can one run come to starting fresh on every interval? | With announced fees, the worst-case multiplier has exponent $1/5$. |
| [08 · Fee patterns](rounds/round_08/README.md) | Which announced schedules give a smaller multiplier? | Counting expensive block boundaries gives a logarithmic guarantee when almost all boundaries are cheap. |
| [09 · Price notice](rounds/round_09/README.md) | What changes if we learn tomorrow's fee before acting today? | One extra round of notice suffices for a scalar guarantee in terms of local fees and observed slopes. |
| [10 · Lean verification](rounds/round_10/README.md) | Which results can we check formally? | The declaration map records the scalar results and the steps checked in the Euclidean proofs. |
| [11 · Paper and talk](rounds/round_11/README.md) | How do we explain the two algorithms using one portfolio? | The same trade illustrates a proposed target, an actual decision, a hindsight comparator, and a regret benchmark. |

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

For the proof artifact, start with the [Lean verification round](rounds/round_10/README.md) and the [module and build guide](verification/README.md).
