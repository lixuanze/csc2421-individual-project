# Round 05. How the order of the fees changes regret

[Read the 2 project chat exchanges](CHAT.md)

**Round timeline.** On November 26, we derived matching bounds for a given fee schedule and starting day. On November 29, we worked through two seven-day schedules to explain the result in the presentation.

**Research command.** Fix the starting day. Find a trading rule that uses each fee as it arrives, and prove how well any learner could do on that same schedule.

Algorithm 1 holds one allocation throughout a block. After each day, it compares the fee for the next move with $G$ times the number of days spent in the block, where $G$ bounds the gradient norm. If the fee falls strictly below that threshold, the block ends. The learner sums its gradients, takes a projected gradient step, and starts the next block at the new allocation. The price determines when to move. The observed gradients guide the move.

If the block lengths are $L_1,\ldots,L_k$ and the decision set has diameter $D$, the minimax regret against the best fixed allocation is of order $DG\sqrt{\sum_j L_j^2}$. Algorithm 1 attains the upper bound for every ending day from the declared start. For the lower bound, choose an independent random loss direction on the latter half of each block. Once the direction is revealed, the internal fees cover what a move could save. Even a learner told every fee in advance faces the same regret scale.

**Check the seven-day example.** Run the [block calculation](check_example.py) from the repository root with Python 3. Each of the six fees applies to the move into the following day. Take $G=1$.

```sh
python3 rounds/round_05/check_example.py
```

The two rows give `[2, 2, 2, 1] 13` and `[4, 1, 1, 1] 19`. Both fee totals are 21. The first free move comes on day 3 or day 5, respectively. With $D=G=1$, the square roots of 13 and 19 give the scales of worst-case regret. Actual regret also depends on the losses.

[Round 06 allows the comparison allocation to move.](../round_06/README.md)
