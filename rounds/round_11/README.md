# Round 11. Explain the results with one portfolio

[Read the 6 project chat exchanges](CHAT.md)

**Round timeline.** We drafted the first report on November 24 and reorganized it around the matching bounds on November 26. On November 29–30, we developed the portfolio slides and speaking notes. On November 30, we also revised the abstract and introduction.

**Research command.** Distinguish the proposed trade, the action the algorithm takes, and the portfolio used to score it. Use the same example to explain both algorithms and the comparison to prior work.

Suppose I hold 30% in stocks. My model suggests 70%. I decide how much to trade before seeing today's returns. If stocks return 3% and bonds return 1%, my unchanged allocation earns 1.60%. For this day the best fixed allocation in hindsight was 100% in stocks. My gap is 1.40 percentage points. The 70% target was my model's suggestion before I knew the returns.

**Check the actual trade.** Under the alternating fees, Algorithm 1 holds the 30% allocation through day two. The first day's slope of loss (minus return) is $0.01-0.03=-0.02$. The next day stocks earn 1% and bonds earn 2%, giving a slope of $+0.01$. The trade into day three is free. With $D=G=1$ and a first block of length two, the step size is $1/\sqrt{2^2}=1/2$. The new stock weight is $0.30-\tfrac12(-0.02+0.01)=0.305$. That is the holding the learner actually carries into day three.

The manuscript now introduces the interval benchmark first. The seven-day example gives two fee orders with the same total and different regret scales. The second question asks what happens if we score several overlapping intervals from one run. Each interval gets its own hindsight comparator and fresh-start benchmark. If day three belongs to two intervals, the manager uses the very same day-three holding in both scores.

The presentation closes by crediting Jacobsen et al. for their all-interval guarantee and explaining what the project adds. The paper gives a rate for each ordered fee schedule and measures the cost of approaching every interval's rate on one run. Qiao and Wu obtained the squared-length statistic for batches specified in advance, with one action per batch. Here each move is available at its stated fee, and the fee order determines the blocks. [Jacobsen et al.](https://arxiv.org/abs/2610.32740v2) · [Qiao and Wu](https://arxiv.org/abs/2611.17500v1)

The remaining research questions include the logarithmic gap in the fifth-root theorem and the simultaneous factor when fees arrive sequentially. [Project overview](../../README.md)
