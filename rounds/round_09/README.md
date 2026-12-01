# Round 09. When must the next fee be announced?

[Read the 2 project chat exchanges](CHAT.md)

**Round timeline.** The November 26 analysis compared learning the next fee before and after the current decision. On November 30, we revised the introduction to explain the difference between those two protocols.

**Research command.** Keep the scalar loss model fixed and change one detail. Reveal the fee for the move from today to tomorrow before today's decision in one experiment, and after today's decision in the other. Prove what each timing allows.

Imagine that moving is free and the losses favor the right endpoint. If I keep waiting, my loss accumulates on that cheap interval. If I go right, the next loss can favor the left endpoint just when moving becomes expensive. With the later announcement, my current action has already been chosen when I learn what it will cost to leave.

**Check one branch of the lower bound.** Take actions in $[-1,1]$. For $m=16$, try $h=m^2/8=32$ rounds with zero fees and loss slope $-1/16$. The best action on those rounds is $+1$. If the learner's expected action stays below $1/2$, its expected regret on the stretch is at least $32/(2\cdot16)=1$, while the sum of squared slopes is only $32/16^2=1/8$. Across the family, this regret grows as $m/16$ while the energy stays at most $1/8$. The proof handles a learner that moves right by constructing the expensive continuation. It uses expected actions to fix the input before the learner draws its random choices.

**Result.** Revealing tomorrow's fee after today's action rules out the proposed first-order guarantee on every interval. Revealing it before today's action suffices. For an interval $[a,b]$, the scalar learner's guarantee then depends on the largest fee for a move between two days of the interval (including the move into $b$ when $b>a$) and on the observed slopes and fees there, up to logarithms and a constant for day $a$. One round of notice suffices for this theorem. The fifth-root theorem uses the whole fee schedule to choose a policy before play.

The two directions appear in *Price notice and interval locality*. [Round 10](../round_10/README.md) records which proof steps were checked in Lean.
