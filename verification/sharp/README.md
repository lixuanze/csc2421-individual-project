# Algorithm 2, Theorem 4.1, Lemma B.1, and Corollary G.1 in Lean

For Theorem 4.1, the final declaration is `CSC2421.SharpTheorem41.sharp_fifth_root`. Its two conclusions, `Achieves` and `Forces`, use the same definition of fresh-start regret. [Statement and proof](SharpTheorem41.lean)

For Corollary G.1, `CSC2421.SharpNoticeG1.price_notice` constructs the feedback trace of the vector learner and bounds its regret on every interval. `one_fee_notice` proves which fee and feedback histories give the same action. [Statement and proof](SharpNoticeG1.lean)

For Lemma B.1, `CSC2421.SharpLemmaB1.variable_outgoing` proves the interval bound with varying gradient caps. The declaration `causal` specifies which announcements are available at each decision. [Statement and proof](SharpLemmaB1.lean)

## Run the proofs

Use Git, Bash, Python 3, and [Elan](https://github.com/leanprover/elan) with its `lean` and `lake` shims on your path. The dyadic learner uses complete aligned intervals in each bin and parity subsequence of Algorithm 3. The release includes the full proof of Theorem 4.1, operation-count lemmas for its expert updates, and the end-to-end proof of the Euclidean price-notice result in Appendix G.

The proof uses Lean **4.19.0** and mathlib **v4.19.0**, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Start in the project repository at the revision linked from Appendix E.

```sh
mathlib_dir="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
git -C "$mathlib_dir" checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
elan toolchain install leanprover/lean4:v4.19.0
(cd "$mathlib_dir" && lake exe cache get)
bash verification/sharp/check-sharp.sh "$mathlib_dir"
```

For a prepared checkout of the same mathlib revision, run just the final command with its path. The script builds the project dependencies for all four results in a fresh temporary directory, treats warnings as errors, and asks Lean for the transitive axioms of each public theorem in the `Sharp*`, `VarCap*` and `AlgoTwo*` modules. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. A successful run exits with status zero and ends with

```text
PASS: 93 modules; 363 public supplement theorems.
```

## From the paper to Lean

For Theorem 4.1, each declaration in the table belongs to the `CSC2421` namespace. A paper interval $[s,e]$ corresponds to the zero-based, half-open interval `[a,b)` with `a = s-1` and `b = e`.

| Paper | Lean | What the definition or proof says |
| --- | --- | --- |
| Information available to Algorithm 3 | [`SharpRescale.trace`, `decision`, `decision_causal`](SharpRescale.lean) | The fee schedule is an input. Two gradient histories that agree before round $t$ give the same decision at $t$. The trace then records a supporting gradient at that decision. |
| Targets in a bin and parity subsequence | [`SharpLearner.pool`, `active`, `prediction`, and `stream_interval`](SharpLearner.lean) and [`SharpDyadicCover.interval_transfer`](SharpDyadicCover.lean) | Each expert covers a complete aligned dyadic interval. Its projected-gradient and weight-update bounds give a regret guarantee on that piece. The transfer proves the same square-root dependence for every local window, up to a universal factor. |
| Expert counts | [`SharpDyadicCost.actual_total_states` and `actual_total_updates`](SharpDyadicCost.lean) | Across streams of total length $J$, Lean bounds the number of states by $2J$ and the number of active expert updates by $J(1+\lfloor\log_2 J\rfloor)$. Each update in the algorithm needs at most one projection. |
| Interval regret against a fixed decision | [`SharpFreshGameCore.regret`, `best`](SharpFreshGameCore.lean) | Only moves with both endpoints inside the interval incur fees. The supremum over fixed comparators is taken for each realized path, inside the expectation. |
| Randomized learner and fresh start | [`SharpFreshGameCore.Policy`, `path`](SharpFreshGameCore.lean) | A feasible decision uses a random seed and the gradients already observed. The first decision on a fresh interval has empty local history. |
| Fresh-start minimax value | [`SharpSeedValue.benchmark`](SharpSeedValue.lean) and [`SharpGameValue.inf_sup_identity`](SharpGameValue.lean) | The benchmark takes the infimum over seed spaces. For each space, the value is the infimum over policies of their worst expected regret over fixed losses and valid supporting feedback. |
| Upper bound | [`SharpTheorem41.Achieves`](SharpTheorem41.lean) and [`SharpTheoremUpper.upper_bound`](SharpTheoremUpper.lean) | Given an initial feasible point, a compact convex set of diameter $D>0$, a gradient bound $G>0$, nonnegative fees, and bounded supporting subgradients, one deterministic run meets the $C T^{1/5}$ guarantee on every nonempty interval. |
| Lower bound | [`SharpTheorem41.Forces`](SharpTheorem41.lean) and [`SharpLowerCommon.uniform_lower`](SharpLowerCommon.lean) | For each $T\ge64$ there is one fee schedule on $[-1,1]$. For every randomized causal learner there are a fixed linear loss sign and a fixed interval on which its expected regret exceeds $T^{1/5}/52$ times the benchmark. |

## Announced fees and Algorithm 2

The theorem [`CSC2421.SharpAlgorithmTwo.schedule_sensitive`](SharpAlgorithmTwo.lean) constructs one deterministic run on the announced fees. Its feedback is a bounded supporting gradient at the decision played. The [transcript version](AlgoTwoTranscript.lean) also accepts any observed gradient sequence and requires the supporting inequality only at the decisions actually played. On every nonempty window it bounds regret against the best fixed feasible decision by that window's fresh-start minimax value times a universal constant and the smaller of two factors.

With fees normalized by $G$, the first factor is $\sqrt{\kappa\mathcal L}$, where $\kappa$ is the ratio of one plus the highest internal fee to one plus the lowest and $\mathcal L=1+\log(2T)$. The second is the minimum of $\sqrt{N_\rho}+\mathcal L\sqrt K+\rho/K$ over the paper's cutoffs and group sizes. $N_\rho$ counts block exits above the cutoff. [`choice_le`](AlgoTwoSelection.lean) verifies the minimization, and [`play`](AlgoTwoPolicy.lean) chooses the branch before the first gradient. Ties go to the price-cap branch. The proof uses a fixed mathematical minimizer over a finite set. The sorting implementation and its running time are outside these statements.

- **Price cap.** The learner holds its initial decision if the maximum fee is at least $T$. Otherwise it runs Lemma B.1 with unit gradient caps and that constant movement price. Lean proves a bound linear in the window length as well as the adaptive bound. It uses the lowest *actual* fee to relate their minimum to the energy of the forward-block fragments. [Cap branch](AlgoTwoPrice.lean) · [Fee floor and interval geometry](AlgoTwoPriceGeometry.lean)
- **Grouped moves.** $W_j$ counts the retained rounds in group $j$. Lemma B.1 receives the sum of their gradients and has outgoing price $2W_{j+1}$. Lean bounds the loss incurred while moving toward the target and the fees paid along the way. Complete groups use the preceding group's outgoing charge. Lean charges the two endpoint groups directly, including the case in which both endpoints lie in the same group. It counts only edges with both endpoints in the interval. [Target charges](AlgoTwoGroupTarget.lean) · [Physical charges](AlgoTwoGroupCharges.lean) · [Partial and ignored blocks](AlgoTwoPartitionScore.lean) · [Grouped bound](AlgoTwoGroupedBound.lean)
- **Benchmark and uniform bound.** For $S_I=\sum_i |B_i\cap I|^2$, [`scored`](AlgoTwoBenchmark.lean) restores $D,G$ and uses the checked inequality $DG\sqrt{S_I}\le 4\sqrt3\,\mathfrak V_I(0;\lambda)$. The benchmark uses the fees on the actual interval. [`uniform`](SharpAlgorithmTwo.lean) gives the same run the multiplier $O(T^{1/5}(1+\log(2T))^{2/5})$.

## Varying gradient caps (Lemma B.1)

On round $t$ the learner sees the cap $H_t$ and the outgoing price $\mu_{t+1}$ before it chooses $z_t$. It then observes $g_t$, with $\lVert g_t\rVert\le H_t$. The horizon bound $T$ is known. Only the $N\le T$ scored rounds have assumptions on the data.

- [The learner](VarCapBase.lean) starts projected-gradient accounts at eligible rates and transfers an account's weight to the seed when it retires. The [weight proof](VarCapBaseWeights.lean) uses eligibility for accounts with positive weight. The [movement proof](VarCapMotion.lean) pays for the change in the actual mixture, including retirements and new accounts.
- [The comparison proof](VarCapCompare.lean) tracks the account born at the start of the interval through its final weight update. [Rate selection](VarCapTune.lean) and [the local maximum](VarCapInterval.lean) give $A_J=\max_{t\in J}(H_t+\mu_{t+1})$ and $V_J=\sum_{t\in J}(\lVert g_t\rVert^2+\mu_{t+1}\lVert g_t\rVert)$. The energy uses the gradients actually observed.
- [The final theorem](SharpLemmaB1.lean) bounds the sum of linear regret and outgoing movement charges by $17000(LA_J+\sqrt{LV_J}+1)$, simultaneously for all nonempty intervals and fixed feasible comparators. Lean also proves $1\le L\le (150/\log 2)(1+\log(2T))$. The proof chooses explicit dyadic rates and a smaller initial account weight than the one displayed in Appendix B.
- [The finite-round protocol](VarCapProtocol.lean) includes the price of the last move, even when it is positive. The terminal prediction is the updated mixture, with no new accounts or retirements. The proof of causality allows caps and outgoing prices through the current round and gradients from strictly earlier rounds. [Runs that end at different times](VarCapStopping.lean) make the same decision on each common round given the same announcements and past gradients.

## Euclidean fee notice (Corollary G.1)

At round $t$, the learner knows the fee for leaving its current decision and the gradients from strictly earlier rounds. Lean numbers the rounds $0,\ldots,N$, so the horizon in the paper is $N+1$. A scoring window is the closed interval $[a,b]$. It includes losses on $a,\ldots,b$ and fees for moves entering $a+1,\ldots,b$. A singleton has zero internal fee maximum and zero energy.

| Step | What Lean checks |
| --- | --- |
| Information and feedback | [`one_fee_notice`, `interval_on_feedback`, `price_notice`](SharpNoticeG1.lean) use a single policy fixed before choosing the fees, losses, comparator, or scoring window. The [recursive trace](SharpNoticeOracle.lean) queries the oracle at each played action. The pathwise statement also allows the observed supporting gradients to be chosen adaptively. |
| Queue and energy | [`threshold_spec`, `queue_sizes`, `gradient_causal`](SharpNoticeQueue.lean) check dyadic rounding, the number waiting at each end of a window, and which observations determine a release. [`delay_comparison`](SharpNoticeQueueTransfer.lean) bounds the effect of using the vectors later. [`internal_energy`](SharpNoticeEnergy.lean) includes vectors released within the window that entered the queue before it began. |
| Outgoing learner | [`outgoing`](SharpNoticeOutgoing.lean) proves the unit-gradient case of Lemma B.1 needed here. The proof builds the projected accounts, updates and transfers their weights, pays for their movement, and selects the comparison rate for each interval. |
| Unbounded fees and original units | [`uncap`](SharpNoticeUncap.lean) proves the bound on both affordable windows and windows containing a fee above the cap. [`original_units`](SharpNoticeUnits.lean) restores the decision diameter $D$ and gradient bound $G$. The final coefficient is independent of dimension. |

The normalized queue rounds the entering fee plus the gradient norm plus $(N+1)^{-2}$ up to the least dyadic power. The proof uses explicit upper bounds for the queue size, a finite grid of account rates, and a small initial account weight. These numerical choices give a universal constant in the displayed bound. The formal statement assumes a known horizon, a nonempty compact convex decision set with positive diameter bound, nonnegative fees, and bounded supporting feedback. Corollary G.1 uses the unit-cap learner throughout its run. The proof of Lemma B.1 above also covers changing caps.

The [earlier all-interval version of the proof](https://github.com/lixuanze/csc2421-individual-project/tree/4762a3e973bbdb685d8d3273a6dee89cbbe2596a/verification/sharp) is available at its original commit.
