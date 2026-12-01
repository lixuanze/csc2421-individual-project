# Theorem 4.1 in Lean

The final declaration is `CSC2421.SharpTheorem41.sharp_fifth_root`. Its two conclusions, `Achieves` and `Forces`, use the same definition of fresh-start regret. [Statement and proof](SharpTheorem41.lean)

## Run the proof

Use Git, Bash, Python 3, and [Elan](https://github.com/leanprover/elan) with its `lean` and `lake` shims on your path. The dyadic learner uses complete aligned intervals in each bin and parity subsequence of Algorithm 3. The release includes the full proof of Theorem 4.1, operation-count lemmas for its expert updates, and supporting lemmas for the Euclidean price-notice result in Appendix G.

The proof uses Lean **4.19.0** and mathlib **v4.19.0**, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Start in the project repository at the revision linked from Appendix E.

```sh
mathlib_dir="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
git -C "$mathlib_dir" checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
elan toolchain install leanprover/lean4:v4.19.0
(cd "$mathlib_dir" && lake exe cache get)
bash verification/sharp/check-sharp.sh "$mathlib_dir"
```

For a prepared checkout of the same mathlib revision, run just the final command with its path. The script builds all project dependencies of the theorem in a fresh temporary directory, treats warnings as errors, and asks Lean for the transitive axioms of each public theorem in the `Sharp*` modules. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. A successful run exits with status zero and ends with

```text
PASS: 40 modules; 173 public supplement theorems.
```

## From the paper to Lean

In the table, each declaration belongs to the `CSC2421` namespace. A paper interval $[s,e]$ corresponds to the zero-based, half-open interval `[a,b)` with `a = s-1` and `b = e`.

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

## Euclidean price notice (Corollary G.1)

[`SharpVectorNotice`](SharpVectorNotice.lean) proves three parts of the argument. `delayed_vectors` bounds the cost of delaying vector feedback given the stated queue occupancy and fee bounds. `movement_prefix` proves that the capped auxiliary trajectory pays for each actual move made after a hold. `cheap_window` uses supporting gradients at the decisions actually played and bounds the loss and movement discrepancy on a window with no internal fee above the cap. Appendix G derives the queue and energy estimates, applies the Euclidean auxiliary learner, and combines these statements into the corollary. The end-to-end Lean declaration above covers Theorem 4.1.

The [earlier all-interval version of the proof](https://github.com/lixuanze/csc2421-individual-project/tree/4762a3e973bbdb685d8d3273a6dee89cbbe2596a/verification/sharp) is available at its original commit.
