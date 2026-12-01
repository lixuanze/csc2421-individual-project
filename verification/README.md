# Lean artifact for Minimax Regret for Online Convex Optimization with Time-Varying Movement Costs

The full proof of the sharp Theorem 4.1 for Algorithm 3 has its own [source, build command, and theorem map](sharp/README.md). The 33-module check below covers the earlier results, including the logarithmic fifth-root bound for Algorithm 2.

## Fresh setup and verification

The artifact uses Lean **4.19.0** and the mathlib **v4.19.0** tag at commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Install [Elan](https://github.com/leanprover/elan)
and have its `lean` and `lake` shims, Git, and Bash on `PATH`.

From the repository root, run

```sh
artifact_dir="$PWD/verification"
mathlib_dir="$(mktemp -d "${TMPDIR:-/tmp}/movement-mathlib.XXXXXX")/mathlib4"
git clone --depth 1 --branch v4.19.0 \
  https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
git -C "$mathlib_dir" checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
elan toolchain install leanprover/lean4:v4.19.0
(cd "$mathlib_dir" && lake exe cache get)
bash "$artifact_dir/check.sh" "$mathlib_dir"
```

For an existing checkout at the same revision with its compiled dependencies,
run `bash verification/check.sh /path/to/mathlib4` from the repository root. If the native
cache executable fails to launch after building its modules, run
`lake env lean --run Cache/Main.lean get` from the pinned mathlib checkout.

[`check.sh`](check.sh) prints the Lean version, builds all 33 source modules in
a temporary directory with warnings treated as errors, and prints the axiom
audit. A successful run exits with status zero. The audited declarations have
axiom dependencies drawn from `propext`, `Classical.choice`, and `Quot.sound`.

## Theorem-to-declaration map

The fully qualified names below are printed by the final audit in `check.sh`
or by `#print axioms` in a module as it builds. The map identifies the finite
estimates and policy constructions checked by Lean and the steps supplied by
the paper's proofs.

### Theorem 3.1 (`thm:fixed`), fixed comparator

[`ScheduleMinimax.lean`](ScheduleMinimax.lean) supplies these estimates.

- `MovementRegret.ScheduleMinimax.forward_suffix_covered` and
  `MovementRegret.ScheduleMinimax.forward_suffix_square` check the price condition and
  squared length of the retained half of a forward block.
- `MovementRegret.ScheduleMinimax.signed_loss_freezing` checks the finite loss telescope,
  given the bound on each projected displacement and the price condition on
  each edge.
- `MovementRegret.ScheduleMinimax.forward_budget` checks the adaptive block step-size
  sum, given nonnegative prior cumulative budgets and positive updated budgets.
- `MovementRegret.ScheduleMinimax.signAverage_second`,
  `MovementRegret.ScheduleMinimax.signAverage_fourth`, and
  `MovementRegret.ScheduleMinimax.signAverage_abs_lower` check the moments of the finite
  fair-sign average and its absolute first-moment lower bound.

The paper combines the block estimates with Euclidean projected gradient
updates and joins. It constructs the signed losses and uses their expectation
to select an oblivious loss sequence for the randomized minimax lower bound.

### Theorem 3.2 (`thm:moving`), moving comparator

- `MovementRegret.SchedulePathBudget.total_charge_le` checks the adaptive charge sum
  using the defining equations for positive block thresholds and nonnegative
  block lengths. Its proof includes the threshold monotonicity estimate.
- `MovementRegret.SchedulePathBudget.threshold_le_split` compares the final threshold
  with each subset objective, given the numerical bound from the threshold
  equation and the chosen subset.

The paper proves existence of the thresholds, the projected-gradient telescope
for a moving comparator, and the consecutive grouping of signed blocks that
converts the path budget into a minimax lower bound.

### Earlier simultaneous factor for Algorithm 2

| Component | Audited declarations and scope |
| --- | --- |
| Forward partition and suffixes | `MovementRegret.SimultaneousPartition.incoming_price_ge_of_not_cut` and `MovementRegret.SimultaneousPartition.outgoing_price_le_light_cap` check the price conditions in and between blocks. `MovementRegret.SimultaneousGroups.fragment_suffix_covers` applies the within-block price condition to a retained interval fragment. |
| Interpolation | `MovementRegret.SimultaneousInterpolation.action_causal`, `MovementRegret.SimultaneousInterpolation.action_edge_cost_le`, and `MovementRegret.SimultaneousInterpolation.original_group_regret_le` check causality given a causal target learner, the per-edge cost given a light-edge price cap and bounded target distances, and the complete-group charge given its loss and outgoing-edge data. |
| Variable-cap targets | `MovementRegret.VariableOutgoing.variable_outgoing` constructs a single causal scalar policy for announced round-dependent score caps and outgoing prices within the horizon's explicit bounds. `MovementRegret.SimultaneousGroups.group_cost_of_outgoing` checks the endpoint charges and energy conversion given an outgoing regret bound for the complete groups. |
| Concrete scalar policy | `MovementRegret.SimultaneousScalarGroups.scalar_group_guarantee` supplies the complete-group bound for scalar targets. `MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_causal`, `MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_feasible`, and `MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_edge_cap` check the causality, feasibility, and paid edge cap of the scalar policy built from the concrete partition. |
| Euclidean estimates | `MovementRegret.SimultaneousVector.projected_step`, `MovementRegret.SimultaneousVector.reweight_le`, `MovementRegret.SimultaneousVector.base_drift_le`, and `MovementRegret.SimultaneousVector.staged_movement_paid` check projected steps, mixture displacement, and the movement bound given the numerical estimates for the update stages. |
| Interval accounting and rate | `MovementRegret.SimultaneousAssembly.interval_score_le` takes the finite interval decomposition and component score bounds as hypotheses. `MovementRegret.SimultaneousAssembly.logarithmic_interval_score` checks the logarithmic fifth-root tuning given the resulting three-term score bound. |
| Outgoing-price refinement | [`SimultaneousScheduleSensitive.lean`](SimultaneousScheduleSensitive.lean) checks the actual outgoing-price rule and `MovementRegret.SimultaneousScheduleSensitive.expensive_count_le` bounds the count of expensive exits by the horizon divided by the normalized threshold. `ignored_fragments_le` uses the actual count in the discarded-block estimate, and `boundary_debit_le` checks that at most one truncated block can pay for an exit inside the interval. |
| Refined interval factor and tuning | `MovementRegret.SimultaneousScheduleSensitive.outgoing_cutoff_interval_score_le` sums the three contributions given the group routing and component score hypotheses. `cutoff_candidates_reduce` checks rounding a real threshold down to an observed exit price or zero without changing the discarded set. `tuned_candidate_factor` gives an allowed cutoff and integer group size in `[1,T]` with the fifth-root coefficient. |
| Constant-price branch | `MovementRegret.SimultaneousScheduleSensitive.constant_price_fallback` combines the linear and square-root interval regret bounds to give the square-root-logarithmic factor relative to the constant-price benchmark scale. The paper proves the block-length formula for that benchmark, obtains the two regret bounds from the original-round application of Appendix B, and supplies the comparison between the capped virtual prices and the actual prices. |
| Two-tier lower bound | `MovementRegret.PriceTiming.simultaneous_factor` verifies the factor lower bound using the pair and full-horizon benchmark ceilings and the nonnegative loss gaps and movement bounds as inputs. |

The paper assembles the Euclidean account learner, proves the group score
hypotheses for the retained-block policy on every interval, and compares its
bound with the schedule-specific minimax value. It also derives the pair and full-
horizon benchmark ceilings, chooses a fixed sign from the first-action
distribution, and extends the lower bound to all sufficiently large horizons.

### Theorem 4.2 (`thm:timing`), price notice and interval locality

- `MovementRegret.PriceTiming.lock_preserves_action` checks the triggering action's
  invariance under the specified next-price causality hypothesis.
  `MovementRegret.PriceTiming.successful_block` checks the locked-block regret given the
  triggering action, the cheap-prefix charge, and the movement bounds.
- `MovementRegret.DelayedMovement.earliestRelease_rule`,
  `MovementRegret.DelayedMovement.pending_threshold_lt`,
  `MovementRegret.DelayedMovement.pending_card_le`,
  `MovementRegret.DelayedMovement.lag_cost_le`,
  `MovementRegret.DelayedMovement.sum_batches_eq_delivered`,
  `MovementRegret.DelayedMovement.delay_comparison`,
  `MovementRegret.DelayedMovement.delay_energy_le`, and
  `MovementRegret.DelayedMovement.delay_internal_energy_le` check the release, queue,
  and finite interval transfer estimates.
- `MovementRegret.PriceTiming.clipped_total_movement` and
  `MovementRegret.PriceTiming.clipped_low_interval_cost` check the clipped-shadow
  movement comparison and the boundary charge on intervals with cheap internal
  prices.
- `MovementRegret.LocalMovement.scalar_interval_local_movement` constructs a single
  causal scalar policy and proves its interval-local regret bound for any
  announced finite nonnegative price schedule and bounded scalar scores.

The formal learner uses the full announced schedule for finite window-account
eligibility. The paper constructs a fixed input from expected actions for the
randomized impossibility result and shows that the real-time account updates
can be implemented when \(\lambda_{t+1}\) is known before playing \(x_t\)
and \(\lambda_{t+2}\) arrives with the round-\(t\) feedback.

### Theorem 5.1 (`thm:memory-exposure`), exposure-sensitive regret

`MovementRegret.exposure_only_memory` in [`IntervalMemory.lean`](IntervalMemory.lean)
proves the scalar memory theorem for a known legal memory schedule. It assumes
coordinate-wise Lipschitz losses on the declared windows and convex,
1-Lipschitz diagonals. It constructs a policy that acts using previous losses,
chooses bounded supporting slopes along its realized trajectory, and compares
its worst fixed-comparator regret with the minimum over all cuts plus the
exposed-slope sum on that trajectory.

The Lean cut certificate uses the largest retained coefficient within the
scored interval and energy after its first round. The paper bounds both by
terms of its benchmark, which allows the retained-coefficient maximum to range
over entire pieces meeting the interval. The paper also converts the explicit
Lean logarithmic multipliers to the stated soft-order bound.

The top-level scalar movement and memory declarations use zero-based rounds
and take the last scoring index as `T`. For an `n`-round horizon their scoring
rounds are `0, …, n-1` with `T = n-1`.

## Supporting modules

- [`AnnouncedInterval.lean`](AnnouncedInterval.lean) checks the scalar
  projected-gradient baseline for one announced memory interval, including
  the finite history charges under supporting-slope and coordinate-loss
  bounds.
- [`LowerBound.lean`](LowerBound.lean) supplies
  `MovementRegret.LowerBound.regret_tradeoff` and `MovementRegret.LowerBound.no_proposed_rate`
  for the repeated binary-memory schedule in the paper's appendix.
- [`MemoryAccounting.lean`](MemoryAccounting.lean),
  [`Grouping.lean`](Grouping.lean), and [`RoutedRegret.lean`](RoutedRegret.lean)
  contain the supporting history, pooling, and prescribed-cut arguments.
  `MovementRegret.grouped_regret_with_cuts` takes the per-stream movement-regret
  bound from Jacobsen et al., Theorem 4.2, as an explicit hypothesis.
- [`Separation.lean`](Separation.lean) checks the schedule comparisons for the
  prescribed-cut and pooling analyses. [`GatedProdMovement.lean`](GatedProdMovement.lean),
  [`ExposureTransfer.lean`](ExposureTransfer.lean), and the account, delay,
  and policy modules supply the finite components of the headline declarations.
