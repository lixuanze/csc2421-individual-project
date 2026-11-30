#!/usr/bin/env bash
set -euo pipefail

proof_directory="$(cd -- "$(dirname -- "$0")" && pwd)"
mathlib_directory="$(cd -- "${1:?Usage: bash check.sh /path/to/mathlib4}" && pwd)"
proof_build="$(mktemp -d "${TMPDIR:-/tmp}/movement-regret-proof-check.XXXXXX")"
trap 'rm -rf -- "$proof_build"' EXIT

cd -- "$mathlib_directory"
lake env lean --version

for module in LowerBound AnnouncedInterval MemoryAccounting Grouping Separation RoutedRegret \
  GatedProdMovement DelayedMovement ExposureTransfer OutgoingTuning OutgoingMovement \
  DelaySchedule LocalMovementTheorem ConcreteLocalMovement PriceContraction WindowAccounts \
  MovementBudgets CappedOutgoing IntervalMovement ExposureTheorem MemoryPolicy IntervalMemory \
  ScheduleMinimax SchedulePathBudget PriceTiming VariableOutgoing SimultaneousPartition \
  SimultaneousInterpolation SimultaneousGroups SimultaneousVector SimultaneousAssembly \
  SimultaneousScalarGroups SimultaneousScheduleSensitive; do
  lake env bash -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    exec lean -DwarningAsError=true -R "$2" -o "$1/$3.olean" "$2/$3.lean"
  ' _ "$proof_build" "$proof_directory" "$module"
done

cat > "$proof_build/Audit.lean" <<'LEAN'
import LowerBound
import AnnouncedInterval
import RoutedRegret
import Separation
import DelayedMovement
import IntervalMemory
import ScheduleMinimax
import SchedulePathBudget
import PriceTiming
import VariableOutgoing
import SimultaneousPartition
import SimultaneousInterpolation
import SimultaneousGroups
import SimultaneousVector
import SimultaneousAssembly
import SimultaneousScalarGroups
import SimultaneousScheduleSensitive

#print axioms MovementRegret.VariableOutgoing.variable_outgoing
#print axioms MovementRegret.SimultaneousPartition.incoming_price_ge_of_not_cut
#print axioms MovementRegret.SimultaneousPartition.outgoing_price_le_light_cap
#print axioms MovementRegret.SimultaneousInterpolation.action_causal
#print axioms MovementRegret.SimultaneousInterpolation.action_edge_cost_le
#print axioms MovementRegret.SimultaneousInterpolation.original_group_regret_le
#print axioms MovementRegret.SimultaneousGroups.fragment_suffix_covers
#print axioms MovementRegret.SimultaneousGroups.group_cost_of_outgoing
#print axioms MovementRegret.SimultaneousVector.projected_step
#print axioms MovementRegret.SimultaneousVector.reweight_le
#print axioms MovementRegret.SimultaneousVector.base_drift_le
#print axioms MovementRegret.SimultaneousVector.staged_movement_paid
#print axioms MovementRegret.SimultaneousAssembly.interval_score_le
#print axioms MovementRegret.SimultaneousAssembly.logarithmic_interval_score
#print axioms MovementRegret.SimultaneousScalarGroups.scalar_group_guarantee
#print axioms MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_causal
#print axioms MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_feasible
#print axioms MovementRegret.SimultaneousScalarGroups.simultaneous_scalar_edge_cap
#print axioms MovementRegret.SimultaneousScheduleSensitive.expensive_count_le
#print axioms MovementRegret.SimultaneousScheduleSensitive.boundary_debit_le
#print axioms MovementRegret.SimultaneousScheduleSensitive.cutoff_candidates_reduce
#print axioms MovementRegret.SimultaneousScheduleSensitive.outgoing_cutoff_interval_score_le
#print axioms MovementRegret.SimultaneousScheduleSensitive.tuned_candidate_factor
#print axioms MovementRegret.SimultaneousScheduleSensitive.constant_price_fallback
#print axioms MovementRegret.ScheduleMinimax.signed_loss_freezing
#print axioms MovementRegret.ScheduleMinimax.forward_budget
#print axioms MovementRegret.ScheduleMinimax.signAverage_abs_lower
#print axioms MovementRegret.SchedulePathBudget.total_charge_le
#print axioms MovementRegret.SchedulePathBudget.threshold_le_split
#print axioms MovementRegret.PriceTiming.simultaneous_factor
#print axioms MovementRegret.PriceTiming.lock_preserves_action
#print axioms MovementRegret.PriceTiming.successful_block
#print axioms MovementRegret.PriceTiming.clipped_total_movement
#print axioms MovementRegret.PriceTiming.clipped_low_interval_cost
#print axioms MovementRegret.LowerBound.regret_tradeoff
#print axioms MovementRegret.LowerBound.no_proposed_rate
#print axioms MovementRegret.grouped_regret_with_cuts
#print axioms MovementRegret.Separation.separated_tail_sum
#print axioms MovementRegret.Separation.shared_retained_sum
#print axioms MovementRegret.Separation.new_expressions_upper
#print axioms MovementRegret.DelayedMovement.earliestRelease_rule
#print axioms MovementRegret.DelayedMovement.pending_threshold_lt
#print axioms MovementRegret.DelayedMovement.pending_card_le
#print axioms MovementRegret.DelayedMovement.lag_cost_le
#print axioms MovementRegret.DelayedMovement.sum_batches_eq_delivered
#print axioms MovementRegret.DelayedMovement.delay_comparison
#print axioms MovementRegret.DelayedMovement.delay_energy_le
#print axioms MovementRegret.DelayedMovement.delay_internal_energy_le
#print axioms MovementRegret.LocalMovement.scalar_interval_local_movement
#print axioms MovementRegret.exposure_only_memory
LEAN

lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  exec lean -DwarningAsError=true "$1/Audit.lean"
' _ "$proof_build"
