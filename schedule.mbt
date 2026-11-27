///|
#derive(Debug)
pub(all) enum InstanceError {
  NonPositiveDeadline(Int32)
  DensityAboveOne
  CalendarTooLarge
}

///|
/// Carries the rejection reason from the verified deadline validator.
pub(all) suberror InvalidInstance {
  InvalidInstance(InstanceError)
}

///|
struct Instance {
  scale : @natural.Nat
  deadlines : FixedArray[Int32]
}

///|
/// Validate the original deadlines before clipping them to the calendar horizon.
pub fn Instance::from_deadlines(
  deadlines : FixedArray[@natural.Nat],
) -> Instance raise InvalidInstance {
  let m = @ops.new_meter()
  match validate_deadlines(deadlines, m, m[0]) {
    Accepted(instance) => instance
    Rejected(reason) => raise InvalidInstance(reason)
  }
}

///|
priv enum Validation {
  Accepted(Instance)
  Rejected(InstanceError)
}

///|
fn validate_deadlines(
  deadlines : FixedArray[@natural.Nat],
  m : @ops.Meter,
  before : @natural.Nat,
) -> Validation where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 23 * deadlines.length() + 20
  },
  proof_ensure: result => classifies_input(deadlines, result),
  proof_ensure: result => {
    deadlines.length() <= 1073741823 &&
    @density.positive_prefix(deadlines, deadlines.length()) &&
    @density.classifies_density(deadlines, true) →
    accepted_input(result)
  },
} {
  let n = @ops.length_nat(m, deadlines, m[0])
  // The bucket table also needs an entry for day zero.
  if @ops.gt(m, n, 1073741823, m[0]) {
    Rejected(CalendarTooLarge)
  } else {
    let horizon = @ops.mul(m, n, 2, m[0])
    proof_assert n == deadlines.length() && 0 <= horizon && horizon == 2 * n
    let keys = @ops.make(m, n, 0, m[0])
    let first_zero = @density.clip_deadlines(deadlines, keys, horizon, m, m[0])
    if @ops.eq(m, first_zero, n, m[0]) {
      proof_assert first_zero == n
      proof_assert @density.validated_prefix(deadlines, keys, horizon, n)
      proof_assert @density.positive_prefix(deadlines, n)
      let scale = @density.common_denominator(deadlines, m, m[0])
      proof_assert @density.validated_prefix(
        deadlines,
        keys,
        2 * deadlines.length(),
        deadlines.length(),
      )
      if @density.fits_at_scale(deadlines, keys, scale, m, m[0]) {
        proof_assert @density.admissible_keys(keys, @natural.value(scale))
        proof_assert @density.classifies_density(deadlines, true)
        proof_assert @density.validated_prefix(deadlines, keys, horizon, n)
        proof_assert @density.valid_instance(
          deadlines,
          keys,
          @natural.value(scale),
        )
        accept_instance(deadlines, keys, scale)
      } else {
        Rejected(DensityAboveOne)
      }
    } else {
      proof_assert 0 <= first_zero && first_zero < deadlines.length()
      proof_assert @natural.value(deadlines[first_zero]) == 0
      proof_assert @density.positive_prefix(deadlines, first_zero)
      Rejected(NonPositiveDeadline(first_zero))
    }
  }
}

///|
fn accept_instance(
  raw : FixedArray[@natural.Nat],
  keys : FixedArray[Int32],
  scale : @natural.Nat,
) -> Validation where {
  proof_require: @density.valid_instance(raw, keys, @natural.value(scale)),
  proof_ensure: outcome => classifies_input(raw, outcome),
  proof_ensure: outcome => accepted_input(outcome),
} {
  Accepted({ deadlines: keys, scale, })
}

///|
/// Days are one-based and job IDs are zero-based input positions.
pub fn schedule(
  instance : Instance,
) -> FixedArray[Int32] where {
  proof_require: @density.admissible_keys(
    instance.deadlines,
    @natural.value(instance.scale),
  ),
  proof_ensure: result => @edf.legal_calendar(instance.deadlines, result),
  proof_ensure: result => meets_original_inputs(instance, result),
} {
  let m = @ops.new_meter()
  let word = construct_calendar(instance, m, m[0])
  proof_assert @edf.legal_calendar(instance.deadlines, word)
  proof_assert ∀ raw : FixedArray[@natural.Nat],
    restores_calendar(raw, instance, word)
  proof_assert meets_original_inputs(instance, word)
  word
}

///|
fn construct_calendar(
  instance : Instance,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _word => {
    @ops.spent(m) <=
    @natural.value(before) + 800 * instance.deadlines.length() + 256
  },
  proof_require: @density.admissible_keys(
    instance.deadlines,
    @natural.value(instance.scale),
  ),
  proof_ensure: result => @edf.legal_calendar(instance.deadlines, result),
} {
  let keys = instance.deadlines
  proof_assert keys.length() <= 1073741823
  let order = @eligibility.sort_jobs(keys, instance.scale, m, m[0])
  proof_assert order.length() == keys.length()
  proof_assert @runs.eligible_prefix(keys, order, order.length())
  proof_assert @ops.spent(m) <= @natural.value(before) + 64 * keys.length() + 26
  let core = @runs.peel_tail(keys, order, m, m[0])
  proof_assert core <= keys.length() && core <= 1073741823
  proof_assert @ops.spent(m) <= @natural.value(before) + 76 * keys.length() + 28
  proof_assert @reservation.eligible_prefix(keys, order, core)
  let rows = @reservation.reserve_rows(keys, order, core, m, m[0])
  proof_assert rows.length() == core
  proof_assert @ops.spent(m) <= @natural.value(before) + 90 * keys.length() + 32
  proof_assert @eligibility.prefix_weight(
      keys,
      order,
      @natural.value(instance.scale),
      core,
    ) <=
    @natural.value(instance.scale)
  proof_assert @runs.reserved_suffix(keys, order, rows, 0, core)
  proof_assert @runs.canonical_suffix(keys, order, rows, 0)
  proof_assert @runs.planning_input(
    keys,
    order,
    rows,
    @natural.value(instance.scale),
  )
  let row_jobs = @allocate.assign_rows(
    keys,
    order,
    rows,
    instance.scale,
    m,
    m[0],
  )
  proof_assert @ops.spent(m) <=
    @natural.value(before) + 250 * keys.length() + 132
  let skeleton = build_skeleton(keys, order, rows, row_jobs, m, m[0])
  proof_assert skeleton.length() == 2 * keys.length()
  proof_assert @ops.spent(m) <=
    @natural.value(before) + 290 * keys.length() + 148
  proof_assert @edf.enough_slots(keys, skeleton, rows)
  let word = @edf.complete(keys, skeleton, rows, m, m[0])
  proof_assert @ops.spent(m) <=
    @natural.value(before) + 438 * keys.length() + 212
  proof_assert @edf.legal_calendar(keys, word)
  word
}

///|
/// Arithmetic operations used from raw deadlines through validation and scheduling.
pub enum ScheduleRun {
  Scheduled(FixedArray[Int32], @natural.Nat)
  Failed(InstanceError, @natural.Nat)
}

///|
/// Run the same validator and constructor as the two-stage API, with a shared counter.
pub fn schedule_with_cost(
  deadlines : FixedArray[@natural.Nat],
) -> ScheduleRun where {
  proof_ensure: result => checked_run(deadlines, result),
  proof_ensure: result => @work.bounded(deadlines.length(), run_cost(result)),
} {
  let m = @ops.new_meter()
  proof_assert @ops.spent(m) == 0
  let outcome = validate_deadlines(deadlines, m, m[0])
  proof_assert @ops.spent(m) <= 23 * deadlines.length() + 20
  match outcome {
    Accepted(instance) => {
      proof_assert @density.valid_instance(
        deadlines,
        instance.deadlines,
        @natural.value(instance.scale),
      )
      proof_assert @density.validated_prefix(
        deadlines,
        instance.deadlines,
        2 * deadlines.length(),
        deadlines.length(),
      )
      proof_assert @density.positive_prefix(deadlines, deadlines.length())
      proof_assert @density.classifies_density(deadlines, true)
      proof_assert admissible_input(deadlines)
      proof_assert instance.deadlines.length() == deadlines.length()
      let after_validation = m[0]
      proof_assert @natural.value(after_validation) <=
        23 * deadlines.length() + 20
      let word = construct_calendar(instance, m, after_validation)
      proof_assert @ops.spent(m) <=
        @natural.value(after_validation) + 800 * deadlines.length() + 256
      proof_assert @edf.legal_calendar(instance.deadlines, word)
      proof_assert restores_calendar(deadlines, instance, word)
      proof_assert @original.legal_for_input(deadlines, word)
      let cost = @ops.read(m)
      proof_assert @natural.value(cost) == @ops.spent(m)
      proof_assert @natural.value(cost) <=
        23 * deadlines.length() + 20 + (800 * deadlines.length() + 256)
      proof_assert @natural.value(cost) <= 823 * deadlines.length() + 276
      proof_assert 823 * deadlines.length() + 276 <=
        1024 * deadlines.length() + 512
      proof_assert @natural.value(cost) <= 1024 * deadlines.length() + 512
      proof_assert within_run_budget(deadlines.length(), cost)
      proof_assert @work.bounded(deadlines.length(), @natural.value(cost))
      Scheduled(word, cost)
    }
    Rejected(reason) => {
      proof_assert classifies_input(deadlines, Rejected(reason))
      proof_assert excludes_admissible(deadlines, reason)
      proof_assert admissible_input(deadlines) == false
      let cost = @ops.read(m)
      proof_assert @natural.value(cost) <= 23 * deadlines.length() + 20
      proof_assert 23 * deadlines.length() + 20 <=
        1024 * deadlines.length() + 512
      proof_assert @natural.value(cost) <= 1024 * deadlines.length() + 512
      proof_assert within_run_budget(deadlines.length(), cost)
      proof_assert @work.bounded(deadlines.length(), @natural.value(cost))
      Failed(reason, cost)
    }
  }
}
