///|
pub fn assign_rows(
  keys : FixedArray[Int32],
  order : FixedArray[Int32],
  rows : FixedArray[Int32],
  scale : @natural.Nat,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(meter) <= @natural.value(before) + 160 * rows.length() + 100
  },
  proof_require: @runs.planning_input(keys, order, rows, @natural.value(scale)),
  proof_require: @runs.late_enough(keys, order, rows.length()),
  proof_ensure: result => @skeleton.layout_input(keys, order, rows, result),
  proof_ensure: result => @budget.enough_capacity(keys, result, rows),
} {
  proof_assert rows.length() <= keys.length() && keys.length() <= 1073741823
  let core = @ops.length(meter, rows, before)
  proof_assert core == rows.length() && core <= 1073741823
  proof_assert @order.positions(keys, order)
  proof_assert rows.length() <= order.length()
  proof_assert @runs.reserved_suffix(keys, order, rows, 0, core)
  let block = @runs.find_heavy_block(rows, meter, meter[0])
  proof_assert @ops.spent(meter) <= @natural.value(before) + 16 * core + 17
  let start = block.start
  let stop = block.stop
  proof_assert 0 <= start && start <= stop && stop <= core
  proof_assert @runs.unique_choice(rows, start, stop)
  let row_jobs = @scatter.copy_jobs(order, core, start, stop, meter, meter[0])
  proof_assert @ops.spent(meter) <= @natural.value(before) + 32 * core + 33
  if @ops.lt(meter, start, stop, meter[0]) {
    proof_assert stop - start <= core && stop <= 1073741823
    proof_assert @runs.maximal_run(rows, start, stop)
    proof_assert stop <= order.length()
    proof_assert @layout.valid_job_prefix(keys, order, stop)
    proof_assert @scatter.valid_indices(keys, order, stop)
    let ds = copy_run_deadlines(
      keys,
      order,
      rows,
      scale,
      start,
      stop,
      meter,
      meter[0],
    )
    proof_assert ds.length() == stop - start
    proof_assert @ops.spent(meter) <= @natural.value(before) + 52 * core + 50
    proof_assert 0 <= stop - 1 && stop - 1 < rows.length()
    @runs.establish_reserved_end(keys, order, rows, stop)
    proof_assert 2 * rows.length() <= 2147483646
    let before_rank = meter[0]
    proof_assert @natural.value(before_rank) == @ops.spent(meter)
    proof_assert @natural.value(before_rank) <=
      @natural.value(before) + 52 * core + 50
    let assignment = rank_run(ds, rows, scale, stop, meter, before_rank)
    proof_assert ds.length() <= core
    proof_assert @ops.spent(meter) <=
      @natural.value(before_rank) + 64 * ds.length() + 35
    let before_scatter = meter[0]
    proof_assert @natural.value(before_scatter) == @ops.spent(meter)
    prove_ranking_cost(before, before_rank, before_scatter, ds, core)
    scatter_assignment(
      keys, order, rows, row_jobs, ds, assignment, scale, start, stop, meter, before_scatter,
    )
    proof_assert @ops.spent(meter) <=
      @natural.value(before_scatter) + 24 * (stop - start) + 16
    proof_assert 1 <= core && stop - start <= core
    proof_assert @ops.spent(meter) <= @natural.value(before) + 140 * core + 101
    proof_assert 140 * core + 101 <= 160 * core + 100
    proof_assert @ops.spent(meter) <= @natural.value(before) + 160 * core + 100
    proof_assert core == rows.length()
    proof_assert @ops.spent(meter) <=
      @natural.value(before) + 160 * rows.length() + 100
  } else {
    proof_assert @ops.spent(meter) <= @natural.value(before) + 32 * core + 34
    proof_assert start == stop
    proof_assert @runs.found_run(rows, start, stop)
    proof_assert start == 0 && stop == 0
    proof_assert @natural.value(scale) > 0
    proof_assert @budget.heavy_share(
      keys,
      row_jobs,
      rows,
      order,
      @natural.value(scale),
      0,
      0,
    )
    proof_assert @layout.identity_slice(row_jobs, order, core)
    proof_assert row_jobs.length() == core
    proof_assert @layout.original_layout(keys, order, rows, row_jobs)
  }
  proof_assert @layout.same_outside(row_jobs, order, start, stop)
  proof_assert @budget.heavy_share(
    keys,
    row_jobs,
    rows,
    order,
    @natural.value(scale),
    start,
    stop,
  )
  proof_assert @budget.funded_layout(
    keys,
    row_jobs,
    rows,
    order,
    @natural.value(scale),
    start,
    stop,
  )
  proof_assert @layout.ready_for_calendar(
    keys,
    order,
    rows,
    row_jobs,
    @natural.value(scale),
  )
  proof_assert @skeleton.layout_input(keys, order, rows, row_jobs)
  proof_assert @budget.enough_capacity(keys, row_jobs, rows)
  row_jobs
}

///|
/// Copy the chosen consecutive run and expose its normalized heavy-block input.
fn copy_run_deadlines(
  keys : FixedArray[Int32],
  order : FixedArray[Int32],
  rows : FixedArray[Int32],
  scale : @natural.Nat,
  start : Int32,
  stop : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: @runs.planning_input(keys, order, rows, @natural.value(scale)),
  proof_require: @runs.maximal_run(rows, start, stop),
  proof_require: @scatter.valid_indices(keys, order, stop),
  proof_require: 0 <= start &&
  start < stop &&
  stop <= order.length() &&
  stop <= 2147483647,
  proof_ensure: _result => {
    @ops.spent(meter) <= @natural.value(before) + 20 * (stop - start) + 16
  },
  proof_ensure: ds => {
    @layout.admitted_slice(
      keys,
      order,
      rows,
      ds,
      @natural.value(scale),
      start,
      stop,
    )
  },
  proof_ensure: ds => ds.length() == stop - start,
  proof_ensure: ds => @layout.copies_slice(keys, order, ds, start, stop - start),
  proof_ensure: ds => {
    @heavy.admissible(ds, rows[stop - 1], @natural.value(scale))
  },
} {
  let ds = @scatter.copy_deadlines(keys, order, start, stop, meter, before)
  proof_assert ds.length() == stop - start
  proof_assert @scatter.copies_slice(keys, order, ds, start, ds.length())
  proof_assert @layout.copies_slice(keys, order, ds, start, ds.length())
  proof_assert @layout.admitted_slice(
    keys,
    order,
    rows,
    ds,
    @natural.value(scale),
    start,
    stop,
  )
  proof_assert @heavy.admissible(ds, rows[stop - 1], @natural.value(scale))
  ds
}

///|
/// Rank each job against the last day of its consecutive run.
fn rank_run(
  ds : FixedArray[Int32],
  rows : FixedArray[Int32],
  scale : @natural.Nat,
  stop : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> @heavy.Assignment where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: 0 < stop && stop <= rows.length() && stop <= 2147483647,
  proof_require: rows[stop - 1] <= 2147483647,
  proof_require: @heavy.admissible(ds, rows[stop - 1], @natural.value(scale)),
  proof_ensure: a => {
    @layout.ranked_assignment(ds, rows[stop - 1], @natural.value(scale), a)
  },
  proof_ensure: a => {
    @heavy.assignment_valid(ds, rows[stop - 1], @natural.value(scale), a)
  },
  proof_ensure: a => @layout.rank_table(a.ranks),
  proof_ensure: _result => {
    @ops.spent(meter) <= @natural.value(before) + 64 * ds.length() + 35
  },
} {
  let last_index = @ops.sub(meter, stop, 1, before)
  let last = @ops.get(meter, rows, last_index, meter[0])
  proof_assert last == rows[stop - 1]
  let a = @heavy.assign_block({ deadlines: ds, last, scale, }, meter, meter[0])
  proof_assert @heavy.assignment_valid(ds, last, @natural.value(scale), a)
  proof_assert @heavy.assignment_valid(
    ds,
    rows[stop - 1],
    @natural.value(scale),
    a,
  )
  proof_assert @layout.ranked_assignment(
    ds,
    rows[stop - 1],
    @natural.value(scale),
    a,
  )
  a
}

///|
/// Scatter the ranked jobs into their reserved rows.
fn scatter_assignment(
  keys : FixedArray[Int32],
  order : FixedArray[Int32],
  rows : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  ds : FixedArray[Int32],
  a : @heavy.Assignment,
  scale : @natural.Nat,
  lo : Int32,
  hi : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: @runs.planning_input(keys, order, rows, @natural.value(scale)),
  proof_require: @runs.maximal_run(rows, lo, hi),
  proof_require: ds.length() == hi - lo,
  proof_require: @layout.admitted_slice(
    keys,
    order,
    rows,
    ds,
    @natural.value(scale),
    lo,
    hi,
  ),
  proof_require: @layout.ranked_assignment(
    ds,
    rows[hi - 1],
    @natural.value(scale),
    a,
  ),
  proof_require: @layout.same_outside(row_jobs, order, lo, hi),
  proof_require: row_jobs.length() == rows.length(),
  proof_ensure: @layout.same_outside(row_jobs, order, lo, hi),
  proof_ensure: @skeleton.eligible_layout(keys, rows, row_jobs),
  proof_ensure: @skeleton.row_permutation(order, row_jobs),
  proof_ensure: @budget.heavy_share(
    keys,
    row_jobs,
    rows,
    order,
    @natural.value(scale),
    lo,
    hi,
  ),
  proof_ensure: @ops.spent(meter) <=
  @natural.value(before) + 24 * (hi - lo) + 16,
} {
  proof_assert @order.positions(keys, order)
  proof_assert rows.length() <= keys.length() && keys.length() <= 1073741823
  proof_assert hi <= rows.length() && row_jobs.length() <= order.length()
  proof_assert @heavy.assignment_valid(
    ds,
    rows[hi - 1],
    @natural.value(scale),
    a,
  )
  proof_assert a.ranks.length() == ds.length()
  proof_assert a.ranks.length() == hi - lo
  @scatter.scatter_rows(row_jobs, order, a.ranks, lo, hi, meter, before)
  proof_assert @layout.relocated(order, row_jobs, a.ranks, lo)
  proof_assert @layout.scattered(row_jobs, order, a.ranks, lo, hi - lo)
  proof_assert @layout.eligible_scatter(
    keys,
    order,
    rows,
    row_jobs,
    ds,
    @natural.value(scale),
    lo,
    hi,
    a,
  )
  proof_assert @share.scatter_funded(
    keys,
    row_jobs,
    rows,
    order,
    ds,
    a,
    @natural.value(scale),
    lo,
    hi,
  )
}

///|
/// Combine the cost of preparing the rows with the cost of ranking this run.
fn prove_ranking_cost(
  before : @natural.Nat,
  before_rank : @natural.Nat,
  before_scatter : @natural.Nat,
  ds : FixedArray[Int32],
  core : Int32,
) -> Unit where {
  proof_require: ds.length() <= core,
  proof_require: @natural.value(before_rank) <=
  @natural.value(before) + 52 * core + 50,
  proof_require: @natural.value(before_scatter) <=
  @natural.value(before_rank) + 64 * ds.length() + 35,
  proof_ensure: @natural.value(before_scatter) <=
  @natural.value(before) + 116 * core + 85,
} {
  proof_assert 64 * ds.length() <= 64 * core
}
