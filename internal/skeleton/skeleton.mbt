///|
pub fn build(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 40 * jobs.length() + 16
  },
  proof_require: layout_input(keys, jobs, rows, row_jobs),
  proof_require: sufficient(keys, row_jobs, rows),
  proof_ensure: result => @edf.enough_slots(keys, result, rows),
  proof_ensure: result => @edf.prepared(keys, result, rows),
  proof_ensure: result => same_reservations(result, rows, row_jobs),
  proof_ensure: result => counts_slots(result, rows),
} {
  let result = fill(jobs, rows, row_jobs, m, m[0])
  proof_assert layout_complete(keys, jobs, rows, row_jobs, result)
  proof_assert @edf.prepared(keys, result, rows)
  proof_assert same_reservations(result, rows, row_jobs)
  proof_assert counts_slots(result, rows)
  proof_assert @edf.enough_slots(keys, result, rows)
  result
}

///|
fn fill(
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_require: jobs.length() <= 1073741823,
  proof_require: rows.length() <= jobs.length(),
  proof_require: row_jobs.length() == rows.length(),
  proof_require: increasing_rows(rows),
  proof_ensure: result => result.length() == 2 * jobs.length(),
  proof_ensure: result => emitted(jobs, rows, row_jobs, result, result.length()),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 40 * jobs.length() + 16
  },
} {
  let core = @ops.length(m, rows, m[0])
  let count = @ops.length(m, jobs, m[0])
  let size = @ops.mul(m, 2, count, m[0])
  let result = @ops.make(m, size, -1, m[0])
  let limit = @ops.length(m, result, m[0])
  @ops.tick(m, m[0]) // Final range check.
  proof_assert boundary(rows, 0, 0)
  proof_assert reserved_before(rows, 0) == 0
  for day in 0..<limit; r = 0 {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let reserved = is_reserved(rows, core, r, day, m, m[0])
    let job = job_for_day(jobs, rows, row_jobs, core, r, day, reserved, m, m[0])
    @ops.charge(m, 2, m[0]) // Checked store.
    result[day] = job
    proof_assert emitted(jobs, rows, row_jobs, result, day)
    proof_assert result[day] == skeleton_id(jobs, rows, row_jobs, day)
    proof_assert emitted(jobs, rows, row_jobs, result, day + 1)
    if reserved {
      continue @ops.add(m, r, 1, m[0])
    } else {
      continue r
    }
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) + 2 * jobs.length() + 6 + 15 * day,
    proof_invariant: 0 <= day && day <= result.length(),
    proof_invariant: emitted(jobs, rows, row_jobs, result, day),
    proof_invariant: r == reserved_before(rows, day),
    proof_invariant: 0 <= r && r <= core,
  }
  result
}

///|
fn is_reserved(
  rows : FixedArray[Int32],
  core : Int32,
  r : Int32,
  day : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_require: 0 <= day && day < 2147483647,
  proof_require: 0 <= r && r <= core,
  proof_require: core == rows.length(),
  proof_require: r == reserved_before(rows, day),
  proof_ensure: result => result == reserved_now(rows, day),
  proof_ensure: result => result → r < core,
  proof_ensure: _result => @ops.spent(m) <= @natural.value(before) + 5,
} {
  if @ops.lt(m, r, core, m[0]) {
    let row = @ops.get(m, rows, r, m[0])
    let date = @ops.add(m, day, 1, m[0])
    @ops.eq(m, row, date, m[0])
  } else {
    false
  }
}

///|
fn job_for_day(
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  core : Int32,
  r : Int32,
  day : Int32,
  reserved : Bool,
  m : @ops.Meter,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_require: core == rows.length() && core == row_jobs.length(),
  proof_require: 0 <= core && core <= 1073741823,
  proof_require: 0 <= day && day < 2 * jobs.length(),
  proof_require: day < 2147483647,
  proof_require: 0 <= r && r <= core,
  proof_require: r == reserved_before(rows, day),
  proof_require: reserved == reserved_now(rows, day),
  proof_require: reserved → r < core,
  proof_ensure: result => result == skeleton_id(jobs, rows, row_jobs, day),
  proof_ensure: _result => @ops.spent(m) <= @natural.value(before) + 5,
} {
  if reserved {
    @ops.get(m, row_jobs, r, m[0])
  } else {
    let end_core = @ops.mul(m, 2, core, m[0])
    if @ops.ge(m, day, end_core, m[0]) {
      let index = @ops.div(m, day, 2, m[0])
      @ops.get(m, jobs, index, m[0])
    } else {
      -1
    }
  }
}
