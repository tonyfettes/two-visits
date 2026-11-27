///|
fn compute_cutoffs(
  ds : FixedArray[Int32],
  skeleton : FixedArray[Int32],
  rows : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 15 * rows.length() + 8
  },
  proof_require: prepared(ds, skeleton, rows),
  proof_ensure: result => result.length() == rows.length(),
  proof_ensure: result => {
    matches_cuts(ds, skeleton, rows, result, rows.length())
  },
  proof_ensure: result => @order.bounded_keys(result, 2 * rows.length()),
} {
  proof_assert valid_rows(ds, skeleton, rows)
  proof_assert rows.length() <= ds.length() && ds.length() <= 1073741823
  proof_assert 2 * rows.length() <= skeleton.length()
  let count = @ops.length(m, rows, m[0])
  let horizon = @ops.mul(m, 2, count, m[0])
  let size = @ops.length(m, rows, m[0])
  let cuts = @ops.make(m, size, 0, m[0])
  let limit = @ops.length(m, rows, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<limit {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let p = @ops.get(m, rows, i, m[0])
    proof_assert 1 <= p && p <= horizon && horizon <= 2147483646
    let index = @ops.sub(m, p, 1, m[0])
    proof_assert 0 <= index && index < skeleton.length()
    let job = @ops.get(m, skeleton, index, m[0])
    proof_assert job == skeleton[rows[i] - 1]
    proof_assert 0 <= skeleton[rows[i] - 1] &&
      skeleton[rows[i] - 1] < ds.length()
    proof_assert rows[i] <= ds[skeleton[rows[i] - 1]]
    let d = @ops.get(m, ds, job, m[0])
    proof_assert p <= d
    let remaining = @ops.sub(m, horizon, p, m[0])
    proof_assert 0 <= remaining && remaining == horizon - p
    let cutoff_day = if @ops.ge(m, d, remaining, m[0]) {
      horizon
    } else {
      proof_assert 0 <= p + d && p + d <= horizon
      @ops.add(m, p, d, m[0])
    }
    @ops.charge(m, 2, m[0]) // Checked store.
    proof_assert cutoff_day == capped(p, d, horizon)
    proof_assert d == ds[skeleton[rows[i] - 1]]
    proof_assert horizon == 2 * rows.length()
    proof_assert cutoff(ds, skeleton, rows, i) == capped(p, d, horizon)
    cuts[i] = cutoff_day
    proof_assert cuts[i] == cutoff(ds, skeleton, rows, i)
    proof_assert matches_cuts(ds, skeleton, rows, cuts, i)
    proof_assert matches_cuts(ds, skeleton, rows, cuts, i + 1)
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) + rows.length() + 6 + 14 * i,
    proof_invariant: 0 <= i && i <= rows.length(),
    proof_invariant: matches_cuts(ds, skeleton, rows, cuts, i),
  }
  proof_assert matches_cuts(ds, skeleton, rows, cuts, rows.length())
  proof_assert @order.bounded_keys(cuts, 2 * rows.length())
  cuts
}

///|
pub fn complete(
  ds : FixedArray[Int32],
  skeleton : FixedArray[Int32],
  rows : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <=
    @natural.value(before) + 100 * rows.length() + 24 * skeleton.length() + 64
  },
  proof_require: prepared(ds, skeleton, rows),
  proof_require: enough_slots(ds, skeleton, rows),
  proof_ensure: result => legal_calendar(ds, result),
} {
  let cuts = compute_cutoffs(ds, skeleton, rows, m, m[0])
  let count = @ops.length(m, rows, m[0])
  let last = @ops.mul(m, 2, count, m[0])
  let due = @order.sort_indices_by_day(cuts, last, m, m[0])
  let size = @ops.length(m, skeleton, m[0])
  let word = @ops.make(m, size, -1, m[0])
  let limit = @ops.length(m, word, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for day in 0..<limit; slot = 0 {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let reserved = @ops.get(m, skeleton, day, m[0])
    if @ops.lt(m, reserved, 0, m[0]) {
      proof_assert slot < free_before(skeleton, skeleton.length())
      proof_assert 0 <= slot && slot < due.length()
      proof_assert 0 <= due[slot] && due[slot] < rows.length()
      proof_assert 1 <= rows[due[slot]] && rows[due[slot]] <= skeleton.length()
      let index = @ops.get(m, due, slot, m[0])
      let row = @ops.get(m, rows, index, m[0])
      let date = @ops.sub(m, row, 1, m[0])
      let job = @ops.get(m, skeleton, date, m[0])
      @ops.charge(m, 2, m[0]) // Checked store.
      word[day] = job
      proof_assert output_prefix(skeleton, rows, due, word, day)
      proof_assert word[day] == job_on_day(skeleton, rows, due, day)
      proof_assert output_prefix(skeleton, rows, due, word, day + 1)
      continue @ops.add(m, slot, 1, m[0])
    } else {
      @ops.charge(m, 2, m[0]) // Checked store.
      word[day] = reserved
      proof_assert output_prefix(skeleton, rows, due, word, day)
      proof_assert word[day] == job_on_day(skeleton, rows, due, day)
      proof_assert output_prefix(skeleton, rows, due, word, day + 1)
      continue slot
    }
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) +
    79 * rows.length() +
    skeleton.length() +
    38 +
    15 * day,
    proof_invariant: 0 <= day && day <= word.length(),
    proof_invariant: slot == free_before(skeleton, day),
    proof_invariant: output_prefix(skeleton, rows, due, word, day),
  }
  proof_assert matching(ds, skeleton, rows, cuts, due, word)
  proof_assert ids_in_range(word, ds.length())
  proof_assert all_have_pairs(ds, word, ds.length())
  word
}
