///|
pub fn copy_jobs(
  jobs : FixedArray[Int32],
  n : Int32,
  lo : Int32,
  hi : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: n <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => @ops.spent(m) <= @natural.value(before) + 16 * n + 16,
  proof_require: 0 <= n,
  proof_require: n <= jobs.length(),
  proof_ensure: r => r.length() == n,
  proof_ensure: r => identity_slice(r, jobs, n),
  proof_ensure: r => same_outside(r, jobs, lo, hi),
} {
  let result = @ops.make(m, n, 0, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<n {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    proof_assert identity_slice(store(result, i, jobs[i]), jobs, i + 1)
    let job = @ops.get(m, jobs, i, m[0])
    @ops.charge(m, 2, m[0]) // Checked store.
    result[i] = job
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + n + 2 + 6 * i,
    proof_invariant: 0 <= i && i <= n,
    proof_invariant: identity_slice(result, jobs, i),
  }
  proof_assert identity_slice(result, jobs, n)
  proof_assert same_outside(result, jobs, lo, hi)
  result
}

///|
pub fn copy_deadlines(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: hi <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 20 * (hi - lo) + 16
  },
  proof_require: valid_indices(keys, jobs, hi),
  proof_require: 0 <= lo,
  proof_require: lo <= hi,
  proof_require: hi <= jobs.length(),
  proof_ensure: r => r.length() == hi - lo,
  proof_ensure: r => copies_slice(keys, jobs, r, lo, hi - lo),
} {
  let size = @ops.sub(m, hi, lo, m[0])
  let ds = @ops.make(m, size, 0, m[0])
  let limit = @ops.length(m, ds, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<limit {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    proof_assert copies_slice(
      keys,
      jobs,
      store(ds, i, keys[jobs[lo + i]]),
      lo,
      i + 1,
    )
    let index = @ops.add(m, lo, i, m[0])
    let job = @ops.get(m, jobs, index, m[0])
    let deadline = @ops.get(m, keys, job, m[0])
    @ops.charge(m, 2, m[0]) // Checked store.
    ds[i] = deadline
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) + hi - lo + 4 + 9 * i,
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: copies_slice(keys, jobs, ds, lo, i),
  }
  ds
}

///|
pub fn scatter_rows(
  row_jobs : FixedArray[Int32],
  jobs : FixedArray[Int32],
  ranks : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: hi <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: @ops.spent(m) <= @natural.value(before) + 24 * (hi - lo) + 16,
  proof_require: same_outside(row_jobs, jobs, lo, hi),
  proof_require: rank_table(ranks),
  proof_require: 0 <= lo,
  proof_require: ranks.length() == hi - lo,
  proof_require: hi <= row_jobs.length(),
  proof_require: row_jobs.length() <= jobs.length(),
  proof_ensure: same_outside(row_jobs, jobs, lo, hi),
  proof_ensure: scattered(row_jobs, jobs, ranks, lo, hi - lo),
  proof_ensure: relocated(jobs, row_jobs, ranks, lo),
} {
  let limit = @ops.length(m, ranks, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<limit {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let rank = @ops.get(m, ranks, i, m[0])
    let first = @ops.add(m, lo, rank, m[0])
    let d = @ops.sub(m, first, 1, m[0])
    let index = @ops.add(m, lo, i, m[0])
    let job = @ops.get(m, jobs, index, m[0])
    proof_assert rank == ranks[i] && 1 <= rank && rank <= ranks.length()
    proof_assert d == lo + ranks[i] - 1 && lo <= d && d < hi
    proof_assert index == lo + i && job == jobs[lo + i]
    proof_assert scattered(store(row_jobs, d, job), jobs, ranks, lo, i + 1)
    proof_assert same_outside(store(row_jobs, d, job), jobs, lo, hi)
    @ops.charge(m, 2, m[0]) // Checked store.
    row_jobs[d] = job
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 2 + 11 * i,
    proof_invariant: 0 <= i && i <= ranks.length(),
    proof_invariant: same_outside(row_jobs, jobs, lo, hi),
    proof_invariant: scattered(row_jobs, jobs, ranks, lo, i),
  }
}
