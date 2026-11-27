///|
pub fn dates(
  rows : FixedArray[Int32],
  lo : Int32,
  n : Int32,
  h : Int32,
  u : Int32,
) -> Unit where {
  proof_require: 0 <= n,
  proof_require: consecutive(rows, lo, n, h),
  proof_ensure: row_date_count(rows, lo, lo + n, u) == clipped(h, n, u),
} {

}

///|
pub fn thin_counts(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  lo : Int32,
  n : Int32,
  h : Int32,
  u : Int32,
) -> Unit where {
  proof_require: 0 <= n,
  proof_require: 0 <= u,
  proof_require: consecutive(rows, lo, n, h),
  proof_require: timely(keys, row_jobs, rows, lo, n),
  proof_ensure: row_date_count(rows, lo, lo + n, u) == clipped(h, n, u),
  proof_ensure: 0 <= row_due_count(keys, row_jobs, rows, lo, lo + n, u),
  proof_ensure: row_due_count(keys, row_jobs, rows, lo, lo + n, u) <=
  clipped(h, n, u / 2),
} {

}

// Materialize mathematical witnesses for proof calls. These functions are
// reached only by erased lemmas, never by either scheduler entry point.

///|
pub fn count_dates_in(
  rows : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
  u : Int32,
) -> Int32 where {
  proof_require: 0 <= lo && lo <= hi && hi <= rows.length(),
  proof_ensure: result => result == row_date_count(rows, lo, hi, u),
} {
  for i in lo..<hi; count = 0 {
    if rows[i] <= u {
      continue count + 1
    } else {
      continue count
    }
  } nobreak {
    count
  } where {
    proof_invariant: lo <= i && i <= hi,
    proof_invariant: count == row_date_count(rows, lo, i, u),
  }
}

///|
pub fn count_due_in(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
  u : Int32,
) -> Int32 where {
  proof_require: 0 <= lo &&
  lo <= hi &&
  hi <= rows.length() &&
  hi <= row_jobs.length(),
  proof_require: in_bounds(keys, row_jobs, lo, hi),
  proof_ensure: result => {
    result == row_due_count(keys, row_jobs, rows, lo, hi, u)
  },
} {
  for i in lo..<hi; count = 0 {
    extend_due(keys, row_jobs, rows, lo, i + 1, u)
    proof_assert row_due(keys, row_jobs, rows, u, i) ==
      (rows[i] + keys[row_jobs[i]] <= u)
    if rows[i] + keys[row_jobs[i]] <= u {
      proof_assert row_due_count(keys, row_jobs, rows, lo, i + 1, u) ==
        count + 1
      continue count + 1
    } else {
      proof_assert row_due_count(keys, row_jobs, rows, lo, i + 1, u) == count
      continue count
    }
  } nobreak {
    count
  } where {
    proof_invariant: lo <= i && i <= hi,
    proof_invariant: count == row_due_count(keys, row_jobs, rows, lo, i, u),
  }
}

///|
/// Extend the prefix of a consecutive run with its next day.
pub fn extend_consecutive(
  rows : FixedArray[Int32],
  lo : Int32,
  n : Int32,
  h : Int32,
) -> Unit where {
  proof_require: consecutive(rows, lo, n - 1, h),
  proof_require: rows[lo + n - 1] == h + n,
  proof_ensure: consecutive(rows, lo, n, h),
} {
  ()
}

///|
pub fn split_dates(
  rows : FixedArray[Int32],
  lo : Int32,
  mid : Int32,
  hi : Int32,
  u : Int32,
) -> Unit where {
  proof_require: lo <= mid && mid <= hi,
  proof_ensure: row_date_count(rows, lo, hi, u) ==
  row_date_count(rows, lo, mid, u) + row_date_count(rows, mid, hi, u),
} {
  ()
}

///|
pub fn extend_due(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
  u : Int32,
) -> Unit where {
  proof_require: lo < hi,
  proof_ensure: row_due(keys, row_jobs, rows, u, hi - 1) →
  row_due_count(keys, row_jobs, rows, lo, hi, u) ==
  row_due_count(keys, row_jobs, rows, lo, hi - 1, u) + 1,
  proof_ensure: !row_due(keys, row_jobs, rows, u, hi - 1) →
  row_due_count(keys, row_jobs, rows, lo, hi, u) ==
  row_due_count(keys, row_jobs, rows, lo, hi - 1, u),
} {
  ()
}

///|
pub fn extend_indices(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
) -> Unit where {
  proof_require: in_bounds(keys, jobs, lo, hi - 1),
  proof_require: 0 <= jobs[hi - 1],
  proof_require: jobs[hi - 1] < keys.length(),
  proof_ensure: in_bounds(keys, jobs, lo, hi),
} {

}
