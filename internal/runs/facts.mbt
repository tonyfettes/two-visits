///|
/// Specialize the prefix bound to every job in a maximal run.
pub fn establish_run_minimum(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  k : Int32,
  lo : Int32,
  hi : Int32,
) -> Unit where {
  proof_require: planning_input(keys, jobs, rows, k),
  proof_require: maximal_run(rows, lo, hi),
  proof_ensure: (hi - lo) * k <=
  rows[hi - 1] * @eligibility.interval_weight(keys, jobs, k, lo, hi),
} {
  proof_assert lo + (hi - lo) == hi
  proof_assert run_minimum(rows, keys, jobs, k, lo, hi, hi - lo)
  proof_assert (hi - lo) * k <=
    rows[hi - 1] *
    (
      @eligibility.prefix_weight(keys, jobs, k, lo + (hi - lo)) -
      @eligibility.prefix_weight(keys, jobs, k, lo)
    )
  proof_assert @eligibility.interval_weight(keys, jobs, k, lo, lo + (hi - lo)) ==
    @eligibility.interval_weight(keys, jobs, k, lo, hi)
}

///|
pub fn establish_day(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  k : Int32,
  lo : Int32,
  hi : Int32,
  j : Int32,
) -> Unit where {
  proof_require: planning_input(keys, jobs, rows, k),
  proof_require: maximal_run(rows, lo, hi),
  proof_require: lo <= j && j < hi,
  proof_ensure: rows[hi - 1] - (hi - lo) + (j - lo) + 1 == rows[j],
  proof_ensure: rows[j] <= keys[jobs[j]],
  proof_ensure: keys[jobs[j]] <= rows[hi - 1],
} {

}

///|
pub fn establish_core_key(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  k : Int32,
  j : Int32,
) -> Unit where {
  proof_require: planning_input(keys, jobs, rows, k),
  proof_require: 0 <= j && j < rows.length(),
  proof_ensure: 0 < keys[jobs[j]] && keys[jobs[j]] < 2 * keys.length(),
} {

}
