///|
pub fn establish_funding(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  order : FixedArray[Int32],
  den : Int32,
  start : Int32,
  stop : Int32,
) -> Unit where {
  proof_require: @runs.planning_input(keys, order, rows, den),
  proof_require: @runs.found_run(rows, start, stop),
  proof_require: @runs.unique_choice(rows, start, stop),
  proof_require: @layout.same_outside(row_jobs, order, start, stop),
  proof_require: row_jobs.length() == rows.length(),
  proof_require: heavy_share(keys, row_jobs, rows, order, den, start, stop),
  proof_ensure: funded_layout(keys, row_jobs, rows, order, den, start, stop),
} {
  proof_assert run_capacity(rows, keys, row_jobs, order, den, start, stop)
  proof_assert funded_layout(keys, row_jobs, rows, order, den, start, stop)
}
