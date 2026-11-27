///|
/// Appending two equal entries preserves equality on a half-open interval.
pub fn extend_same_run(
  row_jobs : FixedArray[Int32],
  order : FixedArray[Int32],
  lo : Int32,
  hi : Int32,
) -> Unit where {
  proof_require: same_on_run(row_jobs, order, lo, hi - 1),
  proof_require: row_jobs[hi - 1] == order[hi - 1],
  proof_ensure: same_on_run(row_jobs, order, lo, hi),
} {
  ()
}

///|
/// Substitute the two observed integer values into a block's funding inequality.
pub fn fund_heavy_day(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  order : FixedArray[Int32],
  den : Int32,
  lo : Int32,
  hi : Int32,
  u : Int32,
  demand : Int32,
  weight : Int32,
) -> Unit where {
  proof_require: demand == prefix_demand(keys, row_jobs, rows, lo, hi, u),
  proof_require: weight == block_weight(keys, order, den, lo, hi),
  proof_require: demand * den < weight * u + den,
  proof_ensure: heavy_paid_at(keys, row_jobs, rows, order, den, lo, hi, u),
} {
  ()
}
