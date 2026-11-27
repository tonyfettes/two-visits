///|
/// Instantiate the telescoping capacity theorem in a caller's proof.
pub fn establish_capacity(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  order : FixedArray[Int32],
  den : Int32,
  start : Int32,
  stop : Int32,
) -> Unit where {
  proof_require: 0 < den && 0 <= start && start <= stop,
  proof_require: @eligibility.prefix_weight(keys, order, den, rows.length()) <=
  den,
  proof_require: @model.run_capacity(
    rows, keys, row_jobs, order, den, start, stop,
  ),
  proof_ensure: enough_capacity(keys, row_jobs, rows),
} {

}
