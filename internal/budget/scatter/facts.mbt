///|
pub fn establish_funding(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  order : FixedArray[Int32],
  ds : FixedArray[Int32],
  a : @heavy.Assignment,
  den : Int32,
  lo : Int32,
  hi : Int32,
) -> Unit where {
  proof_require: @runs.planning_input(keys, order, rows, den),
  proof_require: @runs.maximal_run(rows, lo, hi),
  proof_require: ds.length() == hi - lo,
  proof_require: @layout.copies_slice(keys, order, ds, lo, hi - lo),
  proof_require: @heavy.admissible(ds, rows[hi - 1], den),
  proof_require: @heavy.assignment_valid(ds, rows[hi - 1], den, a),
  proof_require: @layout.scattered(row_jobs, order, a.ranks, lo, hi - lo),
  proof_ensure: scatter_funded(keys, row_jobs, rows, order, ds, a, den, lo, hi),
} {

}
