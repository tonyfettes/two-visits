///|
/// Exposes the slice weight theorem to proof code in other packages.
pub fn establish_slice_weight(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  ds : FixedArray[Int32],
  k : Int32,
  lo : Int32,
  n : Int32,
) -> Unit where {
  proof_require: @runs.planning_input(keys, jobs, rows, k),
  proof_require: 0 <= lo,
  proof_require: 0 <= n,
  proof_require: lo + n <= rows.length(),
  proof_require: copies_slice(keys, jobs, ds, lo, n),
  proof_ensure: same_slice_weight(keys, jobs, ds, k, lo, n),
} {
  proof_assert same_slice_weight(keys, jobs, ds, k, lo, n)
}

///|
/// Makes the admissibility theorem for a copied run callable from proof code.
pub fn establish_slice_admissibility(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  ds : FixedArray[Int32],
  k : Int32,
  lo : Int32,
  hi : Int32,
) -> Unit where {
  proof_require: @runs.planning_input(keys, jobs, rows, k),
  proof_require: @runs.maximal_run(rows, lo, hi),
  proof_require: ds.length() == hi - lo,
  proof_require: copies_slice(keys, jobs, ds, lo, ds.length()),
  proof_ensure: admitted_slice(keys, jobs, rows, ds, k, lo, hi),
} {
  proof_assert admitted_slice(keys, jobs, rows, ds, k, lo, hi)
}
