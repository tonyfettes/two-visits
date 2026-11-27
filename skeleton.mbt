///|
fn build_skeleton(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _word => {
    @ops.spent(m) <= @natural.value(before) + 40 * jobs.length() + 16
  },
  proof_require: @skeleton.layout_input(keys, jobs, rows, row_jobs),
  proof_require: @budget.enough_capacity(keys, row_jobs, rows),
  proof_ensure: result => @edf.enough_slots(keys, result, rows),
  proof_ensure: result => @edf.prepared(keys, result, rows),
} {
  proof_assert @skeleton.sufficient(keys, row_jobs, rows)
  @skeleton.build(keys, jobs, rows, row_jobs, m, m[0])
}
