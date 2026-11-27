///|
pub fn compare_layout(
  keys : FixedArray[Int32],
  row_jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  ds : FixedArray[Int32],
  ranks : FixedArray[Int32],
  lo : Int32,
  h : Int32,
  u : Int32,
) -> Unit where {
  proof_require: consistent(keys, row_jobs, rows, ds, ranks, lo, h, ds.length()),
  proof_require: @tally.row_ranks(i => assigned_rank(ranks, i), ds.length()),
  proof_ensure: count_jobs(ds, h, ranks, u, ds.length()) ==
  @demand.row_due_count(keys, row_jobs, rows, lo, lo + ds.length(), u),
} {
  proof_assert @tally.same_marked_count(
    i => assigned_rank(ranks, i),
    r => is_due(keys, row_jobs, rows, lo, u, r),
    ds.length(),
  )
  proof_assert count_marked(keys, row_jobs, rows, lo, u, ranks, ds.length()) ==
    count_rows(keys, row_jobs, rows, lo, u, ds.length())
  proof_assert count_marked(keys, row_jobs, rows, lo, u, ranks, ds.length()) ==
    count_jobs(ds, h, ranks, u, ds.length())
  proof_assert count_rows(keys, row_jobs, rows, lo, u, ds.length()) ==
    @demand.row_due_count(keys, row_jobs, rows, lo, lo + ds.length(), u)
}
