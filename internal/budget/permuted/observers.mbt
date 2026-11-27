///|
/// Produce the count witness used by the erased proof of the block budget.
pub fn observe_count(
  ds : FixedArray[Int32],
  h : Int32,
  ranks : FixedArray[Int32],
  u : Int32,
) -> Int32 where {
  proof_require: ranks.length() == ds.length(),
  proof_ensure: result => result == count_jobs(ds, h, ranks, u, ds.length()),
} {
  for i in 0..<ds.length(); count = 0 {
    @capacity.step_concrete_due(ds, h + ds.length(), ranks, u, i + 1)
    if h + ranks[i] + ds[i] <= u {
      continue count + 1
    } else {
      continue count
    }
  } nobreak {
    count
  } where {
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: count == count_jobs(ds, h, ranks, u, i),
  }
}
