///|
/// Produce the count witness used by the erased proof of the block budget.
pub fn observe_count(
  ds : FixedArray[Int32],
  last : Int32,
  ranks : FixedArray[Int32],
  u : Int32,
) -> Int32 where {
  proof_require: ranks.length() == ds.length(),
  proof_ensure: result => {
    result == @capacity.concrete_due_count(ds, last, ranks, u, ds.length())
  },
} {
  let h = last - ds.length()
  for i in 0..<ds.length(); count = 0 {
    @capacity.step_concrete_due(ds, last, ranks, u, i + 1)
    if h + ranks[i] + ds[i] <= u {
      proof_assert @capacity.concrete_due_count(ds, last, ranks, u, i + 1) ==
        count + 1
      continue count + 1
    } else {
      proof_assert @capacity.concrete_due_count(ds, last, ranks, u, i + 1) ==
        count
      continue count
    }
  } nobreak {
    count
  } where {
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: count ==
    @capacity.concrete_due_count(ds, last, ranks, u, i),
  }
}
