///|
/// Append one job to the prefix whose second-visit cutoff is at most u.
pub fn step_concrete_due(
  ds : FixedArray[Int32],
  last : Int32,
  ranks : FixedArray[Int32],
  u : Int32,
  n : Int32,
) -> Unit where {
  proof_require: 0 < n,
  proof_ensure: last - ds.length() + ranks[n - 1] + ds[n - 1] <= u →
  concrete_due_count(ds, last, ranks, u, n) ==
  concrete_due_count(ds, last, ranks, u, n - 1) + 1,
  proof_ensure: u < last - ds.length() + ranks[n - 1] + ds[n - 1] →
  concrete_due_count(ds, last, ranks, u, n) ==
  concrete_due_count(ds, last, ranks, u, n - 1),
} {
  proof_assert heavy_due(
      last - ds.length(),
      ds.length(),
      ranks,
      deadline_gaps(ds, last),
      n - 1,
      u,
    ) ==
    (last - ds.length() + ranks[n - 1] + ds[n - 1] <= u)
}

///|
/// Counting the whole concrete block specializes its generic heavy-block count.
pub fn whole_concrete_due(
  ds : FixedArray[Int32],
  last : Int32,
  ranks : FixedArray[Int32],
  u : Int32,
) -> Unit where {
  proof_ensure: concrete_due_count(ds, last, ranks, u, ds.length()) ==
  heavy_cutoff_count(
    last - ds.length(),
    ds.length(),
    ranks,
    deadline_gaps(ds, last),
    u,
  ),
} {
  ()
}
