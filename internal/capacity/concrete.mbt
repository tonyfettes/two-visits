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
  proof_assert concrete_due_count(ds, last, ranks, u, ds.length()) ==
    count_if(
      heavy_indicators(
        last - ds.length(),
        ds.length(),
        ranks,
        deadline_gaps(ds, last),
        u,
      ),
      0,
      ds.length(),
    )
  proof_assert heavy_cutoff_count(
      last - ds.length(),
      ds.length(),
      ranks,
      deadline_gaps(ds, last),
      u,
    ) ==
    count_if(
      heavy_indicators(
        last - ds.length(),
        ds.length(),
        ranks,
        deadline_gaps(ds, last),
        u,
      ),
      0,
      ds.length(),
    )
}

///|
/// Apply the rounded endpoint bound to a concrete pair of prefix sums.
pub fn establish_spacing(
  den : Int32,
  budget : Int32,
  width : Int32,
  gap : Int32,
  left_sum : Int32,
  right_sum : Int32,
  left : Int32,
  right : Int32,
) -> Unit where {
  proof_require: 0 < den,
  proof_require: 0 < budget,
  proof_require: 0 <= gap,
  proof_require: budget <= width * den,
  proof_require: width * gap <= right_sum - left_sum,
  proof_require: rounded_up(left, left_sum * den, budget),
  proof_require: rounded_up(right, right_sum * den, budget),
  proof_ensure: left <= right - gap,
} {
  proof_assert separates_rounded(
    den, budget, width, gap, left_sum, right_sum, left, right,
  )
}
