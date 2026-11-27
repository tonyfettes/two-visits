///|
/// Instantiate the endpoint rank selected for a concrete job.
pub fn establish_rank_choice(
  ds : FixedArray[Int32],
  last : Int32,
  den : Int32,
  b : Int32,
  i : Int32,
) -> Unit where {
  proof_ensure: maximum_rank(
    i + 1,
    endpoint(ds, last, den, b, i) - (last - ds.length()),
    desired_rank(ds, last, den, b, i),
  ),
} {
  ()
}

///|
/// Bound the gap sum of the first n admissible jobs.
pub fn establish_nonnegative_gap(
  ds : FixedArray[Int32],
  last : Int32,
  k : Int32,
  n : Int32,
) -> Unit where {
  proof_require: admissible(ds, last, k),
  proof_require: 0 <= n,
  proof_require: n <= ds.length(),
  proof_ensure: 0 <= gap_sum(ds, last, n),
} {
  ()
}

///|
/// A maximum that retains the original rank lies at that original rank.
pub fn take_original(
  original : Int32,
  shifted : Int32,
  chosen : Int32,
) -> Unit where {
  proof_require: maximum_rank(original, shifted, chosen),
  proof_require: shifted <= original,
  proof_ensure: chosen == original,
} {
  ()
}
