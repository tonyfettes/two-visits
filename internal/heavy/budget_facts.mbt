///|
/// A nonempty prefix of large jobs has a positive common gap budget.
pub fn establish_positive_budget(
  ds : FixedArray[Int32],
  last : Int32,
  den : Int32,
  a : Assignment,
) -> Unit where {
  proof_require: admissible(ds, last, den),
  proof_require: assignment_valid(ds, last, den, a),
  proof_require: 0 < a.large,
  proof_ensure: 0 < @natural.value(a.budget),
} {
  proof_assert 0 < ds.length()
  proof_assert @natural.value(a.weight) == weights(ds, den, ds.length())
  proof_assert @natural.value(a.budget) ==
    gap_budget(ds, last, den, ds.length())
  proof_assert (last - ds[0]) * @natural.value(a.weight) >
    @natural.value(a.budget)
  proof_assert 0 <= endpoint(ds, last, den, @natural.value(a.budget), 0)
  proof_assert 0 < @natural.value(a.budget)
}
