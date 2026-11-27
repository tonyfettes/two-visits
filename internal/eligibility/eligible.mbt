///|
pub fn sort_jobs(
  keys : FixedArray[Int32],
  scale : @natural.Nat,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 64 * keys.length() + 26
  },
  proof_require: @density.admissible_keys(keys, @natural.value(scale)),
  proof_ensure: result => @order.positions(keys, result),
  proof_ensure: result => {
    ∀ m : Int32,
      0 <= m && m <= keys.length() →
      @reservation.eligible_prefix(keys, result, m)
  },
  proof_ensure: result => @order.ranked_order(keys, result, keys.length()),
  proof_ensure: result => @order.sorted_indices(keys, result),
  proof_ensure: result => {
    ∀ i : Int32, 0 <= i && i < keys.length() → i + 1 <= keys[result[i]]
  },
  proof_ensure: result => {
    ∀ m : Int32,
      0 <= m && m <= keys.length() →
      prefix_weight(keys, result, @natural.value(scale), m) <=
      @natural.value(scale)
  },
} {
  let n = @ops.length(m, keys, m[0])
  let last = @ops.mul(m, 2, n, m[0])
  let jobs = @order.sort_indices_by_day(keys, last, m, m[0])
  proof_assert @order.positions(keys, jobs)
  proof_assert jobs.length() == keys.length()
  proof_assert ∀ i : Int32,
    0 <= i && i < jobs.length() → 0 <= jobs[i] && jobs[i] < keys.length()
  proof_assert ∀ i : Int32,
    0 <= i && i < keys.length() → i + 1 <= keys[jobs[i]]
  proof_assert ∀ i : Int32,
    0 <= i && i < keys.length() → @reservation.eligible_at(keys, jobs, i)
  proof_assert @reservation.all_eligible(keys, jobs)
  proof_assert @reservation.eligible_prefixes(keys, jobs)
  jobs
}
