///|
/// Stable counting sort of job indices by bounded calendar day.
pub fn sort_indices_by_day(
  keys : FixedArray[Int32],
  last : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: keys.length() <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <=
    @natural.value(before) + 32 * keys.length() + 16 * last + 24
  },
  proof_require: 0 <= last && last < 2147483647,
  proof_require: bounded_keys(keys, last),
  proof_ensure: result => ranked_order(keys, result, keys.length()),
  proof_ensure: result => positions(keys, result),
  proof_ensure: result => sorted_indices(keys, result),
} {
  let offsets = count_days(keys, last, m, m[0])
  compute_offsets(keys, offsets, m, m[0])
  let jobs = scatter_indices(keys, offsets, m, m[0])
  proof_assert positions(keys, jobs)
  proof_assert sorted_indices(keys, jobs)
  jobs
}

///|
fn count_days(
  keys : FixedArray[Int32],
  last : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: keys.length() <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 10 * keys.length() + last + 5
  },
  proof_require: 0 <= last && last < 2147483647,
  proof_require: bounded_keys(keys, last),
  proof_ensure: result => result.length() == last + 1,
  proof_ensure: result => histogram(keys, result, keys.length(), 0),
} {
  let size = @ops.add(m, last, 1, m[0])
  let counts = @ops.make(m, size, 0, m[0])
  let limit = @ops.length(m, keys, m[0])
  proof_assert counts.length() == last + 1 && limit == keys.length()
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<limit {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let key = @ops.get(m, keys, i, m[0])
    proof_assert key == keys[i] && 0 <= keys[i] && keys[i] <= last
    proof_assert 0 <= key && key < counts.length()
    let previous = @ops.get(m, counts, key, m[0])
    let next = @ops.add(m, previous, 1, m[0])
    @ops.charge(m, 2, m[0]) // Checked store.
    proof_assert previous == count_equal(keys, key, i)
    proof_assert histogram(keys, store_bucket(counts, key, next), i + 1, 0)
    counts[key] = next
    proof_assert histogram(keys, counts, i + 1, 0)
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + last + 5 + 9 * i,
    proof_invariant: 0 <= i && i <= keys.length(),
    proof_invariant: histogram(keys, counts, i, 0),
  }
  counts
}

///|
fn compute_offsets(
  keys : FixedArray[Int32],
  offsets : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: keys.length() <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: @ops.spent(m) <=
  @natural.value(before) + 7 * offsets.length() + 2,
  proof_require: bounded_keys(keys, offsets.length() - 1),
  proof_require: histogram(keys, offsets, keys.length(), 0),
  proof_ensure: starting_offsets(keys, offsets, offsets.length()),
} {
  let limit = @ops.length(m, offsets, m[0])
  @ops.tick(m, m[0]) // Final range check.
  for key in 0..<limit; total = 0 {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let count = @ops.get(m, offsets, key, m[0])
    proof_assert count == offsets[key] && key < offsets.length()
    proof_assert count == count_equal(keys, key, keys.length())
    @ops.charge(m, 2, m[0]) // Checked store.
    proof_assert histogram(
      keys,
      store_bucket(offsets, key, total),
      keys.length(),
      key + 1,
    )
    proof_assert starting_offsets(
      keys,
      store_bucket(offsets, key, total),
      key + 1,
    )
    proof_assert bucket_start(keys, key + 1) ==
      bucket_start(keys, key) + count_equal(keys, key, keys.length())
    offsets[key] = total
    proof_assert total + count == bucket_start(keys, key + 1)
    proof_assert histogram(keys, offsets, keys.length(), key + 1)
    proof_assert starting_offsets(keys, offsets, key + 1)
    continue @ops.add(m, total, count, m[0])
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 2 + 7 * key,
    proof_invariant: 0 <= key && key <= offsets.length(),
    proof_invariant: total == bucket_start(keys, key),
    proof_invariant: starting_offsets(keys, offsets, key),
    proof_invariant: histogram(keys, offsets, keys.length(), key),
  }
}

///|
fn scatter_indices(
  keys : FixedArray[Int32],
  offsets : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: keys.length() <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 12 * keys.length() + 5
  },
  proof_require: bounded_keys(keys, offsets.length() - 1),
  proof_require: starting_offsets(keys, offsets, offsets.length()),
  proof_ensure: result => ranked_order(keys, result, keys.length()),
} {
  let size = @ops.length(m, keys, m[0])
  let result = @ops.make(m, size, 0, m[0])
  let limit = @ops.length(m, keys, m[0])
  proof_assert result.length() == keys.length() && limit == keys.length()
  proof_assert ∀ k : Int32,
    0 <= k && k < offsets.length() → count_equal(keys, k, 0) == 0
  @ops.tick(m, m[0]) // Final range check.
  for i in 0..<limit {
    @ops.charge(m, 2, m[0]) // Range check and increment.
    let key = @ops.get(m, keys, i, m[0])
    proof_assert key == keys[i] && 0 <= key && key <= offsets.length() - 1
    proof_assert 0 <= key && key < offsets.length()
    let destination = @ops.get(m, offsets, key, m[0])
    proof_assert destination == offsets[key]
    proof_assert offsets[key] ==
      bucket_start(keys, key) + count_equal(keys, key, i)
    proof_assert destination == rank(keys, i)
    proof_assert 0 <= destination && destination < keys.length()
    proof_assert ∀ j : Int32, 0 <= j && j < i → rank(keys, j) != destination
    proof_assert ∀ j : Int32,
      0 <= j && j < i → 0 <= rank(keys, j) && rank(keys, j) < result.length()
    @ops.charge(m, 2, m[0]) // Checked store.
    result[destination] = i
    proof_assert ranked_order(keys, result, i)
    proof_assert result[rank(keys, i)] == i
    proof_assert ranked_order(keys, result, i + 1)
    proof_assert ∀ k : Int32,
      0 <= k && k < offsets.length() →
      count_equal(keys, k, i + 1) == count_equal(keys, k, i) + indicator(key, k)
    let next = @ops.add(m, destination, 1, m[0])
    @ops.charge(m, 2, m[0]) // Checked store.
    offsets[key] = next
    proof_assert all_other_offsets(keys, offsets, i)
    proof_assert offsets[key] == rank(keys, i) + 1
    proof_assert next_offsets(keys, offsets, i + 1)
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) + keys.length() + 5 + 11 * i,
    proof_invariant: 0 <= i && i <= keys.length(),
    proof_invariant: next_offsets(keys, offsets, i),
    proof_invariant: ranked_order(keys, result, i),
  }
  result
}
