///|
/// Walk backward, leaving room for every later reserved visit.
pub fn reserve_rows(
  deadlines : FixedArray[Int32],
  jobs : FixedArray[Int32],
  count : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 14 * count + 4
  },
  proof_require: 0 <= count && count <= 1073741823 && count <= jobs.length(),
  proof_require: eligible_prefix(deadlines, jobs, count),
  proof_require: stopped_peeling(deadlines, jobs, count),
  proof_ensure: result => canonical_suffix(deadlines, jobs, result, 0),
  proof_ensure: result => reserved_suffix(deadlines, jobs, result, 0, count),
} {
  let rows = @ops.make(m, count, 0, m[0])
  let horizon = @ops.mul(m, 2, count, m[0])
  let sentinel = @ops.add(m, horizon, 1, m[0])
  @ops.tick(m, m[0])
  for offset in 0..<count; next = sentinel {
    @ops.charge(m, 2, m[0])
    let j = @ops.sub(m, count, offset, m[0])
    let index = @ops.sub(m, j, 1, m[0])
    let id = @ops.get(m, jobs, index, m[0])
    let d = @ops.get(m, deadlines, id, m[0])
    let row = if @ops.lt(m, d, next, m[0]) {
      d
    } else {
      @ops.sub(m, next, 1, m[0])
    }
    proof_assert j <= row && row <= d && row < next && row <= 2 * count
    proof_assert j == count → row == d
    proof_assert j < count → next == rows[j]
    @ops.charge(m, 2, m[0])
    rows[index] = row
    proof_assert canonical_suffix(deadlines, jobs, rows, j)
    proof_assert reserved_suffix(deadlines, jobs, rows, j, count)
    proof_assert j < count → rows[j - 1] < rows[j]
    proof_assert ∀ t : Int32,
      j <= t && t < count → rows[j - 1] + (t - j + 1) <= rows[t]
    proof_assert ends_at_deadline(deadlines, jobs, rows, j - 1)
    proof_assert canonical_suffix(deadlines, jobs, rows, j - 1)
    proof_assert reserved_suffix(deadlines, jobs, rows, j - 1, count)
    continue row
  } where {
    proof_invariant: @ops.spent(m) <=
    @natural.value(before) + count + 13 * offset + 4,
    proof_invariant: 0 <= offset && offset <= count,
    proof_invariant: count - offset < next && next <= 2 * count + 1,
    proof_invariant: offset == 0 → next == 2 * count + 1,
    proof_invariant: offset == 0 || next == rows[count - offset],
    proof_invariant: canonical_suffix(deadlines, jobs, rows, count - offset),
    proof_invariant: reserved_suffix(
      deadlines,
      jobs,
      rows,
      count - offset,
      count,
    ),
  }
  rows
}

///|
/// Make the lower bound available at a specific row in a downstream proof.
pub fn establish_lower(
  ds : FixedArray[Int32],
  jobs : FixedArray[Int32],
  rows : FixedArray[Int32],
  j : Int32,
) -> Unit where {
  proof_require: reserved_suffix(ds, jobs, rows, 0, rows.length()),
  proof_require: 0 <= j && j < rows.length(),
  proof_ensure: j + 1 <= rows[j],
} {

}
