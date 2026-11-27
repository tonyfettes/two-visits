///|
pub struct Block {
  start : Int32
  stop : Int32
}

///|
/// A heavy block ending on D with m rows uses density at least m/D > 1/2.
/// The empty interval at zero represents an entirely thin calendar.
pub fn find_heavy_block(
  rows : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> Block where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 16 * rows.length() + 16
  },
  proof_require: rows.length() <= 1073741823,
  proof_require: ∀ i : Int32,
    0 <= i && i < rows.length() → 1 <= rows[i] && rows[i] <= 2 * rows.length(),
  proof_ensure: result => found_run(rows, result.start, result.stop),
  proof_ensure: result => {
    bounded_interval(result.start, result.stop, rows.length())
  },
} {
  let n = @ops.length(m, rows, m[0])
  @ops.tick(m, m[0])
  for i in 0..<n; start = 0 {
    @ops.charge(m, 2, m[0])
    let stop = @ops.add(m, i, 1, m[0])
    let day = @ops.get(m, rows, i, m[0])
    proof_assert consecutive_rows(rows, start, stop)
    if @ops.eq(m, stop, n, m[0]) ||
      ({
        let next = @ops.get(m, rows, stop, m[0])
        let gap = @ops.sub(m, next, day, m[0])
        @ops.ne(m, gap, 1, m[0])
      }) {
      proof_assert maximal_run(rows, start, stop)
      let size = @ops.sub(m, stop, start, m[0])
      let twice_size = @ops.mul(m, 2, size, m[0])
      if @ops.gt(m, twice_size, day, m[0]) {
        break Block::{ start, stop, }
      }
      proof_assert 2 * (stop - start) <= rows[stop - 1]
      proof_assert maximal_run(rows, start, stop) && thin_before(rows, start)
      proof_assert thin_before(rows, stop)
      continue stop
    }
    proof_assert rows[stop] - rows[stop - 1] == 1
    proof_assert consecutive_rows(rows, start, stop)
    proof_assert consecutive_rows(rows, start, stop + 1)
    continue start
  } nobreak {
    Block::{ start: 0, stop: 0, }
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 16 * i + 2,
    proof_invariant: 0 <= start && start <= i && i <= rows.length(),
    proof_invariant: thin_before(rows, start),
    proof_invariant: i < rows.length() → starts_run(rows, start),
    proof_invariant: i < rows.length() → consecutive_rows(rows, start, i + 1),
    proof_invariant: i == rows.length() → start == i,
    proof_yield: r => {
      @ops.spent(m) <= @natural.value(before) + 16 * n + 16 &&
      bounded_interval(r.start, r.stop, rows.length()) &&
      found_run(rows, r.start, r.stop)
    },
  }
}
