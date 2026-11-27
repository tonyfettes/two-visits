///|
/// Remove jobs whose two final days already satisfy their deadline.
pub fn peel_tail(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  m : @ops.Meter,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 12 * jobs.length() + 2
  },
  proof_require: jobs.length() <= 1073741823,
  proof_require: @order.positions(keys, jobs),
  proof_require: eligible_prefix(keys, jobs, jobs.length()),
  proof_ensure: result => 0 <= result && result <= jobs.length(),
  proof_ensure: result => late_enough(keys, jobs, result),
  proof_ensure: result => stopped_peeling(keys, jobs, result),
  proof_ensure: result => @reservation.eligible_prefix(keys, jobs, result),
} {
  let n = @ops.length(m, jobs, m[0])
  @ops.tick(m, m[0])
  proof_assert n == jobs.length()
  let core = for i in 0..<n {
    @ops.charge(m, 2, m[0])
    let remaining = @ops.sub(m, n, i, m[0])
    let index = @ops.sub(m, remaining, 1, m[0])
    proof_assert remaining == n - i && index == remaining - 1
    proof_assert 0 <= index && index < jobs.length()
    proof_assert 0 <= jobs[index] && jobs[index] < keys.length()
    let id = @ops.get(m, jobs, index, m[0])
    proof_assert id == jobs[index] && 0 <= id && id < keys.length()
    let key = @ops.get(m, keys, id, m[0])
    let twice = @ops.mul(m, 2, remaining, m[0])
    let first = @ops.sub(m, twice, 1, m[0])
    proof_assert key == keys[jobs[remaining - 1]] && first == 2 * remaining - 1
    if @ops.lt(m, key, first, m[0]) {
      proof_assert keys[jobs[remaining - 1]] < 2 * remaining - 1
      proof_assert stopped_peeling(keys, jobs, remaining)
      break remaining
    }
    proof_assert 2 * remaining - 1 <= keys[jobs[remaining - 1]]
    proof_assert late_enough(keys, jobs, remaining)
    proof_assert late_enough(keys, jobs, remaining - 1)
  } nobreak {
    proof_assert stopped_peeling(keys, jobs, 0)
    0
  } where {
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 12 * i + 2,
    proof_invariant: 0 <= i && i <= n,
    proof_invariant: late_enough(keys, jobs, n - i),
    proof_yield: r => {
      @ops.spent(m) <= @natural.value(before) + 12 * n + 2 &&
      0 <= r &&
      r <= n &&
      late_enough(keys, jobs, r) &&
      stopped_peeling(keys, jobs, r)
    },
  }
  proof_assert shorter_prefix(keys, jobs, n, core)
  proof_assert @reservation.eligible_prefix(keys, jobs, core)
  core
}
