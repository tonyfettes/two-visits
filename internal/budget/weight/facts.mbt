// The public constructor supplies an arbitrary-precision scale. This
// mathematical Int witness is used only in an erased correctness proof.

///|
pub fn measure(
  keys : FixedArray[Int32],
  jobs : FixedArray[Int32],
  den : Int32,
  lo : Int32,
  hi : Int32,
) -> Int32 where {
  proof_require: 0 <= lo && lo <= hi && hi <= jobs.length(),
  proof_require: @demand.in_bounds(keys, jobs, lo, hi),
  proof_require: core(keys, jobs, lo, hi),
  proof_ensure: result => {
    result == @eligibility.interval_weight(keys, jobs, den, lo, hi)
  },
  proof_ensure: result => result == @model.block_weight(keys, jobs, den, lo, hi),
  proof_ensure: result => {
    result ==
    @eligibility.prefix_weight(keys, jobs, den, hi) -
    @eligibility.prefix_weight(keys, jobs, den, lo)
  },
} {
  for i in lo..<hi; weight = 0 {
    proof_assert 0 < keys[jobs[i]]
    let d = keys[jobs[i]]
    proof_assert 0 < d
    proof_assert mass(keys, jobs, den, lo, i + 1) ==
      mass(keys, jobs, den, lo, i) + den / keys[jobs[i]]
    continue weight + den / d
  } nobreak {
    weight
  } where {
    proof_invariant: lo <= i && i <= hi,
    proof_invariant: weight == mass(keys, jobs, den, lo, i),
  }
}
