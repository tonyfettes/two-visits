///|
fn binary_logarithm(
  n : Int32,
) -> Int32 where {
  proof_decrease: n,
  proof_require: 1 <= n,
  proof_ensure: k => floor_log2(n, k),
} {
  if n < 2 {
    0
  } else {
    let k = binary_logarithm(n / 2)
    proof_assert floor_log2(n, k + 1)
    k + 1
  }
}

///|
/// Prove the logarithmic bound using the same arbitrary-precision count
/// returned by the scheduler. Calls made from lemmas are erased.
pub fn establish_natural_bound(
  n : Int32,
  count : @natural.Nat,
) -> Unit where {
  proof_require: 0 <= n,
  proof_require: @natural.value(count) <= 1024 * n + 512,
  proof_ensure: bounded(n, @natural.value(count)),
} {
  if 2 <= n {
    let k = binary_logarithm(n)
    proof_assert 1 <= k
    proof_assert 1536 * n <= 1536 * n * k
    proof_assert @natural.value(count) <= 1536 * n * k
    proof_assert log_witness(n, @natural.value(count), k)
    proof_assert ∃ exponent : Int32,
      log_witness(n, @natural.value(count), exponent)
  }
}
