///|
/// Both endpoints of the interval for floor(n/2) double at the next power.
fn lift_log_interval(
  n : Int32,
  k : Int32,
) -> Unit where {
  proof_require: 2 <= n,
  proof_require: floor_log2(n / 2, k),
  proof_ensure: floor_log2(n, k + 1),
} {
  proof_assert power(2, k) <= n / 2 && n / 2 < power(2, k + 1)
  proof_assert power(2, k + 1) == 2 * power(2, k)
  proof_assert power(2, k + 2) == 2 * power(2, k + 1)
  proof_assert 2 * (n / 2) <= n && n < 2 * (n / 2 + 1)
  proof_assert n / 2 + 1 <= power(2, k + 1)
  proof_assert power(2, k + 1) <= n && n < power(2, k + 2)
}

///|
fn binary_logarithm(
  n : Int32,
) -> Int32 where {
  proof_decrease: n,
  proof_require: 1 <= n,
  proof_ensure: k => floor_log2(n, k),
} {
  if n < 2 {
    proof_assert n == 1
    proof_assert power(2, 0) == 1 && power(2, 1) == 2
    proof_assert floor_log2(n, 0)
    0
  } else {
    proof_assert 1 <= n / 2 && n / 2 < n
    let k = binary_logarithm(n / 2)
    lift_log_interval(n, k)
    k + 1
  }
}

///|
/// Supply the actual exponent and derive the bound using integer inequalities.
fn use_log_witness(
  n : Int32,
  count : @natural.Nat,
  k : Int32,
) -> Unit where {
  proof_require: 2 <= n,
  proof_require: floor_log2(n, k),
  proof_require: @natural.value(count) <= 1024 * n + 512,
  proof_ensure: logarithmic_bound(n, @natural.value(count)),
} {
  if k == 0 {
    proof_assert power(2, 1) == 2
    proof_assert n < 2
  }
  proof_assert 1 <= k
  proof_assert 512 <= 512 * n
  proof_assert 1024 * n + 512 <= 1536 * n
  proof_assert 0 <= 1536 * n * (k - 1)
  proof_assert 1536 * n * k == 1536 * n + 1536 * n * (k - 1)
  proof_assert 1536 * n <= 1536 * n * k
  proof_assert @natural.value(count) <= 1536 * n * k
  proof_assert log_witness(n, @natural.value(count), k)
  proof_assert ∃ exponent : Int32,
    exponent == k && log_witness(n, @natural.value(count), exponent)
  proof_assert ∃ exponent : Int32,
    log_witness(n, @natural.value(count), exponent)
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
    use_log_witness(n, count, k)
  } else {
    proof_assert logarithmic_bound(n, @natural.value(count))
  }
  ()
}
