///|
pub fn common_denominator(
  ds : FixedArray[@natural.Nat],
  m : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 5 * ds.length() + 3
  },
  proof_require: positive_prefix(ds, ds.length()),
  proof_ensure: result => common_den(ds, ds.length(), @natural.value(result)),
} {
  let n = @ops.length_nat(m, ds, m[0])
  @ops.tick(m, m[0])
  for i in 0..<n; k = @ops.nat_one(m, m[0]) {
    @ops.charge(m, 2, m[0])
    let d = @ops.get_nat(m, ds, i, m[0])
    let next = @ops.nat_multiply(m, k, d, m[0])
    proof_assert common_den(ds, i + 1, @natural.value(next))
    continue next
  } nobreak {
    k
  } where {
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 5 * i + 3,
    proof_invariant: common_den(ds, i, @natural.value(k)),
  }
}

///|
/// At the common denominator k, job i contributes exactly k/d[i].
fn scaled_numerator(
  ds : FixedArray[@natural.Nat],
  den : @natural.Nat,
  m : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 6 * ds.length() + 3
  },
  proof_require: positive_prefix(ds, ds.length()),
  proof_require: common_den(ds, ds.length(), @natural.value(den)),
  proof_ensure: result => {
    @natural.value(result) == weight_sum(ds, @natural.value(den), ds.length())
  },
} {
  let n = @ops.length_nat(m, ds, m[0])
  @ops.tick(m, m[0])
  for i in 0..<n; num = @ops.nat_zero(m, m[0]) {
    @ops.charge(m, 2, m[0])
    let d = @ops.get_nat(m, ds, i, m[0])
    let term = @ops.nat_ceil_div(m, den, d, m[0])
    proof_assert is_multiple(@natural.value(den), @natural.value(ds[i]))
    proof_assert @natural.value(d) == @natural.value(ds[i])
    proof_assert (@natural.value(term) - 1) * @natural.value(d) <
      @natural.value(den)
    proof_assert is_multiple(@natural.value(den), @natural.value(d))
    proof_assert @natural.value(den) <= @natural.value(term) * @natural.value(d)
    proof_assert @natural.value(term) == @natural.value(den) / @natural.value(d)
    proof_assert @natural.value(den) / @natural.value(d) ==
      @natural.value(den) / @natural.value(ds[i])
    proof_assert @natural.value(term) ==
      scaled_weight(ds, @natural.value(den), i)
    continue @ops.nat_add(m, num, term, m[0])
  } nobreak {
    num
  } where {
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 6 * i + 3,
    proof_invariant: @natural.value(num) ==
    weight_sum(ds, @natural.value(den), i),
  }
}

///|
pub fn fits_at_scale(
  ds : FixedArray[@natural.Nat],
  keys : FixedArray[Int32],
  den : @natural.Nat,
  m : @ops.Meter,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 6 * ds.length() + 5
  },
  proof_require: positive_prefix(ds, ds.length()),
  proof_require: common_den(ds, ds.length(), @natural.value(den)),
  proof_ensure: result => {
    result ==
    (weight_sum(ds, @natural.value(den), ds.length()) <= @natural.value(den))
  },
  proof_require: keys.length() == ds.length() && ds.length() <= 1073741823,
  proof_require: validated_prefix(ds, keys, 2 * ds.length(), ds.length()),
  proof_ensure: result => result → admissible_keys(keys, @natural.value(den)),
  proof_ensure: result => {
    result → valid_instance(ds, keys, @natural.value(den))
  },
  proof_ensure: result => classifies_density(ds, result),
} {
  let num = scaled_numerator(ds, den, m, before)
  let comparison = @ops.nat_compare(m, num, den, m[0])
  let fits = @ops.le(m, comparison, 0, m[0])
  proof_assert fits ==
    (weight_sum(ds, @natural.value(den), ds.length()) <= @natural.value(den))
  fits
}

///|
/// Fill the normalized calendar keys. Returning n means every deadline is
/// positive. Any smaller return value is the index of the first zero.
pub fn clip_deadlines(
  ds : FixedArray[@natural.Nat],
  keys : FixedArray[Int32],
  cap : Int32,
  m : @ops.Meter,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: @ops.spent(m) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(m) <= @natural.value(before) + 11 * ds.length() + 2
  },
  proof_require: keys.length() == ds.length(),
  proof_require: 0 <= cap,
  proof_ensure: result => 0 <= result && result <= ds.length(),
  proof_ensure: result => validated_prefix(ds, keys, cap, result),
} {
  let n = @ops.length_nat(m, ds, m[0])
  @ops.tick(m, m[0])
  for i in 0..<n {
    @ops.charge(m, 2, m[0])
    let d = @ops.get_nat(m, ds, i, m[0])
    let zero = @ops.nat_zero(m, m[0])
    let comparison = @ops.nat_compare(m, d, zero, m[0])
    if @ops.eq(m, comparison, 0, m[0]) {
      proof_assert @natural.value(ds[i]) == 0
      proof_assert validated_prefix(ds, keys, cap, i)
      break i
    }
    proof_assert 0 < @natural.value(d)
    proof_assert @natural.value(d) == @natural.value(ds[i])
    let key = @ops.nat_to_bounded_int(m, d, cap, m[0])
    proof_assert key == clip_value(@natural.value(ds[i]), cap)
    @ops.charge(m, 2, m[0])
    proof_assert positive_prefix(ds, i + 1)
    proof_assert clipped(ds, @ops.after_store(keys, i, key), cap, i + 1)
    proof_assert ∀ k : Int32,
      validated_prefix(ds, keys, cap, k) →
      validated_prefix(ds, @ops.after_store(keys, i, key), cap, k)
    keys[i] = key
    proof_assert positive_prefix(ds, i + 1)
    proof_assert clipped(ds, keys, cap, i + 1)
  } nobreak {
    proof_assert positive_prefix(ds, n)
    proof_assert clipped(ds, keys, cap, n)
    proof_assert n == ds.length()
    proof_assert validated_prefix(ds, keys, cap, n)
    n
  } where {
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: positive_prefix(ds, i),
    proof_invariant: clipped(ds, keys, cap, i),
    proof_invariant: @ops.spent(m) <= @natural.value(before) + 11 * i + 2,
    proof_yield: k => {
      validated_prefix(ds, keys, cap, k) &&
      @ops.spent(m) <= @natural.value(before) + 11 * n + 2
    },
  }
}
