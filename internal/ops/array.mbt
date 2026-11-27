///|
pub fn make(
  m : Meter,
  n : Int32,
  item : Int32,
  before : @natural.Nat,
) -> FixedArray[Int32] where {
  proof_require: 0 <= n && n <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result.length() == n,
  proof_ensure: result => ∀ i : Int32, 0 <= i && i < n → result[i] == item,
  proof_ensure: _result => spent(m) == @natural.value(before) + n + 1,
} {
  charge(m, n, before)
  tick(m, m[0])
  FixedArray::make(n, item)
}

///|
pub fn get(
  m : Meter,
  a : FixedArray[Int32],
  i : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: 0 <= i && i < a.length(),
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == a[i],
  proof_ensure: _result => spent(m) == @natural.value(before) + 2,
} {
  charge(m, 2, before)
  a[i]
}

///|
pub fn length(
  m : Meter,
  a : FixedArray[Int32],
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == a.length(),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  a.length()
}

///|
pub fn get_nat(
  m : Meter,
  a : FixedArray[@natural.Nat],
  i : Int32,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: 0 <= i && i < a.length(),
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => @natural.value(result) == @natural.value(a[i]),
  proof_ensure: _result => spent(m) == @natural.value(before) + 2,
} {
  charge(m, 2, before)
  a[i]
}

///|
pub fn length_nat(
  m : Meter,
  a : FixedArray[@natural.Nat],
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == a.length(),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  a.length()
}
