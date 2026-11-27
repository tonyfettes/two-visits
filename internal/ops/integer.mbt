///|
pub fn add(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: -2147483648 <= x + y && x + y <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == x + y,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x + y
}

///|
pub fn sub(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: -2147483648 <= x - y && x - y <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == x - y,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x - y
}

///|
pub fn mul(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: -2147483648 <= x * y && x * y <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == x * y,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x * y
}

///|
pub fn div(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: -2147483648 <= x / y && x / y <= 2147483647,
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_require: y != 0,
  proof_ensure: result => result == x / y,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x / y
}

///|
pub fn lt(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x < y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x < y
}

///|
pub fn le(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x <= y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x <= y
}

///|
pub fn gt(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x > y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x > y
}

///|
pub fn ge(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x >= y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x >= y
}

///|
pub fn eq(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x == y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x == y
}

///|
pub fn ne(
  m : Meter,
  x : Int32,
  y : Int32,
  before : @natural.Nat,
) -> Bool where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => result == (x != y),
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  x != y
}
