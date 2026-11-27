///|
pub fn nat_zero(
  m : Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => @natural.value(result) == 0,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.zero()
}

///|
pub fn nat_one(
  m : Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => @natural.value(result) == 1,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.one()
}

///|
pub fn nat_from_int(
  m : Meter,
  x : Int32,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => 0 <= x → @natural.value(result) == x,
  proof_ensure: result => x < 0 → @natural.value(result) == 0,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.from_int(x)
}

///|
pub fn nat_add(
  m : Meter,
  x : @natural.Nat,
  y : @natural.Nat,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => {
    @natural.value(result) == @natural.value(x) + @natural.value(y)
  },
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.add(x, y)
}

///|
pub fn nat_subtract(
  m : Meter,
  x : @natural.Nat,
  y : @natural.Nat,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => {
    @natural.value(y) <= @natural.value(x) →
    @natural.value(result) == @natural.value(x) - @natural.value(y)
  },
  proof_ensure: result => {
    @natural.value(x) < @natural.value(y) → @natural.value(result) == 0
  },
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.subtract(x, y)
}

///|
pub fn nat_multiply(
  m : Meter,
  x : @natural.Nat,
  y : @natural.Nat,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => {
    @natural.value(result) == @natural.value(x) * @natural.value(y)
  },
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.multiply(x, y)
}

///|
pub fn nat_compare(
  m : Meter,
  x : @natural.Nat,
  y : @natural.Nat,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => {
    (result == -1) == (@natural.value(x) < @natural.value(y))
  },
  proof_ensure: result => {
    (result == 0) == (@natural.value(x) == @natural.value(y))
  },
  proof_ensure: result => {
    (result == 1) == (@natural.value(x) > @natural.value(y))
  },
  proof_ensure: result => -1 <= result && result <= 1,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.compare(x, y)
}

///|
pub fn nat_ceil_div(
  m : Meter,
  x : @natural.Nat,
  y : @natural.Nat,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_require: 0 < @natural.value(y),
  proof_ensure: result => {
    @natural.value(result) ==
    (@natural.value(x) + @natural.value(y) - 1) / @natural.value(y)
  },
  proof_ensure: result => {
    (@natural.value(result) - 1) * @natural.value(y) < @natural.value(x)
  },
  proof_ensure: result => {
    @natural.value(x) <= @natural.value(result) * @natural.value(y)
  },
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.ceil_div(x, y)
}

///|
pub fn nat_to_bounded_int(
  m : Meter,
  x : @natural.Nat,
  cap : Int32,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: result => cap <= 0 → result == 0,
  proof_ensure: result => {
    0 < cap && @natural.value(x) <= cap → result == @natural.value(x)
  },
  proof_ensure: result => 0 < cap && cap < @natural.value(x) → result == cap,
  proof_ensure: _result => spent(m) == @natural.value(before) + 1,
} {
  tick(m, before)
  @natural.to_bounded_int(x, cap)
}
