///|
pub type Meter = FixedArray[@natural.Nat]

///|
pub fn new_meter() -> Meter where {
  proof_ensure: result => result.length() == 1 && spent(result) == 0,
} {
  FixedArray::make(1, @natural.zero())
}

///|
pub fn read(
  m : Meter,
) -> @natural.Nat where {
  proof_require: m.length() == 1,
  proof_ensure: result => @natural.value(result) == spent(m),
} {
  m[0]
}

///|
pub fn charge(
  m : Meter,
  units : Int32,
  before : @natural.Nat,
) -> Unit where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_require: 0 <= units,
  proof_ensure: spent(m) == @natural.value(before) + units,
} {
  m[0] = @natural.add(before, @natural.from_int(units))
}

///|
pub fn tick(
  m : Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: m.length() == 1,
  proof_require: spent(m) == @natural.value(before),
  proof_ensure: spent(m) == @natural.value(before) + 1,
} {
  m[0] = @natural.add(before, @natural.one())
}
