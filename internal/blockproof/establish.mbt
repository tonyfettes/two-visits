///|
/// Transport the concrete block certificate into a caller's proof.
pub fn establish_cutoff(
  ds : FixedArray[Int32],
  last : Int32,
  den : Int32,
  a : @heavy.Assignment,
  u : Int32,
) -> Unit where {
  proof_require: @heavy.admissible(ds, last, den),
  proof_require: @heavy.assignment_valid(ds, last, den, a),
  proof_require: 0 < ds.length(),
  proof_require: 0 <= u,
  proof_ensure: covers_cutoff(ds, last, den, a, u),
} {
  ()
}

///|
/// Substitute observed counts and the exact block weight into the cutoff bound.
pub fn specialize_cutoff(
  ds : FixedArray[Int32],
  last : Int32,
  den : Int32,
  a : @heavy.Assignment,
  u : Int32,
  dates : Int32,
  due : Int32,
  weight : Int32,
) -> Unit where {
  proof_require: covers_cutoff(ds, last, den, a, u),
  proof_require: dates ==
  @capacity.reserved_count(last - ds.length(), ds.length(), u),
  proof_require: due == assigned_due(ds, last, a, u),
  proof_require: weight == @natural.value(a.weight),
  proof_ensure: funded_work(dates + due, den, weight, u),
} {
  ()
}
