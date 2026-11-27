///|
/// Restore the original arbitrary-precision deadline for every job.
pub fn establish_calendar(
  raw : FixedArray[@natural.Nat],
  ds : FixedArray[Int32],
  word : FixedArray[Int32],
) -> Unit where {
  proof_require: ds.length() == raw.length(),
  proof_require: @density.validated_prefix(
    raw,
    ds,
    2 * raw.length(),
    raw.length(),
  ),
  proof_require: @edf.legal_calendar(ds, word),
  proof_ensure: legal_for_input(raw, word),
} {

}
