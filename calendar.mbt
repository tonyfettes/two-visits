///|
/// Check a calendar against the deadlines carried by this instance.
pub fn Instance::accepts(
  self : Instance,
  word : FixedArray[Int32],
) -> Bool where {
  proof_ensure: result => result → @edf.legal_calendar(self.deadlines, word),
} {
  @checker.accepts(self.deadlines, word)
}
