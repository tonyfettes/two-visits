///|
/// Select the two-visit contract for one job in a completed calendar.
pub fn establish_job(
  ds : FixedArray[Int32],
  word : FixedArray[Int32],
  j : Int32,
) -> Unit where {
  proof_require: legal_calendar(ds, word),
  proof_require: 0 <= j && j < ds.length(),
  proof_ensure: job_has_pair(ds, word, j),
} {

}
