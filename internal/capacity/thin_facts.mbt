// Called only from proof code. The finite cutoff count has already been
// bounded by the number of reserved days through floor(u/2).

///|
pub fn charge_thin(
  h : Int32,
  m : Int32,
  den : Int32,
  w : Int32,
  u : Int32,
  c : Int32,
  a : Int32,
) -> Unit where {
  proof_require: 0 < m,
  proof_require: m <= h,
  proof_require: 0 < den,
  proof_require: m * den <= (h + m) * w,
  proof_require: 0 <= u,
  proof_require: 0 <= c,
  proof_require: c <= reserved_count(h, m, u / 2),
  proof_require: a == reserved_count(h, m, u),
  proof_ensure: (a + c) * den <= w * u,
} {
  proof_assert charged_thin_rows(h, m, den, w, u, c, a)
}
