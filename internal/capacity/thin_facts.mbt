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
  if c == 0 {
    if u <= h {
      proof_assert a == 0 && 0 <= m * u
    } else if u < h + m {
      proof_assert a == u - h && 0 <= h * (h + m - u)
    } else {
      proof_assert a == m && m * (h + m) <= m * u
    }
  } else {
    proof_assert a <= m && c <= m && h + c <= u / 2
    proof_assert (a + c) * (h + m) <= (m + c) * (h + m)
    proof_assert 0 <= (m - c) * (h - m)
    proof_assert (m + c) * (h + m) <= m * (2 * (h + c))
    proof_assert 2 * (h + c) <= u && m * (2 * (h + c)) <= m * u
  }
  proof_assert (a + c) * (h + m) <= m * u
  proof_assert (a + c) * (h + m) * den <= m * u * den
  proof_assert m * den * u <= (h + m) * w * u
  proof_assert (a + c) * den * (h + m) <= w * u * (h + m)
}
