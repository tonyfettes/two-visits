///|
/// Check each day and the two visits for each job.
pub fn accepts(
  ds : FixedArray[Int32],
  word : FixedArray[Int32],
) -> Bool where {
  proof_ensure: result => result → @edf.legal_calendar(ds, word),
} {
  let n = ds.length()
  if n > 1073741823 || word.length() != 2 * n {
    false
  } else {
    let first = FixedArray::make(n, 0)
    let second = FixedArray::make(n, 0)
    for t in 0..<word.length() {
      let j = word[t]
      if j >= 0 && j < n {
        if first[j] == 0 {
          first[j] = t + 1
        } else {
          second[j] = t + 1
        }
      }
    } where {
      proof_invariant: 0 <= t && t <= word.length(),
    }
    if check_days(word, first, second) && check_pairs(ds, word, first, second) {
      proof_assert first.length() == ds.length()
      proof_assert @edf.ids_in_range(word, ds.length())
      proof_assert @edf.legal_calendar(ds, word)
      true
    } else {
      false
    }
  }
}

///|
fn check_days(
  word : FixedArray[Int32],
  first : FixedArray[Int32],
  second : FixedArray[Int32],
) -> Bool where {
  proof_require: first.length() == second.length(),
  proof_ensure: result => {
    result → @edf.covers_prefix(word, first, second, word.length())
  },
} {
  for t in 0..<word.length() {
    let j = word[t]
    if j < 0 || j >= first.length() || (first[j] != t + 1 && second[j] != t + 1) {
      break false
    }
    proof_assert 0 <= word[t] && word[t] < first.length()
    proof_assert @edf.is_visit(t, first[word[t]], second[word[t]])
    proof_assert @edf.covers_prefix(word, first, second, t + 1)
  } nobreak {
    true
  } where {
    proof_invariant: 0 <= t && t <= word.length(),
    proof_invariant: @edf.covers_prefix(word, first, second, t),
    proof_yield: ok => {
      ok → @edf.covers_prefix(word, first, second, word.length())
    },
  }
}

///|
fn check_pairs(
  ds : FixedArray[Int32],
  word : FixedArray[Int32],
  first : FixedArray[Int32],
  second : FixedArray[Int32],
) -> Bool where {
  proof_require: ds.length() == first.length(),
  proof_require: ds.length() == second.length(),
  proof_require: @edf.covers_prefix(word, first, second, word.length()),
  proof_ensure: result => result → @edf.all_have_pairs(ds, word, ds.length()),
} {
  for j in 0..<ds.length() {
    let a = first[j]
    let b = second[j]
    if a < 1 ||
      b <= a ||
      b > word.length() ||
      a > ds[j] ||
      b - a > ds[j] ||
      word[a - 1] != j ||
      word[b - 1] != j {
      break false
    }
    proof_assert 1 <= a && a < b
    proof_assert a <= ds[j] && b - a <= ds[j]
    proof_assert @edf.legal_pair(ds[j], a, b)
    proof_assert ∀ t : Int32,
      0 <= t && t < word.length() && word[t] == j →
      @edf.is_visit(t, first[j], second[j])
    proof_assert @edf.visits_meet_deadline(ds[j], word, j, a, b)
    proof_assert @edf.has_pair(ds, word, j, a, b)
    proof_assert @edf.job_has_pair(ds, word, j)
    proof_assert ∀ i : Int32, 0 <= i && i < j + 1 → i == j || i < j
    proof_assert @edf.all_have_pairs(ds, word, j + 1)
  } nobreak {
    true
  } where {
    proof_invariant: 0 <= j && j <= ds.length(),
    proof_invariant: @edf.all_have_pairs(ds, word, j),
    proof_yield: ok => ok → @edf.all_have_pairs(ds, word, ds.length()),
  }
}
