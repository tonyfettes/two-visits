///|
/// Bijective base two. Digits have weights one and two, so every finite
/// representation is canonical and each recursive operand is smaller.
pub enum Nat {
  Zero
  One(Nat)
  Two(Nat)
}

///|
pub fn zero() -> Nat where { proof_ensure: result => value(result) == 0, } {
  Zero
}

///|
pub fn one() -> Nat where { proof_ensure: result => value(result) == 1, } {
  One(Zero)
}

///|
fn successor(
  x : Nat,
) -> Nat where {
  proof_decrease: x,
  proof_ensure: result => value(result) == value(x) + 1,
} {
  match x {
    Zero => One(Zero)
    One(h) => Two(h)
    Two(h) => One(successor(h))
  }
}

///|
pub fn add(
  x : Nat,
  y : Nat,
) -> Nat where {
  proof_decrease: x,
  proof_ensure: result => value(result) == value(x) + value(y),
} {
  match (x, y) {
    (Zero, _) => y
    (_, Zero) => x
    (One(a), One(b)) => Two(add(a, b))
    (One(a), Two(b)) | (Two(a), One(b)) => One(successor(add(a, b)))
    (Two(a), Two(b)) => Two(successor(add(a, b)))
  }
}

///|
fn twice(
  x : Nat,
) -> Nat where {
  proof_decrease: x,
  proof_ensure: result => value(result) == 2 * value(x),
} {
  match x {
    Zero => Zero
    One(h) => Two(twice(h))
    Two(h) => Two(One(h))
  }
}

///|
pub fn multiply(
  x : Nat,
  y : Nat,
) -> Nat where {
  proof_decrease: x,
  proof_ensure: result => value(result) == value(x) * value(y),
} {
  match x {
    Zero => Zero
    One(h) => add(twice(multiply(h, y)), y)
    Two(h) => twice(add(multiply(h, y), y))
  }
}

///|
pub fn compare(
  x : Nat,
  y : Nat,
) -> Int32 where {
  proof_decrease: x,
  proof_ensure: result => result == sign(value(x), value(y)),
} {
  match (x, y) {
    (Zero, Zero) => 0
    (Zero, _) => -1
    (_, Zero) => 1
    (One(a), One(b)) | (Two(a), Two(b)) => compare(a, b)
    (One(a), Two(b)) => if compare(a, b) <= 0 { -1 } else { 1 }
    (Two(a), One(b)) => if compare(a, b) >= 0 { 1 } else { -1 }
  }
}

///|
pub fn from_int(
  n : Int32,
) -> Nat where {
  proof_decrease: n,
  proof_ensure: result => value(result) == clamp_value(n, n),
} {
  if n <= 0 {
    Zero
  } else {
    // Bound each intermediate by the machine integer supplied by the caller.
    proof_assert 0 <= n - 1 && n - 1 < n
    let half = (n - 1) / 2
    proof_assert 0 <= 2 * half && 2 * half <= n - 1
    proof_assert 1 <= n - 2 * half && n - 2 * half <= n
    let high = from_int(half)
    if n - 2 * half == 1 {
      One(high)
    } else {
      Two(high)
    }
  }
}

///|
fn append_digit(
  high : Int32,
  digit : Int32,
  cap : Int32,
) -> Int32 where {
  proof_require: 0 <= high && 0 < digit && 0 <= cap,
  proof_ensure: result => result == clamp_value(2 * high + digit, cap),
} {
  if cap < digit {
    cap
  } else {
    proof_assert 0 <= cap - digit && cap - digit <= cap
    if high > (cap - digit) / 2 {
      cap
    } else {
      proof_assert 0 <= 2 * high && 2 * high <= cap - digit
      proof_assert 2 * high + digit <= cap
      high * 2 + digit
    }
  }
}

///|
pub fn to_bounded_int(
  x : Nat,
  cap : Int32,
) -> Int32 where {
  proof_decrease: x,
  proof_ensure: result => result == clamp_value(value(x), cap),
} {
  if cap <= 0 {
    0
  } else {
    match x {
      Zero => 0
      One(h) => append_digit(to_bounded_int(h, cap), 1, cap)
      Two(h) => append_digit(to_bounded_int(h, cap), 2, cap)
    }
  }
}

///|
fn predecessor(
  x : Nat,
) -> Nat where {
  proof_ensure: result => value(result) == monus(value(x), 1),
} {
  match x {
    Zero => Zero
    One(h) => twice(h)
    Two(h) => One(h)
  }
}

///|
pub fn subtract(
  x : Nat,
  y : Nat,
) -> Nat where {
  proof_decrease: x,
  proof_ensure: result => value(result) == monus(value(x), value(y)),
} {
  match (x, y) {
    (Zero, _) => Zero
    (_, Zero) => x
    (One(a), One(b)) | (Two(a), Two(b)) => twice(subtract(a, b))
    (One(a), Two(b)) => predecessor(twice(subtract(a, b)))
    (Two(a), One(b)) =>
      if compare(a, b) < 0 {
        Zero
      } else {
        One(subtract(a, b))
      }
  }
}

///|
priv struct Division {
  quotient : Nat
  remainder : Nat
}

///|
/// Extend the quotient by one digit. Bringing down a digit yields at most
/// twice the divisor, including equality for the bijective digit two.
fn extend_quotient(
  q : Nat,
  carry : Nat,
  divisor : Nat,
) -> Division where {
  proof_require: 0 < value(divisor),
  proof_require: value(carry) <= 2 * value(divisor),
  proof_ensure: result => {
    value(result.quotient) * value(divisor) + value(result.remainder) ==
    2 * value(q) * value(divisor) + value(carry)
  },
  proof_ensure: result => value(result.remainder) < value(divisor),
} {
  if compare(carry, divisor) < 0 {
    proof_assert value(carry) < value(divisor)
    { quotient: twice(q), remainder: carry, }
  } else {
    let rest = subtract(carry, divisor)
    proof_assert value(carry) == value(divisor) + value(rest)
    proof_assert value(rest) <= value(divisor)
    if compare(rest, divisor) == 0 {
      proof_assert value(carry) == 2 * value(divisor)
      proof_assert (2 * value(q) + 2) * value(divisor) ==
        2 * value(q) * value(divisor) + value(carry)
      { quotient: Two(q), remainder: Zero, }
    } else {
      proof_assert value(rest) < value(divisor)
      proof_assert (2 * value(q) + 1) * value(divisor) + value(rest) ==
        2 * value(q) * value(divisor) + value(carry)
      { quotient: One(q), remainder: rest, }
    }
  }
}

///|
fn divide(
  x : Nat,
  divisor : Nat,
) -> Division where {
  proof_decrease: x,
  proof_require: 0 < value(divisor),
  proof_ensure: result => {
    division_law(x, divisor, result.quotient, result.remainder)
  },
} {
  match x {
    Zero => { quotient: Zero, remainder: Zero, }
    One(h) => {
      let prev = divide(h, divisor)
      proof_assert value(h) ==
        value(prev.quotient) * value(divisor) + value(prev.remainder)
      proof_assert value(One(prev.remainder)) <= 2 * value(divisor)
      proof_assert value(x) ==
        2 * value(prev.quotient) * value(divisor) + value(One(prev.remainder))
      extend_quotient(prev.quotient, One(prev.remainder), divisor)
    }
    Two(h) => {
      let prev = divide(h, divisor)
      proof_assert value(h) ==
        value(prev.quotient) * value(divisor) + value(prev.remainder)
      // Here a carry of exactly twice the divisor is possible.
      proof_assert value(Two(prev.remainder)) <= 2 * value(divisor)
      proof_assert value(x) ==
        2 * value(prev.quotient) * value(divisor) + value(Two(prev.remainder))
      extend_quotient(prev.quotient, Two(prev.remainder), divisor)
    }
  }
}

///|
pub fn ceil_div(
  x : Nat,
  divisor : Nat,
) -> Nat where {
  proof_require: 0 < value(divisor),
  proof_ensure: result => (value(result) - 1) * value(divisor) < value(x),
  proof_ensure: result => value(x) <= value(result) * value(divisor),
} {
  let parts = divide(x, divisor)
  proof_assert value(x) ==
    value(parts.quotient) * value(divisor) + value(parts.remainder)
  proof_assert 0 <= value(parts.remainder) &&
    value(parts.remainder) < value(divisor)
  match parts.remainder {
    Zero => {
      proof_assert value(x) == value(parts.quotient) * value(divisor)
      proof_assert (value(parts.quotient) - 1) * value(divisor) ==
        value(x) - value(divisor)
      parts.quotient
    }
    _ => {
      proof_assert 0 < value(parts.remainder)
      proof_assert value(parts.quotient) * value(divisor) < value(x)
      proof_assert value(x) < (value(parts.quotient) + 1) * value(divisor)
      successor(parts.quotient)
    }
  }
}
