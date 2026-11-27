///|
pub(all) struct Input {
  deadlines : FixedArray[Int32]
  last : Int32
  scale : @natural.Nat
}

///|
pub struct Assignment {
  ranks : FixedArray[Int32]
  large : Int32
  weight : @natural.Nat
  budget : @natural.Nat
}

///|
priv struct Totals {
  weight : @natural.Nat
  budget : @natural.Nat
}

///|
fn scaled_weight(
  scale : @natural.Nat,
  deadline : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: deadline <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => @ops.spent(meter) <= @natural.value(before) + 2,
  proof_require: 0 < deadline,
  proof_require: @natural.value(scale) ==
  deadline * (@natural.value(scale) / deadline),
  proof_ensure: q => @natural.value(q) == @natural.value(scale) / deadline,
} {
  let d = @ops.nat_from_int(meter, deadline, before)
  proof_assert @natural.value(d) == deadline
  proof_assert integer_equality(@natural.value(d), deadline)
  let q = @ops.nat_ceil_div(meter, scale, d, meter[0])
  proof_assert (@natural.value(q) - 1) * @natural.value(d) <
    @natural.value(scale)
  proof_assert (@natural.value(q) - 1) * deadline < @natural.value(scale)
  proof_assert @natural.value(scale) <= @natural.value(q) * deadline
  q
}

///|
fn total_weight(
  input : Input,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(meter) <=
    @natural.value(before) + 9 * input.deadlines.length() + 3
  },
  proof_require: @geometry.admissible(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
  ),
  proof_ensure: result => {
    @natural.value(result) ==
    @geometry.weights(
      input.deadlines,
      @natural.value(input.scale),
      input.deadlines.length(),
    )
  },
} {
  let ds = input.deadlines
  let n = @ops.length(meter, ds, before)
  // A range loop charges its final guard upfront and one guard and increment per visit.
  @ops.charge(meter, 1, meter[0])
  for i in 0..<n; so_far = @ops.nat_zero(meter, meter[0]) {
    @ops.charge(meter, 2, meter[0])
    let deadline = @ops.get(meter, ds, i, meter[0])
    proof_assert 0 < deadline && deadline <= input.last
    let x = scaled_weight(input.scale, deadline, meter, meter[0])
    let next = @ops.nat_add(meter, so_far, x, meter[0])
    proof_assert @geometry.weights(ds, @natural.value(input.scale), i + 1) ==
      @geometry.weights(ds, @natural.value(input.scale), i) +
      @geometry.weight(ds, @natural.value(input.scale), i)
    continue next
  } nobreak {
    so_far
  } where {
    proof_invariant: @ops.spent(meter) <= @natural.value(before) + 9 * i + 3,
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: @natural.value(so_far) ==
    @geometry.weights(ds, @natural.value(input.scale), i),
  }
}

///|
fn surplus(
  last : Int32,
  m : Int32,
  w : @natural.Nat,
  k : @natural.Nat,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: last <= 2147483647 && m <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => @ops.spent(meter) <= @natural.value(before) + 5,
  proof_require: 0 <= m && 0 <= last,
  proof_require: m * @natural.value(k) <= last * @natural.value(w),
  proof_ensure: result => {
    @natural.value(result) == last * @natural.value(w) - m * @natural.value(k)
  },
} {
  let last_day = @ops.nat_from_int(meter, last, before)
  proof_assert @natural.value(last_day) == last
  proof_assert integer_equality(@natural.value(last_day), last)
  let paid = @ops.nat_multiply(meter, last_day, w, meter[0])
  proof_assert @natural.value(paid) ==
    @natural.value(last_day) * @natural.value(w)
  let size = @ops.nat_from_int(meter, m, meter[0])
  proof_assert @natural.value(size) == m
  proof_assert integer_equality(@natural.value(size), m)
  let baseline = @ops.nat_multiply(meter, size, k, meter[0])
  proof_assert @natural.value(baseline) ==
    @natural.value(size) * @natural.value(k)
  proof_assert @natural.value(paid) == last * @natural.value(w)
  proof_assert @natural.value(baseline) == m * @natural.value(k)
  @ops.nat_subtract(meter, paid, baseline, meter[0])
}

///|
fn measure_block(
  input : Input,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Totals where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(meter) <=
    @natural.value(before) + 9 * input.deadlines.length() + 9
  },
  proof_require: @geometry.admissible(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
  ),
  proof_ensure: t => {
    measured(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      t.weight,
      t.budget,
    )
  },
  proof_ensure: t => {
    @geometry.classified(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      @natural.value(t.weight),
      @natural.value(t.budget),
    )
  },
} {
  let ds = input.deadlines
  let w = total_weight(input, meter, before)
  proof_assert 0 <=
    @geometry.gap_budget(
      ds,
      input.last,
      @natural.value(input.scale),
      ds.length(),
    )
  let n = @ops.length(meter, ds, meter[0])
  proof_assert @geometry.gap_budget(
      ds,
      input.last,
      @natural.value(input.scale),
      n,
    ) ==
    input.last * @geometry.weights(ds, @natural.value(input.scale), n) -
    n * @natural.value(input.scale)
  proof_assert n == ds.length()
  proof_assert integer_equality(n, ds.length())
  proof_assert @natural.value(w) ==
    @geometry.weights(ds, @natural.value(input.scale), ds.length())
  proof_assert integer_equality(
    @natural.value(w),
    @geometry.weights(ds, @natural.value(input.scale), n),
  )
  proof_assert input.last * @natural.value(w) -
    ds.length() * @natural.value(input.scale) ==
    @geometry.gap_budget(
      ds,
      input.last,
      @natural.value(input.scale),
      ds.length(),
    )
  proof_assert n * @natural.value(input.scale) <= input.last * @natural.value(w)
  let b = surplus(input.last, n, w, input.scale, meter, meter[0])
  proof_assert @natural.value(b) ==
    input.last * @natural.value(w) - n * @natural.value(input.scale)
  proof_assert @natural.value(b) ==
    input.last * @natural.value(w) - ds.length() * @natural.value(input.scale)
  proof_assert @natural.value(b) ==
    @geometry.gap_budget(
      ds,
      input.last,
      @natural.value(input.scale),
      ds.length(),
    )
  proof_assert measured(ds, input.last, @natural.value(input.scale), w, b)
  proof_assert @geometry.classified(
    ds,
    input.last,
    @natural.value(input.scale),
    @natural.value(w),
    @natural.value(b),
  )
  { weight: w, budget: b, }
}

///|
fn gap_exceeds_budget(
  ds : FixedArray[Int32],
  last : Int32,
  i : Int32,
  totals : Totals,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Bool where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: 0 <= i && i < ds.length(),
  proof_require: 0 <= ds[i] && ds[i] <= last && last <= 2147483647,
  proof_ensure: _result => @ops.spent(meter) == @natural.value(before) + 7,
  proof_ensure: result => {
    result ==
    @geometry.large_at(
      ds,
      last,
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      i,
    )
  },
  proof_ensure: result => {
    !result →
    (last - ds[i]) * @natural.value(totals.weight) <=
    @natural.value(totals.budget)
  },
} {
  let deadline = @ops.get(meter, ds, i, before)
  let gap_days = @ops.sub(meter, last, deadline, meter[0])
  let gap = @ops.nat_from_int(meter, gap_days, meter[0])
  proof_assert gap_days == last - ds[i] && 0 <= gap_days
  proof_assert @natural.value(gap) == gap_days
  proof_assert integer_equality(@natural.value(gap), gap_days)
  proof_assert integer_equality(@natural.value(gap), last - ds[i])
  let charged = @ops.nat_multiply(meter, gap, totals.weight, meter[0])
  proof_assert @natural.value(charged) ==
    @natural.value(gap) * @natural.value(totals.weight)
  proof_assert @natural.value(charged) ==
    (last - ds[i]) * @natural.value(totals.weight)
  let cmp = @ops.nat_compare(meter, charged, totals.budget, meter[0])
  @ops.gt(meter, cmp, 0, meter[0])
}

///|
fn is_large(
  input : Input,
  totals : Totals,
  i : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Bool where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => @ops.spent(meter) <= @natural.value(before) + 7,
  proof_require: 0 <= i && i < input.deadlines.length(),
  proof_require: @geometry.classified(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
  ),
  proof_ensure: result => {
    result →
    @geometry.step_allowed(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      i,
    )
  },
  proof_ensure: result => {
    !result →
    @geometry.remaining_small(
      input.deadlines,
      input.last,
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      i,
    )
  },
} {
  let large = gap_exceeds_budget(
    input.deadlines,
    input.last,
    i,
    totals,
    meter,
    before,
  )
  large
}

///|
priv struct Placement {
  rank : Int32
  prefix : @natural.Nat
}

///|
fn next_placement(
  input : Input,
  totals : Totals,
  i : Int32,
  prefix : @natural.Nat,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Placement where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => @ops.spent(meter) <= @natural.value(before) + 13,
  proof_require: 0 <= i && i < input.deadlines.length(),
  proof_require: @geometry.classified(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
  ),
  proof_require: @geometry.step_allowed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    i,
  ),
  proof_require: @geometry.prefix_amount(
    input.deadlines,
    input.last,
    i,
    @natural.value(prefix),
  ),
  proof_ensure: p => {
    @geometry.prefix_amount(
      input.deadlines,
      input.last,
      i + 1,
      @natural.value(p.prefix),
    )
  },
  proof_ensure: p => {
    p.rank ==
    @geometry.desired_rank(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.budget),
      i,
    )
  },
  proof_ensure: p => {
    1 <= p.rank &&
    p.rank <= input.deadlines.length() &&
    input.last - input.deadlines.length() + p.rank <= input.deadlines[i]
  },
} {
  let ds = input.deadlines
  let n = @ops.length(meter, ds, before)
  proof_assert 0 <= n && n <= input.last
  let h = @ops.sub(meter, input.last, n, meter[0])
  let deadline = @ops.get(meter, ds, i, meter[0])
  proof_assert 0 < deadline && deadline <= input.last
  let gap_days = @ops.sub(meter, input.last, deadline, meter[0])
  let gap = @ops.nat_from_int(meter, gap_days, meter[0])
  proof_assert @natural.value(gap) == input.last - ds[i]
  let p = @ops.nat_add(meter, prefix, gap, meter[0])
  proof_assert @geometry.gap_sum(ds, input.last, i + 1) ==
    @geometry.gap_sum(ds, input.last, i) + (input.last - ds[i])
  proof_assert @geometry.prefix_amount(ds, input.last, i + 1, @natural.value(p))
  proof_assert 0 < @natural.value(totals.budget)
  let e = scaled_endpoint(input, totals.budget, p, i, meter, meter[0])
  proof_assert 0 <= @natural.value(e) && @natural.value(e) <= ds[i]
  let day = @ops.nat_to_bounded_int(meter, e, input.last, meter[0])
  proof_assert day == @natural.value(e)
  proof_assert 0 <= day && day <= input.last
  proof_assert 0 <= h && h <= input.last
  proof_assert i < input.last
  let shifted = @ops.sub(meter, day, h, meter[0])
  let earliest = @ops.add(meter, i, 1, meter[0])
  let rank = if @ops.gt(meter, shifted, earliest, meter[0]) {
    shifted
  } else {
    earliest
  }
  proof_assert input.last - ds.length() + (i + 1) <= ds[i]
  proof_assert h == input.last - ds.length() && day <= ds[i]
  proof_assert h + shifted == day && earliest == i + 1
  proof_assert shifted ==
    @geometry.endpoint(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.budget),
      i,
    ) -
    (input.last - ds.length())
  proof_assert @geometry.maximum_rank(
    i + 1,
    shifted,
    @geometry.desired_rank(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.budget),
      i,
    ),
  )
  proof_assert shifted > earliest → rank == shifted
  proof_assert shifted <= earliest → rank == earliest
  proof_assert rank ==
    @geometry.desired_rank(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.budget),
      i,
    )
  proof_assert rank == shifted || rank == earliest
  proof_assert h + rank <= ds[i]
  { rank, prefix: p, }
}

///|
fn scaled_endpoint(
  input : Input,
  budget : @natural.Nat,
  prefix : @natural.Nat,
  i : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> @natural.Nat where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: @natural.value(budget) > 0,
  proof_require: @geometry.prefix_amount(
    input.deadlines,
    input.last,
    i + 1,
    @natural.value(prefix),
  ),
  proof_ensure: result => {
    @natural.value(result) ==
    @geometry.endpoint(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      @natural.value(budget),
      i,
    )
  },
  proof_ensure: _result => @ops.spent(meter) == @natural.value(before) + 2,
} {
  proof_assert integer_equality(
    @natural.value(prefix),
    @geometry.gap_sum(input.deadlines, input.last, i + 1),
  )
  let scaled = @ops.nat_multiply(meter, input.scale, prefix, before)
  proof_assert @natural.value(scaled) ==
    @natural.value(input.scale) *
    @geometry.gap_sum(input.deadlines, input.last, i + 1)
  @ops.nat_ceil_div(meter, scaled, budget, meter[0])
}

///|
fn count_large(
  input : Input,
  totals : Totals,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Int32 where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(meter) <=
    @natural.value(before) + 11 * input.deadlines.length() + 2
  },
  proof_require: @geometry.classified(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
  ),
  proof_ensure: n => {
    @geometry.classified_prefix(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      n,
    )
  },
} {
  let ds = input.deadlines
  let n = @ops.length(meter, ds, before)
  @ops.charge(meter, 1, meter[0])
  for i in 0..<n {
    @ops.charge(meter, 2, meter[0])
    if !is_large(input, totals, i, meter, meter[0]) {
      proof_assert @geometry.remaining_small(
        ds,
        input.last,
        @natural.value(totals.weight),
        @natural.value(totals.budget),
        i,
      )
      proof_assert @geometry.classified_prefix(
        ds,
        input.last,
        @natural.value(input.scale),
        @natural.value(totals.weight),
        @natural.value(totals.budget),
        i,
      )
      break i
    }
    proof_assert @geometry.available_steps(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      i + 1,
    )
    proof_assert i + 1 == n →
    @geometry.available_steps(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      n,
    )
  } nobreak {
    proof_assert n == ds.length()
    proof_assert @geometry.remaining_small(
      ds,
      input.last,
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      n,
    )
    proof_assert @geometry.available_steps(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      n,
    )
    proof_assert @geometry.classified_prefix(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      n,
    )
    n
  } where {
    proof_invariant: @ops.spent(meter) <= @natural.value(before) + 11 * i + 2,
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: @geometry.available_steps(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      i,
    ),
    proof_yield: n => {
      @ops.spent(meter) <= @natural.value(before) + 11 * ds.length() + 2 &&
      @geometry.classified_prefix(
        ds,
        input.last,
        @natural.value(input.scale),
        @natural.value(totals.weight),
        @natural.value(totals.budget),
        n,
      )
    },
  }
}

///|
/// Add one proven endpoint to the increasing prefix of reserved ranks.
fn store_large_rank(
  input : Input,
  totals : Totals,
  ranks : FixedArray[Int32],
  i : Int32,
  rank : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_require: 0 <= i && i < input.deadlines.length(),
  proof_require: ranks.length() == input.deadlines.length(),
  proof_require: @geometry.placed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    ranks,
    i,
  ),
  proof_require: @geometry.step_allowed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    i,
  ),
  proof_require: rank ==
  @geometry.desired_rank(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.budget),
    i,
  ),
  proof_require: 1 <= rank && rank <= input.deadlines.length(),
  proof_require: input.last - input.deadlines.length() + rank <=
  input.deadlines[i],
  proof_ensure: @ops.spent(meter) == @natural.value(before) + 2,
  proof_ensure: @geometry.placed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    ranks,
    i + 1,
  ),
} {
  @ops.charge(meter, 2, before)
  proof_assert @geometry.placed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    @geometry.store(ranks, i, rank),
    i + 1,
  )
  ranks[i] = rank
}

///|
fn place_large(
  input : Input,
  totals : Totals,
  ranks : FixedArray[Int32],
  large : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: @ops.spent(meter) <= @natural.value(before) + 19 * large + 2,
  proof_require: @geometry.classified(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
  ),
  proof_require: @geometry.classified_prefix(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    large,
  ),
  proof_require: ranks.length() == input.deadlines.length(),
  proof_ensure: @geometry.placed(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    ranks,
    large,
  ),
} {
  let ds = input.deadlines
  @ops.charge(meter, 1, before)
  proof_assert @geometry.fits(ds, input.last, ranks, 0)
  proof_assert @geometry.increasing(ranks, 0)
  proof_assert @geometry.large_positions(
    ds,
    input.last,
    ranks,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    0,
  )
  proof_assert @geometry.placed(
    ds,
    input.last,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    ranks,
    0,
  )
  for i in 0..<large; prefix = @ops.nat_zero(meter, meter[0]) {
    @ops.charge(meter, 2, meter[0])
    let p = next_placement(input, totals, i, prefix, meter, meter[0])
    store_large_rank(input, totals, ranks, i, p.rank, meter, meter[0])
    continue p.prefix
  } where {
    proof_invariant: @ops.spent(meter) <= @natural.value(before) + 19 * i + 2,
    proof_invariant: 0 <= i && i <= large,
    proof_invariant: @geometry.placed(
      ds,
      input.last,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      ranks,
      i,
    ),
    proof_invariant: @natural.value(prefix) ==
    @geometry.gap_sum(ds, input.last, i),
  }
}

///|
fn fill_small(
  input : Input,
  totals : Totals,
  ranks : FixedArray[Int32],
  large : Int32,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Unit where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: @ops.spent(meter) <=
  @natural.value(before) + 12 * input.deadlines.length() + 2,
  proof_require: @geometry.admissible(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
  ),
  proof_require: 0 <= large &&
  large <= ranks.length() &&
  ranks.length() == input.deadlines.length(),
  proof_require: @geometry.fits(input.deadlines, input.last, ranks, large),
  proof_require: @geometry.increasing(ranks, large),
  proof_require: @geometry.large_positions(
    input.deadlines,
    input.last,
    ranks,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    large,
  ),
  proof_ensure: @geometry.fits(
    input.deadlines,
    input.last,
    ranks,
    ranks.length(),
  ),
  proof_ensure: @geometry.distinct(ranks, ranks.length()),
  proof_ensure: @geometry.large_positions(
    input.deadlines,
    input.last,
    ranks,
    @natural.value(input.scale),
    @natural.value(totals.weight),
    @natural.value(totals.budget),
    large,
  ),
} {
  let ds = input.deadlines
  let n = @ops.length(meter, ds, before)
  @ops.charge(meter, 1, meter[0])
  proof_assert swept(ranks, large, 0, large, 0)
  proof_assert @geometry.distinct(ranks, large)
  for i in 0..<n; used = 0, next = large {
    @ops.charge(meter, 2, meter[0])
    let day = @ops.add(meter, i, 1, meter[0])
    let occupied = if @ops.lt(meter, used, large, meter[0]) {
      let reserved = @ops.get(meter, ranks, used, meter[0])
      @ops.eq(meter, reserved, day, meter[0])
    } else {
      false
    }
    proof_assert occupied == (used < large && ranks[used] == day)
    proof_assert day == i + 1
    if occupied {
      proof_assert used < large && ranks[used] == i + 1
      proof_assert swept(ranks, large, used + 1, next, i + 1)
      let next_used = @ops.add(meter, used, 1, meter[0])
      continue next_used, next
    } else {
      proof_assert used <= large
      proof_assert used == large || ranks[used] != day
      proof_assert used == large || i < ranks[used]
      proof_assert used == large || (i < ranks[used] && ranks[used] != day)
      proof_assert used == large || i + 1 < ranks[used]
      proof_assert free_rank(ranks, large, used, i + 1)
      proof_assert @geometry.fits(ds, input.last, ranks, large)
      proof_assert room_for_free(ranks, ds, input.last, large, used, i)
      proof_assert large + i - used < ds.length()
      proof_assert next < ranks.length()
      proof_assert ∀ j : Int32, 0 <= j && j < next → ranks[j] != i + 1
      proof_assert @geometry.increasing(
        @geometry.store(ranks, next, i + 1),
        large,
      )
      proof_assert @geometry.large_positions(
        ds,
        input.last,
        @geometry.store(ranks, next, i + 1),
        @natural.value(input.scale),
        @natural.value(totals.weight),
        @natural.value(totals.budget),
        large,
      )
      proof_assert i <= next
      proof_assert 1 <= day && day <= ds.length()
      proof_assert input.last - ds.length() + next + 1 <= ds[next]
      proof_assert input.last - ds.length() + day <= ds[next]
      proof_assert @geometry.fits(
        ds,
        input.last,
        @geometry.store(ranks, next, day),
        next + 1,
      )
      proof_assert @geometry.distinct(
        @geometry.store(ranks, next, day),
        next + 1,
      )
      proof_assert swept(
        @geometry.store(ranks, next, day),
        large,
        used,
        next + 1,
        i + 1,
      )
      @ops.charge(meter, 2, meter[0])
      ranks[next] = day
      proof_assert @geometry.fits(ds, input.last, ranks, next + 1)
      proof_assert @geometry.distinct(ranks, next)
      proof_assert @geometry.distinct(ranks, next + 1)
      let next_job = @ops.add(meter, next, 1, meter[0])
      continue used, next_job
    }
  } where {
    proof_invariant: @ops.spent(meter) <= @natural.value(before) + 12 * i + 2,
    proof_invariant: 0 <= i && i <= ds.length(),
    proof_invariant: 0 <= used &&
    used <= large &&
    large <= next &&
    next <= ranks.length(),
    proof_invariant: next == large + i - used,
    proof_invariant: @geometry.fits(ds, input.last, ranks, next),
    proof_invariant: @geometry.distinct(ranks, next),
    proof_invariant: @geometry.increasing(ranks, large),
    proof_invariant: @geometry.large_positions(
      ds,
      input.last,
      ranks,
      @natural.value(input.scale),
      @natural.value(totals.weight),
      @natural.value(totals.budget),
      large,
    ),
    proof_invariant: swept(ranks, large, used, next, i),
  }
}

///|
pub fn assign_block(
  input : Input,
  meter : @ops.Meter,
  before : @natural.Nat,
) -> Assignment where {
  proof_require: input.last <= 2147483647,
  proof_require: meter.length() == 1,
  proof_require: @ops.spent(meter) == @natural.value(before),
  proof_ensure: _result => {
    @ops.spent(meter) <=
    @natural.value(before) + 64 * input.deadlines.length() + 32
  },
  proof_require: @geometry.admissible(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
  ),
  proof_ensure: a => {
    assignment_valid(
      input.deadlines,
      input.last,
      @natural.value(input.scale),
      a,
    )
  },
} {
  let n = @ops.length(meter, input.deadlines, before)
  let ranks = @ops.make(meter, n, 0, meter[0])
  // Accumulate the verified charges of allocation, measurement, classification and both placement passes.
  proof_assert @ops.spent(meter) == @natural.value(before) + n + 2
  let totals = measure_block(input, meter, meter[0])
  proof_assert @ops.spent(meter) <= @natural.value(before) + 10 * n + 11
  proof_assert measured(
    input.deadlines,
    input.last,
    @natural.value(input.scale),
    totals.weight,
    totals.budget,
  )
  let large = count_large(input, totals, meter, meter[0])
  proof_assert @ops.spent(meter) <= @natural.value(before) + 21 * n + 13
  proof_assert 0 <= large && large <= n
  place_large(input, totals, ranks, large, meter, meter[0])
  proof_assert @ops.spent(meter) <=
    @natural.value(before) + 21 * n + 19 * large + 15
  fill_small(input, totals, ranks, large, meter, meter[0])
  proof_assert @ops.spent(meter) <=
    @natural.value(before) + 33 * n + 19 * large + 17
  proof_assert 33 * n + 19 * large + 17 <= 52 * n + 17 &&
    52 * n + 17 <= 64 * n + 32
  { ranks, large, weight: totals.weight, budget: totals.budget, }
}
