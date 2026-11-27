///|
fn main {
  let cmd = @argparse.Command("two-visits", positionals=[
    @argparse.PositionArg("deadlines", num_args=@argparse.ValueRange(lower=0)),
  ])
  let args = cmd.parse().values.get("deadlines").unwrap_or([])
  let ds = FixedArray::makei(args.length(), i => parse_deadline(args[i]))
  match @visits.Instance::from_deadlines(ds) {
    Ok(instance) => {
      let word = @visits.schedule(instance)
      if !instance.accepts(word) {
        fail("Constructed calendar is invalid")
      }
      println(@json.Json(word).stringify())
    }
    Err(reason) => fail(Repr(reason).to_string())
  }
}

///|
fn parse_deadline(text : String) -> @natural.Nat raise {
  if text.length() == 0 {
    fail("Expected a positive integer deadline")
  }
  let ten = @natural.from_int(10)
  for i in 0..<text.length(); value = @natural.zero() {
    let digit = text[i].to_int() - 48
    if digit < 0 || digit > 9 {
      fail("Expected a decimal deadline: " + text)
    }
    continue @natural.add(
        @natural.multiply(ten, value),
        @natural.from_int(digit),
      )
  } nobreak {
    value
  }
}
