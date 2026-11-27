# two-visits

A MoonBit scheduler and machine-checked proof for the finite **2-Visits** problem. If the sum of the reciprocal deadlines is at most one, the scheduler constructs a valid calendar. The proof covers the executable scheduler, its arbitrary-precision arithmetic, and a linear bound on the number of arithmetic operations.

## The problem

There are $n$ jobs with positive integer deadlines $d_1,\ldots,d_n$. Schedule one visit per day for $2n$ days. Each job $i$ must appear on exactly two days $a_i<b_i$, with

$$
a_i \le d_i \qquad\text{and}\qquad b_i-a_i \le d_i.
$$

**Density-one theorem.** Every instance with $\rho=\sum_{i=1}^n 1/d_i\le 1$ has such a schedule. This is the largest universal density guarantee. For $n\ge 2$, giving all $n$ jobs deadline $n-1$ makes it impossible to fit all first visits into the first $n-1$ days, yet the density $n/(n-1)$ approaches one. Individual instances above one can still be feasible. For example, deadlines `[1,3]` admit the calendar `[0,0,1,1]`. For positive deadlines within the size limit, the library reports `DensityAboveOne` whenever $\rho>1$.

Kanellopoulos, Mitropoulos, Pergaminelis, and Tolias studied this finite scheduling problem and proved a sufficient density bound of $\sqrt{2}-1/2$. [ICALP 2026 paper](https://doi.org/10.4230/LIPIcs.ICALP.2026.122)

## Run the scheduler

From the repository root, pass the deadlines in input order.

```sh
moon run --target native cmd -- 6 6 9 9 9 9 9 9
```

```json
[0,2,0,3,4,1,5,6,7,2,1,3,4,5,6,7]
```

Array positions represent days starting at day 1. Job IDs start at 0. In this density-one example, the two jobs with deadline 6 are job 0, visited on days 1 and 3, and job 1, visited on days 6 and 11.

The library offers three entry points. [Public interface](pkg.generated.mbti)

| Entry point | Result |
| --- | --- |
| `Instance::from_deadlines(deadlines)` | Checks the task count, positivity, and exact density. Returns an instance on success and raises `InvalidInstance(reason)` on rejection. |
| `schedule(instance)` | Returns the calendar directly. `instance.accepts(calendar)` can check a proposed calendar independently. |
| `schedule_with_cost(deadlines)` | Runs the same validator and constructor with a shared counter. Returns `Scheduled(calendar, operations)` or `Failed(reason, operations)`. |

The input uses arbitrary-precision natural numbers. The validator computes density from the original deadlines using a common denominator. Once the input passes, the scheduler can use $\min(d_i,2n)$ as a calendar index. The implementation supports up to 1,073,741,823 jobs because its day-indexed bucket table needs $2n+1$ entries. [Density computation](internal/density/density.mbt) · [Arbitrary-precision arithmetic](natural/natural.mbt)

## How the construction proves the theorem

1. **Reserve one visit per job.** Sort jobs by deadline. With $k$ jobs left, if the largest deadline is at least $2k-1$, give that job days $2k-1$ and $2k$, remove it, and repeat. For the remaining $c$ jobs in deadline order, set $p_{c+1}=2c+1$ and work backwards with $p_i=\min(d_i,p_{i+1}-1)$. The first $i$ jobs contribute at least $i/d_i$ to the density, so $d_i\ge i$. The reserved days are therefore positive, distinct, and timely. [Tail removal](internal/runs/reserve.mbt) · [Reserved-day construction](internal/reservation/reserve.mbt)

2. **Identify what must fit by each day.** Give each reserved day $p$ a job whose deadline $d$ satisfies $p\le d$. Its other visit can use any free day at most $p+d$. For each day $u$, let $A(u)$ count reservations up to $u$ and $L(u)$ count jobs with cutoff $p+d\le u$. It suffices to prove $A(u)+L(u)\le u$. There will then be at least $L(u)$ free days for those jobs. [Prefix-capacity lemmas](internal/capacity/matching.mbtp)

3. **Assign jobs within each run of consecutive reserved days.** Consider a maximal run of $m$ days ending on day $D$. Its jobs have deadlines at most $D$ and density $\alpha=\sum 1/d_i$. For a *thin* run, $2m\le D$, assigning jobs in deadline order keeps its contribution to $A(u)+L(u)$ at most $\lfloor\alpha u\rfloor$. A *heavy* run, $2m>D$, needs the bound $\lceil\alpha u\rceil$. There can be at most one heavy run because each would use more than half the total density allowance. [Thin-run proof](internal/capacity/thin.mbtp) · [Heavy-run proof](internal/capacity/heavy.mbtp)

   In the heavy run, write each deadline as $D-g_i$ in decreasing gap order and put $\beta=D\alpha-m$. When $\beta=0$, every gap is zero. Otherwise, for each large gap $g_i>\beta/\alpha$, place job $i$ on day $\max(D-m+i,\lceil(g_1+\cdots+g_i)/\beta\rceil)$, indexing from 1. Fill the remaining rows in deadline order. Moving a job with gap $g$ to row $p$ advances its cutoff from $D+p$ to $D+p-g$. The rounded prefix sums limit how often those advances overlap. The heavy-run lemmas prove that the chosen rows are distinct, meet their deadlines, and satisfy the ceiling bound. [Heavy-run assignment](internal/heavy/assign.mbt) · [Placement lemmas](internal/blockproof/assignment.mbtp) · [Overlap argument](internal/capacity/overlap.mbtp)

4. **Fill the free days.** Summing the run bounds uses at most one ceiling, giving $A(u)+L(u)\le\lceil u\sum_B\alpha_B\rceil\le u$. Sort the jobs by cutoff and pair them, in that order, with the free days in increasing order. The prefix bound makes every pair timely. If the free visit falls before the reserved day, both visits are already within the job's first $d$ days. Otherwise their gap is at most $d$. Together with the jobs removed in step 1, this gives the full calendar. [Free-day assignment](internal/edf/fill.mbt) · [Calendar specification for the original input](internal/original/original.mbtp)

## Replay the formal verification

Use MoonBit `0.1.20261126` with `moonc v1.0.0-rc1+3c0520448`, Z3 `4.16.0`, and cvc5 `1.4.2`. Put `moon`, `moonc`, `z3`, and `cvc5` on your path. Run these commands from the repository root to use the Why3 libraries bundled with MoonBit and check every proof-enabled package.

```sh
toolchain=$(dirname "$(dirname "$(command -v moonc)")")
export WHY3DATA="$toolchain/share/why3"
export WHY3LIB="$toolchain/lib/why3"
moon prove --why3-config why3.conf -j 2
```

The executable contracts and loop invariants live in `.mbt` files. Their mathematical definitions and lemmas live in `.mbtp` files. The checked-in Why3 configuration selects the solvers and the order of proof transformations. The contract on `schedule_with_cost` connects a raw deadline array to either a legal calendar or a specific validation error. The constructor uses the same verified validator and wraps its rejection reason in a typed error at the call boundary. The arithmetic package proves the custom natural-number operations against their mathematical values, including the division used to place heavy-run jobs. [Top-level contract](schedule.mbt) · [Raw-input specification](schedule.mbtp) · [Arithmetic specification](natural/natural.mbtp) · [Solver configuration](why3.conf)

### What the operation bound measures

For $n$ input jobs, the counter returned by `schedule_with_cost` satisfies

$$
\mathrm{operations}\le 1024n+512.
$$

This covers validation and construction, including early returns. Both sorts use counting buckets over at most $2n+1$ keys. The heavy-run loops scan their jobs a bounded number of times. The resulting $O(n)$ bound also gives the verified $O(n\log n)$ bound of $1536n\lfloor\log_2 n\rfloor$ for $n\ge 2$. [Counting sort](internal/order/order.mbt) · [Cost model](internal/ops) · [Bound and logarithm lemmas](internal/work)

The meter charges arithmetic, comparisons, conversions, array operations, and loop control in the scheduler. Each arbitrary-precision operation costs one unit in this model. Bit-level running time depends on the lengths of the deadlines and intermediate integers. Counter maintenance, command-line parsing, the CLI's final calendar check, and output formatting are outside the measured operation.
