# Everywhere unbalanced point sets in the plane

**Proved in Lean.** [Solution.lean](Solution.lean) proves
`Unbalanced.main_result` with no proof placeholders or additional axioms.
Comparator accepted the proof against [Challenge.lean](Challenge.lean)
using Lean's kernel and Nanoda. The challenge keeps its deliberate
`sorry` for the statement under comparison.

## Mathematical target

[Unbalanced.main_result](Challenge.lean) states the lattice construction
in Theorem 1.1 of *Everywhere unbalanced point sets in the plane*. There are
constants $C$ and $N$ such that for every natural number $n \ge N$ there
is a set of exactly $n$ points in $\mathbb Z^2$ for which every line through
two distinct points of the set has imbalance at least

$$
\log_2\log_2 n - 2\log_2\log_2\log_2 n - C.
$$

One choice from the proof is $C=\log_2(768)+2$ and $N=2^{55296}$.
The [construction](Unbalanced/Closing/Construction.lean) uses a size
bound of $2^{192 k^2 2^k}$ before compensation. Allowing for the extra
wires raises $192$ to $768$, and the [final estimate](Unbalanced/Reduction.lean)
starts at $k=3$.

For a line through $p$ and $q$, the sign of the determinant of $q-p$ and
$r-p$ tells which side contains $r$. Zero contributes to neither count,
including when a third point lies on the line. Reversing the pair swaps
the counts and preserves their absolute difference. Thus quantifying over
ordered pairs covers all spanned lines, including vertical ones.

This gives the lower bound for the extremal function $\mu(n)$. The paper
combines it with Pinchasi's upper bound to obtain
$\mu(n)=\Theta(\log\log n)$. The upper bound and that deduction are outside
the current Lean target.

## Proof map

The proof builds a rational arrangement of lines in the dual plane.
During a vertical sweep, a band of consecutive ranks is occupied by
chords of carefully ordered convex and concave chains. The construction
controls which other lines can cross this band. After balancing those
crossings, duality and a common scaling give the desired lattice points.

The two main entry points are
[`construction`](Unbalanced/Closing/Construction.lean), which constructs
the arrangements, and [`main_of_drawings`](Unbalanced/Compensation.lean),
which derives the theorem from them.

- [Reduction](Unbalanced/Reduction.lean) proves the logarithmic estimate
  by taking the largest integer whose exponential size bound fits. It also
  proves that deleting one point costs at most one unit of imbalance.
- [Duality](Unbalanced/Duality.lean) checks finite intersections and parallel
  classes and clears denominators. [Padding](Unbalanced/Padding.lean) adds
  pairs of parallel wires to obtain every larger size of the same parity.
- [Rank](Unbalanced/Rank.lean), [Trace](Unbalanced/Trace.lean) and
  [Compensation](Unbalanced/Compensation.lean) prove the rank calculation,
  including the existence and cost of compensating wires. The cubic upper
  bound on compensation suffices for the main asymptotic.
- [Counts](Unbalanced/Counts.lean) proves the recursive resource estimates.
  `Counts.iterate` takes the starting drawing, one finite construction step
  and the final closure as hypotheses. It uses a longer integral depth to
  avoid sharp logarithmic estimates.
- [Geometry](Unbalanced/Geometry.lean), [Dyadic](Unbalanced/Dyadic.lean)
  and [Order](Unbalanced/Order.lean) implement rational endpoint tests
  and the order lemma for binary trees of chords.
- [Block](Unbalanced/Block.lean), [Join](Unbalanced/Join.lean),
  [Span](Unbalanced/Span.lean) and [Run](Unbalanced/Run.lean) turn the
  geometric hypotheses of the rank lemma into a sweep. `Run.drawing`
  supplies the input to the final reduction from a run of protected blocks.
- [Chain](Unbalanced/Chain.lean), [Split](Unbalanced/Split.lean) and
  [Entries](Unbalanced/Entries.lean) construct and join blocks with prescribed
  slopes or targets. [Sites](Unbalanced/Sites.lean) inserts upper cells and
  additional crossings on strictly concave chains.
- [Backwards](Unbalanced/Backwards.lean), [Lower](Unbalanced/Lower.lean) and
  [StepGeometry](Unbalanced/StepGeometry.lean) construct the lower chain.
  The construction keeps tied crossings together at a junction.
- [Array](Unbalanced/Grid/Array.lean) and [Room](Unbalanced/Grid/Room.lean)
  give a rational version of the affine array lemma. `Grid.pack` chooses
  the slope tolerance, `Grid.Packed.array` proves concurrence and strict
  concavity, and `Grid.Separated.room` separates copies in time.
- [Realize](Unbalanced/Drawing/Realize.lean) and
  [ArrayStep](Unbalanced/Drawing/ArrayStep.lean) track fixed and deferred
  chords. The invariant `Constructible` lets each step request tighter
  slope bounds for the copies it uses.
- [Assembly](Unbalanced/Bridge/Assembly.lean) joins the copies to the new
  arcs and lower chain. [Recursion](Unbalanced/Step/Recursion.lean)
  proves the initial case and the finite step of the induction.
- [Perturb](Unbalanced/Closing/Perturb.lean) proves that a finite set of
  test lines suffices when bending the last diagonal. These tests let us
  draw the deferred chords before choosing their crossings on the ascent.
  [Run](Unbalanced/Closing/Run.lean) checks the joins to the unbounded
  blocks, and [Construction](Unbalanced/Closing/Construction.lean)
  finishes the induction with the required size bound.

The proof aims at the stated logarithmic lower bound. It uses a different
narrow strip for the lower chain, bends the diagonal over the rationals
and uses one full-width block at each infinite end. It does not claim the
sharper leading constant in the manuscript's intermediate size estimate.

## Build

With [Elan](https://github.com/leanprover/elan) installed, run from the project root

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base
lake build
```

The project uses Lean and Mathlib `v4.36.0` and follows the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) layout.
The manifest pins transitive dependencies. Use `lake exe cache get` for the
full cache as the project grows.

## Verification

[Challenge.lean](Challenge.lean) contains the independently readable statement
and its definitions. [Unbalanced/Basic.lean](Unbalanced/Basic.lean) mirrors
the definitions for use in the proof. [Unbalanced.lean](Unbalanced.lean)
collects the development for [Solution.lean](Solution.lean).

On Linux with bubblewrap installed, expose the pinned toolchain's bundled
checkers on `PATH` before running Comparator.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

For the full set of checkers bundled with this toolchain, run

```sh
lake comparator --config comparator.json --paranoid
```

Both runs passed locally, including con-ron in the second run.

To inspect the proof's axiom dependencies directly, run

```sh
printf '%s\n' 'import Solution' '#print axioms Unbalanced.main_result' | lake env lean --stdin
```

The expected list consists of `propext`, `Classical.choice`, and `Quot.sound`.
The only expected build warning is the placeholder in `Challenge.lean`.

## Provenance and review

The source is an unpublished manuscript. OpenAI Codex (GPT-6) drafted
the statement, developed the Lean proof and checked the statement against
the first assertion of Theorem 1.1. No independent human review of that
correspondence is recorded. [formalization.yaml](formalization.yaml)
documents the proof adaptations, automation and verification results.

## Authorship and licence

Jeck Lim is the formalization author and responsible maintainer.
The Lean project is licensed under the [Apache License 2.0](LICENSE).
The manuscript is a separate local reference, excluded from Git and
outside the scope of this licence.
