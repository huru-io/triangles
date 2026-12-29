# Single-colour triangles

This repository formalizes a known result of A. W. Goodman (1959) in Lean. Join every pair of six dots with a red or blue line and at least two triangles will have all three sides the same colour. The proof and examples illustrate the result and claim no new mathematics. Other Lean proofs of Goodman's formula and lower bound exist, for example `GoodmanSupersaturation` by Brian Sanders in Lean Pool.

* **Main result** [`Triangles.six_lower`](Triangles.lean#L244) proves the lower bound and [`Triangles.six_sharp`](Triangles.lean#L291) shows that two suffice.
* **Original paper** A. W. Goodman, *On Sets of Acquaintances and Strangers at Any Party* (1959). This repository includes no paper or briefing PDFs.
* [Check the proof](#checking-the-proof) or [cite the software](#citation-and-license).

## Why exactly two?

**Two suffice** ([`Triangles.six_sharp`](Triangles.lean)). Split the vertices into two groups of three. Make edges within each group red and all edges between groups blue. Each group gives one red triangle. Any other triple has one red edge and two blue edges.

**Two are necessary** ([`Triangles.six_lower`](Triangles.lean)). At a vertex with red degree d there are d(5 − d) ways to choose one red and one blue edge. This is at most six, with equality at d = 2 or 3. A mixed triangle contributes one such pair at each endpoint of its uniquely coloured edge. A single-colour triangle contributes none. Thus at most 6 × 6 / 2 = 18 of the 20 triples are mixed. Equality holds precisely when every red degree is two or three.

For n vertices and M single-colour triples, Goodman’s argument gives

    2 M + ∑ᵥ dᵥ (n − 1 − dᵥ) = 2 choose(n, 3).

## What changes at five vertices?

Five vertices can avoid both colours of triangle and six cannot. In other words, the Ramsey number R(3,3) is 6. R. E. Greenwood and A. M. Gleason prove this in *Combinatorial relations and chromatic graphs*, Canad. J. Math. 7 (1955), 1–7, Theorem 1. The pentagon below is their example for five vertices; for six they give a separate argument.

Draw a pentagon with red sides and blue diagonals. The blue edges trace a second cycle in the order 0, 2, 4, 1, 3, 0. Neither cycle contains a triangle. Conversely, three red neighbours of one vertex would either share a red edge or form a blue triangle. The same argument applies to blue, so avoiding both colours of triangle forces two neighbours of each colour at every vertex. A simple graph of degree two everywhere is a union of cycles. Five vertices only fit one cycle. Fix vertex 0 first and identify the two directions around the cycle to get 4! / 2 = 12 labelled red cycles.

Run `python3 Tests/triangles.py` with Python 3.10 or later. It counts unordered triples directly and checks the identity for every labelled colouring on zero through six vertices. It also enumerates ordered triples independently and checks that their single-colour count is exactly six times the unordered count. Colours are named, so swapping red and blue gives a different colouring whenever there is at least one edge. On zero or one vertex there is just one edge colouring. The program checks all 32,768 six-vertex colourings, one for each choice of colours on 15 edges. For each colouring it counts single-colour triples directly and separately tests whether every red degree is two or three. Both tests identify the same 1,760 minimizers.

Math Foundry is an experimental Huru project.

## Quick start

Use Lean 4.35.0 and the pinned Mathlib revision. Add this to your project's `lakefile.toml`.

```toml
[[require]]
name = "triangles"
git = "https://github.com/huru-io/triangles.git"
rev = "v0.1.1"
```

Run `lake update triangles` and commit the resolved manifest. For a tested example, see [the smoke test](Tests/Smoke.lean). It imports `Triangles` and proves that the minimum on six vertices is two.

## Checking the proof

Use the pinned toolchain from the repository root with Bash.

```bash
set -eo pipefail
lake exe cache get
lake build
python3 Tests/triangles.py
lake env lean -DwarningAsError=true Tests/Smoke.lean
python3 Tests/test_audits.py
log=$(mktemp)
lake env lean -DwarningAsError=true Tests/Axioms.lean | tee "$log"
python3 Tests/check_audits.py "$log"
git diff --exit-code HEAD -- lean-toolchain lakefile.toml lake-manifest.json
```

The smoke test imports only the library and checks the empty graph, the pentagon and the minimum at six vertices. The Python check matches each theorem named below to one audit, one print command and one emitted report. The audit checks the transitive dependencies of all twelve results and rejects an injected test axiom.

* `Triangles.goodman` counts ordered triples. Every unordered triple has six orders, so the equation above becomes `orderedMono + 3 * wedges = orderedTotal`. The diagonal of the symmetric Boolean colour function is ignored.
* `Triangles.ordered_eq_six` proves the factor of six on vertices numbered from 0 to n − 1. For any three distinct vertices, exactly one ordering is increasing. All six orderings agree on whether the triangle is single-colour. `Triangles.mono_eq_increasing` shows that dividing by six in the K6 proof counts these increasing triples exactly.
* `Triangles.increasing_lower` gives the bound below with M defined by counting increasing triples directly.
* `Triangles.degree_card` counts all neighbours except the vertex itself. `Triangles.total_card` counts n(n − 1)(n − 2) ordered triples of distinct vertices, including zero when n < 3.
* `Triangles.goodman_lower` bounds the mixed pairs at each vertex by ⌊(n − 1)²/4⌋. Thus 6M ≥ n(n − 1)(n − 2) − 3n⌊(n − 1)²/4⌋. Rounded up to a whole number, this bound on M is the exact minimum for every n, found by Goodman (1959), as quoted in Cummings and others, arXiv:1206.1987, Theorem 1. Lean checks here that it is reached for n = 5 and n = 6.
* `Triangles.five_zero` checks the pentagon directly. Exhaustive enumeration independently finds 12 minima in 1,024 colourings.
* `Triangles.five_zero_iff` proves that there are no single-colour triangles exactly when every vertex has red degree two. Each vertex contributes at most four mixed pairs, and all 20 pairs are needed to cover the 60 ordered triples. Working directly with zero ordered triples avoids rounding. The Python check tests both directions on every colouring. The cycle classification and count of 12 remain informal.
* `Triangles.six_lower` specializes the general bound to six vertices, leaving at least 120 − 108 = 12 ordered single-colour triples.
* `Triangles.six_eq_iff` characterizes equality. A vertex of red degree zero, one, four or five contributes at most four mixed pairs. That leaves at most 34 pairs in total, hence at most 17 mixed triples and at least three single-colour triples.
* `Triangles.six_sharp` checks the two groups by computing their red degrees and applying the equality criterion.

## Citation and license

J. and Huru (2026). *Triangles. Single-colour triangles in two-coloured complete graphs*, [v0.1.1](https://github.com/huru-io/triangles/tree/v0.1.1). See [CITATION.cff](CITATION.cff) and include the revision and declaration you used.

Licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
