# Induced trees in graphs that are not self-centered (Lean 4)

> **Most of the work is not ours.** This repository adds one short lemma on top of known
> results and machine-checks the combination:
>
> * **P. Erdős, M. Saks, V. T. Sós** (1986): every connected graph has an induced tree on at
>   least `2 rad(G) - 1` vertices.
> * **J. J. Gebendorfer** (2026): `2 rad(G)` vertices if `G` has a cut vertex
>   (manuscript in [formal-conjectures issue #7663](https://github.com/google-deepmind/formal-conjectures/issues/7663)).
> * **ProblemHunter**: the Lean formalization of both theorems,
>   [ProblemHunter/wowii84-lean](https://github.com/ProblemHunter/wowii84-lean). This project
>   imports it unchanged as a dependency.
> * **S. Fajtlowicz** (1988), *A characterization of radius-critical graphs*: the idea of
>   pairing a vertex with a centre that has it as its unique farthest vertex.
>
> New here is only the lemma `core` and the induction that combines it with the results
> above, about 90 lines of Lean.

## Statement

Let `tree(G)` be the number of vertices of a largest induced tree in `G`. A graph is
*self-centered* if all vertices have the same eccentricity, that is `rad(G) = diam(G)`.

**Theorem.** Every finite connected graph `G` that is not self-centered satisfies
`tree(G) ≥ 2 rad(G)`.

Equivalently: if `tree(G) = 2 rad(G) - 1`, the smallest value the Erdős–Saks–Sós bound
allows, then `G` is self-centered. Graphs with a cut vertex are never self-centered, so the
theorem extends Gebendorfer's. Both bounds are sharp: the even cycle `C_2r` is self-centered
with `tree = 2r - 1`, and the path `P_2r` is not self-centered with `tree = 2r`.

```lean
theorem SelfCentered.two_mul_radius_le_of_radius_ne_ediam
    {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hns : G.radius ≠ G.ediam) :
    2 * G.radius.toNat ≤ largestInducedTreeSize G
```

`radius`, `ediam` and `Connected` are Mathlib's. `largestInducedTreeSize` is the definition
from ProblemHunter's library, copied there from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Proof

Induction on the number of vertices. Let `r = rad(G)` and suppose `tree(G) < 2r`.

1. If `G` has a cut vertex, Gebendorfer's theorem applies. So every `G - x` is connected.
2. Fix a vertex `x`. Deleting one vertex lowers the radius by at most one.
   * If `rad(G - x) ≥ r + 1`, Erdős–Saks–Sós gives a tree on `2r + 1` vertices.
   * If `rad(G - x) ≥ r` and `G - x` is not self-centered, the induction hypothesis gives
     `2r` vertices.

   Both contradict `tree(G) < 2r`, so `x` has one of two types:
   * **type D** (`rad(G - x) = r - 1`): some `y ≠ x` is within distance `r - 1` of every vertex
     other than `x`;
   * **type S** (`G - x` self-centered of radius `r`): any two vertices other than `x` are
     within distance `r` in `G`.
3. **Core lemma.** This is impossible when every eccentricity is at least `r ≥ 1` and two
   vertices `v`, `a` are at distance at least `r + 1`. Let `q` be any neighbour of `v`, so
   `d(q, a) ≥ r`.
   * If `q` had type S, then `d(v, a) ≤ r`. So `q` has type D, with witness `y`.
   * If `y` had type S, it would have to be `v` or `a`, the only pair more than `r` apart.
     But `y` is within `r - 1` of both, since neither is `q`, so `d(v, a) ≤ r - 1`. Hence `y`
     has type D, with witness `x'`.
   * `x'` has eccentricity at least `r`, and only `y` can be that far from it, so
     `d(x', y) ≥ r`. Hence `x' = q`, since all other vertices are within `r - 1` of `y`.
   * Now every vertex other than `y` is within `r - 1` of `q`. Since `d(q, a) ≥ r`, this
     forces `a = y`. But then `d(a, v) ≤ r - 1`, a contradiction.

## Is this new?

We did not find the statement in the literature, in DeLaViña's *Written on the Wall II*, or
in formal-conjectures (issues and pull requests included). We could read Fajtlowicz (1988)
only through the summary in C. S. Swart, *Distance measures in graphs and subgraphs*,
MSc thesis, University of Natal, 1996. The argument is short, and it may well be known.
Pointers are welcome.

## Checking the proof

You need [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.35.0) and Mathlib
are pinned by `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

Expected output, from the `#print axioms` lines at the end of `SelfCentered.lean`:

```
'SelfCentered.two_mul_radius_le_of_radius_ne_ediam' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCentered.radius_eq_ediam_of_largestInducedTreeSize_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build` compiles ProblemHunter's library from source as well. The warnings it prints come
from that library and do not affect the result.

| File | Content |
|---|---|
| `SelfCentered.lean` | Core lemma, main theorem and corollary (192 lines) |
| `lakefile.toml`, `lake-manifest.json` | Dependency on ProblemHunter/wowii84-lean at commit `2138266` |

## Related

[lean-graphs-wowii84](https://github.com/Matt-17/lean-graphs-wowii84) is an exercise: a
shorter Lean proof of WOWII Conjecture 84, which the cut-vertex theorem above settled.

## AI disclosure

The core lemma, the Lean code and this text were written by Claude, an AI model by
Anthropic, in a hobby project. Lean checks the proof. No person has reviewed it.

## License

Apache License 2.0, like the library it depends on.
