# The local fractional Brooks’ Theorem

Lean formalization of the corrected paper by Tom Kelly and Luke Postle, generated and checked with [Trellis](https://github.com/wpegden/trellis).

[Formalization viewer](https://tkelly36.github.io/local-fractional-brooks-formalization/) · [Paper PDF](paper/main-revised-clean.pdf) · [LaTeX source](paper/main-revised-clean.tex)

For a finite simple graph and a rational demand function f valued in [0,1], if f(v) ≤ 1/(d(v) + 1/2) at each vertex and the demands sum to at most one on every clique, then the graph has a fractional f-coloring. The coloring assigns measurable subsets of [0,1], disjoint on adjacent vertices, with each vertex receiving at least its demand. The independence-number corollary is included.

| Paper label | Lean module | Result |
| --- | --- | --- |
| `local fractional brooks` | `Tablet.LocalFractionalBrooks` | Theorem 1.2: local fractional Brooks’ theorem |
| `local independence brooks` | `Tablet.LocalIndependenceBrooks` | Corollary 1.3: independence-number bound |

## Build and verify

The project pins Lean 4.33.0 and mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`. With [elan](https://github.com/leanprover/elan) installed, run from this repository:

```sh
lake exe cache get
lake build Tablet
lake env lean verification/PrintAxioms.lean
```

The axiom report for both targets is included in the viewer’s Build Info and in `verification/axioms.txt`. No project-specific axioms are approved; see `APPROVED_AXIOMS.json`.

## Completion and provenance

Trellis reached `Complete / Complete` at cycle 106 on December 8, 2026, at checkpoint `bcf1f93dc9626a6fd6cd505199f000647e98bacd`. The final tablet contains 84 nodes, including 67 proof nodes, with no open nodes. A publication build of `Tablet` passed on December 9, 2026.

- `Tablet/`: paired Lean and natural-language nodes; `Tablet.lean` imports both targets.
- `paper/`: the supplied PDF, original LaTeX, style, bibliography, and the normalized Trellis input.
- `.trellis-history/` and the Git history: saved checkpoints, verifier results, worker handoffs, and event logs.
- `verification/`: final runtime state, completion checkpoint, build and axiom reports, and a release manifest with source hashes.
- `trellis.config.json`, `trellis.policy.json`, and the review rubrics: the run configuration and verification rules. Recorded workstation paths describe the original run; they are not needed to build Lean.
- `docs/`: the static formalization viewer, ready for GitHub Pages with source `master` and folder `/docs`.

Rebuild the static viewer with Python 3.11+ and a checkout of Trellis at `b605705ac6f3cb19b45cee2c7a0582e7a4aa80f4`:

```sh
bash scripts/build-viewer.sh /path/to/trellis
```

The static viewer needs no running Trellis supervisor. To preview it locally, run `python3 -m http.server --directory docs 8000` and open http://localhost:8000/.
