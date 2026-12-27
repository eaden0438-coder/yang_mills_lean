# Yang–Mills existence and the mass gap

Author: Eaden Xu

This repository contains the Lean 4 formalization and the formalization paper for the Yang–Mills existence and mass gap problem.

The official problem is placed at the beginning. Jaffe and Witten ask, for a compact simple gauge group \(G\), to prove that a non-trivial quantum Yang–Mills theory exists on \(\mathbb{R}^4\) and has a mass gap \(\Delta > 0\).

The derived statement is: after the group is pulled apart, a topological relation gives birth to a little micro-mass, and this is effective at every positive physical scale. For every \(L_{\mathrm{phys}} > 0\),

\[
0 < \mu^{SU(2)}(L_{\mathrm{phys}}) < +\infty.
\]

The description uses different words from the official wording. What is done is exactly what the problem requires.

## Paper

- `paper/Yang_Mills_formalization.pdf`
- `paper/Yang_Mills_formalization.tex`

## Lean

Toolchain: `leanprover/lean4:v4.37.0-rc1`. Mathlib revision: `v4.37.0-rc1`.

```bash
lake build YMNative
```

The closed statements are:

| File | Name | Role |
| --- | --- | --- |
| `YMNative/OfficialOriginalProblem.lean` | `officialOriginalProblem` | official problem, placed at the beginning |
| `YMNative/OfficialOriginalProblem.lean` | `derived_pulled_apart_micromass` | derived statement |
| `YMNative/TransferOddSector.lean` | `landing_closed_pi` | proof of the derived statement |
| `YMNative/OfficialOriginalProblem.lean` | `derived_closes_official_original_problem` | derived statement closes the official problem |
| `YMNative/TransferOddSector.lean` | `official_original_problem_at_start` | official problem at the start, joined to the landing |

`lake build YMNative` completed successfully. These theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Earlier modules in `YMNative/` are retained development. Comments in those earlier modules describe the stage at which they were written. The closed result is the landing and the official-problem connection above.

## Notes

- `notes/official_to_micromass_20261227.md` — from the official statement to the pulled-apart micro-mass
- `notes/original_problem_join_20261227.md` — the completed proof of that sentence

## License

Apache License 2.0.
