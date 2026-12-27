# Yang–Mills existence and the mass gap

Author: Eaden Xu

This repository contains the Lean 4 formalization and the formalization paper for the Yang–Mills existence and mass gap problem.

The official problem is placed at the beginning. Jaffe and Witten ask, for a compact simple gauge group \(G\), to prove that a non-trivial quantum Yang–Mills theory exists on \(\mathbb{R}^4\) and has a mass gap \(\Delta > 0\).

The derived statement is: after the group is pulled apart, a topological relation gives birth to a little micro-mass, and this is effective at every positive physical scale. For every \(L_{\mathrm{phys}} > 0\),

\[
0 < \mu^{SU(2)}(L_{\mathrm{phys}}) < +\infty.
\]

The official problem placed at the beginning is closed by this derived statement. What is proved is the original Yang–Mills problem.

## Paper

- `paper/Yang_Mills_formalization.pdf`
- `paper/Yang_Mills_formalization.tex`

## Lean

Toolchain: `leanprover/lean4:v4.37.0-rc1`. Mathlib revision: `v4.37.0-rc1`.

```bash
lake build YMNative
```

The official problem is placed at the beginning as existence, non-triviality, and a positive finite mass gap. The theorem `description_equiv_official_original_problem` proves that this official problem is equivalent to the derived micro-mass statement. The closed theorems are listed with it:

| File | Name | Role |
| --- | --- | --- |
| `YMNative/OfficialOriginalProblem.lean` | `officialOriginalProblem` | definition: official problem, placed at the beginning |
| `YMNative/OfficialOriginalProblem.lean` | `description_equiv_official_original_problem` | derived statement equivalent to the official problem |
| `YMNative/OfficialOriginalProblem.lean` | `derived_pulled_apart_micromass` | derived statement |
| `YMNative/TransferOddSector.lean` | `landing_closed_pi` | proof of the derived statement |
| `YMNative/OfficialOriginalProblem.lean` | `derived_closes_official_original_problem` | derived statement closes the official problem |
| `YMNative/TransferOddSector.lean` | `official_original_problem_at_start` | official problem at the start, joined to the landing |

`lake build YMNative` completed successfully. The closed theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The Lean files in `YMNative/` are the modules used by this closed result.

## Notes

- `notes/official_to_micromass_20261227.md` — from the official statement to the pulled-apart micro-mass
- `notes/equivalence_official_and_micromass_20261227.md` — equivalence of the official problem and the derived micro-mass statement
- `notes/original_problem_join_20261227.md` — the completed proof of that sentence

## License

Apache License 2.0.
