# Working on Unbalanced

- When the manuscript is available locally in `paper/main.tex`,
  read the introduction and relevant proof. The main theorem has
  label `thm:main`. The manuscript is excluded from Git.
- Treat `Challenge.lean` as the specification. Keep it self-contained with
  Mathlib imports only. Preserve its deliberate `sorry`. Do not change the
  statement to simplify a proof. Flag any discrepancy with the paper.
- Work in namespace `Unbalanced`. Put supporting lemmas in focused modules
  under `Unbalanced/` and collect them in `Unbalanced.lean`. Never import
  `Challenge` in the development or solution. Keep the two copies of the
  geometric definitions identical and the final theorem signatures in sync.
- Use the pinned toolchain and manifest. Run `lake build Unbalanced.Basic`
  for a focused check and `lake build` for both entry points. See README.md
  for cache setup. Avoid incidental dependency updates.
- Keep `Solution.lean` and the proof library free of placeholders. Avoid
  new axioms, `native_decide`, and proof bypasses. The only
  permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.
- Keep `comparator.json` and `formalization.yaml` aligned with the advertised
  declarations. Record proof gaps, AI use and review accurately. After proof
  changes run `lake comparator --config comparator.json` with the toolchain's
  `bin` directory on `PATH` as described in README.md.
  Report build and verification results separately.
