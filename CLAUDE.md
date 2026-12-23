@AGENTS.md

## Claude notes

- Use `lake build` output as the feedback loop; fix the current error first, nothing else.
- Try `exact?`, `apply?`, `simp?`, `omega`, `nlinarith`, `positivity`, `field_simp` before long
  manual proofs.
- Keep `README.md` "Plan" checkboxes in sync when a step is finished.
- Do not commit until `lake build` passes and the `sorry` grep is clean.
