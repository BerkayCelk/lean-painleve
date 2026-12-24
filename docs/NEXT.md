# NEXT — current task

Single source of truth for "what do I do now". Update this file (and README checkboxes) when a
step is finished.

Session protocol: see `AGENTS.md`.

## Now

**Phase 6 — write-up.** `paper/main.tex` is a complete draft (`make paper`). Berkay is the only
author and reads it (affiliation is set, no e-mail in the paper, ORCID to be added later); then tag a release, cite the tag in the paper, and submit to
arXiv (cs.LO, cross-list physics.class-ph).

**Phase 7 — second paper**, on the branch `reachability` (pushed). The Lean proofs are complete and
`paper2/main.tex` is a full draft. Berkay approved the new definitions on 2026-12-24 and
still has to read the draft. Tag the release for the first paper from `main` before merging this branch: that paper
describes the library without Phase 7.

**Phase 8 — third paper**, on the branch `resolution` (on top of `reachability`). `exists_jump_and_motion` and
`no_motion_of_paradox` are proved. Berkay approved all definitions, including `ContactMotion`, on 2026-12-24. The draft `paper3/main.tex` is complete; Berkay has
to read it.

**Phase 9 — general mechanisms**, on the branch `mechanisms`; status in `docs/GENERAL.md`. The definition `Mechanism`
and `JamState` are approved; the force equation, the local gap theorem for one shape variable and the loss of the gap for
several are proved, also as motions in time (`exists_diverging_slipMotion`) and for a concrete two-rod arm (`arm_no_gap`).
`SlipMotion` and `ForceDiverges` for mechanisms were approved on 2026-12-24. The converse
(`SlipMotion.exists_limit`) and the gap for motions (`exists_gap`) are proved too. So is the
characterization of `μC` for one shape variable (`CriticalShape.lean`; `jamRate`, `critCoeff` approved on 2026-12-24; equality case open).
On 2026-12-24 the characterization for several
shape variables (`CriticalGeneral.lean`) and motions with a bounded force (`FiniteForce.lean`, `ArmFinite.lean`, `FiniteOnly.lean`) were added.
They need no new definitions except the example `expMechanism`, which Berkay has to approve. The draft
`paper4/main.tex` is complete; Berkay has to read it.

**Phase 10 — extensions**, on the branch `extensions` (on top of `mechanisms`): mechanisms in space, motors, two contacts, impacts, compliant
floor. The Lean proofs are complete; summary in `docs/GENERAL.md`. Berkay has to approve the new definitions
(`SpatialMechanism` with `Dynamics`, `SlipContact`, `SlipMotion`, `RestContact`, `Impact`, `CompliantSlip`; `ContactPair`, `LadderDynamics`, `LadderContact`,
`floorResponse`; `RigidBody` with `Dynamics`, `SlipContact`, `SlipMotion`, `resp`, `μMin`, `IsRodLike`; `turnForm`, `onset`, `Skew`;
the examples `rodInSpace`, `railMechanism`, `forceControl`) and to decide about papers: proposal is paper 5 on space and motors, paper 6
on two contacts, impacts and compliance.

**Phase 11 — goals chosen by Berkay on 2026-12-24**, in this order: (1) `μC = μmin` in space (done), (2) classification of rigid bodies in space
(done), (3) existence of a motion for all time (done, `exists_weakMotion`; on paper this is a theorem of Stewart 1998). Berkay has to approve the definitions
`WeakMotion` and `Steps` and to decide whether (3) becomes a paper of its own.

## Done

- Phase 0 — `LeanPainleve/Warmup.lean` (`detJ`, `detJ_zero_iff`).
- Phase 1 — `LeanPainleve/Defs.lean`.
- Phase 2 — `LeanPainleve/Threshold.lean`.
- Phase 3 — `LeanPainleve/Inconsistency.lean`.
- Phase 4 — `LeanPainleve/Classification.lean`, `Audit.lean`.
- Phase 5 — `numerics/`, `tests/`, `figures/`.
- Generalisation to radius of gyration `r`; the rod is now `LeanPainleve/UniformRod.lean`.
