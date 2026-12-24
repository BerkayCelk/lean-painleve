# NEXT — current task

Single source of truth for "what do I do now". Update this file (and README checkboxes) when a
step is finished.

Session protocol: see `AGENTS.md`.

## Now

**Paused by Berkay on 2026-12-24.** Next step when work resumes: Berkay reads `paper5` and derives the rod example by hand.

**Current plan: three publications, no new theorems** (see the end of this section). Phases 6 to 8 below describe the three earlier drafts, which
`paper123/main.tex` replaces.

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
They need no new definitions except the example `expMechanism`, which Berkay approved on 2026-12-24. The draft
`paper4/main.tex` is complete; Berkay has to read it.

**Phase 10 — extensions**, on the branch `extensions` (on top of `mechanisms`): mechanisms in space, motors, two contacts, impacts, compliant
floor. The Lean proofs are complete; summary in `docs/GENERAL.md`. The draft `paper5/main.tex` (rigid bodies and mechanisms in space) is
complete; Berkay has to read it. Berkay approved the new definitions on 2026-12-24
(`SpatialMechanism` with `Dynamics`, `SlipContact`, `SlipMotion`, `RestContact`, `Impact`, `CompliantSlip`; `ContactPair`, `LadderDynamics`, `LadderContact`,
`floorResponse`; `RigidBody` with `Dynamics`, `SlipContact`, `SlipMotion`, `resp`, `μMin`, `IsRodLike`; `turnForm`, `onset`, `Skew`;
the examples `rodInSpace`, `railMechanism`, `forceControl`). Motors, two contacts, impacts and compliant floors are not in a paper.

**Phase 11 — goals chosen by Berkay on 2026-12-24**, in this order: (1) `μC = μmin` in space (done), (2) classification of rigid bodies in space
(done), (3) existence of a motion for all time (done, `exists_weakMotion`; on paper this is a theorem of Stewart 1998). Berkay has to approve the definitions
`WeakMotion` and `Steps`.

**No new theorems, three publications.** Berkay decided on 2026-12-24 to stop after paper 5 and to merge papers 1, 2 and 3. (A) `paper123/main.tex`, one
formalization paper (draft complete, replaces the drafts in `paper/`, `paper2/`, `paper3/`; `paper/` also holds `refs.bib` and `make_snippets.py` for all papers),
(B) `paper4/`, (C) `paper5/`. Berkay reads A, B and C. A literature search (Astra) found two closely related works that C now cites: Batlle and Cardona 1998 (turning of the sliding
direction in impacts) and Peiret et al. 2019 (threshold for a fixed configuration). No earlier version of the main theorems was found. The second search (Hermes) agrees. It found a preprint of
Li (Zenodo, 2026-12-01) that verifies the instantaneous friction threshold for n contacts in Lean; A and C cite it and A no longer claims to be the first formalization of the paradox.
Order: C first. Berkay reads it, shows it to an expert in mechanics, then arXiv and a journal. ASME journals prohibit content made with
generative AI, SIAM journals require a disclosure; check the policy of a journal before submission.

## Done

- Phase 0 — `LeanPainleve/Warmup.lean` (`detJ`, `detJ_zero_iff`).
- Phase 1 — `LeanPainleve/Defs.lean`.
- Phase 2 — `LeanPainleve/Threshold.lean`.
- Phase 3 — `LeanPainleve/Inconsistency.lean`.
- Phase 4 — `LeanPainleve/Classification.lean`, `Audit.lean`.
- Phase 5 — `numerics/`, `tests/`, `figures/`.
- Generalisation to radius of gyration `r`; the rod is now `LeanPainleve/UniformRod.lean`.
