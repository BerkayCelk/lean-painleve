# PROGRESS — session log

Append-only handoff log for agents. **Newest entry on top, right under this block.**
Every agent session ends with one entry:

```
## YYYY-MM-DD — <agent> — <phase>
- **Did:**
- **Files:**
- **Result:** `make check` ok / failed at ...
- **Commit:**
- **Next:**
- **Open questions:**
```

Current task always lives in `docs/NEXT.md` — update it too when the task changes.

---

## 2026-12-24 — Claude Code — README
- **Did:** rewrote the README: idea, example and main results first, full theorem and file tables in collapsible sections. Work is paused.
- **Files:** `README.md`, `docs/NEXT.md`
- **Result:** all names in the README exist
- **Commit:** see `git log` on branch `extensions`, pushed
- **Next:** Berkay reads `paper5`
- **Open questions:** approval of `WeakMotion` and `Steps`; update of `main`

## 2026-12-24 — Claude Code — second literature search
- **Did:** compared the Hermes report with the Astra report and checked the critical sources. Li's preprint (Zenodo, 2026-12-01) verifies the instantaneous friction threshold for n contacts in Lean, so the merged paper no longer says that no formalization of the paradox was found.
- **Files:** `paper123/main.tex`, `paper5/main.tex`, `paper/refs.bib`, `docs/NEXT.md`
- **Result:** no earlier version of the main theorems of paper 5 found by either search; four more works cited
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** Berkay reads `paper5`
- **Open questions:** approval of `WeakMotion` and `Steps`; push of `extensions`; the old draft `paper/` still has the outdated sentence

## 2026-12-24 — Claude Code — papers 1 to 3 merged
- **Did:** merged the first three drafts into one paper with one notation (`paper123/`); papers 4 and 5 cite it. Berkay approved the definitions of paper 5. Literature search on the novelty of paper 5 (Astra with sub-agents; a second one by Berkay with Hermes).
- **Files:** `paper123/`, `paper4/main.tex`, `paper5/main.tex`, `paper/{refs.bib,make_snippets.py}`, `Makefile`, `README.md`, `docs/NEXT.md`
- **Result:** papers build, all Lean names in the appendix exist; paper 5 cites four more works and states its novelty more narrowly
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** Berkay reads `paper123`, `paper4`, `paper5`
- **Open questions:** approval of `WeakMotion` and `Steps` (`expMechanism` was approved on 2026-12-24); when to delete the old drafts; push of `extensions`

## 2026-12-24 — Claude Code — fifth paper
- **Did:** draft of the paper on rigid bodies in space with a table of example bodies, a figure and the snippets from Lean; the model functions of the test moved to `numerics/rigid_body.py`. Independent review by Astra.
- **Files:** `paper5/`, `numerics/{rigid_body,run_spatial}.py`, `tests/test_rigid_body.py`, `figures/spatial.*`, `paper/{refs.bib,make_snippets.py}`, `Makefile`, `README.md`, `docs/NEXT.md`
- **Result:** paper builds, tests pass. `RigidBody.exists_diverging_slipMotion` has a stronger conclusion (`v ≠ 0` and a positive turn rate in the limit), as suggested by the review; no other change in Lean
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** no new theorems; Berkay reads the drafts and decides how many papers to publish
- **Open questions:** approval of the definitions of Phases 10 and 11; merging papers 1 to 3

## 2026-12-24 — Claude Code — Phase 11, motions for all time
- **Did:** new definition `WeakMotion` (normal force as a measure). Proved that a motion exists for all time from every initial state, by the convergence of a time stepping scheme, and that an impulse is forced in the paradox.
- **Files:** `LeanPainleve/{WeakMotion,TimeStepping,SchemeLimit,GlobalMotion,ForcedImpulse}.lean`, `Audit.lean`, `tests/test_time_stepping.py`, `README.md`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** approval of the definitions, papers
- **Open questions:** uniqueness; several contacts; a body in space; the split into papers

## 2026-12-24 — Claude Code — Phase 11, rigid bodies in space
- **Did:** new structure `RigidBody` without coordinates for the orientation. Proved that the critical friction coefficient of every rigid body in space is `2 √(λ₁ λ₃) / (λ₃ - λ₁)`, with a bounded force below and diverging forces above, and that a body has only attracting singular states iff `λ₂ = λ₃`. General criterion for mechanisms in space.
- **Files:** `LeanPainleve/{SlipDirections,SpatialOnset,RigidBody,RigidBodyMotion,RigidBodyCritical,RigidBodyOnset,RigidBodyClass}.lean`, `Audit.lean`, `tests/test_rigid_body.py`, `README.md`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** existence of a motion for all time
- **Open questions:** approval of the definitions; novelty, to be checked by an expert

## 2026-12-24 — Claude Code — Phase 10, space, motors, two contacts, impacts, compliance
- **Did:** new structure `SpatialMechanism`. Proved the attracting and repelling singular states in space with the growth rate of the force, the critical value `μmin` for a rod in space, theorems on motors, the paradox of two contacts with a ladder as example, impacts of planar mechanisms, and the stiff limit of a compliant floor.
- **Files:** `LeanPainleve/{TransversalFlow,SpatialMechanism,SpatialMotion,SpatialEnergy,RodInSpace,OneShapeSpace,Motors,TwoContacts,MechanismImpact,StiffLimit,Compliance}.lean`, `Audit.lean`, `tests/test_extensions.py`, `README.md`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `extensions`, not pushed
- **Next:** approval of the definitions, then papers
- **Open questions:** novelty; motions after an impact for mechanisms; damping in the floor; three-dimensional impacts

## 2026-12-24 — Claude Code — Phase 9, jam states for several variables and bounded forces
- **Did:** proved when the existence of a jam state decides about a diverging force for any number of shape variables, `μC = μmin` for the arm, and that singular states can be reached with a bounded force (general criterion, the arm for an interval of `μ`, and a mechanism whose force never diverges). Added all of it to the fourth paper. Astra's review led to a weaker assumption in the characterization (the first version failed at every minimum of `μP`).
- **Files:** `LeanPainleve/{CriticalGeneral,FiniteForce,ArmFinite,FiniteOnly,SingularFlow}.lean`, `Audit.lean`, `tests/test_finite_force.py`, `numerics/explore_mechanisms.py`, `paper4/`, `paper/make_snippets.py`, `README.md`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass, paper builds
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** Berkay reads the drafts; possible extension to motor torques
- **Open questions:** approval of the example `expMechanism`; equality case; continuation after a singular state with bounded force; novelty

## 2026-12-24 — Claude Code — Phase 9, draft of the fourth paper
- **Did:** searched once more for later work on Or's open problem (none found), wrote `paper4/main.tex` with a figure of the two-rod arm, had it reviewed by Astra and corrected it. The review showed that the numerical gap of the compass biped holds only near the walking configuration: with the free leg pointing up there is none.
- **Files:** `paper4/`, `numerics/{arm,run_arm,explore_links,explore_mechanisms}.py`, `figures/arm.*`, `tests/test_two_link_arm.py`, `paper/{refs.bib,make_snippets.py}`, `paper3/main.tex` (wording), `README.md`, `Makefile`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass, papers build
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** Berkay reads the drafts
- **Open questions:** equality `2β = jamRate`; gap for several variables if `B < 0` on `c^⊥`; novelty, to be checked by an expert

## 2026-12-24 — Claude Code — Phase 9, critical coefficient for one shape variable
- **Did:** proved conjecture 1 up to the case of equality: sufficient and necessary condition in terms of the shape, `μC` as an infimum, the formula with `μP'`, the gap on compact sets of shapes, and the check against the rigid body.
- **Files:** `LeanPainleve/CriticalShape.lean`, `Audit.lean`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** draft of the fourth paper
- **Open questions:** approval of the helper definitions `jamRate` and `critCoeff`; the case `2β = jamRate`

## 2026-12-24 — Claude Code — Phase 9, a diverging force needs a jam state
- **Did:** Berkay approved `SlipMotion`, `ForceDiverges` and `ContactMotion`. Proved the converse for mechanisms with any number of shape variables (energy bound, limit state, inequality of the rates), the gap for motions with one shape variable, and that the arm has no diverging motion below `8/15`.
- **Files:** `LeanPainleve/{DivergingLimit,LimitState,OneShape,SlipMotion,TwoLinkArm}.lean`, `Audit.lean`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** draft of the fourth paper
- **Open questions:** novelty, to be checked by an expert

## 2026-12-24 — Claude Code — Phase 9, diverging motions and a concrete arm
- **Did:** proved that every jam state produces a slip motion in time with a diverging normal force, and that an arm of two uniform rods has no gap: consistent slip in every state for `μ < 8/15`, diverging motions for `μ` arbitrarily close to `8/15`.
- **Files:** `LeanPainleve/{SingularFlow,SlipMotion,TwoLinkArm,Mechanism}.lean`, `Audit.lean`, `tests/test_two_link_arm.py`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass, tests pass
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** the converse for one shape variable, then the paper draft
- **Open questions:** approval of `SlipMotion` and `ForceDiverges` for mechanisms, and of `ContactMotion`

## 2026-12-24 — Claude Code — Phase 9, loss of the gap
- **Did:** Berkay approved `JamState`. Proved that with several shape variables jam states can exist for friction coefficients arbitrarily close to the smallest paradoxical one.
- **Files:** `LeanPainleve/GapLoss.lean`, `Audit.lean`, `docs/{GENERAL,NEXT}.md`
- **Result:** build and checks pass
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** from `JamState` to a motion whose force diverges
- **Open questions:** a concrete mechanism in Lean that satisfies the assumptions

## 2026-12-24 — Claude Code — Phase 9, first proofs for general mechanisms
- **Did:** read Peiret et al. (2019): static threshold only, does not solve the reachability question. Definition `Mechanism` (approved), force equation, solvability criterion, local gap theorem for one shape variable. Found that the gap claim fails if `β = 0` at the minimum and corrected the conjecture.
- **Files:** `LeanPainleve/{Mechanism,OneShape}.lean`, `Audit.lean`, `docs/{GENERAL,NEXT,REFS}.md`
- **Result:** build and checks pass
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** loss of the gap for two shape variables
- **Open questions:** approval of `JamState`

## 2026-12-24 — Claude Code — Phase 9, literature and conjectures
- **Did:** read Or & Rimon (2012) and Or (2014), supplied by Berkay. Or names the generalization of `μmin` and `μC` to `n` degrees of freedom an open problem. Extended the conjecture to several shape variables: the gap between `μmin` and `μC` can vanish. Numerical checks agree.
- **Files:** `docs/GENERAL.md`, `numerics/explore_links.py`
- **Result:** no Lean changes
- **Commit:** see `git log` on branch `mechanisms`, not pushed
- **Next:** approval of the definition of a mechanism; then Lean
- **Open questions:** has a paper after 2014 solved the problem?

## 2026-12-24 — Claude Code — Phase 8, motion after the jump
- **Did:** proved that from every state with the contact point on the floor and an acute angle a motion exists for a positive time, after a velocity jump if the point hits the floor or the state is paradoxical (`exists_jump_and_motion`), and that a paradoxical state admits no motion without a jump (`no_motion_of_paradox`). All borderline cases are included.
- **Files:** `LeanPainleve/{ContactMotion,OneSided,LocalMotion}.lean`, `Audit.lean`, `tests/test_continuation.py`, `docs/`
- **Review by GPT-6.3 Astra:** `ContactMotion` states the laws correctly; the first version of the theorem used a jump also where the body lifts off by itself. The statement now says when a jump is used.
- **Definition added (NOT yet approved by Berkay):** `ContactMotion`; auxiliary formulas `press`, `slip…`, `stick…`
- **Result:** `make check` ok, 36 tests ok
- **Commit:** see `git log` on branch `resolution`, not pushed
- **Third paper:** `paper3/main.tex` is a full draft. Astra refereed it: a missing hypothesis in one theorem of the text, a wrong claim in a figure caption, too strong a comparison with Stewart, and a gap (points that move up) that is now closed in Lean. All corrected.
- **Phase 9 started:** conjecture for mechanisms with one shape variable, checked numerically on three examples (`docs/GENERAL.md`, `numerics/explore_mechanisms.py`).
- **Next:** Berkay approves `ContactMotion` and reads the draft; Phase 9 in Lean
- **Open questions:** none

## 2026-12-24 — Claude Code — Phase 8, impulses
- **Did:** literature scan; proved that one implicit time step with contact impulses always has a solution, that the paradoxical states give an impact without collision, and that the other states give the usual contact force.
- **Added after reading Stewart (1998):** the jump does not increase the energy, and the state after it has consistent forces.
- **Files:** `LeanPainleve/{ContactStep,Impulse,Jump}.lean`, `Audit.lean`, `tests/test_impulse.py`, `docs/`
- **Review by GPT-6.3 Astra:** no wrong statement; docstrings no longer speak of a resolution, since only single steps are treated.
- **Definitions added (approved by Berkay on 2026-12-24):** `ContactStep`, `ImpulseStep`, `stopImpulse`, `kineticEnergy`, `RestContact`
- **Result:** `make check` ok
- **Commit:** see `git log` on branch `resolution`, not pushed
- **Next:** scope of the third paper: add the motion after the jump on a time interval, or write the draft now
- **Open questions:** none

## 2026-12-24 — Claude Code — Phase 7, sliding motions in time
- **Did:** formalized the Génot–Brogliato result for any radius of gyration: a sliding motion can reach the threshold, and its force can diverge, iff `μ > μCrit = (2/√3) μMin`; otherwise the force stays bounded. The proof uses a differential equation for the force instead of linearization. Independent time integration, figure, draft of the second paper.
- **Files:** `LeanPainleve/{Critical,Motion,Unreachable,Analysis,Reachable,Force,Bounded}.lean`, `Audit.lean`, `numerics/`, `tests/`, `figures/orbits.*`, `paper2/`, `docs/`
- **Definitions added (approved by Berkay on 2026-12-24):** `μCrit`, `SlidingMotion`, `ReachesThreshold`, `ForceDiverges`
- **Novelty:** the general formula for `μCrit` is in Kristiansen & Hogan (2018); ours are the formal proof and its form.
- **Numerics:** with a stopping distance of 1e-6 some motions below `μCrit` seem to reach the threshold; the tests use 1e-10.
- **Result:** `make check` (94 theorems), `make numerics` (29 tests) and `make paper` ok
- **Commit:** see `git log` on branch `reachability`, not pushed
- **Next:** Berkay reads both papers; tag the first paper's release before merging
- **Open questions:** ORCID; release tag

## 2026-12-23 — Claude Code — Phase 6, draft
- **Did:** first full draft of the preprint; bibliography checked against Crossref/arXiv; two reviews of the draft by GPT-6.3 Astra, findings applied. `make audit` now fails on a missing theorem or a non-standard axiom and runs in CI. New theorem `rod_example` (concrete values).
- **Files:** `paper/`, `scripts/check_axioms.py`, `LeanPainleve/UniformRod.lean`, `Audit.lean`, `Makefile`, CI, `README.md`, `docs/`
- **Added after a look at `homochirality-bounds`:** overview drawing, two explanatory figures, (Lean) tags, appendix with the Lean names. Its REVTeX template was not adopted: two columns are too narrow for the Lean code.
- **Corrected:** arXiv:1601.03545 is by Champneys and Várkonyi, not Nordmark et al.; `−3.1 mg` was labelled a literature value without a source.
- **Result:** `make check`, `make numerics`, `make paper` ok
- **Commit:** see `git log`
- **Next:** Berkay reads the draft
- **Open questions:** ORCID; release tag

## 2026-12-23 — Claude Code — general body
- **Did:** with Berkay's approval, changed `Defs.lean` from the uniform rod to a body with radius of gyration `r` (inertia `m r²`); minimum of the threshold is now `μMin r l = 2 r √(r² + ℓ²) / ℓ²`. The rod theorems are kept as the case `r = ℓ/√3`. Statements reviewed by GPT-6.3 Astra.
- **Files:** `LeanPainleve/`, `Audit.lean`, `numerics/painleve.py`, `tests/`, `README.md`, `docs/`
- **Result:** `make check` ok, `make numerics` ok (10 tests, three values of `r`), figure unchanged
- **Fixed:** `leanchecker LeanPainleve` loaded Mathlib once per module, all at once, and exhausted the memory (it froze the PC and stalled CI). `make checker` and CI now check one module per process, two at a time.
- **Commit:** see `git log`; Phases 0–5 pushed
- **Next:** Phase 6 — preprint outline
- **Open questions:** none

## 2026-12-23 — Claude Code — Phases 4–5
- **Did:** counted the solutions in all nine cases; numerical solver on the raw equations, compared with the Lean statements on 200,000 random states; figure of the regions. Phases renumbered with Berkay's permission (classification is new, write-up is now Phase 6).
- **Files:** `LeanPainleve/Classification.lean`, `Audit.lean`, `numerics/`, `tests/`, `figures/`, `Makefile`, `README.md`, `docs/`
- **Result:** `make check` ok, `make numerics` ok (4 tests)
- **Commit:** see `git log`; pushed
- **Next:** Phase 6 — preprint outline
- **Open questions:** none

## 2026-12-23 — Claude Code — Phases 0–3, audit
- **Did:** Phase 0–3 theorems and `Audit.lean`. Berkay signed off on the equations and chose the complementarity form (`N ≥ 0`, `aₙ ≥ 0`, `N * aₙ = 0`) for "consistent solution". GPT-6.3 Astra derived the equations blind (agrees) and reviewed the statements (no blocker, minor remarks applied).
- **Files:** `LeanPainleve/{Warmup,Defs,Threshold,Inconsistency}.lean`, `Audit.lean`, `docs/`, `README.md`; template `Basic.lean` removed
- **Result:** `make check` ok; axioms only `propext`, `Classical.choice`, `Quot.sound`
- **Commit:** one per phase, see `git log`; not pushed
- **Next:** Phase 4 — Python numerics and figure, then the preprint
- **Open questions:** none. Changed in docs: `μP` is defined by the README form, the `tan` form is the lemma `μP_eq_tan`; `B` at θ = 63° corrected from −0.324 to −0.3233.

## 2026-12-23 — Hermes — setup
- **Did:** elan + Lean v4.37.1 + Mathlib v4.37.1; repo skeleton; CI (build + leanchecker + sorry grep); MIT + CITATION.cff; agent context (AGENTS.md, CLAUDE.md, GEMINI.md); docs (PLAN, DERIVATION draft, REFS, TOOLS, NEXT); Makefile (`make check`); `scripts/loogle.py`; pre-commit hook; Python venv (`~/.venvs/painleve`), tectonic, leanblueprint installed.
- **Files:** repo root, `docs/`, `scripts/`, `.github/workflows/lean.yml`
- **Result:** `make check` ok; CI green (run 51414544392)
- **Commit:** 8db07ef
- **Next:** Phase 0 — `LeanPainleve/Warmup.lean` (see `docs/NEXT.md`)
- **Open questions:** `docs/DERIVATION.md` sign check by Berkay before Phase 1.
