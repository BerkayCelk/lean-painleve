# The Painlevé paradox in Lean

[![Lean build](https://github.com/BerkayCelk/lean-painleve/actions/workflows/lean.yml/badge.svg)](https://github.com/BerkayCelk/lean-painleve/actions/workflows/lean.yml)
![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-blue)
![Mathlib 4.37.1](https://img.shields.io/badge/Mathlib-4.37.1-blue)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Push a rod over a rough table with its tip ahead of its centre. If the friction is large enough, there are positions in which
**no contact force satisfies Newton's laws, Coulomb's law of friction and the condition that the table can only push**. This is the Painlevé paradox (1895).

This repository contains a machine-checked theory of the paradox in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4).
It answers three questions:

1. **When does the paradox occur?** The exact friction threshold and the number of solutions in every case.
2. **Can a sliding body get there?** In the plane only above a second, larger threshold. In space this gap disappears, if every orientation is allowed.
3. **What can happen next?** No motion without a velocity jump is possible. After a jump, as in an impact, the motion continues.

![Number of consistent solutions of a uniform rod](figures/regions.png)

*A uniform rod. In the orange region no contact force is consistent with the laws of mechanics.*

## An example

A uniform rod slides with `tan θ = 2`, friction coefficient `μ = 1.6` and no rotation.

- If the tip stays on the floor, the equations require the normal force `N = −3.125 mg`. The floor would have to pull.
- If the tip leaves the floor, then `N = 0`, and gravity accelerates the tip into the floor.

Both are impossible.

![The equations of motion against the contact condition](figures/solutions.png)

*The equations of motion give the black line, the floor allows the blue corner. A solution is a point on both: there can be none, one or two.*

## Main results

The body has mass `m` and radius of gyration `r`. Its centre of mass has the distance `ℓ` from the contact point, at the angle `θ` above the floor.

| Question | Answer | Lean |
|---|---|---|
| When is there a paradox at angle `θ`, without rotation? | iff `μ ≥ μ_P(θ) = (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)` | `hasConsistentSolution_iff` |
| At which friction does it begin? | `μ_min = 2r√(r² + ℓ²)/ℓ²`, which is `4/3` for a uniform rod | `exists_paradox_iff` |
| Can the contact force of a sliding body in the plane tend to infinity? | iff `μ > μ_C = (2/√3) μ_min` | `forceDiverges_iff` |
| Can the motion go on from a paradoxical state? | not without a velocity jump, but after one it can (in the plane, acute `θ`) | `no_motion_of_paradox`, `exists_jump_and_motion` |
| Does the gap between `μ_min` and `μ_C` exist for mechanisms? | not always: an arm of two rods, with bounded angles, has `μ_C = μ_min` | `arm_ratio` |
| Does it exist for a rigid body in space? | no, if every orientation is allowed: the force can diverge for every `μ > μ_min` and stays bounded for `μ < μ_min` | `RigidBody.exists_diverging`, `RigidBody.SlipMotion.force_bounded` |

This is how the second answer looks in Lean:

```lean
theorem exists_paradox_iff (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) :
    (∃ θ, 0 < θ ∧ θ < π / 2 ∧ ¬ HasConsistentSolution m r l g μ θ 0) ↔ μMin r l ≤ μ
```

**In space.** The friction force also turns the sliding direction. It can turn it towards the paradox, which makes the force larger, which turns the direction faster.

![A cube and a brick that slide on a corner](figures/spatial.png)

*Top: orientations of a cube and a brick on one corner. In the coloured regions the paradox occurs for some sliding directions; in the dark blue ones the force turns the sliding
direction into the paradox on both sides. Bottom: motions of the cube until the contact force diverges.*

The results about the rod in the plane are mostly known in mechanics; new there are the formal proofs. The papers say for each result what is known and what we believe to be new.

## Papers

The drafts are preprints and not peer-reviewed. `make paper` builds the PDF files.

| Draft | Topic |
|---|---|
| [`paper123/`](paper123/main.tex) | *The Painlevé paradox in Lean: when it occurs, which motions reach it, and what can follow* |
| [`paper4/`](paper4/main.tex) | *When does a sliding mechanism jam? Machine-checked theorems on the Painlevé paradox beyond rigid bodies* |
| [`paper5/`](paper5/main.tex) | *Sliding into the Painlevé paradox in space: the critical friction coefficient of a rigid body* |

The folders `paper/`, `paper2/` and `paper3/` contain earlier drafts that `paper123/` replaces.

## Build and check

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # check all proofs
make check           # also: no sorry, axioms, replay in the kernel
make numerics        # independent Python checks and figures (numpy, matplotlib, pytest)
make paper           # the papers (tectonic)
```

**What is checked.** There is no `sorry`. The 608 audited theorems use only the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`. Lean checks that the
theorems follow from the definitions. Whether the definitions describe the mechanics has to be judged by reading them; start with [`Defs.lean`](LeanPainleve/Defs.lean) and [`DERIVATION.md`](docs/DERIVATION.md).

## All results

<details>
<summary><b>One instant: threshold and number of solutions</b></summary>

| Theorem | Statement (acute `θ`) |
|---|---|
| `painleve_paradox` | no consistent solution if `μ > μ_P(θ)` and `ℓ sin θ ω² < g` |
| `hasConsistentSolution_iff` | if `ℓ sin θ ω² < g`, a solution exists iff `μ < μ_P(θ)` |
| `μMin_le_μP`, `μP_eq_μMin_iff` | `μ_P(θ) ≥ 2r√(r² + ℓ²)/ℓ²`, with equality iff `tan θ = √(r² + ℓ²)/r` |
| `exists_paradox_iff` | a non-rotating body has the paradox at some angle iff `μ` is at least this minimum |
| `four_thirds_le_μP`, `μP_eq_four_thirds_iff` | uniform rod: `μ_P(θ) ≥ 4/3`, with equality iff `tan θ = 2` |
| `ncard_normalForces_of_fast_of_gt` | exactly two solutions if `μ > μ_P(θ)` and `ℓ sin θ ω² > g` |

</details>

<details>
<summary><b>Sliding motions in the plane</b></summary>

![Sliding motions below and above the critical value](figures/orbits.png)

| Theorem | Statement |
|---|---|
| `reachesThreshold_iff` | some sliding motion reaches the threshold iff `μ > μ_C` |
| `forceDiverges_iff` | some sliding motion has a contact force that tends to infinity in finite time iff `μ > μ_C` |
| `SlidingMotion.force_bounded` | for `μ ≤ μ_C` the contact force of a sliding motion stays bounded near the end of a bounded time interval |

</details>

<details>
<summary><b>After the paradox</b></summary>

![Modes in which the rod continues](figures/modes.png)

| Theorem | Statement |
|---|---|
| `exists_impulseStep` | a time step with contact impulses always has a solution |
| `tendsto_impulse_of_paradox` | in a paradoxical state its impulse has a positive limit as the step size tends to zero |
| `no_motion_of_paradox` | from a paradoxical state no motion without a velocity jump exists |
| `exists_jump_and_motion` | from every state on the floor (acute `θ`) a motion exists for a positive time, if necessary after a jump that does not increase the kinetic energy |
| `exists_weakMotion` | from every initial state a rigid body in the plane has a motion for all time, with impacts, through every paradoxical state |
| `WeakMotion.impulse_of_paradox` | in a paradoxical state every motion has an impulse at once, although the contact point does not approach the floor |

</details>

<details>
<summary><b>Mechanisms</b></summary>

`p` is the coefficient of the contact force in the equation for the normal acceleration. A *jam state* is a state from which the force can diverge.

![Where the paradox of a two-rod arm begins, and motions close to a jam state](figures/arm.png)

| Theorem | Statement |
|---|---|
| `Mechanism.exists_slipContact_iff` | when consistent slip exists in a state of a mechanism |
| `Mechanism.JamState.exists_slipMotion` | next to every jam state there is a sliding motion whose contact force tends to infinity in finite time |
| `Mechanism.SlipMotion.exists_limit` | every such motion with bounded shape converges to a jam state, up to equality and the sign of the velocity |
| `Mechanism.isGLB_diverging` | the critical friction coefficient for one shape variable, as an infimum over shapes |
| `Mechanism.exists_gap` | one shape variable: no diverging force near a configuration where the paradox begins (if `β ≠ 0`) |
| `Mechanism.exists_diverging_slipMotion` | several shape variables: a criterion under which this gap disappears |
| `arm_not_diverging`, `arm_no_gap` | an arm of two uniform rods: no diverging force for `μ < 8/15`, diverging forces for `μ` arbitrarily close to `8/15` |
| `arm_ratio` | so for this arm `μC = μmin`; the ratio `2/√3` of rigid bodies is not universal |
| `Mechanism.exists_diverging_iff_jamState` | under a condition on the rates, the force can diverge if and only if a jam state exists |
| `Mechanism.exists_finite_slipMotion`, `arm_finite_force` | a criterion for motions that reach the singular states with a bounded force, and the arm as an example |

</details>

<details>
<summary><b>Rigid bodies and mechanisms in space</b></summary>

| Theorem | Statement |
|---|---|
| `SpatialMechanism.exists_diverging_slipMotion` | in space the contact force can turn the sliding direction towards the paradox; then it diverges like `1/√(T - t)` for an open set of initial states |
| `SpatialMechanism.turnRate_one_shape` | with one shape variable it turns the direction away |
| `rodInSpace.exists_diverging`, `rodInSpace.force_bounded` | a rod in space: diverging forces for `μ > μ_min`, bounded forces for `μ < μ_min` |
| `RigidBody.exists_diverging`, `RigidBody.SlipMotion.force_bounded` | every rigid body in space: diverging force for every `μ > μMin`, bounded force for `μ < μMin`, with `μMin` from two eigenvalues |
| `RigidBody.forall_turnRate_nonneg_iff` | which rigid bodies have only attracting singular states: those like a rod |
| `SpatialMechanism.sInf_attracting_eq` | in space the critical friction coefficient is the smallest one with the paradox |

</details>

<details>
<summary><b>Motors, two contacts, impacts of mechanisms and elastic floors (not in a paper)</b></summary>

| Theorem | Statement |
|---|---|
| `SpatialMechanism.exists_joint_torque_iff` | when motors in the joints can remove the paradox |
| `forall_exists_contactPair_iff`, `ladder_paradox` | when two contacts are inconsistent although each alone is not; a ladder as an example |
| `SpatialMechanism.paradox_continuation` | every paradoxical state of a planar mechanism can be left by an impact |
| `SpatialMechanism.exists_stiffness` | on a stiff elastic floor the slip from a paradoxical state stops within any given time |

</details>

<details>
<summary><b>Files</b></summary>

| File | Content |
|---|---|
| `LeanPainleve/Defs.lean` | equations of motion, Coulomb friction, unilateral contact |
| `LeanPainleve/Threshold.lean` | `μ_P` and its minimum |
| `LeanPainleve/Inconsistency.lean` | the paradox and the sharp threshold |
| `LeanPainleve/Classification.lean` | number of solutions in every case |
| `LeanPainleve/UniformRod.lean` | the uniform rod as a special case |
| `LeanPainleve/Critical.lean`, `LeanPainleve/Motion.lean` | `μ_C`; sliding motions in time |
| `LeanPainleve/Unreachable.lean`, `LeanPainleve/Reachable.lean` | which motions reach the threshold |
| `LeanPainleve/Force.lean`, `LeanPainleve/Bounded.lean` | divergence and boundedness of the contact force |
| `LeanPainleve/Mechanism.lean`, `LeanPainleve/OneShape.lean`, `LeanPainleve/GapLoss.lean` | mechanisms, jam states, the gap and its loss |
| `LeanPainleve/SlipMotion.lean`, `LeanPainleve/SingularFlow.lean` | motions with a diverging force |
| `LeanPainleve/LimitState.lean`, `LeanPainleve/DivergingLimit.lean` | the limit of such motions |
| `LeanPainleve/CriticalShape.lean`, `LeanPainleve/TwoLinkArm.lean` | critical coefficient for one shape variable; the two-rod arm |
| `LeanPainleve/CriticalGeneral.lean` | jam states and the critical coefficient for any number of shape variables |
| `LeanPainleve/FiniteForce.lean`, `LeanPainleve/ArmFinite.lean`, `LeanPainleve/FiniteOnly.lean` | singular states reached with a bounded force; two examples |
| `LeanPainleve/SpatialMechanism.lean`, `LeanPainleve/SpatialMotion.lean`, `LeanPainleve/TransversalFlow.lean`, `LeanPainleve/SpatialEnergy.lean` | mechanisms in space, diverging motions, energy |
| `LeanPainleve/RodInSpace.lean`, `LeanPainleve/OneShapeSpace.lean` | the rod in space; one shape variable |
| `LeanPainleve/RigidBody.lean`, `LeanPainleve/RigidBodyMotion.lean`, `LeanPainleve/RigidBodyCritical.lean`, `LeanPainleve/RigidBodyOnset.lean`, `LeanPainleve/RigidBodyClass.lean` | rigid bodies in space without coordinates; critical coefficient and classification |
| `LeanPainleve/SlipDirections.lean`, `LeanPainleve/SpatialOnset.lean` | sliding directions near the onset; mechanisms in space |
| `LeanPainleve/Motors.lean`, `LeanPainleve/TwoContacts.lean` | motors; two contacts and the ladder |
| `LeanPainleve/MechanismImpact.lean`, `LeanPainleve/StiffLimit.lean`, `LeanPainleve/Compliance.lean` | impacts of mechanisms; compliant floor |
| `LeanPainleve/WeakMotion.lean`, `LeanPainleve/TimeStepping.lean`, `LeanPainleve/SchemeLimit.lean`, `LeanPainleve/GlobalMotion.lean`, `LeanPainleve/ForcedImpulse.lean` | motions with impacts for all time: definition, time stepping, limit, existence, forced impulses |
| `LeanPainleve/Analysis.lean` | auxiliary facts about functions on open intervals |
| `LeanPainleve/Warmup.lean` | warm-up: singularities of the planar 2R arm |
| `Audit.lean` | axioms used by each theorem |
| `paper123/`, `paper4/`, `paper5/` | preprints; `paper123/` merges the earlier drafts in `paper/`, `paper2/` and `paper3/`; Lean statements are copied from the sources by `paper/make_snippets.py` |
| `numerics/`, `tests/` | independent numerical check and the figure |

</details>

## Use of AI

The author chose the problem, decided on the contact conditions and the generalization, approved the
definitions, and is responsible for the content. The Lean development, the numerical program and the drafts of
the papers were written with an AI system (Claude Opus 5.6, Anthropic); GPT-6.3 Astra (OpenAI) was used to
cross-check the equations and the drafts.

## Citation and license

Berkay Çelik, Manisa Celal Bayar University. To cite this work, use [`CITATION.cff`](CITATION.cff) or the button *Cite this repository* on GitHub. The code is under the [MIT license](LICENSE).
