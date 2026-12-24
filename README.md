# lean-painleve

Lean 4 formalization of the **Painlevé paradox** — the inconsistency of rigid-body contact
with Coulomb friction.

A rigid body, such as a rod, slides on a rough floor with one point in contact. Do Newton's laws, Coulomb friction and a floor that can only
push always determine its motion? No: if the friction coefficient is large enough, no motion satisfies
all of them, and for a rotating body there can also be two.

Status: theorems proved and checked numerically (Lean 4.37.1 + Mathlib v4.37.1); preprint drafts in `paper123/`, `paper4/` and `paper5/`.

## Results

The body has mass `m`, radius of gyration `r`, and distance `ℓ` from the contact to the centre of mass,
seen at angle `θ` from the floor; `ω` is its angular velocity. The critical friction coefficient is
`μ_P(θ) = (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)`. For a uniform rod (`r = ℓ/√3`) it is
`(1/3 + cos²θ) / (sin θ cos θ)`; the figure shows this case.

![Number of consistent solutions in parameter space](figures/regions.png)

Why there can be no solution, one, or two: the equations of motion give the black line, the floor allows the
blue corner, and a solution is a point on both.

![The equations of motion against the contact condition](figures/solutions.png)

| Theorem | Statement (acute `θ`) |
|---|---|
| `painleve_paradox` | no consistent solution if `μ > μ_P(θ)` and `ℓ sin θ ω² < g` |
| `hasConsistentSolution_iff` | if `ℓ sin θ ω² < g`, a solution exists iff `μ < μ_P(θ)` |
| `μMin_le_μP`, `μP_eq_μMin_iff` | `μ_P(θ) ≥ 2r√(r² + ℓ²)/ℓ²`, with equality iff `tan θ = √(r² + ℓ²)/r` |
| `exists_paradox_iff` | a non-rotating body has the paradox at some angle iff `μ` is at least this minimum |
| `four_thirds_le_μP`, `μP_eq_four_thirds_iff` | uniform rod: `μ_P(θ) ≥ 4/3`, with equality iff `tan θ = 2` |
| `ncard_normalForces_of_fast_of_gt` | exactly two solutions if `μ > μ_P(θ)` and `ℓ sin θ ω² > g` |

Motions in time: `μ_C = (2/√3) μ_min` is the critical friction coefficient for reaching the threshold `μ_P(θ) = μ`
while sliding; for the uniform rod it is `8/(3√3) ≈ 1.54` (Génot and Brogliato, 1999).

![Sliding motions below and above the critical value](figures/orbits.png)

| Theorem | Statement |
|---|---|
| `reachesThreshold_iff` | some sliding motion reaches the threshold iff `μ > μ_C` |
| `forceDiverges_iff` | some sliding motion has a contact force that tends to infinity in finite time iff `μ > μ_C` |
| `SlidingMotion.force_bounded` | for `μ ≤ μ_C` the contact force of a sliding motion stays bounded near the end of a bounded time interval |

After the paradox (`paper3/`): what the body does if the velocities may jump.

![Modes in which the rod continues](figures/modes.png)

| Theorem | Statement |
|---|---|
| `exists_impulseStep` | a time step with contact impulses always has a solution |
| `tendsto_impulse_of_paradox` | in a paradoxical state its impulse has a positive limit as the step size tends to zero |
| `no_motion_of_paradox` | from a paradoxical state no motion without a velocity jump exists |
| `exists_jump_and_motion` | from every state on the floor (acute `θ`) a motion exists for a positive time, if necessary after a jump that does not increase the kinetic energy |

Mechanisms with any finite number of shape variables (`paper4/`): `p` is the coefficient of the contact force in the equation for the
normal acceleration, and a *jam state* is a state from which the force can diverge.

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

Extensions (no paper yet): space, motors, two contacts, impacts and a compliant floor.

| Theorem | Statement |
|---|---|
| `SpatialMechanism.exists_diverging_slipMotion` | in space the contact force can turn the sliding direction towards the paradox; then it diverges like `1/√(T - t)` for an open set of initial states |
| `SpatialMechanism.turnRate_one_shape` | with one shape variable it turns the direction away |
| `rodInSpace.exists_diverging`, `rodInSpace.force_bounded` | a rod in space: diverging forces for `μ > μ_min`, bounded forces for `μ < μ_min` |
| `SpatialMechanism.exists_joint_torque_iff` | when motors in the joints can remove the paradox |
| `forall_exists_contactPair_iff`, `ladder_paradox` | when two contacts are inconsistent although each alone is not; a ladder as an example |
| `SpatialMechanism.paradox_continuation` | every paradoxical state of a planar mechanism can be left by an impact |
| `RigidBody.exists_diverging`, `RigidBody.SlipMotion.force_bounded` | every rigid body in space: diverging force for every `μ > μMin`, bounded force for `μ < μMin`, with `μMin` from two eigenvalues |
| `RigidBody.forall_turnRate_nonneg_iff` | which rigid bodies have only attracting singular states: those like a rod |
| `SpatialMechanism.sInf_attracting_eq` | in space the critical friction coefficient is the smallest one with the paradox |
| `exists_weakMotion` | from every initial state a rigid body in the plane has a motion for all time, with impacts, through every paradoxical state |
| `WeakMotion.impulse_of_paradox` | in a paradoxical state every motion has an impulse at once, although the contact point does not approach the floor |
| `SpatialMechanism.exists_stiffness` | on a stiff elastic floor the slip from a paradoxical state stops within any given time |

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

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
make check         # build, no sorry, axioms, leanchecker
make numerics      # Python checks and figure (numpy, matplotlib, pytest)
make paper         # the four papers (tectonic)
```

## Use of AI

The author chose the problem, decided on the contact conditions and the generalization, approved the
definitions, and is responsible for the content. The Lean development, the numerical program and the drafts of
the papers were written with an AI system (Claude Opus 5.6, Anthropic); GPT-6.3 Astra (OpenAI) was used to
cross-check the equations and the drafts.
