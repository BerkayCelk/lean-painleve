"""Copy the Lean statements quoted in the papers from the sources, without proofs and docstrings."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SNIPPETS = {
    "paper/defs": ("Defs", ["structure SlidingDynamics", "structure SlidingContact", "def HasConsistentSolution"]),
    "paper/threshold": ("Threshold", ["noncomputable def μP", "noncomputable def μMin", "theorem μP_eq_μMin_iff"]),
    "paper/paradox": ("Inconsistency", ["theorem painleve_paradox", "theorem hasConsistentSolution_iff",
                                        "theorem exists_paradox_iff"]),
    "paper/count": ("Classification", ["def normalForces", "theorem SlidingDynamics.unique_of_normal",
                                       "theorem ncard_normalForces_of_fast_of_gt"]),
    "paper2/motion": ("Motion", ["structure SlidingMotion"]),
    "paper2/reaches": ("Motion", ["def ReachesThreshold", "def ForceDiverges"]),
    "paper2/crit": ("Critical", ["noncomputable def μCrit"]),
    "paper2/reach": ("Reachable", ["theorem reachesThreshold_iff", "theorem rod_reachesThreshold_iff"]),
    "paper2/force": ("Force", ["theorem forceDiverges_iff"]),
    "paper2/bounded": ("Bounded", ["theorem SlidingMotion.force_bounded"]),
    "paper3/motion": ("ContactMotion", ["structure ContactMotion"]),
    "paper3/nomotion": ("LocalMotion", ["theorem no_motion_of_paradox"]),
    "paper3/main": ("LocalMotion", ["theorem exists_jump_and_motion"]),
    "paper3/step": ("Impulse", ["structure ImpulseStep", "theorem exists_impulseStep"]),
    "paper3/limit": ("Impulse", ["noncomputable def stopImpulse", "theorem tendsto_impulse_of_paradox"]),
    "paper123/defs": ("Defs", ["structure SlidingDynamics", "structure SlidingContact", "def HasConsistentSolution"]),
    "paper123/paradox": ("Inconsistency", ["theorem hasConsistentSolution_iff", "theorem exists_paradox_iff"]),
    "paper123/threshold": [("Threshold", ["noncomputable def μP", "noncomputable def μMin"]),
                           ("Critical", ["noncomputable def μCrit"])],
    "paper123/sliding": ("Motion", ["structure SlidingMotion"]),
    "paper123/reaches": ("Motion", ["def ReachesThreshold", "def ForceDiverges"]),
    "paper123/reach": [("Reachable", ["theorem reachesThreshold_iff"]), ("Force", ["theorem forceDiverges_iff"]),
                       ("Bounded", ["theorem SlidingMotion.force_bounded"])],
    "paper123/motion": ("ContactMotion", ["structure ContactMotion"]),
    "paper123/nomotion": ("LocalMotion", ["theorem no_motion_of_paradox"]),
    "paper123/main": ("LocalMotion", ["theorem exists_jump_and_motion"]),
    "paper123/step": ("Impulse", ["structure ImpulseStep", "theorem exists_impulseStep"]),
    "paper123/limit": ("Impulse", ["noncomputable def stopImpulse", "theorem tendsto_impulse_of_paradox"]),
    "paper4/mechanism": ("Mechanism", ["structure Mechanism", "structure Dynamics", "structure SlipContact"]),
    "paper4/motion": ("SlipMotion", ["structure SlipMotion"]),
    "paper4/jam": ("OneShape", ["structure JamState"]),
    "paper4/exists": ("SlipMotion", ["theorem JamState.exists_slipMotion"]),
    "paper4/limit": ("LimitState", ["theorem SlipMotion.exists_limit"]),
    "paper4/nogap": ("SlipMotion", ["theorem exists_diverging_slipMotion"]),
    "paper4/finite": ("FiniteForce", ["theorem exists_finite_slipMotion"]),
    "paper4/arm": ("TwoLinkArm", ["theorem arm_consistent", "theorem arm_not_diverging", "theorem arm_no_gap"]),
    "paper5/body": ("RigidBody", ["structure RigidBody", "structure Dynamics", "noncomputable def slipForce",
                                  "structure SlipContact"]),
    "paper5/motion": ("RigidBody", ["structure SlipMotion"]),
    "paper5/resp": [("RigidBody", ["noncomputable def resp"]), ("RigidBodyCritical", ["noncomputable def μMin"]),
                    ("RigidBody", ["noncomputable def slipCoeff"]), ("RigidBodyMotion", ["noncomputable def turnRate"])],
    "paper5/main": [("RigidBodyOnset", ["theorem exists_diverging"]), ("RigidBodyClass", ["theorem SlipMotion.force_bounded"])],
    "paper5/class": ("RigidBodyClass", ["def IsRodLike", "theorem forall_turnRate_nonneg_iff"]),
    "paper5/flow": ("RigidBodyMotion", ["theorem exists_diverging_slipMotion"]),
}


def declaration(source, head):
    match = re.search(rf"^{re.escape(head)}\b.*?(?=\n\n|\Z)", source, re.S | re.M)
    if match is None:
        raise SystemExit(f"declaration not found: {head}")
    text = re.sub(r"^ */--.*?-/\n", "", match.group(), flags=re.S | re.M)
    if head.startswith("theorem"):
        text = re.split(r" :=(?: by)?\n", text)[0]
    return text


def main():
    for name, parts in SNIPPETS.items():
        text = "\n\n".join(declaration((ROOT / "LeanPainleve" / f"{module}.lean").read_text(), head)
                           for module, heads in (parts if isinstance(parts, list) else [parts]) for head in heads)
        folder, stem = name.split("/")
        out = ROOT / folder / "snippets"
        out.mkdir(exist_ok=True)
        (out / f"{stem}.txt").write_text(text + "\n")


if __name__ == "__main__":
    main()
