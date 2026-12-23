"""Read the output of `lean Audit.lean` on stdin and check it.

Fails if a theorem of the library is missing from the audit, or if one uses an axiom other than the
three standard ones.
"""

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]


def main():
    text = sys.stdin.read()
    audited = {name: set() for name in re.findall(r"'LeanPainleve\.(\S+)' does not depend on any axioms", text)}
    for name, axioms in re.findall(r"'LeanPainleve\.(\S+)' depends on axioms: \[([^\]]*)\]", text):
        audited[name] = set(re.split(r",\s*", axioms.strip()))
    declared = set()
    for path in (ROOT / "LeanPainleve").glob("*.lean"):
        declared |= set(re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:private )?(?:theorem|lemma) (\S+)", path.read_text(), re.M))
    errors = [f"not audited: {name}" for name in sorted(declared - audited.keys())]
    errors += [f"{name} uses {sorted(axioms - ALLOWED)}" for name, axioms in audited.items() if axioms - ALLOWED]
    if errors or not audited:
        sys.exit("\n".join(errors) or "no audited theorems found in the input")
    print(f"axioms ok: {len(audited)} theorems use only {', '.join(sorted(ALLOWED))}")


if __name__ == "__main__":
    main()
