#!/usr/bin/env python3
"""Independent hygiene and negative-control verifier for Crust bounty PL-09 (#755).

Checks:
1. Standalone Lean files contain no `sorry`, `admit`, or `axiom` tokens outside comments.
2. Patch touches only Percolator.lean, Percolator/Matchers/Audit/LimitBookWithCore.lean,
   and Percolator/Core/Proofs/LimitBookIsSafe.lean (never programs.json or implementations).
3. Patch reconstructs the exact standalone Lean files byte-for-byte.
4. Audit header explicitly discloses that taker limit privacy (`MatcherBlindToTakerLimit`) is not covered.
5. Negative controls verify this checker rejects injected `sorry`, `axiom`, and `programs.json` changes.
6. Optionally checks SHA256SUMS when invoked with --check-sums.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED_PROGRAMS_JSON_SHA256 = "d67de59879312d88669f039859200fbfdea3c43514dccfc99293c259076dd456"
ALLOWED_PATCH_PATHS = {
    "Percolator.lean",
    "Percolator/Matchers/Audit/LimitBookWithCore.lean",
    "Percolator/Core/Proofs/LimitBookIsSafe.lean",
}
FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|sorryAx)\b")


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments (nested) and line comments."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif src[i : i + 2] == "/-":
            block_depth = 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def check_lean_tokens(src: str) -> list[str]:
    stripped = strip_lean_comments(src)
    return sorted(set(FORBIDDEN_RE.findall(stripped)))


def parse_patch_files(patch_text: str) -> dict[str, list[str]]:
    files: dict[str, list[str]] = {}
    current = None
    for line in patch_text.splitlines():
        if line.startswith("diff --git "):
            parts = line.split()
            path = parts[3][2:] if len(parts) >= 4 and parts[3].startswith("b/") else ""
            current = path
            files[current] = []
        elif current is not None:
            files[current].append(line)
    return files


def extract_added_new_file(lines: list[str]) -> str:
    body = []
    in_hunk = False
    for line in lines:
        if line.startswith("@@ "):
            in_hunk = True
            continue
        if in_hunk and line.startswith("+"):
            body.append(line[1:])
    return "\n".join(body) + "\n"


def check_patch_scope(patch_text: str) -> list[str]:
    touched = set(parse_patch_files(patch_text).keys())
    return sorted(touched - ALLOWED_PATCH_PATHS)


def main() -> int:
    results = {}
    audit_path = HERE / "LimitBookWithCore.lean"
    proof_path = HERE / "LimitBookIsSafe.lean"
    patch_path = HERE / "pl09-limitbook-with-core.patch"

    audit_src = audit_path.read_text(encoding="utf-8")
    proof_src = proof_path.read_text(encoding="utf-8")
    patch_text = patch_path.read_text(encoding="utf-8")

    # 1. No forbidden tokens outside comments
    audit_bad = check_lean_tokens(audit_src)
    proof_bad = check_lean_tokens(proof_src)
    results["lean_no_sorry_admit_axiom"] = (not audit_bad and not proof_bad)

    # 2. All 4 Audit sentences declared
    expected_defs = [
        "def MakerOrderAndMarketBounds : Prop",
        "def MakerCostBoundedByFee : Prop",
        "def AggregateFillWithinOrderRemaining : Prop",
        "def CutSidePositionSlackAtMostOne : Prop",
    ]
    results["audit_sentences_present"] = all(d in audit_src for d in expected_defs)

    # 3. All 4 theorems declared
    expected_thms = [
        "theorem makerOrderAndMarketBounds : MakerOrderAndMarketBounds",
        "theorem makerCostBoundedByFee : MakerCostBoundedByFee",
        "theorem aggregateFillWithinOrderRemaining : AggregateFillWithinOrderRemaining",
        "theorem cutSidePositionSlackAtMostOne : CutSidePositionSlackAtMostOne",
    ]
    results["proof_theorems_present"] = all(t in proof_src for t in expected_thms)

    # 4. Explicit NOT COVERED disclosure for MatcherBlindToTakerLimit
    results["not_covered_privacy_disclosed"] = (
        "NOT COVERED" in audit_src and "MatcherBlindToTakerLimit" in audit_src
    )

    # 5. Patch scope strictly limited to the 3 intended files
    parsed = parse_patch_files(patch_text)
    unexpected = check_patch_scope(patch_text)
    results["patch_scope_exact"] = (set(parsed.keys()) == ALLOWED_PATCH_PATHS and not unexpected)

    # 6. Byte-for-byte match between patch and standalone Lean copies
    p_audit = extract_added_new_file(parsed.get("Percolator/Matchers/Audit/LimitBookWithCore.lean", []))
    p_proof = extract_added_new_file(parsed.get("Percolator/Core/Proofs/LimitBookIsSafe.lean", []))
    results["patch_matches_standalone_audit"] = (p_audit == audit_src)
    results["patch_matches_standalone_proof"] = (p_proof == proof_src)

    # 7. Percolator.lean diff only adds the two imports (+2 / -0)
    perc_lines = parsed.get("Percolator.lean", [])
    perc_added = [l[1:] for l in perc_lines if l.startswith("+") and not l.startswith("+++")]
    perc_removed = [l[1:] for l in perc_lines if l.startswith("-") and not l.startswith("---")]
    results["percolator_lean_imports_only"] = (
        perc_added == [
            "import Percolator.Matchers.Audit.LimitBookWithCore",
            "import Percolator.Core.Proofs.LimitBookIsSafe",
        ]
        and perc_removed == []
    )

    # 8. Negative controls
    results["negctl_rejects_sorry"] = check_lean_tokens("theorem bad : True := by sorry") == ["sorry"]
    results["negctl_rejects_axiom"] = check_lean_tokens("axiom bad : False") == ["axiom"]
    results["negctl_rejects_programs_json"] = check_patch_scope(
        "diff --git a/programs.json b/programs.json\n--- a/programs.json\n+++ b/programs.json\n"
    ) == ["programs.json"]

    # 9. Optional SHA256SUMS verification
    if "--check-sums" in sys.argv:
        sums_path = HERE / "SHA256SUMS"
        mismatches = []
        checked = 0
        for line in sums_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, fname = line.split(None, 1)
            fname = fname.lstrip("*").strip()
            actual = hashlib.sha256((HERE / fname).read_bytes()).hexdigest()
            checked += 1
            if actual != digest:
                mismatches.append(fname)
        results["sha256sums_ok"] = (checked > 0 and not mismatches)

    # 10. Verify local upstream pin check if --percolator-dir supplied
    for i, arg in enumerate(sys.argv):
        if arg == "--percolator-dir" and i + 1 < len(sys.argv):
            pdir = Path(sys.argv[i + 1])
            pj_sha = hashlib.sha256((pdir / "programs.json").read_bytes()).hexdigest()
            results["programs_json_sha256_unchanged"] = (pj_sha == EXPECTED_PROGRAMS_JSON_SHA256)

    all_pass = all(results.values())
    print(json.dumps({"all_pass": all_pass, "checks": results}, indent=2))
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
