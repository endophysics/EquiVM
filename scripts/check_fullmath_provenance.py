#!/usr/bin/env python3
"""Check the promoted arithmetic against its pinned EquiVM source ranges."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = "f40875a43ab59eade03bc515554f459549b16995"
POOL = "Benchmarks/UniswapV3/Pool"
ORIGINALS = {
    "FullMathSource.lean", "ProductLimbs.lean", "LowBit.lean", "DoubleWordArithmetic.lean",
    "WordXor.lean", "WordInverse.lean", "FullMathArithmetic.lean", "FullMathRoundSource.lean",
    "FullMathRoundBounds.lean",
}


def original(path: str) -> str:
    return subprocess.check_output(("git", "-C", ROOT, "show", f"{BASE}:{path}"), text=True)


def check() -> None:
    promoted = (ROOT / "Reasoning/FullMath.lean").read_text(encoding="utf-8")
    prefix = f"/-\nExtracted from EquiVM at {BASE},\n{POOL}/ (original files and line ranges below).\n"
    if not promoted.startswith(prefix) or original("LICENSE") + "-/\n" not in promoted:
        raise SystemExit("Promoted FullMath lost its pinned provenance or exact upstream MIT notice")
    parts = re.split(r"^-- (\w+[.]lean):(\d+)–(\d+)\n", promoted, flags=re.MULTILINE)
    if len(parts) != 1 + 4 * len(ORIGINALS) or set(parts[1::4]) != ORIGINALS:
        raise SystemExit("Incomplete FullMath source provenance")
    for i in range(1, len(parts), 4):
        name, first, last, section = parts[i:i + 4]
        native = original(f"{POOL}/{name}").splitlines()
        if not 0 < int(first) <= int(last) <= len(native):
            raise SystemExit(f"Invalid FullMath source range: {name}:{first}–{last}")
        expected = "\n".join(native[int(first) - 1:int(last)]).strip("\n")
        if name == "ProductLimbs.lean":
            expected = expected.replace("UInt256.size - 1 := by decide +kernel",
                                        "UInt256.size - 1 := u256_lnot_zero_toNat", 1)
        elif name == "FullMathArithmetic.lean":
            expected += "\n\nsection Rounding\n\nattribute [local instance] Classical.propDecidable"
        elif name == "FullMathRoundBounds.lean":
            expected += "\n\nend Rounding\n\nend Reasoning.FullMath"
        if section.strip("\n") != expected:
            raise SystemExit(f"Promoted arithmetic differs from {name}:{first}–{last}")
    for name in ("DoubleWordArithmetic", "FullMathArithmetic", "LowBit", "ProductLimbs", "WordInverse"):
        if (ROOT / POOL / f"{name}.lean").exists():
            raise SystemExit(f"Superseded FullMath implementation remains: {name}")
    print(f"FullMath provenance: {len(ORIGINALS)} exact source ranges and the original MIT notice")


if __name__ == "__main__":
    check()
