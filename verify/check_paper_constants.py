"""
Cross-check every numerical constant, rational enclosure, integer certificate,
author spelling, and dash-hygiene constraint across paper/main.tex,
verify/verify_zero_float.py, verify/hp_check.py, and lean/CrouzeixAttainment.lean.
"""

from pathlib import Path
import re
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
ZF = (REPO_ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
LEAN = (REPO_ROOT / "lean" / "CrouzeixAttainment.lean").read_text(encoding="utf-8")

# 1. Canonical author spelling and dash hygiene in paper/main.tex
assert "Lluis Eriksson" in TEX, "Missing canonical author Lluis Eriksson"
assert "\u00ed" not in TEX, "Accented i found in paper/main.tex"
assert "\\'i" not in TEX, "LaTeX accented i found in paper/main.tex"
assert "--" not in TEX, "Double hyphen '--' found in paper/main.tex"
assert "\u2014" not in TEX, "Em-dash found in paper/main.tex"
assert "\u2013" not in TEX, "En-dash found in paper/main.tex"

# 2. Run verify_zero_float.py and capture exact certified outputs
proc = subprocess.run(
    [sys.executable, "-W", "error", str(REPO_ROOT / "verify" / "verify_zero_float.py")],
    capture_output=True,
    text=True,
    check=True,
)
out = proc.stdout
assert "AST_AUDIT = (0, 0, 0) PASS" in out
assert "ZERO_FLOAT_ALL_PASS" in out

# 3. Every exact numerical enclosure and integer witness cited in paper/main.tex
required_in_tex = [
    "289/100",
    "(17/10)^2",
    "1.780776406404",
    "1.780776406405",
    "1.548583770354",
    "1.548583770355",
    "1.414213562373",
    "1.414213562374",
    "1.5040411704",
    "1.5040411706",
    "0.53717",
    "0.53718",
    "53717/10^5",
    "53718/10^5",
    "1.500000802909",
    "1.4999999998",
    "6196",
    "61.55514",
    "61.55629",
    "0.3535533906",
    "0.4142135623",
    "512 < 529",
    "1.018591635788",
    "1.018591635789",
    "1.553773974030",
    "1.553773974031",
    "16/(5\\pi)",
]
for tok in required_in_tex:
    assert tok in TEX, f"Missing certified token in paper/main.tex: {tok}"

# 4. Confirm verify_zero_float.py stdout certifies those exact digits
required_in_zf_out = [
    "289/100=(17/10)^2",
    "1.780776406404",
    "1.548583770354",
    "1.414213562373",
    "1.5040411705",
    "alpha_L=0.53717, psi_real(0.264) >= 1.500000802909 > 3/2 PASS",
    "alpha_U=0.53718, sup_{t>=0} psi_real <= 1.4999999998 < 3/2 (6196 intervals) PASS",
    "2*ALPHA_STAR_DEG in [61.55514, 61.55629]",
    "W(B_0) radius <= 0.3535533905 < inradius >= 0.4142135623 (512 < 529) PASS",
    "16/(5*pi) in [1.018591635788, 1.018591635788] > 1 PASS",
    "sqrt(1+sqrt(2)) in [1.553773974030, 1.553773974030] > 1 PASS",
]
for tok in required_in_zf_out:
    assert tok in out, f"Missing certified token in verify_zero_float.py output: {tok}"

# 5. Confirm Lean source has zero sorry/admit/native_decide and key integer witnesses
for forbidden in ("sorry", "admit", "native_decide"):
    # Check outside comments
    lean_nocomment = re.sub(r"/-.*?-/", "", LEAN, flags=re.S)
    code_lines = [l for l in lean_nocomment.splitlines() if not l.lstrip().startswith("--")]
    assert not any(forbidden in l for l in code_lines), f"Forbidden token {forbidden} in Lean file"
for lean_tok in ("1780776406", "1780776407", "1548583770", "1548583771", "8 * 64 < 23 * 23", "16 * (113 : Int) > 5 * 355"):
    assert lean_tok in LEAN, f"Missing token {lean_tok} in Lean file"

print("CHECK_PAPER_CONSTANTS_ALL_PASS")