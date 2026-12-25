#!/usr/bin/env python3
"""
Automated Repository Audit Script for charp-pontryagin-decoupling-projections.
Checks:
  1. Lean 4.36.0 forbidden tokens, module headers, portability of lakefile/manifest.
  2. Live `lake build` + `lake env lean CharpPontryaginDecoupling.lean` `#print axioms`
     (strictly within {propext, Classical.choice, Quot.sound}; skipped with --static-only).
  3. LaTeX pure-ASCII safety, balanced braces/environments, 100% \label/\ref/\cite/\bibitem closure.
  4. Markdown hygiene (zero accidental bare half-width `~` strikethroughs outside code spans/fences).
  5. Privacy / local-path leak scan across all tracked repository files.
"""

import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"

FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"^\s*partial\b", "partial"),
    (r"^\s*opaque\b", "opaque"),
    (r"@\[extern\b", "extern"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ (non-nested approximation + line comments --)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    lines = []
    for line in text.splitlines():
        line = re.sub(r"--.*$", "", line)
        lines.append(line)
    return "\n".join(lines)


def iter_project_files(base: Path, suffix: str | None = None):
    skip = {".lake", ".git", "__pycache__"}
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = [d for d in dirnames if d not in skip]
        for fn in filenames:
            p = Path(dirpath) / fn
            if suffix is None or p.suffix.lower() == suffix:
                yield p


def audit_lean_static():
    errors = []
    lean_files = sorted(iter_project_files(LEAN_DIR, ".lean"))
    if not lean_files:
        return ["No .lean files found under lean/"], 0, 0
    total_lines = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        lines = raw.splitlines()
        total_lines += len(lines)
        stripped = strip_lean_comments(raw)
        for pat, name in FORBIDDEN_LEAN_PATTERNS:
            if re.search(pat, stripped, flags=re.M):
                errors.append(f"Forbidden Lean token '{name}' in {lf.relative_to(ROOT)}")
        if not raw.lstrip().startswith("module"):
            errors.append(f"Missing `module` header in {lf.relative_to(ROOT)}")

    # Portability check on lakefile.toml and lake-manifest.json
    for cfg in [LEAN_DIR / "lakefile.toml", LEAN_DIR / "lake-manifest.json"]:
        if not cfg.exists():
            errors.append(f"Missing {cfg.relative_to(ROOT)}")
            continue
        txt = cfg.read_text(encoding="utf-8")
        if re.search(r"[A-Za-z]:\\|/Users/|/home/", txt):
            errors.append(f"Hardcoded host path found in {cfg.relative_to(ROOT)}")
        if "autoImplicit" in txt and cfg.name == "lakefile.toml":
            if "autoImplicit = false" not in txt or "relaxedAutoImplicit = false" not in txt:
                errors.append("lakefile.toml must set autoImplicit = false and relaxedAutoImplicit = false")

    print(f"[LEAN STATIC] Checked {len(lean_files)} .lean files ({total_lines} total lines): {len(errors)} errors")
    return errors, len(lean_files), total_lines


def audit_lean_live():
    errors = []
    root_lean = LEAN_DIR / "CharpPontryaginDecoupling.lean"
    if not root_lean.exists():
        return ["Missing lean/CharpPontryaginDecoupling.lean"]

    print("[LEAN LIVE] Running `lake build`...")
    res_build = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res_build.returncode != 0:
        errors.append(f"`lake build` failed (code {res_build.returncode}):\n{res_build.stdout}\n{res_build.stderr}")
        return errors
    if "warning:" in (res_build.stdout + res_build.stderr).lower():
        errors.append(f"`lake build` produced warnings:\n{res_build.stdout}\n{res_build.stderr}")

    print("[LEAN LIVE] Running `lake env lean CharpPontryaginDecoupling.lean` for #print axioms...")
    res_ax = subprocess.run(
        ["lake", "env", "lean", "CharpPontryaginDecoupling.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res_ax.returncode != 0:
        errors.append(f"Root axiom check failed:\n{res_ax.stdout}\n{res_ax.stderr}")
        return errors

    out = res_ax.stdout + "\n" + res_ax.stderr
    ax_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    no_ax_lines = re.findall(r"'([^']+)' does not depend on any axioms", out)
    total_audited = len(ax_lines) + len(no_ax_lines)
    if total_audited == 0:
        errors.append("No `#print axioms` output detected from CharpPontryaginDecoupling.lean")
    for decl, ax_str in ax_lines:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        if bad:
            errors.append(f"Disallowed axioms {sorted(bad)} in {decl}")
    if "warning:" in out.lower():
        errors.append(f"Root file emitted warnings:\n{out}")

    print(f"[LEAN LIVE] `lake build` passed (0 errors, 0 warnings); audited {total_audited} theorems via #print axioms (all strictly within {sorted(ALLOWED_AXIOMS)})")
    return errors


def audit_latex():
    errors = []
    if not PAPER_TEX.exists():
        return ["Missing paper/main.tex"]
    txt = PAPER_TEX.read_text(encoding="utf-8")
    non_ascii = [(i + 1, c) for i, line in enumerate(txt.splitlines()) for c in line if ord(c) > 127]
    if non_ascii:
        errors.append(f"Non-ASCII characters in paper/main.tex (first 5): {non_ascii[:5]}")

    labels = set(re.findall(r"\\label\{([^}]+)\}", txt))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", txt))
    bibs = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", txt))
    cites = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", txt):
        for k in grp.split(","):
            cites.add(k.strip())

    miss_refs = sorted(refs - labels)
    miss_cites = sorted(cites - bibs)
    uncited = sorted(bibs - cites)
    if miss_refs:
        errors.append(f"Missing LaTeX labels referenced: {miss_refs}")
    if miss_cites:
        errors.append(f"Missing bibliography keys cited: {miss_cites}")
    if uncited:
        errors.append(f"Uncited bibliography entries: {uncited}")

    bc = Counter(re.findall(r"\\begin\{([^}]+)\}", txt))
    ec = Counter(re.findall(r"\\end\{([^}]+)\}", txt))
    for env in sorted(set(bc) | set(ec)):
        if bc[env] != ec[env]:
            errors.append(f"Unbalanced LaTeX environment '{env}': begin={bc[env]}, end={ec[env]}")

    cleaned = re.sub(r"\\[{}]", "", txt)
    depth = 0
    for ch in cleaned:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append("Negative brace depth in paper/main.tex")
                break
    if depth != 0:
        errors.append(f"Unbalanced braces in paper/main.tex: final depth={depth}")

    print(f"[LATEX] Checked paper/main.tex ({len(txt.splitlines())} lines, {len(labels)} labels, {len(bibs)} bibs): {len(errors)} errors")
    return errors


def audit_markdown():
    errors = []
    md_files = sorted(iter_project_files(ROOT, ".md"))
    for mf in md_files:
        txt = mf.read_text(encoding="utf-8")
        in_fence = False
        for lineno, line in enumerate(txt.splitlines(), 1):
            if line.strip().startswith("```"):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            # Strip inline code spans `...` and math spans $...$
            s = re.sub(r"`[^`]*`", "", line)
            s = re.sub(r"\$\$[^$]*\$\$", "", s)
            s = re.sub(r"\$[^$]*\$", "", s)
            # Check for unescaped bare ~ (not \~)
            if re.search(r"(?<!\\)~", s):
                errors.append(f"Bare half-width tilde '~' in {mf.relative_to(ROOT)}:{lineno}")
    print(f"[MARKDOWN] Checked {len(md_files)} .md files for bare '~' hygiene: {len(errors)} errors")
    return errors


def audit_privacy():
    errors = []
    leak_pat = re.compile(r"[Cc]:\\Users\\|[Ff]:\\AntiGravity\\|fwb45|@gmail\.com|@outlook\.com", re.I)
    for p in iter_project_files(ROOT):
        if p.name == "verify_lean_audit.py":
            continue
        if p.suffix.lower() in {".py", ".tex", ".md", ".lean", ".toml", ".json", ".yml", ".yaml"}:
            txt = p.read_text(encoding="utf-8", errors="ignore")
            m = leak_pat.search(txt)
            if m:
                errors.append(f"Potential local path / privacy leak ({m.group(0)!r}) in {p.relative_to(ROOT)}")
    print(f"[PRIVACY] Scanned repository files for host paths/PII: {len(errors)} errors")
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-only", action="store_true")
    args = parser.parse_args()

    all_errors = []
    e_lean, _, _ = audit_lean_static()
    all_errors.extend(e_lean)
    if not args.static_only:
        all_errors.extend(audit_lean_live())
    all_errors.extend(audit_latex())
    all_errors.extend(audit_markdown())
    all_errors.extend(audit_privacy())

    if all_errors:
        print("\nAUDIT FAILED:")
        for err in all_errors:
            print("  -", err)
        sys.exit(1)
    print("\nALL_REPOSITORY_AUDITS_PASSED")


if __name__ == "__main__":
    main()
