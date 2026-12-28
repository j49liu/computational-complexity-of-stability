"""Build the companion and audit every declaration in the local library."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_paper_imports():
    paper = ROOT / "Stability" / "Paper.lean"
    files = set(paper.parent.rglob("*.lean")) - {paper}
    expected = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts) for path in files
    }
    imports = re.findall(r"^import (\S+)$", paper.read_text(), re.MULTILINE)
    if set(imports) != expected or len(imports) != len(expected):
        missing = sorted(expected.difference(imports))
        extra = sorted(set(imports) - expected)
        raise ValueError(f"Paper imports differ. Missing {missing}, extra {extra}, or duplicates")
    sections = [f"Section{i:02}" for i in range(1, 13)]
    sections.extend(["AppendixA", "AppendixB", "AppendixC", "AppendixD"])
    order = [name.split(".")[1] for name in imports]
    if list(dict.fromkeys(order)) != sections or order != sorted(order, key=sections.index):
        raise ValueError("Expected the twelve sections followed by Appendices A through D")
    print(f"All {len(files)} paper files are listed in manuscript order.", flush=True)


def verify():
    check_paper_imports()
    subprocess.run(["lake", "build", "Stability"], cwd=ROOT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "-j4", "Audit.lean"],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    requested = re.findall(
        r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.MULTILINE
    )
    if not requested or len(set(requested)) != len(requested):
        raise ValueError("Expected a nonempty list of distinct declarations")
    checked = []
    for name, deps in re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout,
    ):
        extra = {s.strip() for s in deps.split(",") if s.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(extra)}")
        checked.append(name)
    if checked != requested:
        raise ValueError("The named audit did not return all expected declarations")
    files = [ROOT / "Stability.lean"]
    files.extend((ROOT / "Stability").rglob("*.lean"))
    match = re.search(r"Checked (\d+) declarations in (\d+) local modules", result.stdout)
    if not match or int(match[1]) < len(checked) or int(match[2]) != len(files):
        raise ValueError(f"Expected an audit covering all {len(files)} local modules")
    print(f"All {len(checked)} named checks passed.")


if __name__ == "__main__":
    verify()
