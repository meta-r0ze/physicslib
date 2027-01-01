"""Keep the links from documents to theorems on the right lines.

A link has the form [`name`](path/File.lean#L12). Its line is where `name` is declared in that file.
Run with no argument to correct the lines, and with --check to report only.
The links of the top README.md have words and no name: [words](path/File.lean#L12). There the name is the one
that was on that line when the line of the README was last committed (git). Without git, as in a copy,
only this is checked: the file is there and a declaration starts on the line.
Each file of tools/ that a document, a comment or build.sh names has to be there.
"""
import re
import subprocess
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
FILES = [ROOT / "src/E8Transitions/OVERVIEW.md"]
LINK = re.compile(r"\[`([\w'.]+)`\]\(([^)#]+\.lean)(?:#L\d+)?\)")


def line_of(path, name):
    word = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|lemma)\s+" + re.escape(name.split(".")[-1]) + r"(?![\w'])")
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if word.match(line):
            return number
    return None


TOP = ROOT / "README.md"
PLAIN = re.compile(r"\]\((src/[^)#]+)(?:#L(\d+))?\)")
TOOL = re.compile(r"(?<![\w/])tools/[\w/]+\.(?:py|cpp|lean|md|txt)\b")
START = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(?:theorem|def|abbrev|structure|lemma|instance|inductive|class)\s+([\w'.]+)")


def git(*args):
    run = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    return run.stdout if run.returncode == 0 else None


def name_at(text, number):
    lines = text.splitlines() if text else []
    match = START.match(lines[number - 1]) if number <= len(lines) else None
    return match[1] if match else None


def top_readme():
    """The errors in the links of the top README, corrected if there is no --check."""
    lines, errors = TOP.read_text().split("\n"), 0
    blame = git("blame", "--line-porcelain", "README.md")
    commits = re.findall(r"^([0-9a-f]{40}) \d+ \d+", blame, re.M) if blame else []
    for i, line in enumerate(lines):
        def fix(match):
            nonlocal errors
            path = ROOT / match[1]
            if not path.exists():
                errors += 1
                print(f"not found: README.md line {i + 1}", match[1])
                return match[0]
            if not match[2]:
                return match[0]
            now = name_at(path.read_text(), int(match[2]))
            was = name_at(git("show", f"{commits[i]}:{match[1]}"), int(match[2])) if commits and set(commits[i]) != {"0"} else now
            if now and (now == was or not was):
                return match[0]
            number = line_of(path, was) if was else None
            if "--check" in sys.argv or number is None:
                errors += 1
                print(f"line has moved: README.md line {i + 1}", match[1], match[2], was or "")
                return match[0]
            return f"]({match[1]}#L{number})"
        lines[i] = PLAIN.sub(fix, line)
    if "--check" not in sys.argv:
        TOP.write_text("\n".join(lines))
    return errors


bad = top_readme()
for file in FILES:
    text = file.read_text()

    def fix(match):
        global bad
        path = (file.parent / match[2]).resolve()
        number = line_of(path, match[1]) if path.exists() else None
        if number is None:
            bad += 1
            print("not found:", file.relative_to(ROOT), match[1], match[2])
            return match[0]
        return f"[`{match[1]}`]({match[2]}#L{number})"
    new = LINK.sub(fix, text)
    if new != text:
        if "--check" in sys.argv:
            bad += 1
            print("lines have moved:", file.relative_to(ROOT))
        else:
            file.write_text(new)
for file in sorted([*ROOT.glob("*.md"), *(ROOT / "src").rglob("*.md"), *(ROOT / "src").rglob("*.lean"), *(ROOT / "tools").rglob("*.md"), *(ROOT / "tools").glob("*.py"), ROOT / "build.sh"]):
    for name in sorted(set(TOOL.findall(file.read_text())) if "classification" not in file.parts else ()):
        if not (ROOT / name).exists():
            bad += 1
            print("no such tool:", file.relative_to(ROOT), name)
print("README links:", "failed" if bad else "passed")
sys.exit(bool(bad))
