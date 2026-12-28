"""Keep the links from README files to theorems on the right lines.

A link has the form [`name`](path/File.lean#L12). Its line is where `name` is declared in that file.
Run with no argument to correct the lines, and with --check to report only.
"""
import re
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
FILES = [ROOT / "src/E8Transitions/README.md"]
LINK = re.compile(r"\[`([\w'.]+)`\]\(([^)#]+\.lean)(?:#L\d+)?\)")


def line_of(path, name):
    word = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|lemma)\s+" + re.escape(name.split(".")[-1]) + r"(?![\w'])")
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if word.match(line):
            return number
    return None


bad = 0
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
print("README links:", "failed" if bad else "passed")
sys.exit(bool(bad))
