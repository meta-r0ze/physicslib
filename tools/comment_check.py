#!/usr/bin/env python3
"""Two checks on the comments of the Lean files. They need no build.

1. Names. A comment that names a theorem or definition of ours in backticks must name one that is there. This fails.
2. Status. A comment says what a definition is, what a theorem says and what is assumed. It does not say how far
   the work is (`still open`, `not yet`, `candidate module`, a date, a task number). That goes stale and nothing
   checks it. Open work is in TODO.md and SCOPE.md. The number of such words may only go down: `comment_baseline.txt`
   has the number for each library. After you took some out run `python3 tools/comment_check.py --lower`.

`--list LIBRARY` prints the places for one library. `src/classification` is not read.
"""
import re, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
BASE = Path(__file__).with_name("comment_baseline.txt")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)

STATUS = [re.compile(p, re.M) for p in (
    r"\b20[2-9]\d-\d\d(-\d\d)?\b",
    r"\*\*Status|[Aa]udit status",
    r"\b([Bb]ridge task|Task [A-Z]?\d*\b|Review Part)",
    r"\b(remain|remains|still|left) (an? )?open\b",
    r"\b(is|are) (an? )?(still )?open (item|question|premise|input|condition|candidate|problem)?s?(?=[ .,;:)]*(\.|;|\)|$))",
    r"\bstill (an? )?(input|inputs|need|needs|needed|missing|unproved|premise|premises|to be)\b",
    r"\bnot yet\b|\bfor now\b|\bfuture work\b|\bto be done\b",
    r"\b([Ee]xperimental|[Cc]andidate)(/candidate)? module",
    r"\b(retired|superseded|formerly|provisional|parked)\b",
    r"\*\*(Open|open|Done|done|Settled|settled|Closed)\.?\*\*",
    r"\bnow (closed|proved|derived|done|settled)\b",
    r"\bgit history\b|\(git: ",
    r"\bTODO\b",
    r"\b[Pp]reviously (derived|proved|constructed|checked|specified)\b|\b[Ee]arlier versions?\b|\((Moved|moved) from\b",
    r"\bno longer (an? (input|hypothesis|assumption|premise|separate)|an independent|assumed|supplied|free)\b",
)]


def names():
    """Each word that is code somewhere: in src, in tools, and the names of the files."""
    code = set()
    for folder in (SRC, ROOT / "tools"):
        for f in folder.rglob("*"):
            if f.suffix in (".lean", ".py"):
                text = f.read_text()
                code.update(re.findall(r"[\w']+", COMMENT.sub(" ", text) if f.suffix == ".lean" else text))
                code.add(f.stem)
    return code


def main():
    code = names()
    stale, status = [], Counter()
    show = sys.argv[sys.argv.index("--list") + 1] if "--list" in sys.argv else None
    for f in sorted(SRC.rglob("*.lean")):
        rel = f.relative_to(SRC)
        if rel.parts[0] == "classification" or rel.name.startswith("Audit"):
            continue
        lib, text = rel.parts[0].removesuffix(".lean"), f.read_text()
        for m in COMMENT.finditer(text):
            line = lambda at: text.count("\n", 0, m.start() + at) + 1
            for k in re.finditer(r"`([A-Za-z][\w'.]*)`", m[0]):
                last = k[1].split(".")[-1]
                # Only what looks like a Lean name of ours: Module.name, or snake_case with whole words.
                ours = re.fullmatch(r"([A-Z]\w+\.)+\w[\w']*", k[1]) or re.match(r"[a-z][a-z0-9]{2,}_[a-z]{2,}", last)
                if ours and last not in code and last not in ("lean", "md", "py", "txt"):
                    stale.append(f"src/{rel}:{line(k.start())}: `{k[1]}`")
            # The target of a link is a file name and no word about the work, so a link to a TODO.md is fine.
            words = re.sub(r"\]\([^)\n]*\)", lambda l: "]" + " " * (len(l[0]) - 1), m[0])
            for p in STATUS:
                for k in p.finditer(words):
                    status[lib] += 1
                    if show == lib:
                        print(f"src/{rel}:{line(k.start())}: {k[0].strip()}")
    old = Counter({a: int(b) for a, b in (l.split() for l in BASE.read_text().splitlines())}) if BASE.exists() else status
    if "--lower" in sys.argv or not BASE.exists():
        new = {l: min(status[l], old.get(l, status[l])) for l in set(status) | set(old)}
        BASE.write_text("".join(f"{l} {n}\n" for l, n in sorted(new.items()) if n))
        old = Counter(new)
    more = [f"{l}: {n} status words in comments, and {old[l]} are allowed. See `--list {l}`." for l, n in sorted(status.items()) if n > old[l]]
    for s in stale:
        print("no such name:", s)
    for s in more:
        print(s)
    if stale or more:
        sys.exit(1)
    print(f"Comment check passed ({sum(status.values())} status words left)")


if __name__ == "__main__":
    main()
