#!/usr/bin/env python3
"""Is a gov session due? A gov session closes named premises and adds none.

The measure is the number of rows under "Named premises" in SCOPE.md, set against the number at the end of the
last session (`gov_mark.txt`: commit and number). It is due if the number has gone up by LIMIT or more.
The areas in PARKED are not worked on now. Their rows are counted apart and do not make a session due.

    python3 tools/gov.py            the number, and the rows that came in since the mark
    python3 tools/gov.py --mark     set the mark to what is committed now. Do this at the end of a session.

A number says when to look, and not what is wrong. A row that many results use is worth more than ten that none use.
Do not take a row out to lower the number: a premise with no row is worse.
"""
import subprocess, sys
from pathlib import Path

LIMIT = 30
PARKED = ("Atoms", "Cosmology")
ROOT = Path(__file__).resolve().parent.parent
MARK = Path(__file__).with_name("gov_mark.txt")


def rows(text):
    """(section, name of the premise) for each row of the tables of named premises."""
    out, part, on = [], "", False
    for l in text.splitlines():
        if l.startswith("## "):
            on = l == "## Named premises"
        elif l.startswith("### "):
            part = l[4:]
        elif on and l.startswith("|"):
            name = l.split("|")[1].strip()
            if name and set(name) - set(":- ") and name not in ("Condition", "Premise"):
                out.append((part, name))
    return out


def active(text):
    return [r for r in rows(text) if r[0] not in PARKED]


def git(*a):
    return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def main():
    if "--mark" in sys.argv:
        head = git("rev-parse", "--short=8", "HEAD").strip()
        n = len(active(git("show", "HEAD:SCOPE.md")))
        MARK.write_text(f"{head} {n}\n")
        print(f"mark: {n} named premises at {head}")
        return
    commit, was = MARK.read_text().split()
    text, was = (ROOT / "SCOPE.md").read_text(), int(was)
    now = active(text)
    up = len(now) - was
    print(f"Named premises: {len(now)}. At the last gov session ({commit}): {was}. Change: {up:+d}, limit {LIMIT}.")
    print("Parked:", ", ".join(f"{a} {sum(p == a for p, _ in rows(text))}" for a in PARKED))
    print("A GOV SESSION IS DUE." if up >= LIMIT else "No gov session needed.")
    if "--short" in sys.argv:
        return
    try:
        old = {n for _, n in rows(git("show", f"{commit}:SCOPE.md"))}
    except subprocess.CalledProcessError:
        print("The commit of the mark is not in this clone, so the new rows can not be listed.")
        return
    part = None
    for p, n in now:
        if n not in old:
            if p != part:
                part = p
                print(f"\n{p}")
            print("  +", n)


if __name__ == "__main__":
    main()
