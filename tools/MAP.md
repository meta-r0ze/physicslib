This file contains a list of tasks to help keep physicslib persisting. These are GOV tasks.

Review the possible tasks in this file and any prior commits that have that task, prioritize them and do zero or one of them for a maximum reasonable amount of time (say 3 hours).

When a task is done and something changes the commit message for that task should include detailed notes for future runs to utilize as input and use --author="PhysicsLib DarkFactory <kate@meyerhome.net>" to prior runs can be easily seen.  Commit messages should use the task name to make searching for prior runs easy too.

Like a biological systems a task can be skipped over during runs based on the change in warnings that are seen over time. This might be an exponential style back off, but it could do something else depending on the situation.  

Meta: While this could be a full blown classic CI/CD with lints that are run every commit here we demonstrate a much more expressive and responsive system.  This is the simplest version of this one could make (aka it only uses this 1 file).


# CAP tasks
[Build] build the modules using 'build fast' one by one in dependency order. This can result in one more more build errors and warnings that can be fixed.
[Build e8p] build e8p and update the e8p_output.txt (the default output when no arguments are passed in) 

[e8p notes cleanup] Review the e8p_output.txt TODO's for any that can be closed and see if you can write the valid lean with no premise's etc that close it.  We are not trying to close everything, but doing basic cleanup of any todo that should have been closed, but we just have not got around to it. For example we proved out a bunch of other stuff that makes this easy to also do.
[Lean AI linter] Review the repo for anything that would be flagged by ai_lint.txt and fix that in module order.
[Do unblocked TODOs] Review the module TODO's files that the README status line say[s is "done" for anything simple to do and if you find anything do them.  Leave anything that isn't obvious alone, this is just a quick cleanup pass, noticing todos that might have become easily closable by recent works for example.

# MAP tasks
[TODO cleanup] Cleanup the TODO files, removing anything that is done, move todos that are in the wrong module to the right module
[Review e8p] Review the e8p_output.txt that mentions TODO items, premises, etc for any that are inaccurate or out of date (such as have been fixed) and the text needs updating.

# PRO tasks
[Patterns in errors] Review recent commits for any pattern in errors, could those errors have been prevented or are they caused by something that exists in the repo that could be improved to reduce the frequency.
[Lean status] Look for status in the Lean comments (what is done, open, planned, old or experimental) and remove it. Keep what is assumed as a plain premise, and move real open work to the TODO of the library (`python3 tools/comment_check.py --list LIBRARY` shows many of them).
[Lean readability] Pick 1 random lean file and review to see it can get any readability improvements, for example function and variable names or docs (following lean doc rules) or even the file name itself.  

# GOV tasks
[Old WIP] Look for lean, python, etc files that were created during earlier R&D that has been replaced by the correct formal lean proofs, nothing imports or mentions etc and need to be removed.
[Overgrowth] Look for files that have grown over time and can/should be trimmed back (for example an overview.md file with a lot of churn and should be trimmed back)
[Complex Lean] Look for a lean file that is overly complex that can be made *simpler*, if it can't be made simpler don't change.
[Premises] Review the "Named premises" in SCOPE.md for any that are open but should be closed: recent proofs close them, two of them contradict, they repeat another one, or they are listed under the wrong library.
[Task errors] Review previous runs in the commit log for any errors and ponder how they could have been prevented, potentially reverting previous run commits (and no one else's)

# TOL tasks
[Waste] Any obvious waste in the build system, here, or elsewhere whose improvement wouldn't introduce complexity?

# MAR tasks
[Split Work] If tasks are unable to finish because they have to much to do, they timeout, etc figure out if there is a tweak to help do the work in smaller chunks. (for example rather than building everything, build the modules one at a time)

# The final task is to decide based on the work that just occurred when the next run should happen. This might be updating the job timer or a shell script depending on the environment it is being running.  (Then an hour or a week from now this file is re-read and we start all over)
