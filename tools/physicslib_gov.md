# List of tasks to help keep physicslib persisting.

# While this could be converted to a full blown classic CI/CD linting project here we demonstrate a much more expressive system. Every task is a little more open prompt and every task can have a single Notes: at the end of the line which is freeform from the prior AI run, to start it has the DateTime of the last "run". The AI "executing" this file can review the notes and decide what to run and any tweaks to the notes.  Like a biological systems it might run [build warnings] more frequently or less frequently based on the growth in warnings. 

# The meta on this is that it is the simplest version of this one could make (such as with this 1 file) before considering a more complex system.

# CAP tasks
build the modules using 'build fast' one by one in dependency order. Fixing any build errors and warnings.  Notes:
build e8p and update the e8p_output.txt (the default output when no arguments are passed in) 

Review the module TODO's files that the README says is "done" for anything simple to do and if you find anything do them.  Leave anything that isn't obvious alone, this is just a quick cleanup pass, noticing todos that might have become easily closable by recent works for example.
Review the e8p_output.txt TODO's for any that can be closed and see if you can write the valid lean with no premise's etc that close it.  We are not trying to close everything, but doing basic cleanup of any todo that should have been closed, but we just have not got around to it. FOr example we proved out a bunch of other stuff that makes this easy to also do.
Review the repo for anything that would be flagged by ai_linter.md and fix that in module order.

# MAP tasks
Cleanup the TODO files, removing anything that is done, move todos that are in the wrong module to the right module
Review the e8p_output.txt that mentions TODO items, premises, etc for any that are inaccurate or out of date (such as have been fixed) and the text needs updating.

# PRO tasks
Review recent commits for any pattern in errors, could those errors have been prevented or are they caused by something that exists in the repo that could be improved to reduce the frequency.

# GOV tasks
Look for lean, python, etc files that were created during earlier R&D that has been replaced by the correct formal lean proofs and need to be removed
Look for files that have grown over time and can/should be trimmed back (for example an overview.md file with a lot of churn and should be trimmed back)
Look for a lean file that is overly complex that can be made *simpler*

# TOL tasks
Any obvious waste in the build system whose improvement wouldn't introduce complexity?


# MAR tasks



Notes: Here lives the meta notes for the last run, unrelated to specific tool notes.
