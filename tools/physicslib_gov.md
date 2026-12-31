# Initial list of things that every once in a while we want to check to see and cleanup in the project.
# While this list could easily be converted to the classic CI/CD linting thing I want to explore what it would take to make this list more automatically reactive.  Thing biological systems where one of these might be up or downregulated.  We might look for [build warnings] more frequently or less frequently based on severity or growth. (We edit this file with every run with a log message from last time?) We also want probably a meta prompt that even goes looking for things to do and adds a new one a prompt that is no longer needed and removes it. Also need a better name than prompt or lint or hooks.  Not sure what I would call these. The meta on this is what is the simplest version of this one could make (such as with this 1 file) before concidering a much bigger messy system.  

# Grouping: we could/should probably group these by pillars... because essentially this helps the physicslib ... persists.

build the modules using 'build fast' one by one in dependency order. Fixing any build errors and warnings
build e8p and update the e8p_output.txt (the default output when no arguments are passed in) 

Cleanup the TODO files, removing anything that is done, move todos that are in the wrong module to the right module
Review the e8p_output.txt that mentions TODO items, premises, etc for any that are inaccurate or out of date (such as have been fixed) and the text needs updating.
Review the e8p_output.txt TODO's for any that can be closed and see if you can write the valid lean with no premise's etc that close it.  We are not trying to close everything, but doing basic cleanup of any todo that should have been closed, but we just have not got around to it. FOr example we proved out a bunch of other stuff that makes this easy to also do.

Review the repo for anything that would be flagged by ai_linter.md and fix that in module order.

Review the module TODO's files that the README says is "done" for anything simple to do and if you find anything do them.  Leave anything that isn't obvious alone, this is just a quick cleanup pass, noticing todos that might have become easily closable by recent works for example.

# Misc idea 1: Look for lean files that were created during earlier R&D that has been replaced by the correct formal lean proofs
# Misc idea 2: Review recent commits for any pattern in errors, could those errors have been prevented or are they caused by something that exists in the repo that could be improved to reduce the frequency.
