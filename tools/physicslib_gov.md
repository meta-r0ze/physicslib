build the modules using 'build fast' one by one in dependency order. Fixing any build errors and warnings
build e8p and update the e8p_output.txt (the default output when no arguments are passed in) 

Cleanup the TODO files, removing anything that is done, move todos that are in the wrong module to the right module
Review the e8p_output.txt that mentions TODO items, premises, etc for any that are inaccurate or out of date (such as have been fixed) and the text needs updating.
Review the e8p_output.txt TODO's for any that can be closed and see if you can write the valid lean with no premise's etc that close it.  We are not trying to close everything, but doing basic cleanup of any todo that should have been closed, but we just have not got around to it. FOr example we proved out a bunch of other stuff that makes this easy to also do.

Review the repo for anything that would be flagged by ai_linter.md and fix that in module order.

Review the module TODO's files that the README says is "done" for anything simple to do and if you find anything do them.  Leave anything that isn't obvious alone, this is just a quick cleanup pass, noticing todos that might have become easily closable by recent works for example.
