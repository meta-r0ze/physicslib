#!/usr/bin/env python3
"""Verify v2 source lock and permanent v1 artifacts; never edits or compares values."""
from pathlib import Path
import hashlib,json,sys
r=Path(__file__).resolve().parents[2]
m=json.loads((r/'tools/e8p/tier_ladder_v2_freeze.json').read_text())
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
actual={str(p.relative_to(r)) for p in (r/'src').rglob('*') if p.is_file()}
assert actual==set(m['sources']),'Source set changed after v2 freeze.'
for p,d in {**m['sources'],**m['v1Permanent']}.items():
 assert h(r/p)==d,'Frozen file changed: '+p
assert h(r/'SCOPE.md')==m['scopeSHA256'],'Premises changed after v2 freeze.'
a=(r/'tools/e8p/E8PConstants/PMElementaryParticles/TierLadderPredictions.lean').read_text()
b=(r/'tools/e8p/E8PConstants/PMElementaryParticles/TierLadderPredictionsV2.lean').read_text()
ref=lambda s:s[s.index('private def electronMeV'):s.index('/-- The only official comparison entry point')] if '/-- The only official comparison entry point' in s else s[s.index('private def electronMeV'):s.index('private def fl')]
assert ref(a).strip()==ref(b).strip(),'V2 reference block differs from permanent v1.'
print('V2 source/premise lock verified; permanent v1 artifacts and reference block unchanged.')
