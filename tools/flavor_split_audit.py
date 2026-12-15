#!/usr/bin/env python3
"""Reproducible import-only proposal. Does not move files or rewrite imports."""
from pathlib import Path
import re, subprocess
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'src'
TRANSITIONS={
 'DressingInheritance':'Rate calibration/outlet readouts; amplitude-inheritance lemmas are mixed content.',
 'FlavorTransition':'Admitted before/product transition and event Born readout.',
 'InclusiveWidth':'Inclusive charged-current width and label-sum readout.',
 'TransitionSelection':'Required-work constraints on flux and dissipation/rate minima.',
 'RestorationBudget':'Repair capacity, minimum event flux and density; mixed work-budget core.',
 'GenerationPersistence':'Population transfer rates, bounded inflow/outflow and balance.'}
REASONS={
 'FlavorCurrent':'Interaction/current matrices and mass-basis mixing vertices, not a width.',
 'GoldenGeometry':'Geometric comparison angles, not an event rate.',
 'Mixing':'Amplitude normalization and dressing probabilities; no physical time/rate selection.',
 'NativeFlavorCurrent':'Spin/flavor current conjugation and amplitude matrices.',
 'NativeFlavorPropagation':'Unitary light-branch propagation and supplied spectral mixing frames.',
 'NativeMassBasis':'Native current expressed in the mass basis.',
 'PMNS':'Lepton mixing matrix/angle comparison formulas.',
 'PMNSIntervals':'Certified intervals for supplied lepton mixing formulas.',
 'SixHundredCell':'Finite geometry supplying candidate mixing angles.',
 'TriangleGamma':'Certified CKM triangle-angle comparison.',
 'TransferWorkLaw':'Spectral work per transfer and pair choice; imports rate/budget bridges (mixed).',
 'TransferAmount':'Positive amplitude-transfer work and zero-work no-transfer criterion (mixed dependencies).',
 'AllRootRestoration':'Native root-word/operator repair and minimum price; terminal flux/density lemmas are mixed.',
 'RootRepairSelection':'Minimum native repair word/action and conditional persistence selection.',
 'LabelResponseSelection':'Unitary comparison overlaps and phase response, not an admitted decay rate.',
 'Values':'Mixing-value facade; keep rate exports separate if added.',
 'FlavorCoherence':'Phase windows and restoration predicates, not event widths.'}
def imports(text): return re.findall(r'^import\s+(\S+)',text,re.M)
def project(m): return (SRC/Path(*m.split('.')).with_suffix('.lean')).exists()
def rank(m):
 p=m.split('.')[0]
 if p in {'PersistenceMechanics','E8Substrate','E8Action','E8Constants'}: return 0
 return {'ParticleSubstrate':1,'ParticleAction':2,'ParticleConstants':3,
         'ParticleTransitions':4,'ParticleTransfer':5,'HadronConstants':6,
         'HadronSubstrate':6,'HadronTransitions':6,'PMAtoms':6,'PMCosmology':6}.get(p)
def run():
 allsrc={'.'.join(p.relative_to(SRC).with_suffix('').parts):p for p in SRC.rglob('*.lean')}
 graph={m:[d for d in imports(p.read_text()) if project(d)] for m,p in allsrc.items()}
 mods=sorted(m for m in allsrc if m=='ParticleTransfer' or m.startswith('ParticleTransfer.'))
 records={}
 for m in mods:
  leaf=m.split('.')[-1]; text=allsrc[m].read_text()
  category='Transitions' if leaf in TRANSITIONS else 'Action'
  heading=re.search(r'^# (.+)',text,re.M)
  reason=TRANSITIONS.get(leaf,REASONS.get(leaf,('Mixing/node amplitude law: '+heading.group(1)) if heading else 'Mixing/current algebra; no event-rate definition.'))
  if m=='ParticleTransfer': reason='Mixed umbrella facade: Action ownership proposed, but rate exports must be split before moving.'
  dest=('ParticleTransitions.Transfer.' if category=='Transitions' else 'ParticleAction.Transfer.')+leaf if m!='ParticleTransfer' else 'ParticleAction.Transfer'
  records[m]={'class':category,'reason':reason,'dest':dest,'imports':graph[m]}
 def destination(m): return records[m]['dest'] if m in records else m
 incoming={m:sorted(a for a,ds in graph.items() if m in ds) for m in mods}
 def bad_edge(a,b):
  ra,rb=rank(a),rank(b)
  return ra is not None and rb is not None and rb>ra
 safe_now=[]; conflicts=[]
 for m,rec in records.items():
  dest=rec['dest']; outs=[(dest,d) for d in graph[m]]
  ins=[(a,dest) for a in incoming[m]]
  collision=project(dest)
  rec['safe_now']=not collision and not any(bad_edge(*e) for e in outs+ins)
  rec['batch_bad']=[(dest,destination(d)) for d in graph[m] if bad_edge(dest,destination(d))]
  rec['incoming']=incoming[m]
  if rec['safe_now']: safe_now.append(m)
  conflicts+=rec['batch_bad']
 # Greedy dependency-closed import-safe waves; unmoved modules still belong to Flavor.
 moved=set(); waves=[]
 while True:
  wave=[]
  for m,rec in records.items():
   if m in moved or project(rec['dest']): continue
   target=rec['dest']
   if all(not bad_edge(target,destination(d) if d in moved else d) for d in graph[m]) and all(
       not bad_edge(destination(a) if a in moved else a,target) for a in incoming[m]): wave.append(m)
  if not wave: break
  moved.update(wave); waves.append(wave)
 lines=['# Flavor split audit (no moves)', '',
 'Current source is `ParticleTransfer` (the user’s former PMFlavor). Baseline `'+subprocess.check_output(['git','rev-parse','--short','HEAD'],cwd=ROOT,text=True).strip()+'`. The inventory covers every Lean module including the root facade.', '',
 'Proposed paths are `ParticleAction.Transfer.<module>` / `ParticleTransitions.Transfer.<module>`; nested paths avoid basename collisions such as the existing Values facades. These are proposed import paths, not file or namespace mutations.', '',
 'Action means mixing matrices, currents/vertices, phase/coherent propagation, node conductance/passages, or work per operation. Transitions means admitted before/product events, population rates, widths, event flux, or rate-calibration readouts. Born/probability algebra alone does not make a module Transitions. Mixed files receive a primary owner and an explicit split warning.', '',
 'Import-safe means rank-compatible under the current AuditDependencies rules, with every direct importer rewired to the proposed path. It is not a proof of namespace/API/build compatibility. The isolated test keeps all other modules in Flavor; outgoing/incoming lists show the complete proposed partition. Audit harness modules are not ranked as Foundation. Every project import and incoming edge is listed below; Mathlib/Lean imports are omitted because they are ownership-neutral.', '',
 f'Inventory: {len(mods)} modules; {sum(r["class"]=="Action" for r in records.values())} Action, {sum(r["class"]=="Transitions" for r in records.values())} Transitions.','',
 '## Safe isolated moves now','', ', '.join('`'+m+'`' for m in safe_now) or 'None.', '',
 '## Dependency-closed move waves (still audit only)','']
 for i,wave in enumerate(waves,1): lines.append(f'{i}. '+', '.join('`'+m+'`' for m in wave))
 lines+=['',f'{len(moved)} modules are import-safe in these waves; {len(mods)-len(moved)} remain blocked. No wave was executed.','',
 '## Boundaries violated by the complete proposed partition','']
 lines += ['- `'+a+' → '+b+'`' for a,b in sorted(set(conflicts))] or ['None.']
 lines+=['','These direct edges must be split, moved to a genuinely earlier owner, or replaced by a proved earlier API before the complete partition is import-safe. Merely adding back-edge permissions would preserve the architectural problem. Action modules downstream of one of these edges may also remain blocked even if their own immediate edge points to another Action module.','',
 '## Every module: primary ownership and exact proposed edges','']
 for m,rec in records.items():
  lines += [f'### {m}', '', f'**{rec["class"]}** — {rec["reason"]}', '',
   'Proposed: `'+rec['dest']+'`. Isolated move now: **'+('import-safe' if rec['safe_now'] else 'blocked')+'**.', '',
   'Outgoing: '+('; '.join('`'+rec['dest']+' → '+destination(d)+'`' for d in graph[m]) or 'none')+'.', '',
   'Incoming: '+('; '.join('`'+destination(a)+' → '+rec['dest']+'`' for a in rec['incoming']) or 'none')+'.','']
 lines+=['## Specific mixed-content cuts','',
 '- AllRootRestoration: retain native root alphabet, operators, price and cheapest-word results in Action; extract required_flux/minimum_density to Transitions so Action need not import TransitionSelection.',
 '- TransferWorkLaw: retain frameCost/pair-work bounds in Action; extract population-policy and RestorationBudget/rate bridge results to Transitions. TransferAmount and the spectral/node-path chain currently inherit these later dependencies.',
 '- DressingInheritance: its rate-calibration/readout application belongs in Transitions; any reusable uniform amplitude/Closure lemma can be factored into an earlier Action helper before reuse.',
 '- RestorationBudget: event flux/density belongs in Transitions; an earlier budget-only helper may be useful, but no second work or queue definition should be introduced.',
 '- The root facade currently exports both ownership groups. Split facade exports rather than pulling Transitions into an Action umbrella. Values is an amplitude/comparison facade, not a mandate to merge rate exports.', '',
 'No files moved. Report generated by tools/flavor_split_audit.py from source imports and the explicit ownership policy above.']
 out=ROOT/'tools/flavor_split_report.md';out.write_text('\n'.join(lines)+'\n')
 print(f'{len(mods)} modules: {len(safe_now)} isolated-safe; {len(moved)} in {len(waves)} waves; {len(set(conflicts))} partition boundary conflicts')
 print('Isolated-safe:', ', '.join(m.split('.')[-1] for m in safe_now))
 print('Conflicts:', ', '.join(a+' -> '+b for a,b in sorted(set(conflicts))))
if __name__=='__main__': run()
