#!/usr/bin/env python3
"""Library-granularity level x slot check: counts imports that point to a later cell.
Cells by library (E8Action includes the node machine; KA walk is particle substrate), not by module content.
Run from the repo root. Expected output: upward edges: 0."""
import re,os,collections
root='src'; mods={}
for dp,_,fs in os.walk(root):
  for f in fs:
    if f.endswith('.lean'):
      p=os.path.join(dp,f); m=p[4:-5].replace('/','.')
      mods[m]=[l.split()[1] for l in open(p,errors='ignore') if l.startswith('import ')]
order=[('PersistenceMechanics',0),('E8Substrate',1),('E8Action',2),('E8Constants',3),('E8Transitions',3.3),('E8Transfer',3.5),
 ('ParticleSubstrate',4),('ParticleTransitions',7),('ParticleAction',5),('ParticleConstants',6),('ParticleTransfer',8),
 ('HadronSubstrate',9),('HadronAction',10),('HadronConstants',11),('HadronTransitions',12),('HadronTransfer',13),('AtomSubstrate',14),('PMAtoms',15),('PMCosmology',16)]
names={0:'PM',1:'E8.Substrate',2:'E8.Action(E8Action)',3:'E8.Constants',3.3:'E8.Transitions',3.5:'E8.Transfer',4:'Particle.Substrate(KA walk)',5:'Particle.Catalogue+Action(EP)',6:'Particle.Constants(FC)',7:'Particle.Transitions(EPDecay)',8:'Particle.Transitions(Flavor)',9:'Hadron.Substrate',10:'Hadron.Action',11:'Hadron.Constants',12:'Hadron.Transitions',13:'Hadron.Transfer',14:'Atom.Substrate',15:'Atoms',16:'Cosmology'}
def rank(m):
  for p,r in order:
    if m==p or m.startswith(p+'.'): return r
  return None
bad=collections.Counter(); ex={}
for m,imps in mods.items():
  r=rank(m)
  if r is None or m in [p for p,_ in order]: continue
  for i in imps:
    s=rank(i)
    if s is not None and s>r: bad[(r,s)]+=1; ex.setdefault((r,s),(m,i))
print('upward edges:',sum(bad.values()))
for k,v in bad.items(): print(names[k[0]],'->',names[k[1]],v,ex[k])
if bad: raise SystemExit(1)
