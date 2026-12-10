#!/usr/bin/env python3
"""The refresh's service schedule under Maximin (scoping test for KA's joint execution).

PMSubstrate.PersistenceMaximin: by Closure any slot or service can be the reference, so the law in
force maximizes the worst case. Applied to the fixed refresh (43 slots, 32 services, 11 idle, no
adjacent idle; SubstrateSchedule):

1. Idle slots: the worst-served stretch is the longest active run. Maximin makes the runs as equal
   as possible: ten runs of 3 and one of 2. That pattern is unique up to rotation (the clock
   origin). Of the 4,032,015 no-adjacent-idle patterns up to rotation, it is the only one.
2. Services: four streams (2 sectors x 2 directions), 8 services each. Maximin makes each stream's
   longest wait as short as possible: every cyclic gap is 5 or 6 slots. With the idle pattern of
   step 1 there is exactly one such assignment up to rotation and the naming of the streams: the
   round robin a b c d, carried across the idle slots.
The probability theorem does not itself choose a latency objective. The schedule
selection uses the named reading "minimize the worst real-slot gap". A gap counts
successor ticks between service starts; excluding the arriving tick subtracts one
from every reported wait without changing the ordering.

3. Left free: which (sector, direction) each letter is (the cyclic order of the four streams up to
   rotation and reflection: three abstract classes, but those operations need not
   preserve waits on the fixed idle pattern), the carrier order inside a stream (Closure prices no
   label, so it is not physical), and the reference booking.

Usage: python3 tools/refresh_maximin_schedule.py
"""
from itertools import permutations
from collections import Counter
from math import comb
n,k=43,11
idle=sorted({(i*n)//k for i in range(k)})
act=[s for s in range(n) if s not in idle]
runs=[(idle[(i+1)%k]-idle[i])%n-1 for i in range(k)]
assert sorted(runs)==[2]+[3]*10
tot=n*comb(n-k-1,k-1)//k
print('no-adjacent-idle patterns: %d (%d up to rotation); maximin idle runs: %s'%(tot,tot//n,runs))
sols=[]; assign={}; last=[None]*4; cnt=[0]*4; first=[None]*4
def rec(i):
    if i==len(act):
        if all((first[s]+n-last[s])%n in (5,6) for s in range(4)): sols.append(dict(assign))
        return
    p=act[i]
    for st in range(4):
        if cnt[st]>=8: continue
        if last[st] is not None and p-last[st] not in (5,6): continue
        if last[st] is None and st>0 and first[st-1] is None: continue
        if any(o!=st and last[o] is not None and p-last[o]>6 for o in range(4)): continue
        saved=(last[st],first[st]); assign[p]=st; cnt[st]+=1
        if first[st] is None: first[st]=p
        last[st]=p; rec(i+1)
        del assign[p]; cnt[st]-=1; last[st],first[st]=saved
rec(0)
print('balanced stream assignments (streams named by first appearance): %d'%len(sols))
for s in sols: print(''.join('.' if q in idle else 'abcd'[s[q]] for q in range(n)))
assert len(sols)==1


def cyclic_gaps(slots):
    slots = sorted(slots)
    if not slots:
        return []  # No finite service guarantee, not a zero wait.
    return [b-a for a,b in zip(slots, slots[1:]+[slots[0]+n])]


def stream_orders():
    """All 24 physical namings. Do not quotient away their idle-relative offset.

    RingReceiver's retained port routing and RecordTransport.tick_fifo do not
    assign these (D4 sector, class-selection direction) addresses. CarrierEvents
    gives primitive matrices, not a scheduled input-before-output contract.
    CarrierActions.weak is chiral on Packet's banks; there is no supplied map
    from these banks or Sites walls to SubstrateSchedule.Service.
    """
    rows=[]
    for order in permutations([(0,0),(0,1),(1,0),(1,1)]):
        waits=[]
        for axis in (0,1):
            waits.append([max(cyclic_gaps([p for i,p in enumerate(act)
                                         if order[i%4][axis]==v])) for v in (0,1)])
        rows.append(dict(order=order, sector_waits=waits[0], direction_waits=waits[1],
                         worst=max(sum(waits,[]))))
    best=min(r['worst'] for r in rows)
    winners=[r for r in rows if r['worst']==best]
    assert best==4 and len(winners)==8
    counts=Counter((tuple(sorted(r['sector_waits'])),tuple(sorted(r['direction_waits']))) for r in rows)
    assert sorted(counts.values())==[4]*6
    return rows,winners,counts


orders,winners,wait_counts=stream_orders()
print('\nAll 24 stream namings, real-slot worst gaps (sector pair / direction pair / count):')
for (sector,direction),count in sorted(wait_counts.items()):
    print(sector, direction, count)
print('Best combined worst gap: 4; 8 namings, two tied families.')
print('Three abstract cyclic orders anchored at (0,0), NOT physical wait equivalence classes:')
for r in orders:
    if r['order'][0]==(0,0) and r['order'][1]<r['order'][-1]:
        print(r['order'], r['sector_waits'], r['direction_waits'], 'worst', r['worst'])
print('Surviving physical orders:')
for r in winners:
    print(r['order'], r['sector_waits'], r['direction_waits'])
print('No repo service-to-port/bank/wall map or primitive causal-slot contract selects between them.')
