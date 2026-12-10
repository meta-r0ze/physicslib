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

Usage: python3 tools/refresh_maximin_schedule.py [--bookings] [--execution]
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


def booking_options():
    """Conditional census within ONE supplied stream, at EVERY quota.

    reference_class_eligibility requires the selected class pair to include
    vector class 0 if a nonempty reference booking is confined to it. It does
    not select a D4 sector/direction, a quota, or a carrier-address coding.
    The generic Booking permits any subset of all 32 services. This restricted
    census is not a new physical eligibility rule. For a fixed quota, minimize
    the largest real-slot gap, retaining every tie, with no label price.
    """
    out={}
    for stream in range(4):
        points=act[stream::4]
        assert len(points)==8
        out[stream]={}
        for quota in range(9):
            candidates=[]
            for mask in range(256):
                addresses=[i for i in range(8) if mask>>i&1]
                if len(addresses)!=quota: continue
                points_used=[points[i] for i in addresses]
                gaps=cyclic_gaps(points_used)
                candidates.append(dict(addresses=addresses, slots=points_used,
                                       worst=max(gaps) if gaps else None))
            if quota:
                best=min(b['worst'] for b in candidates)
                out[stream][quota]=[b for b in candidates if b['worst']==best]
            else:
                out[stream][quota]=candidates
    return out


bookings=booking_options()
print('\nConditional one-stream booking census (ALL quotas; count is not selected):')
print('quota | best worst gaps for streams a,b,c,d | number of tied bookings per stream')
for quota in range(9):
    best=[bookings[s][quota][0]['worst'] for s in range(4)]
    ties=[len(bookings[s][quota]) for s in range(4)]
    print(quota, best, ties)
print('Generic Booking: all 2^32 subsets; if confined to one supplied stream: all 256 subsets.')
print('At fixed quota the full retained address/slot lists are in booking_options().')
print('With no quota/cost constraint latency alone fills a stream; it does not prove that workload.')
print('Missing: the reference primitive maintenance/read contract assigning class services and quota.')

# Optional full finite census. The default report stays short.
if __name__ == '__main__':
    import sys
    if '--bookings' in sys.argv:
        for stream in range(4):
            for quota in range(9):
                print('stream', 'abcd'[stream], 'quota', quota, bookings[stream][quota])


# This is a temporal census, NOT a carrier/class-to-service identification.
execution_rows=[]
for r in winners:
    sector_alternates=all(r['order'][i][0]!=r['order'][(i+1)%4][0] for i in range(4))
    direction_alternates=all(r['order'][i][1]!=r['order'][(i+1)%4][1] for i in range(4))
    assert sector_alternates != direction_alternates
    assert sector_alternates == (max(r['sector_waits'])==3)
    family='sector-alternating' if sector_alternates else 'direction-alternating'
    for stream in range(4):
        for quota in range(9):
            for booking in bookings[stream][quota]:
                booked=set(booking['slots'])
                adjacent=set(act) & (booked | {(p+1)%n for p in booked})
                assert (not adjacent) if quota==0 else (0<len(adjacent)<32)
                execution_rows.append(dict(order=r['order'], family=family,
                    reference_stream=stream, quota=quota, addresses=booking['addresses'],
                    booked_slots=sorted(booked), adjacent_active_slots=sorted(adjacent),
                    nonadjacent_active_slots=sorted(set(act)-adjacent),
                    class2_first_service=None, class1_entry_exit=None,
                    phase_deg=None, physical_admission=False))

print('\nAdjacency table: temporal annotations only; event addresses are NOT defined.')
print('family | reference quota | adjacent candidate service slots | class-2 adjacency | class-1 entry/exit')
for family in ('sector-alternating','direction-alternating'):
    for quota in range(9):
        rows=[r for r in execution_rows if r['family']==family and r['quota']==quota]
        counts=[len(r['adjacent_active_slots']) for r in rows]
        print(f"{family} | {quota} | {min(counts)}..{max(counts)} of 32 | undefined | undefined")
print('These groups cover all 8 optimal stream namings and every retained conditional one-stream booking.')
print('Generic empty/full bookings make the temporal test false/true; neither is admitted by stationarity.')
print('\nPhi table (no borrowed angle or selected mode):')
print('family | per-change phases (class 0,1,2) | Phi | pull | removal-corner delta / gamma benchmarks (deg)')
for family in ('sector-alternating','direction-alternating'):
    print(f'{family} | undefined, undefined, undefined | undefined | undefined | 67.10 (CKM.delta) / 65.9 +/- 3.4')
print('Missing for a schedule-level Phi: event-to-service/operator map, primitive/walk clock and transport mode/lift. CKM.delta itself is the removal corner (EventTransfer.removal_corner).')
print('No parameter-free phase follows; no CyclePhase module is justified. CKM formulas are unchanged.')
if __name__ == '__main__' and '--execution' in __import__('sys').argv:
    for row in execution_rows:
        print(row)
