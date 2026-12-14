#!/usr/bin/env python3
"""PM support routing and order countertests, before Lean; no measured input."""
import itertools, random, json
rng=random.Random(43)
subsets=[frozenset(i for i in range(3) if mask>>i&1) for mask in range(8)]
def edges(s): return {e for e in range(3) if any(i!=e for i in s)}
def price(s,w): return sum(w[e] for e in edges(s))
for _ in range(100):
 w=[rng.uniform(.01,10) for _ in range(3)]
 for s in subsets:
  if len(s)>=2:
   assert edges(s)==set(range(3))
   assert all(price({r},w)<price(s,w) for r in range(3))
 assert price(set(),w)==0  # Empty references must be excluded by admission, not this cost.
orders=[p for p in itertools.permutations(range(3)) if p.index(0)<p.index(2)]
assert len(orders)==3
reforders=[tuple(2-i for i in p) for p in orders]
# Swap 1,2 fixes the clock class; it does not relate edge opposite 0 to the other two.
w=[9,1,1]; assert w[1]==w[2] and w[0]!=w[1]
# Even symmetric positive handoff prices respecting 1<->2 need not select two orders.
def handoff_cost(p,a,b):
 return sum(b if {x,y}=={1,2} else a for x,y in zip(p,p[1:]))
mins=[]
for a,b in [(1,1),(1,2),(2,1)]:
 costs=[handoff_cost(p,a,b) for p in reforders]
 mins.append(sum(c==min(costs) for c in costs))
assert mins==[3,1,2]
# Same zero phase duty and capacity persist independently of absent amplitude content.
reserve=[n*3.141592653589793 for n in range(10)]
assert min(reserve)>=0
print(json.dumps({'positive_weight_tests':100,'transfer_orders':orders,'reference_orders':reforders,
 'shared_handoffs':'all three orders have two changes; equal handoff price cannot distinguish them',
 'symmetric_handoff_minimizer_counts':mins,
 'zero_support':'cheapest unless nonempty reference content is admitted'},indent=2))
