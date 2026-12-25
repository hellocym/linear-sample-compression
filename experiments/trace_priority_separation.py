#!/usr/bin/env python3
"""Independent exact verification of the six-row priority separation.

The flexible selector uses only the coordinate mask (not the retained
labels). Every realizable partial sample has a fully fitting row at a
key of size <= 2. Every global first-representative order fails even
the weaker pointwise 3/4 test on one of four private three-point samples.
"""
from itertools import permutations
from pathlib import Path
import json
from trace_feasibility import samples, seeds, keystr, verify_certificate, vc_dimension

ROWS=[3,4,9,10,12,15]
POOLS={0:[5],1:[0,4],2:[0,1],3:[0,1,2,3],4:[0,1],5:[0,1,3,5],
       6:[0,1,2,5],8:[0,2],9:[0,1,2,3],10:[0,1,2,3],12:[0,1,2,4]}
WITNESSES=[(7,3),(11,11),(13,9),(14,10)]

def weak_ok(pool,sample):
    mask,label=sample
    errs=[(ROWS[i]^label)&mask for i in pool]
    return 0 in errs or (len(errs)==4 and all(
        (a&b)==0 for i,a in enumerate(errs) for b in errs[i+1:]))

def first_pool(order,k):
    seen=set()
    result=[]
    for i in order:
        t=ROWS[i]&k[0]
        if t not in seen:
            seen.add(t)
            result.append(i)
    return result

def main(write_certificate=True):
    ss=samples(ROWS,4)
    keys=sorted({k for s in ss for k in seeds(s,2)})
    reps={keystr(k):POOLS[k[0]] for k in keys}
    solutions={}
    for s in ss:
        ks=seeds(s,2)
        matches=[(k,i) for k in ks for i in POOLS[k[0]] if (ROWS[i]^s[1])&s[0]==0]
        if not matches:
            raise ValueError(f"No exact fit for {s}")
        k,i=matches[0]
        solutions[keystr(s)]={"key":list(k),"weights":[[i,1,1]]}
    cert={"n":4,"rows":ROWS,"budget":2,"representatives":reps,"solutions":solutions}
    verify_certificate(cert)
    out=Path(__file__).resolve().parent.parent/"audit"/"SC06"/"certificates"/"priority-gap-exact-fit-certificate.json"
    if write_certificate:
        out.parent.mkdir(parents=True,exist_ok=True)
        out.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
    counts=[0]*len(WITNESSES)
    norders=0
    for order in permutations(range(len(ROWS))):
        bad=[i for i,s in enumerate(WITNESSES)
             if not any(weak_ok(first_pool(order,k),s) for k in seeds(s,2))]
        if not bad:
            raise ValueError(f"Unrefuted order: {order}")
        for i in bad:
            counts[i]+=1
        norders+=1
    print(json.dumps({"vc":vc_dimension(ROWS,4),"rows":ROWS,
        "budget":2,"all_partial_samples":len(ss),"exact_fit_certificate":True,
        "global_orders_checked":norders,"orders_succeeding_on_all_four":0,
        "private_sample_failures":list(zip(WITNESSES,counts))},indent=2))

if __name__=="__main__":
    main()

