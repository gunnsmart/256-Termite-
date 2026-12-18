"""Exact #{u in Z/2^32 : sigma0(u)-u = y (mod 2^32)} via a bit-serial borrow automaton
with lazily-introduced u-bits (window state). Pure math, no 2^32 scan."""
import sys, time
def taps(k):
    t={k,(k+7)%32,(k+18)%32}
    if k+3<32: t.add(k+3)
    return sorted(t)
T=[taps(k) for k in range(32)]
last={}
for k in range(32):
    for i in T[k]: last[i]=k
def count(y):
    states={(0,0,0):1}   # (borrow, chosen_mask, values) -> count
    maxs=1
    for k in range(32):
        new={}
        yk=(y>>k)&1
        for (b,ch,val),c in states.items():
            free=[i for i in T[k] if not (ch>>i)&1]
            for m in range(1<<len(free)):
                ch2,val2=ch,val
                for j,i in enumerate(free):
                    ch2|=1<<i
                    if (m>>j)&1: val2|=1<<i
                g=lambda i:(val2>>i)&1
                s=g((k+7)%32)^g((k+18)%32)^(g(k+3) if k+3<32 else 0)
                u=g(k)
                if s^u^b!=yk: continue
                b2=((1-s)&u)|((1-(s^u))&b)
                # forget bits no longer needed
                for i in T[k]:
                    if last[i]==k and (ch2>>i)&1:
                        ch2&=~(1<<i); val2&=~(1<<i)
                key=(b2,ch2,val2)
                new[key]=new.get(key,0)+c
        states=new; maxs=max(maxs,len(states))
    # after bit 31, final borrow must equal 0? subtraction mod 2^32: ignore final borrow
    return sum(states.values()),maxs
if __name__=="__main__":
    for y in [0,0x2bfbfddc,0x38466ce5,0x2c097df2,0x0e9da2dd]:
        t=time.time(); n,m=count(y); print(hex(y),n,'maxstates',m,'%.1fs'%(time.time()-t))
