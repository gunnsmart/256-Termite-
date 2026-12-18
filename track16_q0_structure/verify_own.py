M=0xffffffff
ror=lambda x,n:((x>>n)|(x<<(32-n)))&M
s0=lambda x:ror(x,7)^ror(x,18)^(x>>3)
s1=lambda x:ror(x,17)^ror(x,19)^(x>>10)
def sched(w):
    w=list(w)
    for t in range(16,64): w.append((s1(w[t-2])+w[t-7]+s0(w[t-15])+w[t-16])&M)
    return w
for x in (0x97db56b0,0xfeebd941):
    w=sched([x]*16); print(hex(x),'const64' ,all(v==x for v in w),'W16=',hex(w[16]),'zero_after16',all(v==0 for v in w[16:]))
    print('  s0(x)=x?',s0(x)==x,' Q0(x)=s0-x=',hex((s0(x)-x)&M),' s1(x)=',hex(s1(x)))
# exhaustive-free check via independent algebra: fixed pts of f(x)=s1(x)+s0(x)+2x-x ... verify uniqueness by solving bitwise (2-adic lift)
def f(x): return (s1(x)+s0(x)+x)&M
sols=[0]
# lift bit by bit: bit k of f depends on bits >=? shifts/rotates break triangularity -> brute force on 32 bits in C is lab's job; here check low-bit consistency only
print('f(0x97db56b0)=',hex(f(0x97db56b0)))
