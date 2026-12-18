#include <stdio.h>
#include <stdint.h>
static inline uint32_t ror(uint32_t x,int n){return (x>>n)|(x<<(32-n));}
static inline uint32_t s0(uint32_t x){return ror(x,7)^ror(x,18)^(x>>3);}
int main(){uint32_t ys[]={0x0e9da2dd,0x12345678,0xdeadbeef,0xffffffff,1,0x80000000,0xcafebabe,0x5a5a5a5a};int n[8]={0};
 uint64_t u=0;do{uint32_t q=s0((uint32_t)u)-(uint32_t)u;for(int i=0;i<8;i++)n[i]+=(q==ys[i]);}while(++u<(1ull<<32));
 for(int i=0;i<8;i++)printf("%08x %d\n",ys[i],n[i]);}
