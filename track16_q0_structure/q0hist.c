#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static inline uint32_t ror(uint32_t x,int n){return (x>>n)|(x<<(32-n));}
static inline uint32_t s0(uint32_t x){return ror(x,7)^ror(x,18)^(x>>3);}
int main(){
  uint8_t *c=calloc(1ull<<32,1); if(!c){puts("nomem");return 1;}
  for(uint64_t u=0;u<(1ull<<32);u++){uint32_t q=s0((uint32_t)u)-(uint32_t)u; if(c[q]<255)c[q]++;}
  uint64_t h[256]={0};
  for(uint64_t y=0;y<(1ull<<32);y++)h[c[y]]++;
  for(int k=0;k<256;k++)if(h[k])printf("preimages=%d : %llu targets\n",k,(unsigned long long)h[k]);
  printf("Q0(0x97db56b0)=%08x  #pre(Q0 value 0)=%d\n",s0(0x97db56b0u)-0x97db56b0u,c[0]);
  return 0;}
