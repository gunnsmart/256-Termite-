#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static inline uint32_t ror(uint32_t x,int n){return (x>>n)|(x<<(32-n));}
static inline uint32_t s0(uint32_t x){return ror(x,7)^ror(x,18)^(x>>3);}
int main(){
  uint8_t *c=calloc(1ull<<32,1);
  for(uint64_t u=0;u<(1ull<<32);u++){uint32_t q=s0((uint32_t)u)-(uint32_t)u; if(c[q]<255)c[q]++;}
  FILE*f=fopen("q0_hot.txt","w");
  for(uint64_t u=0;u<(1ull<<32);u++){uint32_t q=s0((uint32_t)u)-(uint32_t)u; if(c[q]>=8)fprintf(f,"%08x %08x %d\n",q,(uint32_t)u,c[q]);}
  fclose(f);return 0;}
