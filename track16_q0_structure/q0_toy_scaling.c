// Collision ratio R(n)=sum_y N_y^2 / (2*2^n) for Q0_n(u)=sigma0_n(u)-u mod 2^n,
// sigma0_n = ror(r1)^ror(r2)^shr(s) with (r1,r2,s)=round(n*(7,18,3)/32). Poisson(1) gives R=1.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
int main(){
 for(int n=8;n<=28;n+=2){
  int r1=(int)lround(n*7/32.0),r2=(int)lround(n*18/32.0),s=(int)lround(n*3/32.0);
  uint32_t M=(n==32)?0xffffffffu:((1u<<n)-1); uint64_t N=1ull<<n;
  uint32_t*c=calloc(N,4);
  for(uint64_t u=0;u<N;u++){uint32_t x=u;
   uint32_t a=((x>>r1)|(x<<(n-r1)))&M,b=((x>>r2)|(x<<(n-r2)))&M;
   uint32_t sg=(a^b^(x>>s))&M; c[(sg-x)&M]++;}
  double S2=0;uint32_t mx=0,z=0;for(uint64_t y=0;y<N;y++){S2+=(double)c[y]*c[y];if(c[y]>mx)mx=c[y];if(!c[y])z++;}
  printf("n=%2d rot=(%d,%d,shr%d) R=%.6f zero_frac=%.5f max=%u\n",n,r1,r2,s,S2/(2.0*N),(double)z/N,mx);
  free(c);}
}
