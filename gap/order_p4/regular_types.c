/* Regular subgroups R of Hol(N) for a group N of order p^4 (p > 3), sorted by the isomorphism type of R.
   Extends regular_chain.c, which explains the method: chains R_1 < R_2 < R_3 < R_4 = R in N x| S, up to S,
   and the weight 1/s(R), s(R) = number of Sylow p-subgroups of Aut N that contain lambda(R).
   N is read from a file written by groups_table.g.  See the end of Section 8 of the paper.

   Usage: regular_types FILE mode [jobs]      mode = all | ab  (ab: only abelian R);  jobs = number of processes

   Columns (B = skew brace of R, + is N, o is R):
     all, lambda(R) abelian, [R,R] <= Ann(B),
     dual:  N abelian, R of class 2:      [R,R] <= Ann(B) and Z(R) is lambda-invariant;
            N non-abelian, R abelian:     a (.) b = a (+) lambda_a(b) is a group, (+) = sum of the Lie ring of N
                                          (it is listed under the type of the group (.)).                       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/wait.h>
typedef unsigned short u16; typedef long long ll; typedef unsigned long long u64;
enum {n=4};
static int p, pw[6], sz, ab, sec, nonab; static u16 *mt, ninv[2401]; static int nk; static u16 *im; static char *ok; static int *kinv;
#define M(x,y) mt[(x)*sz+(y)]
#define IM(k) (im+(size_t)(k)*sz)
static int dg(int x,int i){return x/pw[i]%p;}
static int keyof(int a,int b,int c){return a-pw[1]+p*(b-pw[2])+p*p*p*(c-pw[3]);}
typedef struct{int m,k;} E;
static int comp(int a,int b){u16*A=IM(a),*B=IM(b); return keyof(A[B[pw[1]]],A[B[pw[2]]],A[B[pw[3]]]);}
static E mul(E a,E b){E r={M(a.m,IM(a.k)[b.m]),comp(a.k,b.k)};return r;}
static E inv(E a){int k=kinv[a.k];E r={IM(k)[ninv[a.m]],k};return r;}
/* flags, only for N = C_p^4 */
static int nf,words,vec; static u16 (*fv)[3]; static u64 (*fs)[3][38]; static u64 **fb;
#define HAS(s,x) ((s)[(x)>>6]>>((x)&63)&1)
static void genflags(int d,u16*v,u64 s[4][38]){ if(d==n-1){
    if(fv){for(int i=0;i<n-1;i++){fv[nf][i]=v[i];memcpy(fs[nf][i],s[i+1],sizeof fs[0][0]);}} nf++;return;}
  u64 seen[38];memcpy(seen,s[d],sizeof seen);
  for(int x=1;x<sz;x++)if(!HAS(seen,x)){memcpy(s[d+1],s[d],sizeof seen);
    for(int t=1,y=x;t<p;t++,y=M(y,x))for(int w=0;w<sz;w++)if(HAS(s[d],w)){int q=M(w,y);s[d+1][q>>6]|=1ull<<(q&63);seen[q>>6]|=1ull<<(q&63);}
    v[d]=x;genflags(d+1,v,s);}}
static u64*flagset(int k){if(fb[k])return fb[k];u64*b=calloc(words,8);u16*f=IM(k);
  for(int i=0;i<nf;i++){int g=1;for(int j=0;j<n-1&&g;j++)g=HAS(fs[i][j],f[fv[i][j]]);if(g)b[i>>6]|=1ull<<(i&63);}return fb[k]=b;}
static int nsyl(E*g){
  if(vec){int c=0;u64*b[4];for(int i=0;i<n;i++)b[i]=flagset(g[i].k);
    for(int w=0;w<words;w++)c+=__builtin_popcountll(b[0][w]&b[1][w]&b[2][w]&b[3][w]);return c;}
  if(sec){for(int i=0;i<n;i++)if(dg(IM(g[i].k)[pw[sec-1]],sec-2))return 1;return p+1;}
  return 1;}
/* a group on 0..sz-1 that respects the chain, given by op; its isomorphism type */
static int lam[2401]; static u16 *od; static int useod;
static int op(int x,int y){return useod?od[x*sz+y]:M(x,IM(lam[x])[y]);}
static int gpow(int x,int e){int r=0;while(e--)r=op(r,x);return r;}
static int ginv(int x){int y=x,z;while((z=op(y,x)))y=z;return x?y:0;}
static int cm(int x,int y){return op(op(x,y),op(ginv(x),ginv(y)));}
static int inpow(int x,int t){for(int e=0,r=0;e<p;e++,r=op(r,t))if(r==x)return e;return -1;}   /* x = t^e ? */
static const char*TN[]={"abelian","A1","A2","A3","A4","A5","A6","B1","B2","B3","B4","class3?"};
static int T0,cen[49],ncen,G3;                     /* class 2: generator of R', centre; class 3: a commutator, gen of gamma_3 */
static int type(void){int c[4][4],t=0,u=0,g[4],pp[4],hi=0;
  for(int i=0;i<4;i++){g[i]=pw[i];pp[i]=gpow(g[i],p);if(pp[i]&&gpow(pp[i],p))hi=1;}
  for(int i=0;i<4;i++)for(int j=0;j<i;j++){c[i][j]=cm(g[i],g[j]);if(c[i][j])t=c[i][j];}
  if(!t)return 0;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(c[i][j])for(int l=0;l<4;l++){int x=cm(c[i][j],g[l]);if(x){t=c[i][j];u=x;}}
  T0=t;G3=u;
  int np=0,q=0;for(int i=0;i<4;i++)if(pp[i]){if(!q){q=pp[i];np=1;}else if(np==1&&inpow(pp[i],q)<0)np=2;}
  if(!u){                                          /* class 2; for these groups |R'| = p and |Z(R)| = p^2 */
    int f[4][4]={{0}};for(int i=0;i<4;i++)for(int j=0;j<i;j++){f[i][j]=inpow(c[i][j],t);f[j][i]=p-f[i][j];if(f[i][j]<0){puts("BUG R'");exit(1);}}
    ncen=0;int zc=0;for(int d=0;d<sz;d++){int o=1;for(int j=0;j<4&&o;j++){int s=0;for(int i=0;i<4;i++)s+=dg(d,i)*f[i][j];o=s%p==0;}
      if(o){int x=0;for(int i=3;i>=0;i--)for(int e=dg(d,i);e;e--)x=op(x,g[i]);cen[ncen++]=x;if(gpow(x,p))zc=1;}}
    if(ncen!=p*p){puts("BUG centre");exit(1);}
    if(hi)return 4; if(!np)return 1; if(np==2)return 5; if(inpow(t,q)<0)return 6; return zc?3:2;}
  if(!np)return 7;
  int l[4],d=-1;for(int i=0;i<4;i++){l[i]=inpow(cm(t,g[i]),u);if(l[i]<0){puts("BUG class 3");exit(1);}if(l[i])d=i;}
  for(int i=0;i<4;i++){int a=g[i];while(cm(t,a))a=op(a,g[d]);
    int b=cm(a,g[d]);if(inpow(b,u)>=0)continue;       /* a in C(R'), not in the Frattini subgroup */
    int s=inpow(gpow(a,p),u),r=inpow(cm(b,g[d]),u);if(!s)return 10;
    for(int e=1;e<p;e++)if((e*e*s-r)%p==0)return 8; return 9;}
  return 11;}
/* (+): sum of the Lie ring of N, class <= 3 */
static u16*ls; static int npow(int x,int e){int r=0;while(e--)r=M(r,x);return r;}
static int ncm(int x,int y){return M(M(x,y),M(ninv[x],ninv[y]));}
static int modinv(int a){a%=p;for(int e=1;;e++)if(a*e%p==1)return e;}
static void liesum(void){ls=malloc(2*sz*sz);int h=p-modinv(2),i12=modinv(12);
  for(int x=0;x<sz;x++)for(int y=0;y<sz;y++){int c=ncm(x,y),r=M(M(x,y),npow(c,h));
    ls[x*sz+y]=M(r,M(npow(ncm(x,c),5*i12%p),npow(ncm(y,c),7*i12%p)));}
  for(int x=0;x<sz;x++)for(int y=0;y<sz;y++){if(ls[x*sz+y]!=ls[y*sz+x]){puts("BUG Lie sum");exit(1);}
    for(int i=0;i<4;i++)if(ls[ls[x*sz+y]*sz+pw[i]]!=ls[x*sz+ls[y*sz+pw[i]]]){puts("BUG Lie sum 2");exit(1);}}}
static ll *cnt[12][4]; static int smax, jobs=1, job; static ll nodes[5];
static void leaf(E*g,E*R3,ll w){E q={0,0};
  for(int t=0;t<p;t++){for(int m=0;m<pw[3];m++){E z=mul(q,R3[m]);lam[z.m]=z.k;}q=mul(q,g[3]);}
  useod=0;int t=type(),s=nsyl(g),la=1,an=1,du=0;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(comp(g[i].k,g[j].k)!=comp(g[j].k,g[i].k))la=0;
  if(t){ /* R' <= Ann(B): enough to test the commutators of generators and their commutators */
    for(int i=0;i<4;i++)for(int j=0;j<i;j++){int x=cm(pw[i],pw[j]);for(int l=-1;l<4;l++){int y=l<0?x:cm(x,pw[l]);if(!y)continue;
      if(lam[y])an=0;for(int m=0;m<4;m++)if(IM(g[m].k)[y]!=y||M(y,pw[m])!=M(pw[m],y))an=0;}}}
  if(!nonab&&t>=1&&t<=6&&an){static char in[2401];for(int i=0;i<ncen;i++)in[cen[i]]=1;
    du=1;for(int i=0;i<ncen;i++)for(int m=0;m<4;m++)if(!in[IM(g[m].k)[cen[i]]])du=0;
    for(int i=0;i<ncen;i++)in[cen[i]]=0;}
  cnt[t][0][s]+=w;if(la)cnt[t][1][s]+=w;if(an)cnt[t][2][s]+=w;if(du)cnt[t][3][s]+=w;
  if(nonab&&!t){int good=1;for(int a=0;a<sz&&good;a++)for(int i=0;i<sz&&good;i++)good=lam[ls[a*sz+IM(lam[a])[i]]]==lam[M(a,IM(lam[a])[i])];
    if(good){for(int a=0;a<sz;a++)for(int b=0;b<sz;b++)od[a*sz+b]=ls[a*sz+IM(lam[a])[b]];useod=1;cnt[type()][3][s]+=w;useod=0;}}}
static int*All,nAll;                              /* the elements of S */
static int in(E*R,int i,E x){return x.m<pw[i]&&R[x.m].k==x.k;}
static void rec(int i,E*g,E*R,int*H,int nH,ll w){
  nodes[i]++; if(i==2&&nodes[2]%jobs!=job)return;      /* the jobs share the nodes of level 2 */
  int *C=malloc(nk*sizeof(int)),nC=0;
  for(int a=0;a<nAll;a++){int k=All[a];E x={pw[i],k},xi=inv(x);int good=1;
    for(int j=0;j<i&&good;j++){E c=mul(mul(x,g[j]),xi);good=ab?(c.m==g[j].m&&c.k==g[j].k):in(R,i,c);}
    if(!good)continue;E q=x;for(int t=1;t<p;t++)q=mul(q,x);
    if(in(R,i,q))C[nC++]=k;}
  if(i==n-1){for(int c=0;c<nC;c++){g[i]=(E){pw[i],C[c]};nodes[n]++;leaf(g,R,w);}free(C);return;}
  char*seen=calloc(nk,1);int*St=malloc(nH*sizeof(int));E*R2=malloc(pw[i+1]*sizeof(E));
  for(int c=0;c<nC;c++)if(!seen[C[c]]){int nS=0;ll orb=0;
    for(int h=0;h<nH;h++){E s={0,H[h]},x={pw[i],C[c]};E y=mul(mul(s,x),inv(s));
      int u=IM(kinv[y.k])[M(ninv[y.m],pw[i])];y=mul(y,R[u]);
      if(y.m!=pw[i]){puts("BUG");exit(1);}
      if(!seen[y.k]){seen[y.k]=1;orb++;}
      if(y.k==C[c])St[nS++]=H[h];}
    if(orb*nS!=nH){puts("BUG orbit");exit(1);}
    g[i]=(E){pw[i],C[c]};E q={0,0};
    for(int t=0;t<p;t++){for(int m=0;m<pw[i];m++){E z=mul(q,R[m]);R2[z.m]=z;}q=mul(q,g[i]);}
    rec(i+1,g,R2,St,nS,w*orb);}
  free(seen);free(St);free(R2);free(C);}
int main(int c,char**v){ll oS,nS,oA;FILE*F=fopen(v[1],"r");ab=!strcmp(v[2],"ab");if(c>3)jobs=atoi(v[3]);
  if(!F||fscanf(F,"%d %lld %lld %d %lld",&p,&oS,&nS,&sec,&oA)!=5){puts("cannot read");return 1;}
  pw[0]=1;for(int i=1;i<6;i++)pw[i]=pw[i-1]*p; sz=pw[n];
  int*rg=malloc(4*sz*sizeof(int));for(int i=0;i<4*sz;i++)if(fscanf(F,"%d",rg+i)!=1){puts("cannot read");return 1;}
  mt=malloc(sizeof(u16)*sz*sz);
  for(int x=0;x<sz;x++)for(int y=0;y<sz;y++){int a=x;for(int i=3;i>=0;i--)for(int e=dg(y,i);e;e--)a=rg[i*sz+a];M(x,y)=a;if(!a)ninv[x]=y;}
  for(int x=0;x<sz;x++)for(int y=0;y<sz;y++)if(M(x,y)!=M(y,x))nonab=1;
  vec=!nonab;for(int x=0;x<sz&&vec;x++){int a=0;for(int e=0;e<p;e++)a=M(a,x);if(a)vec=0;}
  if(nonab){liesum();od=malloc(2*sz*sz);if(!ab)puts("warning: the last two columns are for ab mode");}
  nk=pw[3]*p*p*p;im=malloc((size_t)nk*sz*2);ok=calloc(nk,1);kinv=calloc(nk,sizeof(int));
  int*H=malloc(nk*sizeof(int)),nH=0;
  for(int k=0;k<nk;k++){int g[4]={1,pw[1]+k%p,pw[2]+k/p%(p*p),pw[3]+k/(p*p*p)};u16*f=IM(k);int good=1;
    for(int x=0;x<sz;x++){int b=0;for(int i=n-1;i>=0;i--)for(int e=dg(x,i);e;e--)b=M(b,g[i]);f[x]=b;}
    for(int x=0;x<sz&&good;x++)for(int i=0;i<n&&good;i++)good=f[M(x,pw[i])]==M(f[x],f[pw[i]]);
    if(good){ok[k]=1;H[nH++]=k;}}
  if(nH!=oS){printf("BUG |S| %d\n",nH);return 1;}
  All=H;nAll=nH;
  for(int a=0;a<nH;a++){u16 iv[2401];u16*f=IM(H[a]);for(int x=0;x<sz;x++)iv[f[x]]=x;kinv[H[a]]=keyof(iv[pw[1]],iv[pw[2]],iv[pw[3]]);
    if(!ok[kinv[H[a]]]){puts("BUG inverse");exit(1);}}
  if(vec){u16 vv[3];static u64 s[4][38];s[0][0]=1;genflags(0,vv,s);fv=malloc(nf*sizeof*fv);fs=malloc(nf*sizeof*fs);nf=0;
    memset(s,0,sizeof s);s[0][0]=1;genflags(0,vv,s);words=(nf+63)/64;fb=calloc(nk,sizeof*fb);if(nS!=nf){puts("BUG flags");return 1;}}
  smax=nS+1;size_t tot=48*(size_t)smax+5;
  ll*sh=mmap(0,jobs*tot*sizeof(ll),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANON,-1,0);if(sh==MAP_FAILED){puts("mmap");return 1;}
  fflush(stdout);
  for(job=0;job<jobs;job++)if(!fork()){alarm(600);ll*b=sh+job*tot;for(int t=0;t<12;t++)for(int s=0;s<4;s++)cnt[t][s]=b+(4*t+s)*(size_t)smax;
    E R[1]={{0,0}},g[4];rec(0,g,R,H,nH,1);for(int i=0;i<5;i++)b[tot-5+i]=nodes[i];fflush(stdout);_exit(0);}
  for(int j=0;j<jobs;j++){int st;if(wait(&st)<0||st){puts("a job failed");return 1;}}
  for(int j=1;j<jobs;j++)for(size_t i=0;i<tot;i++)sh[i]+=sh[j*tot+i];
  for(int t=0;t<12;t++)for(int s=0;s<4;s++)cnt[t][s]=sh+(4*t+s)*(size_t)smax;
  for(int i=0;i<5;i++)nodes[i]=sh[tot-5+i]/(i<3?jobs:1);
  const char*nm=strrchr(v[1],'/');nm=nm?nm+1:v[1];
  printf("N=%s p=%d mode=%s |S|=%d Sylow=%lld |Aut N|=%lld nodes %lld %lld %lld %lld\n",nm,p,v[2],nH,nS,oA,nodes[1],nodes[2],nodes[3],nodes[4]);
  for(int t=0;t<12;t++){int any=0;ll out[4];for(int s=0;s<4;s++){
    __int128 num=0,den=1;for(int j=1;j<smax;j++)if(cnt[t][s][j]){any=1;
      num=num*j+den*(__int128)cnt[t][s][j]*nS;den*=j;__int128 a=num,b=den;while(b){__int128 z=a%b;a=b;b=z;}num/=a;den/=a;}
    if(num%den){puts("NOT INTEGRAL");}out[s]=num/den;}
    if(any)printf("e' N=%s R=%s all %lld lam-ab %lld RR-ann %lld dual %lld\n",nm,TN[t],out[0],out[1],out[2],out[3]);}
}
