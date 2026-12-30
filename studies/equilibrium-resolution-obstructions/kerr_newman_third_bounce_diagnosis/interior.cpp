// Port of the finite-difference solver of PR 102 (verify_quiet_stretch.py / verify_quiet_stretch_spin.py, class Potential), templated on
// the floating-point type, carried through phase 2 and the third bounce.  REAL = double, long double or __float128.
// usage: interior start.txt n cfl freeze_from pace inject_eps inject_at last_phase        (phases are counted from 2)
// environment: CK=prefix writes checkpoints; RS=file RSD=phase restarts from one; PACE2, CFL2 apply after freeze_from;
//              BRIDGE=1 BSTOP=t BEV=k BPACE=p evolves in conformal gauge from the checkpoint and prints every k steps.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <string>
#ifdef MPFR
#include "mpfr_real.h"
#elif defined(QUAD)
#include <quadmath.h>
typedef __float128 R;
static R Exp(R x){return expq(x);} static R Log(R x){return logq(x);} static R Sin(R x){return sinq(x);} static R Sqrt(R x){return sqrtq(x);}
static R Tan(R x){return tanq(x);} static R Tanh(R x){return tanhq(x);} static R Abs(R x){return fabsq(x);} static bool Fin(R x){return finiteq(x);} static R Pow(R a,int k){return powq(a,(R)k);}
static R rd(const char*s){return strtoflt128(s,0);}
#else
#ifdef LONGD
typedef long double R;
#else
typedef double R;
#endif
static R Exp(R x){return std::exp(x);} static R Log(R x){return std::log(x);} static R Sin(R x){return std::sin(x);} static R Sqrt(R x){return std::sqrt(x);}
static R Tan(R x){return std::tan(x);} static R Tanh(R x){return std::tanh(x);} static R Abs(R x){return std::fabs(x);} static bool Fin(R x){return std::isfinite(x);} static R Pow(R a,int k){return std::pow(a,(R)k);}
static R rd(const char*s){return strtold(s,0);}
#endif
typedef std::vector<R> V;
#define FOR(i,n) for(int i=0;i<(n);i++)
static const int B=6;
static R PI;
static int n; static R h;
static V weights(R(*rhs)(int),const V&pts){int m=pts.size();std::vector<V>A(m,V(m+1));FOR(k,m){FOR(j,m)A[k][j]=k?Pow(pts[j],k):(R)1;A[k][m]=rhs(k);}
  FOR(c,m){int p=c;for(int r=c;r<m;r++)if(Abs(A[r][c])>Abs(A[p][c]))p=r;std::swap(A[c],A[p]);FOR(r,m)if(r!=c){R f=A[r][c]/A[c][c];for(int j=c;j<=m;j++)A[r][j]-=f*A[c][j];}}
  V x(m);FOR(i,m)x[i]=A[i][m]/A[i][i];return x;}
static R r1(int k){return k==1;} static R r0(int k){return k==0;}
static R half_(int k){return Pow((R).5,k+1);} static R mhalf(int k){return Pow((R)-.5,k+1);}
static R rc(int k){return (half_(k)-mhalf(k))/(k+1);} static R rh(int k){return -mhalf(k)/(k+1);}
static V D1,CELL,HALF,EDGE,STAG,FIL,xi,x,J1,q,je;
static inline R P(const V&f,int i,int l,int r){return i<0?(R)l*f[-1-i]:i>=n?(R)r*f[2*n-1-i]:f[i];}
static V raw(const V&f,int l,int r){V o(n);FOR(i,n){R s=0;for(int k=4;k>=1;k--)s+=D1[4+k]*(P(f,i+k,l,r)-P(f,i-k,l,r));o[i]=s/h;}return o;}
static void ends(const V&f,int r,V&a,V&b){V w(n),g(n);FOR(i,n){R s=0,t=0;FOR(k,9){R p=P(f,i-4+k,1,r);s+=CELL[k]*p;t+=HALF[k]*p;}w[i]=h*s;g[i]=h*t;}
  a.resize(n);b.resize(n);R s=0;FOR(i,n){a[i]=s+g[i];s+=w[i];}s=0;for(int i=n-1;i>=0;i--){b[i]=s+w[i]-g[i];s+=w[i];}}
static V De(const V&f){V g(n);FOR(i,n)g[i]=f[i]-f[n-1];g=raw(g,1,1);FOR(i,n)g[i]/=J1[i];return g;}
static V Do(const V&f){V g=raw(f,-1,1);FOR(i,n)g[i]/=J1[i];return g;}
static V edge(const V&f){V o(n-1);FOR(i,n-1){R s=0;FOR(k,8)s+=EDGE[k]*P(f,i-3+k,1,1);o[i]=s;}return o;}
static R at(int w,const V&f){R s=0;FOR(k,4)s+=2*EDGE[4+k]*(w?f[n-1-k]:f[k]);return s;}
static std::vector<int> pf,pe;static V pv;
static void pattern(){FOR(i,n)FOR(a,8)FOR(b,8){int e=i-4+a;R s=e<-1?-1:1;if(e==-1||e==n-1)continue;if(e<-1)e=-2-e;if(e>n-1)e=2*n-2-e;e=std::min(std::max(e,0),n-2);
  int j=e-3+b;if(j<0)j=-1-j;if(j>=n)j=2*n-1-j;pf.push_back(i*15+j-i+7);pe.push_back(e);pv.push_back(-s*STAG[a]*STAG[b]);}}
static V solve(const V&k,const V&d,const V&r){static V A;A.assign(15*n,0);size_t m=pf.size();FOR(t,(int)m)A[pf[t]]+=k[pe[t]]*pv[t];R h2=h*h;FOR(i,15*n)A[i]/=h2;FOR(i,n)A[i*15+7]+=d[i];
  V u=r;FOR(i,n){R pi=1/A[i*15+7];for(int r_=i+1;r_<std::min(n,i+8);r_++){R f=A[r_*15+7+i-r_]*pi;if(f==0)continue;for(int c=i;c<std::min(n,i+8);c++)A[r_*15+7+c-r_]-=f*A[i*15+7+c-i];u[r_]-=f*u[i];}}
  for(int i=n-1;i>=0;i--){R s=u[i];for(int c=i+1;c<std::min(n,i+8);c++)s-=A[i*15+7+c-i]*u[c];u[i]=s/A[i*15+7];}return u;}
enum{LA,X_,SN,SP,MU,PZ,W_,H_,S_,G_,PP,I1,I2,I3,K1,K2,K3,KF,GF,NF};
static const int MIR[NF]={1,1,1,1,1,1,-1,1,-1,-1,1,1,1,1,1,1,1,1,1};
typedef std::vector<V> Y;
static R Q,Jt,Ec,rate_;static V shiftv,b;static bool extra=false;static int mode=0;static R Kgoal;  // mode 0: constant K; 1: conformal gauge, K a field, no wall; 2: relax to K=Kgoal (tried, did not converge, not used for any number)
static R E(R p){R s=Sin(rate_*p);return Ec*s*s;} static R K(R p){return -Sin(2*rate_*p)/(2*rate_);}
static Y old(const Y&y){Y f=y;V t(n);FOR(i,n)t[i]=J1[i]*J1[i]*J1[i]*y[S_][i];t=raw(t,-1,-1);V dA=De(y[H_]);
  FOR(i,n){f[S_][i]=(-3*Jt+(t[i]-x[i]*q[i]*y[S_][i])/q[i]-2*y[PZ][i]*y[H_][i])/y[MU][i];f[H_][i]=q[i]*dA[i]-2*x[i]*y[H_][i];}return f;}
struct L{V N,s2,tw,en,ep,bn,bp,a2,eta,dt;};
static L lapse(const Y&f,R p){L l;for(V*v:{&l.N,&l.s2,&l.tw,&l.en,&l.ep,&l.bn,&l.bp,&l.a2,&l.eta,&l.dt})v->resize(n);V k(n),d(n),r(n);R e=E(p);
  FOR(i,n){R a2=Exp(2*f[LA][i]),eX=Exp(f[X_][i]),eta=q[i]*eX,mu=f[MU][i],sn=f[SN][i],sp=f[SP][i];l.a2[i]=a2;l.eta[i]=eta;l.dt[i]=a2*eta;l.tw[i]=f[S_][i]*f[S_][i]*a2*q[i]/eX;
    l.s2[i]=sn*sn+sp*sp+(sn+sp)*(sn+sp)+2*l.tw[i];R c=f[PZ][i]/mu;l.en[i]=a2*c*c;c=f[PP][i]/mu;l.ep[i]=eta*c*c;c=f[G_][i]/mu;l.bn[i]=eta*c*c;c=f[H_][i]/mu;l.bp[i]=a2*c*c;
    k[i]=a2*eX/mu;d[i]=J1[i]*mu*(l.s2[i]+l.en[i]+l.ep[i]+l.bn[i]+l.bp[i]+e/2);r[i]=J1[i]*mu;}
  k=edge(k);FOR(i,n-1)k[i]*=je[i];l.N=solve(k,d,r);return l;}
static void free_lapse(const Y&f,L&l,V&lap){V k(n),d(n),r(n);FOR(i,n){R mu=f[MU][i];if(mode==1)l.N[i]=mu*J1[i]/(Sqrt(l.dt[i])*f[GF][i]);else{R kk=f[KF][i];k[i]=l.a2[i]*Exp(f[X_][i])/mu;d[i]=J1[i]*mu*(l.s2[i]+l.en[i]+l.ep[i]+l.bn[i]+l.bp[i]+kk*kk/3);r[i]=J1[i]*mu*(kk-Kgoal);}}
  if(mode==2){k=edge(k);FOR(i,n-1)k[i]*=je[i];l.N=solve(k,d,r);}V g=De(l.N);FOR(i,n)g[i]*=l.dt[i]/f[MU][i];g=Do(g);lap.resize(n);FOR(i,n)lap[i]=g[i]/f[MU][i];}
static bool br(int j){return j<11||j==KF||j==GF;}
static Y rhs(const Y&y,R p,L&l){Y f=old(y);V lap;if(mode){l=lapse(f,0);free_lapse(f,l,lap);}else l=lapse(f,p);R e=mode?(R)0:E(p),k=mode?(R)0:K(p);Y r(NF,V(n));V dla=De(f[LA]),dX=De(f[X_]),t1(n),t2(n),a,bb,a_,b_;
  FOR(i,n){t1[i]=f[MU][i]*J1[i];t2[i]=l.N[i]*t1[i];}ends(t1,-1,a,bb);ends(t2,-1,a_,b_);R m=(a_[0]+b_[0])/(a[0]+bb[0]);b.resize(n);
  FOR(i,n)b[i]=mode?(R)0:k*(a[i]<bb[i]?m*a[i]-a_[i]:b_[i]-m*bb[i])/f[MU][i]+shiftv[i];
  V u2(n),u3(n),u4(n),u5(n),u6(n),u9(n),u10(n);
  FOR(i,n){R F=l.N[i]/f[MU][i],eX=Exp(f[X_][i]),deta=eX*(q[i]*dX[i]-2*x[i]),wd=2*l.N[i]*f[S_][i]*l.a2[i]/eX;
    u2[i]=F*2*l.dt[i]*dla[i];u3[i]=F*l.a2[i]*deta;u4[i]=b[i]*f[MU][i];u5[i]=F*l.eta[i]*f[G_][i]+b[i]*f[PZ][i];u6[i]=wd+b[i]*f[W_][i];
    u9[i]=F*l.a2[i]*f[PZ][i]+b[i]*f[G_][i];u10[i]=F*l.a2[i]*f[H_][i]+b[i]*f[PP][i];}
  u2=Do(u2);u3=Do(u3);u4=Do(u4);u5=Do(u5);u6=De(u6);u9=De(u9);u10=Do(u10);V dsn=De(f[SN]),dsp=De(f[SP]),dA=De(y[H_]);
  FOR(i,n){R N=l.N[i],mu=f[MU][i],F=N/mu,eX=Exp(f[X_][i]),eta=l.eta[i],w=f[W_][i],wd=2*N*f[S_][i]*l.a2[i]/eX,cen=N*eta*eta*w*w/(2*mu*mu),A=y[H_][i];
    R rho=l.en[i]+l.ep[i]+l.bn[i]+l.bp[i];if(mode){k=y[KF][i];e=2*k*k/3;r[KF][i]=lap[i]-N*(l.s2[i]+rho+k*k/3);}
    R t=(mode?N*(l.s2[i]+2*rho-e)-lap[i]:1+N*rho-(R)1.5*e*N)/3+N*(2*rho/3-2*(l.bn[i]+l.bp[i]));
    r[LA][i]=N*(f[SN][i]+k/3)+b[i]*dla[i];r[X_][i]=2*N*(f[SP][i]+k/3)+b[i]*(dX[i]-2*x[i]/q[i]);
    r[SN][i]=-k*N*f[SN][i]+u2[i]/(2*mu)+cen-2*N*l.tw[i]+t+2*N*(l.bn[i]-l.en[i])+b[i]*dsn[i];
    r[SP][i]=-k*N*f[SP][i]+u3[i]/(2*mu)-cen+2*N*l.tw[i]+t+2*N*(l.bp[i]-l.ep[i])+b[i]*dsp[i];
    r[MU][i]=N*k*mu+u4[i];r[PZ][i]=u5[i];r[W_][i]=u6[i];
    r[G_][i]=u9[i]+F*eta*f[PP][i]*w-wd*f[H_][i];r[PP][i]=u10[i]-F*eta*w*f[G_][i]+wd*f[PZ][i];
    r[H_][i]=F*eX*f[PP][i]+b[i]*(dA[i]-2*x[i]/q[i]*A);r[S_][i]=F*eX*((R).5*eX*w+2*A*f[G_][i])+b[i]/q[i]*(mu*f[S_][i]+2*f[PZ][i]*A);}
  if(mode){V bg(n),dK=De(y[KF]);FOR(i,n)bg[i]=b[i]*y[GF][i];V dg=Do(bg);FOR(i,n){r[KF][i]+=b[i]*dK[i];r[GF][i]=dg[i]+bg[i]*x[i]/q[i];}}
  if(extra){for(int j=I1;j<KF;j++){V d=De(y[j]);FOR(i,n)r[j][i]=b[i]*d[i];}
    FOR(i,n){R N=l.N[i];r[I1][i]+=N*(k/3-f[SN][i]-f[SP][i]);r[I2][i]+=N*(k/3+f[SP][i]);r[I3][i]+=N*(k/3+f[SN][i]);}}
  return r;}
static R pace=.02;static const double share[4]={.15,.15,.3,.4};
static V drift(const Y&f,const L&l){V v(n,0);if(pace==0)return v;R width=(R)35/1000,w2=width*width;V e(n);R mx=0;FOR(i,n){e[i]=l.s2[i]+l.en[i]+l.ep[i]+l.bn[i]+l.bp[i];mx=std::max(mx,e[i]);}
  V r(n),bend(n);V dX=De(f[X_]);FOR(i,n){e[i]+=mx/10;r[i]=Sqrt(e[i]);bend[i]=Exp(f[LA][i]+f[X_][i])*(q[i]*dX[i]-2*x[i])/(2*f[MU][i]);}
  V fl[6];for(auto&g:fl)g.resize(n);V tw(n);FOR(i,n){R eX=Exp(f[X_][i]);fl[0][i]=f[LA][i];fl[1][i]=Log(1+q[i]*eX*e[i])/2;fl[2][i]=Log(e[i])/2;fl[3][i]=f[SN][i]/r[i];fl[4][i]=f[SP][i]/r[i];fl[5][i]=mode==2?(R)0:Log(l.N[i]);
    tw[i]=Exp(f[LA][i]+f[X_][i])*q[i]*f[W_][i]/f[MU][i]/r[i];}
  V p3(n,0);for(auto&g:fl){V d=De(g);FOR(i,n)p3[i]+=d[i]*d[i];}V d=Do(tw);V db=Do(bend);V p[4];for(auto&g:p)g.assign(n,1);
  FOR(i,n){R be=bend[i]*bend[i],tube=be*(1-be)*(1-be)/(q[i]*Exp(f[X_][i])),g=f[MU][i]*f[MU][i]/l.dt[i];p[1][i]=q[i]*db[i]*db[i];p[2][i]=q[i]*e[i]*g;p[3][i]=q[i]*(p3[i]+d[i]*d[i]+tube*g);}
  V want(n,0);FOR(j,4){R s=0;FOR(i,n)s+=Sqrt(p[j][i]);s=std::max(s/n,(R)1);R c=(R)share[j]/s;FOR(i,n)want[i]+=c*c*p[j][i];}
  V ll(n),lg(n);FOR(i,n){want[i]=Sqrt(want[i]);ll[i]=f[MU][i]/Sqrt(l.dt[i])*J1[i];}FOR(i,n)lg[i]=Log(ll[i]/ll[n-1]);d=raw(lg,1,1);V dd=raw(d,-1,-1),keep(n);R s1=0,s2=0;
  FOR(i,n){keep[i]=1+w2*(dd[i]-d[i]*d[i]);s1+=ll[i]*keep[i];s2+=ll[i]*want[i];}R c=std::max(s1/s2,(R).1);V g(n),k(n-1);FOR(i,n)g[i]=J1[i]*5*Tanh((keep[i]-c*want[i])/5);FOR(i,n-1)k[i]=w2*je[i];
  g=solve(k,J1,g);V a,bb,a_,b_;ends(ll,1,a,bb);FOR(i,n)g[i]*=ll[i];ends(g,1,a_,b_);R m=(a_[0]+b_[0])/(a[0]+bb[0]),top=0;
  FOR(i,n){v[i]=(a[i]<bb[i]?a_[i]-m*a[i]:m*bb[i]-b_[i])*J1[i]/ll[i];top=std::max(top,Abs(v[i])/J1[i]);}
  R z=std::min(pace,(R).6*h/top);FOR(i,n)v[i]*=z;return v;}
struct M{R s2,ric,rho,share,area,ham,mom,own,flux,cpt,csl,thr,Nmax,s2max,Smax,mabs,ownabs,Weq,C;};
static int J_ric;
static M measure(const Y&y,R p,bool full=false){Y f=old(y);L l=lapse(f,mode?(R)0:p);R e=E(p),k=K(p);M m=M();V dla=De(f[LA]),dX=De(f[X_]),dmu=De(f[MU]),ddt(n),u(n),v(n),z(n),deta(n),sx(n),ar(n),fx=f[PZ];
  FOR(i,n){R mu=f[MU][i];deta[i]=Exp(f[X_][i])*(q[i]*dX[i]-2*x[i]);ddt[i]=l.a2[i]*(deta[i]+2*l.eta[i]*dla[i]);u[i]=-2*l.dt[i]*dla[i]/mu;v[i]=-l.a2[i]*deta[i]/mu;z[i]=-l.eta[i]*l.eta[i]*f[W_][i]/mu;sx[i]=-f[SN][i]-f[SP][i];ar[i]=mu*Exp(-f[LA][i])*J1[i];fx[i]*=J1[i];}
  V d1=Do(ddt),d2=Do(u),d3=Do(v),d4=Do(z),dsx=De(sx),a,bb;if(mode){V dk=De(y[KF]);FOR(i,n)dsx[i]-=2*dk[i]/3;}  // D_j(K^j_i - K delta^j_i) on slices where K varies
  ends(ar,-1,a,bb);m.area=at(0,a)+at(0,bb);ends(fx,-1,a,bb);m.flux=Abs(at(0,a)+at(0,bb)-Q);R hm=0,mm=0,sz=0;
  FOR(i,n){if(mode){k=y[KF][i];e=2*k*k/3;}R mu=f[MU][i],w=f[W_][i],cen=l.eta[i]*l.eta[i]*w*w/(2*mu*mu),Rs=-(d1[i]-ddt[i]*dmu[i]/mu-l.a2[i]*dla[i]*deta[i])/(mu*mu)-cen,rn=d2[i]/(2*mu)-cen,rp=d3[i]/(2*mu)+cen,rt=d4[i]/(2*mu)*Sqrt(l.a2[i]/l.eta[i]);
    R rl=Rs-rn-rp,ric=Sqrt(rn*rn+rp*rp+2*rt*rt+rl*rl),rho=l.en[i]+l.ep[i]+l.bn[i]+l.bp[i],gi=Sqrt(l.dt[i])/mu;
    R t[6]={gi*dsx[i],gi*(sx[i]-f[SN][i])*dla[i],gi*(sx[i]-f[SP][i])*deta[i]/l.eta[i]/2,-gi*q[i]*f[S_][i]*w,-gi*2*f[PZ][i]*f[G_][i]/mu,-gi*2*f[PP][i]*f[H_][i]/mu},mo=0,ow=0;FOR(j,6){mo+=t[j];ow+=Abs(t[j]);}
    R hh=Abs(Rs+e-l.s2[i]-2*rho),S=Abs(Rs)+e+l.s2[i]+2*rho,Kab=l.s2[i]+k*k/3;
    if(ric>m.ric){m.ric=ric;m.thr=xi[i];J_ric=i;}m.s2=std::max(m.s2,l.s2[i]);m.rho=std::max(m.rho,rho);m.share=std::max(m.share,2*l.tw[i]/(l.s2[i]+2*rho));m.Nmax=std::max(m.Nmax,l.N[i]);
    hm=std::max(hm,hh);mm=std::max(mm,Abs(mo));sz=std::max(sz,S);if(ow>0)m.own=std::max(m.own,Abs(mo)/ow);m.ownabs=std::max(m.ownabs,ow);m.cpt=std::max(m.cpt,Sqrt(hh*hh/4+mo*mo)/(Kab+Abs(Rs)+2*rho+e));}
  m.ham=hm/sz;m.mom=mm/sz;m.csl=Sqrt(hm*hm/4+mm*mm)/sz;m.mabs=mm;m.Smax=sz;
  V vv(n),W(n);FOR(i,n){if(mode)k=y[KF][i];vv[i]=(f[SN][i]+f[SP][i]+2*k/3)*f[MU][i]*J1[i];W[i]=Sqrt(l.dt[i]);}ends(vv,-1,a,bb);FOR(i,n)m.C=std::max(m.C,W[i]+Abs(a[i]));m.Weq=at(0,W);return m;}
static void put(const char*k,R v,const char*t=","){printf("\"%s\":%.17g%s",k,(double)v,t);}
static bool near(double a,double b){return std::fabs(a-b)<=1e-6*std::fabs(b);}
static bool want_ck(double d){for(double e:{-1e-4,-1e-10,-1e-15,-1e-20,1e-20,1e-3})if(near(d,e))return true;return false;}
int main(int c,char**v){
#ifdef MPFR
 mpfr_const_pi(PI.v,MPFR_RNDN);
#elif defined(QUAD)
 PI=4*atanq(1);
#else
 PI=4*std::atan((R)1);
#endif
  FILE*fi=fopen(v[1],"r");if(!fi){fprintf(stderr,"no start file\n");exit(5);}n=atoi(v[2]);R cfl=rd(v[3]);double freeze=atof(v[4]);pace=rd(v[5]);double inj=atof(v[6]),injat=atof(v[7]),lastp=atof(v[8]);char buf[128];auto rdn=[&]{if(fscanf(fi,"%127s",buf)!=1)exit(3);return rd(buf);};
  Q=rdn();Ec=rdn();Jt=rdn();Y y(NF,V(n,0));FOR(j,11)FOR(i,n)y[j][i]=rdn();
  h=PI/2/n;V p9,p8;for(int i=-4;i<5;i++)p9.push_back(i);for(int i=-4;i<4;i++)p8.push_back(i+(R).5);D1=weights(r1,p9);{V t=D1;FOR(i,9)D1[i]=(t[i]-t[8-i])/2;}CELL=weights(rc,p9);HALF=weights(rh,p9);EDGE=weights(r0,p8);STAG=weights(r1,p8);
  FIL=V(1,1);FOR(t,10){V g(FIL.size()+1,0);FOR(i,(int)FIL.size()){g[i]+=FIL[i]/2;g[i+1]-=FIL[i]/2;}FIL=g;}
  FOR(i,n){xi.push_back((n-1-i+(R).5)*h);}FOR(i,n){x.push_back(Sin((i+(R).5)*h));J1.push_back(Sin(xi[i]));q.push_back(J1[i]*J1[i]);if(i<n-1)je.push_back(Sin((n-1-i)*h));}pattern();
  rate_=Sqrt(2/(3*Ec));shiftv=V(n,0);R w=PI/rate_;R phi=-2*w;V bump(n);FOR(i,n){R t=(n-1-i+(R).5)/2;bump[i]=Exp(-t*t);}
  // stops: phase minus 2
  std::vector<double> st={-1,-.5,-.1,-.05,-.02,-.01,-.005,-.002};for(int k=3;k<=24;k++)st.push_back(-std::pow(10.,-k));st.push_back(0);for(int k=24;k>=2;k--)st.push_back(std::pow(10.,-k));for(double d:{.02,.05,.1,.2,.3,.4,.45,.5,.55,.6,.7,.8,.9})st.push_back(d);
  R T=0;const char*CK=getenv("CK"),*RS=getenv("RS"),*P2=getenv("PACE2"),*C2=getenv("CFL2");R pace2=P2?rd(P2):(R)0,cfl2=C2?rd(C2):cfl;size_t first=0;
  if(RS){FILE*g=fopen(RS,"r");if(!g){fprintf(stderr,"no checkpoint\n");exit(5);}auto rg=[&]{if(fscanf(g,"%127s",buf)!=1)exit(4);return rd(buf);};FOR(j,11)FOR(i,n)y[j][i]=rg();FOR(i,n)shiftv[i]=rg();fclose(g);double rs=getenv("RSD")?atof(getenv("RSD")):.001;while(first<st.size()&&!near(st[first],rs))first++;if(first==st.size())exit(6);phi=st[first]*w;first++;}
  if(getenv("BRIDGE")){double d1=atof(getenv("BRIDGE"));Kgoal=K(d1*w);FOR(i,n){y[KF][i]=K(phi);y[GF][i]=1;}shiftv=V(n,0);R keep=pace;pace=getenv("BPACE")?rd(getenv("BPACE")):pace;R Cw=measure(y,0).C;(void)Cw;mode=1;long s=0,s1=0;R Ts=0,ds=0;bool ok=true;double stopf=getenv("BSTOP")?atof(getenv("BSTOP")):1;
    auto brow=[&]{M z=measure(y,0);printf("{\"tau\":%.17g,\"T\":%.17g,\"b_steps\":%ld,",(double)T,(double)Ts,s+1);put("ham",z.ham);put("mom",z.mom);put("cslice",z.csl);put("ric",z.ric);put("s2",z.s2);put("rho",z.rho);put("share",z.share);put("area",z.area);put("C",z.C);put("Weq",z.Weq);put("dQ",z.flux);put("K_eq",y[KF][0]);put("K_pole",y[KF][n-1],"}\n");fflush(stdout);};
    int every=getenv("BEV")?atoi(getenv("BEV")):20;for(;;s++){L l,l2;R kmin=y[KF][0],kmax=kmin;FOR(i,n){kmin=std::min(kmin,y[KF][i]);kmax=std::max(kmax,y[KF][i]);}
      if(Ts>=(R)stopf)break;
      R off=0;FOR(i,n)off=std::max(off,Abs(y[KF][i]/Kgoal-1));if(mode==2&&off<(R)1e-9)break;if(s>200L*n||!Fin(kmin)||!Fin(kmax)){ok=false;break;}
      Y q1=rhs(y,0,l);R H;{R f1=0,f2=0;FOR(i,n){R e=l.s2[i]+l.en[i]+l.ep[i]+l.bn[i]+l.bp[i];f1=std::max(f1,Abs(l.N[i])*(Sqrt(e)+Abs(y[KF][i])));f2=std::max(f2,Abs(l.N[i])*Sqrt(l.dt[i])/y[MU][i]/J1[i]);}f2=0;FOR(i,n)f2=std::max(f2,(Abs(l.N[i])*Sqrt(l.dt[i])/y[MU][i]+Abs(shiftv[i]))/J1[i]);H=std::min((R).5,cfl/(2*f1+f2/h));}
      auto ad=[&](const Y&k,R a){Y z=y;FOR(j,NF)if(br(j))FOR(i,n)z[j][i]+=a*k[j][i];return z;};Y q2=rhs(ad(q1,H/2),0,l2),q3=rhs(ad(q2,H/2),0,l2),q4=rhs(ad(q3,H),0,l2);
      FOR(j,NF)if(br(j)){FOR(i,n)y[j][i]+=H/6*(q1[j][i]+2*q2[j][i]+2*q3[j][i]+q4[j][i]);V g=y[j];FOR(i,n){R t=0;FOR(k,11)t+=FIL[k]*P(g,i+k-5,MIR[j],1);y[j][i]+=t;}}
      V t(n);FOR(i,n)t[i]=Log(y[MU][i])-y[LA][i]-y[X_][i];R a1=at(1,t);FOR(i,n)y[X_][i]+=a1*bump[i];FOR(i,n)t[i]=y[SN][i]+2*y[SP][i];a1=at(1,t)/2;FOR(i,n)y[SP][i]-=a1*bump[i];
      if(pace!=0){shiftv=drift(old(y),l);FOR(i,n)shiftv[i]/=H;}if(mode==1)Ts+=H;else ds+=H;T+=H*(at(0,l.N)+2*at(0,l2.N))/3;if(s%every==0)brow();
    }
    (void)ok;(void)s1;(void)ds;(void)keep;(void)d1;return 0;}
  long step=0;M m=M();bool dead=false,frozen=false,injected=false;
  for(size_t s=first;s<st.size()&&!dead;s++){double d=st[s];if(d>lastp+1e-12)break;R stop=d*w;M top=M();double ricat=0,thr=0;R amin=1e30;R hs=0;
    while(phi<stop){double ph=(double)(phi/w);if(!frozen&&ph>=freeze){frozen=true;pace=pace2;cfl=cfl2;if(pace==0)shiftv=V(n,0);}
      if(inj!=0&&!injected&&ph>=injat){injected=true;FOR(i,n){R z=2*x[i]*x[i]-1;y[SN][i]*=1+(R)inj*z;}}
      L l,l2,l3,l4;Y k1=rhs(y,phi,l);V b1=b;R kk=Abs(K(phi)),ee=Sqrt(E(phi)),f1=0,f2=0;
      FOR(i,n){R e=l.s2[i]+l.en[i]+l.ep[i]+l.bn[i]+l.bp[i];f1=std::max(f1,l.N[i]*(Sqrt(e)+kk+ee));f2=std::max(f2,(l.N[i]*Sqrt(l.dt[i])/y[MU][i]+Abs(b1[i]))/J1[i]);}
      R fast=2*f1+rate_+f2/h;R H=std::min(cfl/fast,stop-phi);if(!Fin(fast)||fast<=0){dead=true;break;}
      auto ad=[&](const Y&k,R a){Y z=y;FOR(j,extra?NF:11)FOR(i,n)z[j][i]+=a*k[j][i];return z;};
      Y k2=rhs(ad(k1,H/2),phi+H/2,l2),k3=rhs(ad(k2,H/2),phi+H/2,l3),k4=rhs(ad(k3,H),phi+H,l4);Y z=y;
      FOR(j,extra?NF:11)FOR(i,n)z[j][i]+=H/6*(k1[j][i]+2*k2[j][i]+2*k3[j][i]+k4[j][i]);
      FOR(j,extra?NF:11){V g=z[j];FOR(i,n){R t=0;FOR(k,11)t+=FIL[k]*P(g,i+k-5,MIR[j],1);z[j][i]+=t;}}
      V t(n);FOR(i,n)t[i]=Log(z[MU][i])-z[LA][i]-z[X_][i];R a1=at(1,t);FOR(i,n)z[X_][i]+=a1*bump[i];FOR(i,n)t[i]=z[SN][i]+2*z[SP][i];a1=at(1,t)/2;FOR(i,n)z[SP][i]-=a1*bump[i];
      if(pace!=0){shiftv=drift(old(y),l);FOR(i,n)shiftv[i]*=fast/cfl;}
      T+=H/6*(at(0,l.N)+2*at(0,l2.N)+2*at(0,l3.N)+at(0,l4.N));y=z;bool end=H==stop-phi;phi=end?stop:phi+H;hs=H;step++;
      if(!Fin(y[LA][0])||!Fin(y[LA][n-1])||step>400L*n/(double)cfl){dead=true;break;}
      if(step%3==0||end){m=measure(y,phi);top.s2=std::max(top.s2,m.s2);if(m.ric>top.ric){top.ric=m.ric;ricat=(double)(phi/w);thr=(double)m.thr;}top.rho=std::max(top.rho,m.rho);top.share=std::max(top.share,m.share);amin=std::min(amin,m.area);
        top.ham=std::max(top.ham,m.ham);top.mom=std::max(top.mom,m.mom);top.own=std::max(top.own,m.own);top.csl=std::max(top.csl,m.csl);top.cpt=std::max(top.cpt,m.cpt);}
    }
    if(dead)break;
    if(CK&&want_ck(d)){char nm[512];snprintf(nm,512,"%s_%.0e",CK,d);FILE*g=fopen(nm,"w");FOR(j,12)FOR(i,n){R z=j<11?y[j][i]:shiftv[i];
#ifdef MPFR
      mpfr_snprintf(buf,128,"%.60Rg",z.v);
#elif defined(QUAD)
      quadmath_snprintf(buf,128,"%.36Qg",z);
#else
      snprintf(buf,128,"%.21Lg",(long double)z);
#endif
      fprintf(g,"%s\n",buf);}fclose(g);}
    printf("{\"d\":%.17g,",d);put("s2",m.s2);put("ric",m.ric);put("rho",m.rho);put("share",m.share);put("area",m.area);put("ham",m.ham);put("mom",m.mom);put("own",m.own);put("cslice",m.csl);put("cpoint",m.cpt);put("dQ",m.flux);put("Nmax",m.Nmax);put("Weq",m.Weq);put("C",m.C);put("th_ric",m.thr);put("mom_abs",m.mabs);put("own_abs",m.ownabs);put("size",m.Smax);
    put("top_s2",top.s2);put("top_ric",top.ric);put("top_ric_at",ricat);put("top_ric_th",thr);put("top_rho",top.rho);put("top_share",top.share);put("area_min",amin);put("top_ham",top.ham);put("top_mom",top.mom);put("top_own",top.own);put("top_cslice",top.csl);put("top_cpoint",top.cpt);put("T_eq",T);put("h",hs);
    if(d==.5){Y f=old(y);R g=Sqrt(Ec);FOR(i,n){y[K1][i]=(-f[SN][i]-f[SP][i])/g;y[K2][i]=f[SP][i]/g;y[K3][i]=f[SN][i]/g;}put("k1",y[K1][n-1]);put("k2",y[K2][n-1]);put("k3",y[K3][n-1]);}
    if(d==.4){extra=true;for(int j=I1;j<KF;j++)y[j].assign(n,0);}
    if(d==.6){R c0=Sqrt((R)2/3)*2*Log(Tan(3*PI/10)/Tan(PI/4));
      R wo=0,bad=0,tot=0;FOR(i,n){R e=0;FOR(j,3)e=std::max(e,Abs(y[I1+j][i]-c0*y[K1+j][i]));R a=y[MU][i]*Exp(-y[LA][i])*J1[i];tot+=a;if(e>(R).02)bad+=a;wo=std::max(wo,e);}
      put("g1",Exp(y[I1][n-1]));put("g2",Exp(y[I2][n-1]));put("g3",Exp(y[I3][n-1]));put("t7_worst",wo);put("t7_ok",1-bad/tot);}
    printf("\"steps\":%ld,\"n\":%d}\n",step,n);fflush(stdout);
  }
  printf("{\"end\":%.17g,\"off_two\":%.17g,\"steps\":%ld,\"dead\":%s}\n",(double)(phi/w),(double)(phi/w),step,dead?"true":"false");}
