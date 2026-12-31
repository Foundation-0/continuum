// CPU CMC evolution. Grid angle increases from pole to equator.
// Fields are log meridian, log circle/sin, log axial, transverse sum
// of Killing shears, axial shear, twist, connection and two Maxwell pairs.
#include <array>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <vector>
#include <algorithm>
#include <limits>
#include <stdexcept>
using namespace std;
using R=long double;
const R pi=acosl(-1);
using Vec=vector<R>;
enum {M,C,Z,L,S,T,B,U,F,A,Y,NF};
using Pt=array<R,NF>;
using Grid=vector<Pt>;
constexpr int poleParity[NF]={1,1,1,1,1,-1,1,1,1,-1,-1};
constexpr int eqParity[NF]={1,1,1,1,1,1,-1,-1,1,1,-1};
R square(R a){return a*a;}
int n;
R h,Q,a,ec,w,pace,spacing=1;
Vec sn,cs,cot,rad,lat,pot,lap,monitor;
Grid state,dx;
Pt reflected(const Grid& u,int i){
    if(i>=0 && i<n) return u[i];
    auto v=u[i<0?-1-i:2*n-1-i];
    for(int j=0;j<NF;j++)v[j]*=i<0?poleParity[j]:eqParity[j];
    return v;
}
void initial(){
    Vec coeff;R ck;
    while(cin>>ck)coeff.push_back(ck);
    if(coeff.size()<12)throw runtime_error("surface missing");
    state.resize(n);dx.resize(n);
    for(Vec *v:{&sn,&cs,&cot,&rad,&lat,&pot,&lap,&monitor})v->resize(n);
    for(int i=0;i<n;++i){
        R x=h*(i+0.5L),r=0,dr=0;
        for(int k=int(coeff.size())-1;k>=0;--k){
            r+=coeff[k]*cosl(2*k*x);
            dr-=2*k*coeff[k]*sinl(2*k*x);
        }
        R s=sn[i]=sinl(x),c=cs[i]=cosl(x);cot[i]=c/s;
        R H=r*r+square(a*c),D=1-Q*Q-a*a-square(r-1),mu=sqrtl(H*(D-dr*dr));
        R G=square(r*r+a*a)+D*square(a*s),om=-a*(2*r-Q*Q)/G;
        R m=mu/sqrtl(D),R0=s*sqrtl(G/H),z=sqrtl(D*H/G);
        auto diff=[&](R b,R d){
            R dh=2*(r*b-a*a*c*s*d),dd=2*(1-r)*b;
            R dg=4*(r*r+a*a)*r*b+a*a*s*(s*dd+2*D*c*d);
            R dz=Q*(b-r*dh/H)/H,dp=-a*s*(s*dz+2*c*d*Q*r/H);
            return array<R,5>{(dd/D+dh/H-dg/G)/2,(dg/G-dh/H)/2+d*c/s,
                               (-2*a*b-om*dg)/G,dz-om*dp,dp};
        };
        auto t=diff(dr,1),v=diff(-D/mu,-dr/mu);
        state[i]={logl(m),logl(R0/s),logl(z),v[0]+v[1],v[0],R0*v[2]/z,
                  R0*t[2]/(m*z),-t[4]/(m*R0),v[3]/z,-v[4]/R0,t[3]/(m*z)};
    }
}
// Coefficients from polynomial reproduction. Apply second derivatives
// directly to logarithms. Keep neighbouring differences small.
constexpr int D=5;
R d1[D+1],d2[D+1],noise[8];
vector<array<R,2*D+1>> matrix_;
void tables(){
    R f=1;
    for(int k=1;k<=D;k++){
        f*=-R(D+1-k)/(D+k);
        d1[k]=-f/(h*k); d2[k]=2*d1[k]/(h*k);
    }
    f=1;
    for(int k=1;k<=7;k++){f*=-R(8-k)/(7+k);noise[k]=-f*3432/16384;}
    matrix_.resize(n);
}
Vec mc,zc,cc;
void gradients(const Grid& u){
    mc.resize(n);zc.resize(n);cc.resize(n);
    for(int i=0;i<n;i++){
        Pt dd={};R zz=0,rr=0;
        for(int k=1;k<=D;k++){
            auto lo=reflected(u,i-k),hi=reflected(u,i+k);
            for(int j=0;j<NF;j++)dd[j]+=d1[k]*(hi[j]-lo[j]);
            zz+=d2[k]*((hi[Z]-u[i][Z])+(lo[Z]-u[i][Z]));
            rr+=d2[k]*((hi[C]-u[i][C])+(lo[C]-u[i][C]));
        }
        dx[i]=dd;
        mc[i]=cot[i]+dd[C]+dd[Z]-dd[M];
        zc[i]=zz+mc[i]*dd[Z];
        cc[i]=rr-1+mc[i]*dd[C]+cot[i]*(mc[i]-cot[i]);
    }
}
// Row-scaled elliptic equation, even ghosts and band elimination.
void elliptic(){
    for(int i=0;i<n;i++){
        auto &row=matrix_[i];row.fill(0);
        lap[i]=square(rad[i]);row[D]=pot[i]*lap[i];
        for(int k=1;k<=D;k++){
            row[D]+=2*d2[k];
            row[D+min(k,2*(n-i)-1-k)]-=d2[k]+d1[k]*mc[i];
            row[D+max(-k,k-2*i-1)]-=d2[k]-d1[k]*mc[i];
        }
    }
    for(int i=0;i<n;i++){
        auto &r=matrix_[i];
        R inv=1/r[D];
        lap[i]*=inv;
        for(int k=1;k<=D;k++)r[D+k]*=inv;
        for(int j=1;j<=D&&i+j<n;j++){
            auto &b=matrix_[i+j];R scale=b[D-j];
            lap[i+j]-=scale*lap[i];
            for(int k=1;k<=D;k++)b[D+k-j]-=scale*r[D+k];
        }
    }
    for(int i=n-1;i>=0;i--){
        for(int k=1;k<=D&&i+k<n;k++)lap[i]-=matrix_[i][D+k]*lap[i+k];
        if(!(lap[i]>0))throw runtime_error("lapse");
    }
}
struct Reading{
    R area=0,s2=0,ric=0,rho=0,tw=0,H=0,P=0,self=0,charge=0,spin=0,eq=0,peak=0,step=0;
    R poleT=0,equatorT=0;
};
Vec energy,shear;
// Cell integrals by degree-12 interpolation of the densities.
Vec cumulative(Vec v,int parity){
    static R weight[2][13]={};
    if(!weight[0][0]){
        for(int k=-6;k<=6;k++){
            R b[13]={1};int m=0;
            for(int j=-6;j<=6;j++)if(j!=k){
                m++;
                for(int a=m;a>=0;a--)b[a]=((a?b[a-1]:0)-j*b[a])/(k-j);
            }
            R t=1;
            for(int j=0;j<=12;j++){
                t/=2;weight[0][k+6]+=t*b[j]/(j+1)*(j%2?-1:1);
                if(j%2==0)weight[1][k+6]+=2*t*b[j]/(j+1);
            }
        }
    }
    Vec y(n+1);R sum=0;
    for(int i=0;i<n;i++){
        R part=0,full=0;
        for(int k=-6;k<=6;k++){
            int z=i+k;
            R a=z<0?-v[-1-z]:z<n?v[z]:parity*v[2*n-1-z];
            part+=a*weight[0][k+6];full+=a*weight[1][k+6];
        }
        y[i]=sum+part;sum+=full;
    }
    y[n]=sum;return y;
}
void conserved(Reading &o){
    Vec f(n),j(n),u(n);
    for(int i=0;i<n;i++){
        R da=h*lat[i]*rad[i];
        f[i]=da*state[i][F];u[i]=da*state[i][U];
        j[i]=-da*lat[i]*state[i][T]/4;
    }
    auto phi=cumulative(u,-1);
    for(int i=0;i<n;i++)j[i]+=phi[i]*f[i];
    o.charge=cumulative(f,1)[n];o.spin=cumulative(j,1)[n];
}
Reading field(const Grid& u,Grid& rhs,R phase,bool inspect){
    R x=pi*phase,k=-sinl(x)*cosl(x)/w,e=ec*square(sinl(x));
    gradients(u);
    energy.resize(n);shear.resize(n);
    for(int i=0;i<n;i++){
        auto &v=u[i];
        rad[i]=expl(v[M]);
        energy[i]=square(v[U])+square(v[A])+square(v[Y])+square(v[F]);
        shear[i]=square(v[L])+square(v[S])+square(v[L]-v[S])+square(v[T])/2;
        pot[i]=energy[i]+shear[i]+e/2;
    }
    elliptic();
    Reading o;
    R vmax=0,zmax=0,omax=0,phi=0,conj=0;
    for(int i=0;i<n;i++){
        R dn=0;
        for(int j=1;j<=D;j++)dn+=d1[j]*(lap[min(i+j,2*n-1-i-j)]-lap[max(i-j,j-1-i)]);
        const auto &g=dx[i]; const auto &v=u[i];
        R N=lap[i],im=1/rad[i],H=g[Z]*im,J=(g[C]+cot[i])*im,dn0=dn*im/N;
        R l=v[L],s=v[S],p=l-s,tt=v[T],bb=v[B],f=v[F],y=v[Y],b=v[U],a0=v[A];
        R V=k/3-l, P=k/3+p, axial=k/3+s, vp=cc[i]*im*im,vs=zc[i]*im*im;
        R stress=(bb*bb-tt*tt)/2+a0*a0+y*y-f*f-b*b;
        R drift=1/3.L-e*N/2;
        Pt &r=rhs[i];
        r[M]=N*V;r[C]=N*P;r[Z]=N*axial;
        r[L]=N*(vp+vs+(J+H)*dn0-k*l)+2*drift;
        r[S]=N*(vs+H*dn0-k*s+stress)+drift;
        r[T]=N*(im*g[B]+(dn0+2*J)*bb-(k+P-axial)*tt+4*(a0*f-b*y));
        r[B]=N*(im*g[T]+(dn0+H-J)*tt+(2*P-k)*bb);
        r[U]=N*(im*g[A]+(dn0+J)*a0+(axial-k)*b);
        r[F]=N*(im*g[Y]+(dn0+J)*y+(axial-k)*f);
        r[A]=N*(im*g[U]+(dn0+H)*b+(P-k)*a0+bb*y-tt*f);
        r[Y]=N*(im*g[F]+(dn0+H)*f+(P-k)*y+tt*b-bb*a0);
        vmax=max(vmax,N*(im/h+3*sqrtl(pot[i]+e+bb*bb)));
        if(!inspect)continue;
        R R0=lat[i]=sn[i]*expl(v[C]),dA=h*R0*rad[i],W=R0*expl(v[Z]);
        R Rp=-vp+bb*bb/2,Rs=-vs-bb*bb/2,Rv=Rp+Rs+2*H*J-bb*bb/2;
        R scalar=Rp+Rs+Rv,Rt=-(im*g[B]/2+J*bb);
        R sum=0,ab=0;
        for(R part:{-im*g[L],(V-P)*J,(V-axial)*H,-tt*bb/2,-2*a0*b,-2*y*f}){
            sum+=part;ab+=abs(part);
        }
        o.P=max(o.P,abs(sum));omax=max(omax,ab);
        o.H=max(o.H,abs(scalar+e-shear[i]-2*energy[i]));
        zmax=max(zmax,abs(scalar)+e+shear[i]+2*energy[i]);
        o.s2=max(o.s2,shear[i]);
        o.rho=max(o.rho,energy[i]);
        o.ric=max(o.ric,sqrtl(Rp*Rp+Rs*Rs+Rv*Rv+2*Rt*Rt));
        o.tw=max(o.tw,tt*tt/(2*shear[i]+4*energy[i]));
        o.charge+=dA*f; o.area+=dA;
        phi+=dA*b/2;o.spin+=dA*(phi*f-R0*tt/4);phi+=dA*b/2;
        o.eq=W;
    }
    if(inspect){
        for(int i=n-1;i>=0;i--){
            R W=lat[i]*expl(u[i][Z]),dv=h*rad[i]*W*(u[i][L]+2*k/3);
            conj+=dv/2;o.peak=max(o.peak,W+abs(conj));conj+=dv/2;
        }
        o.poleT=acosl(clamp(conj/o.peak,-1.L,1.L));
        o.equatorT=asinl(min(1.L,o.eq/o.peak));
        if(u[n-1][L]+2*k/3<0)o.equatorT=pi-o.equatorT;
        o.self=omax?o.P/omax:0;o.H/=zmax;o.P/=zmax;
    }
    o.step=pace*min(0.83L/(vmax+w),0.009L/(w+sqrtl(*max_element(lap.begin(),lap.end()))));
    return o;
}
// Rezoning by a smooth displacement. Choose a cosine series for the
// Jacobian and integrate it analytically. No implicit velocity from CFL.
vector<Vec> cosine,sine;
void move_points(){
    int modes=min(96,n/3);
    if(cosine.empty()){
        cosine.resize(modes,Vec(n));sine=cosine;
        for(int k=1;k<modes;k++)for(int i=0;i<n;i++){
            R t=2*k*h*(i+0.5L);
            cosine[k][i]=cosl(t);sine[k][i]=sinl(t)/(2*k);
        }
    }
    R len=0,ell=1/sqrtl(*max_element(pot.begin(),pot.end()));
    for(int i=0;i<n;i++){
        len+=rad[i]*h/2;
        R g=dx[i][C]+cot[i],b=lat[i]*g/rad[i];
        R s=square(rad[i])/lap[i],u=pot[i]+square(state[i][B])+square(g/rad[i]);
        R f=1+square(dx[i][Z])+square(g)*square((1-b*b)/(1+b*b))
          +square(rad[i]/hypotl(ell,len))+s/(6+s/900);
        for(int j=L;j<NF;j++)f+=square(dx[i][j])/u;
        monitor[i]=logl(f)/2;
        len+=rad[i]*h/2;
    }
    Vec delta(n),jac(n);
    for(int k=1;k<modes;k++){
        R low=0,high=0;
        for(int i=0;i<n;i++){
            low+=monitor[i]*cosine[k][i];high+=state[i][M]*cosine[k][i];
        }
        R smooth=1/(1+square(k*0.068L*spacing));
        R coeff=-2*(smooth*low+(1-smooth)*high)/n*expl(-square(square(1.8L*k/modes)));
        for(int i=0;i<n;i++){
            delta[i]+=coeff*sine[k][i];jac[i]+=coeff*cosine[k][i];
        }
    }
    R gain=0.32L;
    for(int i=0;i<n;i++)gain=min(gain,0.19L/(abs(jac[i])+abs(delta[i]*dx[i][M])+0.001L));
    Grid v(n);
    constexpr int p=8;
    for(int i=0;i<n;i++){
        R pos=R(i)+gain*delta[i]/h;
        int cell=lroundl(pos);
        R r=pos-cell;
        // Local cardinal interpolation on symmetric nodes
        for(int k=-p;k<=p;k++){
            R c=1;
            for(int j=-p;j<=p;j++)if(j!=k)c*=(r-j)/(k-j);
            Pt pt=reflected(state,cell+k);
            for(int j=0;j<NF;j++)v[i][j]+=c*pt[j];
        }
        v[i][M]+=log1pl(gain*jac[i]);
        v[i][C]+=logl(sinl((pos+0.5L)*h)/sn[i]);
    }
    state.swap(v);
}
void regularize(){
    Grid v(n);
    for(int i=0;i<n;i++){
        auto &a0=state[i];
        for(int k=1;k<=7;k++){
            auto l=reflected(state,i-k),r=reflected(state,i+k);
            for(int j=0;j<NF;j++)v[i][j]+=noise[k]*((l[j]-a0[j])+(r[j]-a0[j]));
        }
        for(int j=0;j<NF;j++)v[i][j]=a0[j]+0.3L*v[i][j];
    }
    state.swap(v);
    R cone=0,ax=0,bb=0;
    for(int i=0;i<8;i++){
        R c=1;
        for(int j=0;j<8;j++)if(i!=j)c*=square(j+0.5L)/((j-i)*(j+i+1));
        cone+=c*(state[i][M]-state[i][C]);
        ax+=c*(state[i][L]-state[i][S]/2);
        bb+=c*state[i][B];
    }
    for(int i=0;i<16;i++){
        R f=expl(-square((i+0.5L)/3));
        state[i][C]+=cone*f;state[i][L]-=ax*f;state[i][B]-=bb*f;
    }
}
int main(int argc,char** argv){
    if(argc<7)return 2;
    n=stoi(argv[1]);Q=stold(argv[2]);a=stold(argv[3]);ec=stold(argv[4]);
    pace=stold(argv[5]);R last=stold(argv[6]);
    h=pi/(2*n);w=sqrtl(2/(3*ec));
    initial();tables();
    Grid k1(n),k2(n),k3(n),k4(n),tmp(n),start,mid;
    R d=-2,elapsed=0,top=0,ric=0,light=0,low=1e99L,H=0,P=0,O=0,t1=0;
    R base=0,peak=0,ric1=0;
    int steps=0;
    Vec stops={-2,-1.5L,-1,-0.5L,-0.1L,-0.05L,-0.01L};
    int decades=ec==100 && Q>0.8L && last>0 ? 34:20;for(int i=3;i<=decades;i++)stops.push_back(-powl(10,-i));
    stops.push_back(0);
    for(int i=decades;i>0;i--)stops.push_back(powl(10,-i));
    for(R p:{0.4L,0.5L,0.6L,0.9L})stops.push_back(p);
    cout<<setprecision(14);
    bool early=argc>7 && stold(argv[7])>0; if(argc>7 && !early)spacing=-stold(argv[7]);
    if(early){
        stops.clear();R center=stold(argv[7]);
        for(int j=-5;j<=5;j++)stops.push_back(-2+(center+j*0.01L)*w/pi);
    }
    bool fourth=false;
    size_t count=stops.size();
    if(last>1) for(size_t j=4;j<count;j++)stops.push_back(stops[j]);
    for(size_t row=0;row<stops.size();row++){
        if(row==count){d=-0.1L;fourth=true;}
        R stop=stops[row];
        if(stop+(fourth?1:0)>last)break;
        Reading o;
        while(true){
            bool see=d>=0||d==stop||elapsed>0.065L*spacing;
            o=field(state,k1,d,see);
            if(d>=0){
                top=max(top,o.s2);ric=max(ric,o.ric);light=max(light,o.rho);low=min(low,o.area);
            }
            if(d>=0.4L&&d<=0.6L){
                H=max(o.H,H);P=max(o.P,P);O=max(o.self,O);t1=max(t1,o.s2);
            }
            if(d==stop)break;
            if(elapsed>0.065L*spacing && d<0.001L){move_points();elapsed=0;continue;}
            R dd=min(stop-d,o.step*w/pi),dt=dd*pi/w;
            if(!(dd>0&&d+dd>d))return 4;
            if(++steps>1000000){cerr<<"step budget reached"<<endl;return 5;}
            auto eval=[&](Grid& k,Grid& y,R f){
                for(int i=0;i<n;i++)for(int j=0;j<NF;j++)tmp[i][j]=state[i][j]+dt*f*k[i][j];
                field(tmp,y,d+f*dd,false);
            };
            eval(k1,k2,0.5L);eval(k2,k3,0.5L);eval(k3,k4,1);
            for(int i=0;i<n;i++)for(int j=0;j<NF;j++)
                state[i][j]+=dt*((k1[i][j]+k4[i][j])+2*(k2[i][j]+k3[i][j]))/6;
            regularize();
            elapsed+=dt*(w+sqrtl(*max_element(lap.begin(),lap.end())));
            d=(dd==stop-d?stop:d+dd);
        }
        if(early){
            Vec v(n);
            for(int i=0;i<n;i++)v[i]=lat[i]*rad[i]*h;
            R inner=1-sqrtl(1-Q*Q-a*a);
            cout<<"area "<<(d+2)*pi/w<<" "<<logl(cumulative(v,1)[n]/(a*a+inner*inner))<<" "<<o.H<<" "<<o.P<<endl;
            continue;
        }
        conserved(o);cout<<(fourth?"later ":"slice ")<<d<<" "<<steps<<" "<<o.s2<<" "<<o.ric<<" "<<o.rho<<" "<<o.tw<<" "<<o.area<<" "<<o.H<<" "<<o.P<<" "<<o.self<<" "<<o.charge<<" "<<o.spin<<" "<<o.poleT<<" "<<o.equatorT<<endl;
        if(fourth){if(d==0.5L)cout<<"axis "<<-state[0][L]/sqrtl(ec)<<" "<<(state[0][L]-state[0][S])/sqrtl(ec)<<" "<<state[0][S]/sqrtl(ec)<<endl;continue;}
        if(d==-0.1L)base=4*pi*o.area;
        if(abs(d-0.1L)<1e-15L)ric1=o.ric;
        if(d==0.4L)start=state;
        if(d==0.5L){mid=state;peak=o.tw;cout<<"ratio "<<o.ric/ric1<<endl;}
        if(d==0.6L){
            R good=0,total=0,err=0;
            R time=sqrtl(2/3.L)*logl(tanl(pi*0.3L)/tanl(pi*0.2L));
            for(int i=0;i<n;i++){
                R l=mid[i][L],s=mid[i][S],area=sn[i]*expl(mid[i][M]+mid[i][C]);
                array<R,3> rate={-l,l-s,s};R worst=0;
                if(!i)cout<<"rates";
                for(int j=0;j<3;j++){
                    R k=rate[j]/sqrtl(ec);
                    if(!i)cout<<" "<<k;
                    worst=max(worst,abs(state[i][j]-start[i][j]-time*k));
                }
                if(!i){
                    cout<<" growth";
                    for(int j=0;j<3;j++)cout<<" "<<expl(state[i][j]-start[i][j]);
                    cout<<endl;
                }
                err=max(err,worst);total+=area;if(worst<=0.02L)good+=area;
            }
            cout<<"fit "<<good/total<<" "<<err<<endl;
        }
        if(d==0.9L)cout<<"tests "<<t1/ec<<" "<<peak<<" "<<top/ec<<" "<<ric/ec<<" "<<light/ec<<" "<<4*pi*low<<" "<<base<<" "<<H<<" "<<P<<" "<<O<<endl;
        if(o.H>0.5L)return 3;
    }
}
