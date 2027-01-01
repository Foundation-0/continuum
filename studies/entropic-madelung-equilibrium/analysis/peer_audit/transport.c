/* Method of lines on u=x^3. State blocks r,m,log F,log p; first ray x=0.
   Arguments: subdivisions, wall type, beta, charge squared, tail power, gamma. */
#include <math.h>
#include <stddef.h>
void flow(int n,double s,double b,double q,double power,double gamma,
          double v,const double *y,double *out,double *obs){
    int d=n+1;
    double source[201],integral[201],radial[201],logw[201];
    double loglum=gamma>0? log(.05)-gamma*v : -power*log(v);
    for(int i=0;i<d;i++){
        double x=(double)i/n,r=y[i],m=y[d+i],r2=r*r;
        double h=(2*m-q/r)/(r2*r),t=b*h;
        if(s==0) logw[i]=-t;
        else if(s>0) logw[i]=-s*log1p(t);
        else logw[i]=(1/s-1)*log1p(pow(t,-s));
        double F=exp(y[2*d+i]);
        radial[i]=2*(1+F)/r+exp(logw[i])*(q/(r2*r)-3*h*r);
        source[i]=3*x*x*radial[i]*exp(y[3*d+i]-y[2*d+i]);
    }
    integral[0]=0;
    for(int i=0;i<n;i+=2){
        double h=1./(12*n),a=source[i],c=source[i+1],e=source[i+2];
        integral[i+1]=integral[i]+h*(5*a+8*c-e);
        integral[i+2]=integral[i]+4*h*(a+4*c+e);
    }
    for(int i=0;i<d;i++){
        double lna=y[2*d+i]-y[2*d]+integral[i];
        double rate=-0.5*radial[i]*exp(-lna);
        out[i]=-.5*exp(y[2*d]-integral[i]);
        out[d+i]=exp(loglum+lna);
        out[2*d+i]=rate+2*exp(logw[i]+loglum+integral[i]-y[2*d])/y[i];
        out[3*d+i]=rate;
        if(obs){
            obs[i]=logw[i];
            obs[d+i]=log(8.)+loglum+2*lna+logw[i]-2*log(y[i]);
            obs[2*d+i]=lna;
        }
    }
}
void advance(int n,double s,double b,double q,double power,double gamma,
             double start,double end,int count,double *y){
    int size=4*(n+1);
    double tmp[804],k[804],sum[804],dt=(end-start)/count;
    for(int j=0;j<count;j++){
        for(int z=0;z<4;z++){
            double fraction=z==0?0:z==3?1:.5;
            for(int i=0;i<size;i++) tmp[i]=z==0?y[i]:y[i]+fraction*dt*k[i];
            flow(n,s,b,q,power,gamma,start+(j+fraction)*dt,tmp,k,NULL);
            for(int i=0;i<size;i++) sum[i]=(z==0?0:sum[i])+(z==1||z==2?2:1)*k[i];
        }
        for(int i=0;i<size;i++) y[i]+=dt*sum[i]/6;
    }
}
