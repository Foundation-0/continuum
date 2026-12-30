// minimal fixed-precision MPFR value type (224 bits = 67 decimal digits)
#include <mpfr.h>
struct R{mpfr_t v;
 R(){mpfr_init2(v,224);mpfr_set_zero(v,1);} R(const R&o){mpfr_init2(v,224);mpfr_set(v,o.v,MPFR_RNDN);} R(R&&o)noexcept{v[0]=o.v[0];o.v[0]._mpfr_d=0;}
 R(double d){mpfr_init2(v,224);mpfr_set_d(v,d,MPFR_RNDN);} R(int d){mpfr_init2(v,224);mpfr_set_si(v,d,MPFR_RNDN);} R(bool d):R((int)d){}
 ~R(){if(v[0]._mpfr_d)mpfr_clear(v);} R&operator=(const R&o){if(!v[0]._mpfr_d)mpfr_init2(v,224);mpfr_set(v,o.v,MPFR_RNDN);return*this;} R&operator=(R&&o)noexcept{std::swap(v[0],o.v[0]);return*this;}
 explicit operator double()const{return mpfr_get_d(v,MPFR_RNDN);}
 R&operator+=(const R&o){mpfr_add(v,v,o.v,MPFR_RNDN);return*this;} R&operator-=(const R&o){mpfr_sub(v,v,o.v,MPFR_RNDN);return*this;}
 R&operator*=(const R&o){mpfr_mul(v,v,o.v,MPFR_RNDN);return*this;} R&operator/=(const R&o){mpfr_div(v,v,o.v,MPFR_RNDN);return*this;}
 R operator-()const{R r(*this);mpfr_neg(r.v,r.v,MPFR_RNDN);return r;}};
inline R operator+(R a,const R&b){a+=b;return a;} inline R operator-(R a,const R&b){a-=b;return a;} inline R operator*(R a,const R&b){a*=b;return a;} inline R operator/(R a,const R&b){a/=b;return a;}
#define CMP(op,f) inline bool operator op(const R&a,const R&b){return f(a.v,b.v)!=0;}
CMP(<,mpfr_less_p) CMP(>,mpfr_greater_p) CMP(<=,mpfr_lessequal_p) CMP(>=,mpfr_greaterequal_p) CMP(==,mpfr_equal_p)
inline bool operator!=(const R&a,const R&b){return !(a==b);}
#define FN(N,f) static R N(R x){f(x.v,x.v,MPFR_RNDN);return x;}
FN(Exp,mpfr_exp) FN(Log,mpfr_log) FN(Sin,mpfr_sin) FN(Sqrt,mpfr_sqrt) FN(Tanh,mpfr_tanh) FN(Abs,mpfr_abs) FN(Tan,mpfr_tan)
static bool Fin(const R&x){return mpfr_number_p(x.v);} static R Pow(R a,int k){R o(1);for(int i=0;i<k;i++)o*=a;return o;}
static R rd(const char*s){R r;mpfr_set_str(r.v,s,10,MPFR_RNDN);return r;}
