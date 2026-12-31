// Draws of all links of D4 with colour, for tools/filled_waves.py (src/HadronAction/FilledWaves.lean). The weight is that of the triangles, with n sets of
// readers, and time and place are alike. The links are written after some rounds of smoothing, in which each link takes a part of the triangles beside it.
//   g++ -O3 -march=native -ffast-math -std=c++17 -o /tmp/filled_waves tools/filled_waves.cpp; /tmp/filled_waves 6 8 2.3 10 1 3 /tmp/links.bin
//   (places along an axis of space, ticks, n, draws, seed, rounds of smoothing, file)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <complex>
#include <vector>
#include <random>
#include <chrono>
#include <cstring>
#include <array>
using namespace std; typedef complex<double> C; struct M{C a[9];};
static inline M mul(const M&x,const M&y){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++)r.a[3*i+j]=x.a[3*i]*y.a[j]+x.a[3*i+1]*y.a[3+j]+x.a[3*i+2]*y.a[6+j];return r;}
static inline M dag(const M&x){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++)r.a[3*i+j]=conj(x.a[3*j+i]);return r;}
static inline void add(M&x,const M&y){for(int i=0;i<9;i++)x.a[i]+=y.a[i];}
static inline double retr(const M&x,const M&y){double t=0;for(int i=0;i<3;i++)for(int k=0;k<3;k++)t+=real(x.a[3*i+k]*y.a[3*k+i]);return t;}
mt19937_64 rng; double U01(){return uniform_real_distribution<double>(0,1)(rng);}
int L,T0;int V; int R[24][4]; int pos[24],sgn[24]; vector<int> nb; // nb[24*x+r]
vector<M> U; // 12*V
static inline M lk(int x,int r){return sgn[r]>0?U[12*x+pos[r]]:dag(U[12*nb[24*x+r]+pos[r]]);}
static M one(){M m;for(int i=0;i<9;i++)m.a[i]=(i%4==0);return m;}
void unit(M&u){ // gram schmidt
  double n=0;for(int i=0;i<3;i++)n+=norm(u.a[i]);n=1/sqrt(n);for(int i=0;i<3;i++)u.a[i]*=n;
  C d=0;for(int i=0;i<3;i++)d+=conj(u.a[i])*u.a[3+i];for(int i=0;i<3;i++)u.a[3+i]-=d*u.a[i];
  n=0;for(int i=0;i<3;i++)n+=norm(u.a[3+i]);n=1/sqrt(n);for(int i=0;i<3;i++)u.a[3+i]*=n;
  u.a[6]=conj(u.a[1]*u.a[5]-u.a[2]*u.a[4]);u.a[7]=conj(u.a[2]*u.a[3]-u.a[0]*u.a[5]);u.a[8]=conj(u.a[0]*u.a[4]-u.a[1]*u.a[3]);}
int S2[3][2]={{0,1},{0,2},{1,2}};
void su2(M&u,const M&St,double w,bool over){ // maximise w Re tr(u St)
  for(int s=0;s<3;s++){int p=S2[s][0],q=S2[s][1];M W=mul(u,St);
    C a=W.a[3*p+p],b=W.a[3*p+q],c=W.a[3*q+p],d=W.a[3*q+q];
    // project to quaternion: k*v, v=[[x,y],[-y*,x*]]
    C x=.5*(a+conj(d)),y=.5*(b-conj(c));double k=sqrt(norm(x)+norm(y));if(k<1e-14)continue;x/=k;y/=k;
    C g0,g1; // g=[[g0,g1],[-g1*,g0*]]
    if(over){ // g = (v^+)^2
      C x2=conj(x),y2=-y; g0=x2*x2-y2*conj(y2);g1=x2*y2+y2*conj(x2);}
    else{ double be=2*w*k; double a0; // weight sqrt(1-a0^2) exp(be a0)
      if(be>1.5){for(;;){double r1=1-U01(),r2=U01(),r3=1-U01(),r4=U01();double cc=cos(2*M_PI*r2);double dl=-(log(r1)+cc*cc*log(r3))/be; if(r4*r4<=1-dl/2){a0=1-dl;break;}}}
      else{double e=exp(-2*be);for(;;){a0=1+log(e+(1-e)*(1-U01()))/be;if(be<1e-9)a0=2*U01()-1; if(U01()<=sqrt(max(0.,1-a0*a0)))break;}}
      double r=sqrt(max(0.,1-a0*a0)),ct=2*U01()-1,ph=2*M_PI*U01(),st=sqrt(1-ct*ct);
      C h0(a0,r*ct),h1(r*st*sin(ph),r*st*cos(ph)); // h
      C x2=conj(x),y2=-y; // v^+ = [[x*,-y],[y*,x]]
      g0=h0*x2-h1*conj(y2);g1=h0*y2+h1*conj(x2);}
    for(int j=0;j<3;j++){C A=u.a[3*p+j],B=u.a[3*q+j];u.a[3*p+j]=g0*A+g1*B;u.a[3*q+j]=-conj(g1)*A+conj(g0)*B;}
  }unit(u);}
int rid(int*v){for(int i=0;i<24;i++)if(!memcmp(R[i],v,16))return i;return -1;}
int ap[24][8][2];
int main(int c,char**v){L=atoi(v[1]);T0=atoi(v[2]);double n=atof(v[3]);int num=atoi(v[4]);rng.seed(atoi(v[5]));int nsm=atoi(v[6]);double w=n/2;int E[4]={T0,L,L,L};
  int k=0;for(int a=-1;a<2;a++)for(int b=-1;b<2;b++)for(int d=-1;d<2;d++)for(int e=-1;e<2;e++)if(a*a+b*b+d*d+e*e==2){int t[4]={a,b,d,e};memcpy(R[k++],t,16);}
  int np=0;for(int s=0;s<2;s++)for(int i=0;i<24;i++){int m[4];for(int j=0;j<4;j++)m[j]=-R[i][j];int o=rid(m);if(!s&&i>o)pos[i]=np++,sgn[i]=1;if(s&&i<o)pos[i]=pos[o],sgn[i]=-1;}
  vector<int> id(T0*L*L*L,-1);vector<array<int,4>>X;for(int a=0;a<T0;a++)for(int b=0;b<L;b++)for(int d=0;d<L;d++)for(int e=0;e<L;e++)if((a+b+d+e)%2==0){id[((a*L+b)*L+d)*L+e]=X.size();X.push_back({a,b,d,e});}V=X.size();nb.resize(24*V);
  for(int x=0;x<V;x++)for(int r=0;r<24;r++){int q=0;for(int j=0;j<4;j++)q=q*E[j]+(X[x][j]+R[r][j]+E[j])%E[j];nb[24*x+r]=id[q];}
  for(int r=0;r<24;r++){int m=0;for(int a=0;a<24;a++){int d=0;for(int j=0;j<4;j++)d+=R[a][j]*R[r][j];if(d==1){int t[4],u[4];for(int j=0;j<4;j++)t[j]=R[a][j]-R[r][j],u[j]=-R[a][j];ap[r][m][0]=rid(t);ap[r][m][1]=rid(u);m++;}}}
  U.assign(12*V,one());for(auto&u:U){for(int i=0;i<9;i++)u.a[i]=C(normal_distribution<double>()(rng),normal_distribution<double>()(rng));unit(u);}
  auto sweep=[&](bool ov){for(int r=0;r<24;r++)if(sgn[r]>0)for(int x=0;x<V;x++){M S;memset((void*)&S,0,sizeof S);int y=nb[24*x+r];for(int m=0;m<8;m++){int z=nb[24*y+ap[r][m][0]];add(S,mul(lk(y,ap[r][m][0]),lk(z,ap[r][m][1])));}su2(U[12*x+pos[r]],S,w,ov);}};
  FILE*f=fopen(v[7],"wb");
  for(int g=0;g<num;g++){for(int i=0;i<(g?60:400);i++){sweep(false);sweep(true);sweep(true);}
    vector<M> keep=U;for(int s=0;s<nsm;s++){vector<M>N=U;for(int r=0;r<24;r++)if(sgn[r]>0)for(int x=0;x<V;x++){M S;memset((void*)&S,0,sizeof S);int y=nb[24*x+r];for(int m=0;m<8;m++){int a=ap[r][m][0],b=ap[r][m][1];add(S,mul(lk(y,a),lk(nb[24*y+a],b)));}
      M D=dag(S);M u=U[12*x+pos[r]];for(int i=0;i<9;i++)u.a[i]=.4*u.a[i]+.075*D.a[i];M P=U[12*x+pos[r]],Q=dag(u);for(int it=0;it<4;it++)su2(P,Q,1e8,false);N[12*x+pos[r]]=P;}U=N;}
    for(int x=0;x<V;x++)for(int r=0;r<24;r++)if(sgn[r]>0){int q[7]={X[x][0],X[x][1],X[x][2],X[x][3],r,nb[24*x+r],x};fwrite(q,4,7,f);fwrite(U[12*x+pos[r]].a,16,9,f);}
    fflush(f);U=keep;}
  fclose(f);}
