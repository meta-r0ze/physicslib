// Hattori--Takesue local-gradient equations, exact arithmetic modulo 2^31-1.
// A length-L density is gauged by the de Bruijn tree that appends zero:
// tree-edge densities vanish; the remaining chords are independent coordinates.
// Its one-tick difference D on length L+2 words is a spatial gradient iff
// D(w) - J(source(w)) + J(target(w)) = 0. The tree fixes J recursively.
// Output is transformed to translation-reduced Walsh coordinates. Python
// verifies every lifted vector over Q and its independence modulo the prime.
// Thus modular rank is a lower bound and the verified Q basis the matching
// upper bound. No floating-point rank or physical energy assumption is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <utility>
#include <vector>
constexpr std::uint32_t prime=2147483647;
struct Entry { std::uint32_t col,val; };
using Row=std::vector<Entry>;
std::uint32_t mul(std::uint32_t a,std::uint32_t b) {
  std::uint64_t v=std::uint64_t(a)*b;
  v=(v&prime)+(v>>31); return v>=prime?v-prime:v;
}
std::uint32_t power(std::uint32_t a,std::uint32_t n) {
  std::uint32_t r=1;for(;n;n>>=1,a=mul(a,a))if(n&1)r=mul(r,a);return r;
}
std::uint32_t subtract(std::uint32_t a,std::uint32_t b) {return a>=b?a-b:prime-(b-a);}
int nativeSite(int s,int kind,int flip) {
  int f=s&1,b=(s>>1)&1,m=(s>>2)&1;
  if(f==b)return f+2*b+4*(m^(f?flip:0));
  int turn=(kind==0||kind==2)?m:kind==1?0:kind==3?!m:1;
  if(turn)std::swap(f,b);
  return f+2*b+4*(m^(kind!=0));
}
std::uint32_t normalize(std::uint32_t m){while(m&&!(m&7))m>>=3;return m;}
Row eliminate(const Row& a,const Row& b,std::uint32_t factor){
  Row out;out.reserve(a.size()+b.size());std::size_t i=0,j=0;
  while(i<a.size()||j<b.size()){
    std::uint32_t col,val;
    if(j==b.size()||(i<a.size()&&a[i].col<b[j].col)){col=a[i].col;val=a[i++].val;}
    else if(i==a.size()||b[j].col<a[i].col){col=b[j].col;auto v=mul(factor,b[j++].val);val=v?prime-v:0;}
    else{col=a[i].col;val=subtract(a[i++].val,mul(factor,b[j++].val));}
    if(val)out.push_back({col,val});
  }return out;
}
int main(int argc,char** argv){
  if(argc!=5)return 2;
  int kind=std::atoi(argv[1]),flip=std::atoi(argv[2]),radius=std::atoi(argv[3]);
  if(kind<0||kind>4||flip<0||flip>1||radius<0||radius>2)return 2;
  constexpr int expected[5][2][8]={{{0,1,2,3,4,6,5,7},{0,1,2,7,4,6,5,3}},{{0,5,6,3,4,1,2,7},{0,5,6,7,4,1,2,3}},{{0,5,6,3,4,2,1,7},{0,5,6,7,4,2,1,3}},{{0,6,5,3,4,1,2,7},{0,6,5,7,4,1,2,3}},{{0,6,5,3,4,2,1,7},{0,6,5,7,4,2,1,3}}};
  for(int k=0;k<5;++k)for(int b=0;b<2;++b)for(int t=0;t<8;++t)assert(nativeSite(t,k,b)==expected[k][b][t]);
  int length=2*radius+1;std::uint32_t size=1u<<(3*length),vertexCount=1u<<(3*(length+1));
  std::uint32_t cutoff=size/8,wordMask=size-1,vertexMask=vertexCount-1;
  std::vector<std::uint32_t> nodes{0};for(std::uint32_t w=cutoff;w<size;++w)if(w)nodes.push_back(w);
  std::vector<int> index(size,-1);for(std::size_t j=0;j<nodes.size();++j)index[nodes[j]]=j;
  std::array<int,8> local{};for(int s=0;s<8;++s)local[s]=nativeSite(s,kind,flip);
  auto differential=[&](std::uint32_t w){
    std::uint32_t after=0;
    for(int j=0;j<length;++j){
      auto left=local[(w>>(3*j))&7],center=local[(w>>(3*(j+1)))&7],right=local[(w>>(3*(j+2)))&7];
      after|=std::uint32_t((left&1)|(right&2)|(center&4))<<(3*j);
    }
    auto before=(w>>3)&wordMask;Row r;
    int a=index[after],b=index[before];
    if(a==b)return r;
    if(a>=0)r.push_back({std::uint32_t(a),1});if(b>=0)r.push_back({std::uint32_t(b),prime-1});
    std::sort(r.begin(),r.end(),[](auto a,auto b){return a.col<b.col;});return r;
  };
  std::vector<Row> flux(vertexCount);
  for(std::uint32_t v=1;v<vertexCount;++v)flux[v]=eliminate(differential(v),flux[v>>3],prime-1);
  std::vector<Row> equations;equations.reserve(1u<<(3*(length+2)));
  for(std::uint32_t w=vertexCount;w<(1u<<(3*(length+2)));++w){
    auto r=eliminate(differential(w),flux[w&vertexMask],1);r=eliminate(r,flux[w>>3],prime-1);
    if(!r.empty())equations.push_back(std::move(r));
  }
  flux.clear();flux.shrink_to_fit();std::cerr<<"equations "<<equations.size()<<'\n';
  std::vector<std::uint32_t> order,tail;
  for(std::uint32_t i=0;i<equations.size();++i)(equations[i].size()<=3?order:tail).push_back(i);
  std::mt19937 rng(43);std::shuffle(tail.begin(),tail.end(),rng);order.insert(order.end(),tail.begin(),tail.end());
  std::vector<Row> pivots(nodes.size());std::size_t rank=0,processed=0;
  for(auto id:order){
    Row row=std::move(equations[id]);
    while(!row.empty()){
      auto p=row.back().col;
      if(pivots[p].empty()){
        auto inv=power(row.back().val,prime-2);assert(mul(inv,row.back().val)==1);
        for(auto& t:row)t.val=mul(t.val,inv);pivots[p]=std::move(row);++rank;break;
      }
      row=eliminate(row,pivots[p],row.back().val);
    }
    if(++processed%65536==0)std::cerr<<"rank "<<rank<<" after "<<processed<<'\n';
    if(rank==nodes.size()-2)break;
  }
  equations.clear();equations.shrink_to_fit();std::vector<std::uint32_t> free;
  for(std::uint32_t j=0;j<nodes.size();++j)if(pivots[j].empty())free.push_back(j);
  std::ofstream out(argv[4]);if(!out)return 3;
  out<<"{\"coordinate\":\"indicator_chord\",\"prime\":"<<prime<<",\"variables\":"<<nodes.size()<<",\"rank\":"<<rank<<",\"basis_mod\":[";
  for(std::size_t j=0;j<free.size();++j){
    std::vector<std::uint32_t> v(nodes.size());v[free[j]]=1;
    for(std::size_t p=0;p<nodes.size();++p)if(!pivots[p].empty()){
      std::uint32_t total=0;for(auto t:pivots[p])if(t.col!=p)total=(std::uint64_t(total)+mul(t.val,v[t.col]))%prime;
      v[p]=total?prime-total:0;
    }
    std::vector<std::uint32_t> a(size);for(std::size_t i=0;i<v.size();++i)a[nodes[i]]=v[i];
    for(std::uint32_t step=1;step<size;step*=2)for(std::uint32_t start=0;start<size;start+=2*step)for(std::uint32_t k=0;k<step;++k){
      auto x=a[start+k],y=a[start+k+step];a[start+k]=(std::uint64_t(x)+y)%prime;a[start+k+step]=subtract(x,y);
    }
    std::unordered_map<std::uint32_t,std::uint32_t> canonical;
    for(std::uint32_t m=0;m<size;++m)if(a[m]){auto key=normalize(m);canonical[key]=(std::uint64_t(canonical[key])+a[m])%prime;}
    if(j)out<<',';out<<'{';bool first=true;
    for(auto [mask,value]:canonical)if(value){if(!first)out<<',';first=false;out<<'"'<<mask<<"\":"<<value;}
    out<<'}';
  }
  out<<"]}";std::cerr<<"rank "<<rank<<", nullity "<<free.size()<<'\n';
}
