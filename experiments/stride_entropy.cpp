// Compare exp(N H) with integer products. Each factor product is at most 14^14.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using I = std::int64_t;
using Wide = __int128;
constexpr int maximum = 14;
struct Profile {
    I num=0, den=0, total=0;
    std::map<I,I> square;
    void add(I a,I b,I risk) {
        ++total;
        Wide cmp=Wide(a)*den-Wide(b)*num;
        if (den&&cmp>0) return;
        if (!den||cmp<0) {num=a;den=b;square.clear();}
        ++square[risk];
    }
};
struct Experiment {
    int n=0, code[maximum]{};
    int mass[maximum]{}, count[maximum][maximum]{};
    I unit=0, scale[maximum+1][maximum+1]{};
    Profile best[maximum+1];
    void observe(int k) {
        I a=1,b=1,err=0;
        // Reconstruct the transition counts independently from this completed word.
        for (int p=0;p<n;++p) {
            int i=code[p], j=code[p+1==n ? 0 : p+1];
            ++mass[i];
            ++count[i][j];
        }
        for (int p=0;p<n;++p) {
            int i=code[p], j=code[p+1==n ? 0 : p+1];
            assert(count[i][j]&&mass[j]&&mass[i]);
            a*=mass[i]; b*=count[i][j];
            err+=(mass[i]-count[i][j])*scale[mass[i]][mass[j]];
        }
        assert(a>=b&&b>0);
        best[k].add(a,b,err);
        for (int p=0;p<n;++p) {
            int i=code[p], j=code[p+1==n ? 0 : p+1];
            mass[i]=0;
            count[i][j]=0;
        }
    }
    void grow(int pos,int labels) {
        if(pos==n){observe(labels);return;}
        for(int i=labels;i>=0;--i) {
            code[pos]=i;
            grow(pos+1,std::max(labels,i+1));
        }
    }
    void search(int length) {
        n=length;
        I l=1;
        for(int i=1;i<=n;++i)l=std::lcm<I>(l,i);
        unit=l*l;
        for(int i=1;i<=n;++i)for(int j=1;j<=n;++j)scale[i][j]=unit/(i*j);
        grow(0,0);
        for(int k=1;k<=n;++k) {
            auto &r=best[k];
            I g=std::gcd(r.num,r.den);
            std::cout<<"{\"n\":"<<n<<",\"k\":"<<k<<",\"codes\":"<<r.total
                <<",\"opt\":["<<r.num/g<<","<<r.den/g<<"],\"risks\":[";
            bool comma=false;
            for(auto [s,count0]:r.square) {
                I h=std::gcd(s,unit);
                if(comma)std::cout<<",";
                std::cout<<"["<<s/h<<","<<unit/h<<","<<count0<<"]";
                comma=true;
            }
            std::cout<<"]}\n";
        }
        std::cout.flush();
    }
};
int main(){for(int n=1;n<=maximum;++n){Experiment task{};task.search(n);}}
