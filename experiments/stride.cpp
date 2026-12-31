// Every restricted growth string exactly once, incl. rotations with distinct origins.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
using I = std::int64_t;
constexpr int cap = 14;
struct Record {
    I best = -1, wins = 0;
    std::string first;
    void add(I v, int n, const int* x) {
        if (best < 0 || v < best) {
            best = v;
            first.clear();
            for(int j=0;j<n;++j) first+=char('a'+x[j]);
            wins=0;
        }
        if(v==best) ++wins;
    }
    void print(I den) const {
        if(best<0) { std::cout<<"null"; return; }
        I g=std::gcd(best,den);
        std::cout<<"["<<best/g<<","<<den/g<<","<<wins<<",\""<<first<<"\"]";
    }
};
struct Row {
    I size=0;
    Record all, positive, balanced;
};
struct Search {
    int n, x[cap]{}, m[cap]{}, c[cap][cap]{};
    I unit=1, value[cap+1][cap+1][cap+1]{};
    Row rows[cap+1]{};
    void leaf(int k) {
        // Each occurrence of edge i->j contributes c(i,j)/(m_i*m_j).
        ++c[x[n-1]][0];
        I loss=k*unit;
        int b=x[n-1];
        for(int a=0;a<n;++a) {
            int y=x[a];
            loss-=value[m[b]][m[y]][c[b][y]];
            b=y;
        }
        --c[x[n-1]][0];
        assert(loss>=0);
        auto &r=rows[k];++r.size;
        r.all.add(loss,n,x);
        if(loss>0) {
            r.positive.add(loss,n,x);
            if(n%k==0 && std::all_of(m,m+k,[&](int j){return j==n/k;})) r.balanced.add(loss,n,x);
        }
    }
    void visit(int j,int k) {
        if(j==n) { leaf(k);return; }
        const int prev=x[j-1];
        for(int a=0;a<=k;++a) {
            x[j]=a;++m[a];++c[prev][a];
            visit(j+1,k+(a==k));
            --c[prev][a];--m[a];
        }
    }
    void run(int length) {
        n=length;
        for(int i=1;i<=n;++i)unit=std::lcm<I>(unit,i);
        unit*=unit;
        for(int i=1;i<=n;++i)for(int j=1;j<=n;++j)for(int h=1;h<=std::min(i,j);++h)
            value[i][j][h]=unit/(i*j)*h;
        m[0]=1;visit(1,1);
        for(int k=1;k<=n;++k) {
            auto&r=rows[k];
            std::cout<<"{\"n\":"<<n<<",\"k\":"<<k<<",\"codes\":"<<r.size<<",\"best\":";
            r.all.print(unit);std::cout<<",\"positive\":";
            r.positive.print(unit);std::cout<<",\"balanced\":";
            r.balanced.print(unit);std::cout<<"}\n";
        }
        std::cout.flush();
    }
};
int main() {
    for(int n=1;n<=cap;++n){ Search s{};s.run(n); }
}
