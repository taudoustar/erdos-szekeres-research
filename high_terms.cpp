// Independent verifier of the small paired bounds in 任意方向的高次项.md.
// C++17.  No input, files, or libraries beyond the C++ standard library.
// Unlike high_terms.py this stores every column of the upper set, keeps
// both orientations, uses every admissible budget p and optimizes backwards.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>

namespace {
constexpr int limit = 10;
using Scores = std::array<int, limit>;
using Key = std::uint64_t;
using Table = std::unordered_map<Key, Scores>;
int n;
Table memo;
std::uint64_t activeCount, tailCount;

int height(Key board, int x) {
    return int((board >> (4*x)) & 15);
}
void put(Key &board, int x, int y) {
    board |= Key(y) << (4*x);
}
Key transpose(Key a) {
    Key b = 0;
    int x = n+1;
    for (int y=0; y<=n; ++y) {
        while (x>0 && height(a, x-1)<=y) --x;
        put(b,y,x);
    }
    return b;
}
int level(Key a) {
    int x=0;
    while (x<=n && height(a,x)>n) ++x;
    if (x>n) throw std::logic_error("empty set of cuts");
    return x+height(a,n);
}
void update(Scores &best, const Scores &prev, int s, int p) {
    for (int t=1; t<n; ++t) {
        const int v=prev[t]+(p<n-t ? s : 0)+std::max(s-t,0);
        best[t]=std::max(best[t],v);
    }
}

Scores extension(Key board) {
    if (auto it=memo.find(board); it!=memo.end()) return it->second;
    Scores best{};
    const int old=level(board);
    for (Key a : {board, transpose(board)}) {
        for (int p=0; p<n; ++p) {
            // p bounds the rank of the first side.  We retain all candidate
            // cuts with this upper bound.  The best lower bound for the
            // second side is exactly height(a,p).
            const int q=height(a,p);
            for (int s=1; s<=p+1 && s+q<=n; ++s) {
                Key b=0;
                for (int x=0; x<=n; ++x)
                    put(b,x,x<s ? n+1 : height(a,std::min(x-1,p)));
                if (level(b)<=old) throw std::logic_error("non-increasing level");
                ++activeCount;
                update(best,extension(b),s,p);
            }
        }
    }
    memo.emplace(board,best);
    return best;
}

void check(int dimension) {
    n=dimension;
    memo.clear();
    activeCount=tailCount=0;
    Table tails;
    tails.emplace(Key(0),Scores{});
    Scores result{};
    for (int h=1; h<=n; ++h) {
        Table next;
        for (const auto &item : tails) {
            for (Key a : {item.first, transpose(item.first)}) {
                for (int s=1; s<=h; ++s) {
                    Key b=0;
                    for (int x=0; x<=n; ++x)
                        put(b,x,x<s ? h : height(a,x-1));
                    update(next[b],item.second,s,h-1);
                    ++tailCount;
                }
            }
        }
        tails.swap(next);
        for (const auto &item : tails) {
            Scores rest=extension(item.first);
            for (int t=1; t<n; ++t)
                result[t]=std::max(result[t],item.second[t]+rest[t]);
        }
    }
    std::cout<<"N="<<n<<" states="<<memo.size()<<" tail="<<tailCount
             <<" active="<<activeCount<<" maxima";
    for (int t=1; t<n; ++t) {
        std::cout<<" "<<result[t];
        if (result[t]!=(n-t)*(n-t+1))
            throw std::logic_error("paired bound failed");
    }
    std::cout<<std::endl;
}
}
int main() {
    for (int m=2; m<=limit; ++m) check(m);
}
