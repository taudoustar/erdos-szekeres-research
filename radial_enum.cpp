// Enumerate signed words with maximum half-turn LIS at most r <= 4.
// C++17. Compile with -O2. No external libraries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Word = std::array<int, 16>;
using Counts = std::array<std::uint64_t, 16>;

// The new largest letter can only end an increasing subsequence.
// The new smallest can only start one. In both cases the remaining
// letters must be drawn from the same half-turn, immediately after -k.
bool can_insert(const Word& w, int n, int pos, int sign, int r) {
    Word tails{};
    int len = 0;
    for (int j = pos; j < pos + n; ++j) {
        const int v = -sign * (j < n ? w[j] : -w[j-n]);
        int i = int(std::lower_bound(tails.begin(), tails.begin()+len, v) - tails.begin());
        tails[i] = v;
        if (i == len && ++len == r) return false;
    }
    return true;
}

void enumerate(const Word& w, int n, int r, Counts& count) {
    if (n >= int(w.size())-1) throw std::runtime_error("buffer exhausted");
    ++count[n];
    for (int pos = 1; pos <= n; ++pos) {
        for (int sign : {-1, 1}) {
            if (!can_insert(w, n, pos, sign, r)) continue;
            Word next{};
            std::copy_n(w.begin(), pos, next.begin());
            next[pos] = sign * (n+1);
            std::copy(w.begin()+pos, w.begin()+n, next.begin()+pos+1);
            enumerate(next, n+1, r, count);
        }
    }
}
}

int main() {
    for (int r = 2; r <= 4; ++r) {
        Counts count{};
        // Rotate to put -1 first. Reflect if necessary to put -2
        // in this half-turn. No bounds from the theorem used for pruning.
        enumerate(Word{-1,-2}, 2, r, count);
        std::cout << "r=" << r << "\n";
        for (int i = 2; i < int(count.size()); ++i)
            if (count[i]) std::cout << " N=" << i << " count=" << count[i] << "\n";
        const int best = r*(r+1)/2;
        const std::uint64_t expected = r == 2 ? 2 : (r == 3 ? 256 : 1700352);
        if (count[best] != expected || count[best+1] != 0) return 1;
    }
}
