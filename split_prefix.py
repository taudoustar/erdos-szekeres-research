"""Check the prefix construction and level counts in 共用终点的前缀码.md.
Python 3.9+. A plus sign marks a red triple, a minus sign a blue triple.
The triple order is itertools.combinations(range(n), 3). Chain lengths count edges.
"""
import argparse
import itertools
import math
import random

def word_from_marks(a, b, f, h):
    """Return the unique word whose r-th path visits the prescribed point."""
    assert len(f) == len(h) == a and b >= a+1
    assert all(a <= x and y >= 1 and x+y <= b for x,y in zip(f,h))
    assert list(f) == sorted(f) and list(h) == sorted(h,reverse=True)
    positions = []
    for r in range(a,0,-1):
        x,y = f[r-1],h[r-1]
        t = x+y
        unseen = sum(p >= t for p in positions)
        p = x+r-a+unseen
        assert r <= p < t and (not positions or p < positions[-1])
        positions.append(p)
    ones = set(positions)
    W = ''.join('1' if p in ones else '0' for p in range(1,b))
    assert W.count('1') == a
    # Re-read the bits directly to avoid assuming formula (5) in the check.
    for r,(x,y) in enumerate(zip(f,h),1):
        assert checkpoint(W,r,x+y)==(x,y)
    assert checkpoint(W,a+1,b) == (b,0)
    return W

def checkpoint(W,r,t):
    assert 1 <= t <= len(W)+1 and r >= 1
    seen = 0
    y = 0
    for bit in W[:t-1]:
        if bit=='1':
            seen+=1
            if seen==r:
                y=1
        elif seen>=r:
            y+=1
    return t-y,y

def choose(n,k):
    return math.comb(n,k) if 0 <= k <= n else 0

def encode(n, signs, brute=False):
    assert n >= 1 and len(signs)==math.comb(n,3) and set(signs) <= {'+','-'}
    vertices=range(n)
    red={triple: s=='+' for triple,s in zip(itertools.combinations(vertices,3),signs)}
    edges=list(itertools.combinations(vertices,2))
    a=[0]*n
    z=[0]*n
    I={}
    D={}
    for i,j in edges:
        I[i,j]=1+max([0]+[I[g,i] for g in range(i) if red[g,i,j]])
        D[i,j]=1+max([0]+[D[g,i] for g in range(i) if not red[g,i,j]])
        a[j]=max(a[j],I[i,j])
        z[j]=max(z[j],D[i,j])
    K=max([1]+[x+y for x,y in zip(a,z)])
    # Backwards DP. R[i,j] counts edges after i,j plus the other colour
    # ending rank at the final vertex of the continued monochromatic chain.
    both=[]
    for colour,rank,opp in [(False,D,a),(True,I,z)]:
        R={}
        score=[1]*n
        for i,j in reversed(edges):
            R[i,j]=max([opp[j]]+[1+R[j,k] for k in range(j+1,n) if red[i,j,k]==colour])
            v=rank[i,j]+R[i,j]
            score[i]=max(score[i],v)
            score[j]=max(score[j],v)
        if not colour:
            blue=R
        both.append(score)
    b=both[0]
    s=list(map(max,zip(*both)))
    assert max(s)==K and max(b)==K
    words=[]
    for v in vertices:
        f=[]; h=[]
        for r in range(1,a[v]+1):
            h.append(max(D[i,v] for i in range(v) if I[i,v]>=r))
            f.append(max([a[v]]+[1+blue[v,k] for k in range(v+1,n) if I[v,k]<=r]))
        words.append(word_from_marks(a[v],b[v],f,h))
    for i,j in edges:
        assert not words[i].startswith(words[j]) and not words[j].startswith(words[i])
    # The parity partition shortens one incoming rank simultaneously at all
    # noninitial vertices. Use a fresh DP on each part.
    pivot=[max([0]+[min(2*I[h,v]-1,2*D[h,v]) for h in range(v)]) for v in vertices]
    for colour in (0,1):
        # Even parts lose red. Odd parts lose blue.
        part=[i for i in vertices if pivot[i]%2==colour]
        T={}
        for i,j in itertools.combinations(part,2):
            T[i,j]=1+max([0]+[T[h,i] for h in part if h<i and red[h,i,j]!=(colour==1)])
        for j in part:
            if j:
                short=max([0]+[T[i,j] for i in part if i<j])
                assert short < (a[j] if not colour else z[j])
    if brute:
        # Independent reference: enumerate the two families of subsequences.
        sub=[[],[]]
        for l in range(1,n+1):
            for path in itertools.combinations(vertices,l):
                colours={red[path[g:g+3]] for g in range(l-2)}
                for c in (0,1):
                    if 1-c not in colours:
                        sub[c].append(path)
        A=[[max(len(P)-1 for P in sub[c] if P[-1]==v) for v in vertices] for c in (0,1)]
        assert A == [z,a]
        brute_score=[[1]*n for _ in range(2)]
        for c in (0,1):
            for path in sub[c]:
                value=len(path)-1+A[1-c][path[-1]]
                for i in path:
                    brute_score[c][i]=max(brute_score[c][i],value)
        assert brute_score==both
    for L in range(K):
        w1=sum(choose(K-s[v],L-a[v]) for v in vertices)
        w2=sum(choose(K-b[v],L-a[v]) for v in vertices)
        assert w1<=w2<=choose(K-1,L)
    return K,a,b,s,words

def check_marks(bound):
    count=0
    for b in range(1,bound+1):
        for a in range(b):
            for f in itertools.combinations_with_replacement(range(a,b),a):
                for l in itertools.combinations_with_replacement(range(1,b-a+1),a):
                    h=l[::-1]
                    if all(x+y<=b for x,y in zip(f,h)):
                        word_from_marks(a,b,f,h)
                        count+=1
    return count

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exhaustive',type=int,default=5)
    parser.add_argument('--random',type=int,default=500)
    parser.add_argument('--marks',type=int,default=10)
    opts=parser.parse_args()
    y=[4,0,4,9,2,3,3]
    signs=''
    for i,j,k in itertools.combinations(range(len(y)),3):
        cross=(j-i)*(y[k]-y[i])-(k-i)*(y[j]-y[i])
        assert cross!=0
        signs+='+' if cross>0 else '-'
    K,a,b,s,_=encode(7,signs,True)
    t=encode(7,signs.translate(str.maketrans('+-','-+')),True)[2]
    totals=[sum(choose(K-min(x,z),L-r) for x,z,r in zip(b,t,a)) for L in range(K)]
    assert totals==[1,1,3,5,1]
    print('Mixed-side obstruction',signs,'red rank',a,'blue marked',b,'red marked',t,'totals',totals)
    # The seven-vertex example in the source paper's discussion of doubling.
    r=encode(7,'-+-+--++++--+-+-++++--++-++++----+-',True)
    print('K, a, b, s, words',*r)
    ex=0
    for n in range(1,opts.exhaustive+1):
        for w in itertools.product('+-',repeat=math.comb(n,3)):
            encode(n,w,brute=n<=6)
            ex+=1
    rng=random.Random(773192)
    for j in range(opts.random):
        n=rng.randint(6,12) if j%2 else rng.randint(7,27)
        encode(n,rng.choices('+-',k=math.comb(n,3)),brute=n<=11)
    print('Verified',ex,'exhaustive colourings,',opts.random,'random colourings and',
          check_marks(opts.marks),'systems of marks.')

if __name__=='__main__':
    main()

