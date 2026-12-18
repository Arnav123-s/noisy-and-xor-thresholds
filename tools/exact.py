#!/usr/bin/env python3
"""Independent arithmetic. Standard library only. All inequalities use integers
or fractions. Decimals are used only to format interval endpoints."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb
from itertools import product
from pathlib import Path
import json
import re

LIB = Path(__file__).resolve().parents[1] / 'ParityNoise'


class FailedCheck(ValueError):
    pass


def check(ok, why):
    if not ok:
        raise FailedCheck(why)


def must_fail(test, why):
    try:
        test()
    except FailedCheck:
        return
    raise FailedCheck('ineffective mutation: ' + why)


def show(x, digits=26):
    with localcontext() as context:
        context.prec = digits
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def bisect(f, digits=85):
    # Fixed common denominator, with no rounded polynomial evaluations.
    lo, hi, d = 0, 10**digits, 10**digits
    check(f(Q(0)) < 0 < f(Q(1)), 'bracket')
    while hi - lo > 1:
        m = (lo+hi)//2
        if f(Q(m, d)) > 0:
            hi = m
        else:
            lo = m
    x, y = Q(lo, d), Q(hi, d)
    check(f(x) < 0 < f(y), 'strict signs at endpoints')
    return x, y


def log_bounds(x):
    # 2 atanh((x-1)/(x+1)). Tail after the last odd power bounded geometrically.
    check(x > 0, 'positive logarithm argument')
    if x < 1:
        a, b = log_bounds(1/x)
        return -b, -a
    z, n = (x-1)/(x+1), 45
    s = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return s, s + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def roots():
    r, rh = bisect(lambda z: (1+2*z)**2-7)
    t, th = bisect(lambda z: 5*z*(5*(1+z))**4-12**4)
    p, ph = 5*(1+t)/12, 5*(1+th)/12
    check(r > Q(2, 3) and rh < Q(823, 1000) and rh*64/63 < Q(837, 1000), 'R bounds')
    alpha = lambda u: Q(44,285)+Q(16,57)*(1+2*u)
    check(Q(897,1000) < alpha(r) < alpha(rh) < Q(898,1000), 'quartic coefficients')
    # Bound L using rational round-out first to keep the log series small.
    floor = lambda x: Q(int(x*10**14), 10**14)
    Llow = -log_bounds(floor(ph)+Q(1,10**14))[1]
    Lhigh = -log_bounds(floor(p))[0]
    check(Q(3249,10000) < Llow < Lhigh < Q(3252,10000), 'entropy scale')
    check(5*t*p**4 < 1 < 5*th*ph**4, 'derivative contact')
    check((1+t)/2-th*ph**5 < p < ph < (1+th)/2-t*p**5, 'fixed point')
    # At x=P^5 z and y=1-(z-1)/5, the difference t F(x)-F(P y)
    # divided by P is (6/5)(z-1)L + y log y - (z/5) log z.
    z = Q(99,100)
    y = 1-(z-1)/5
    gap = Q(6,5)*(z-1)*Lhigh + y*log_bounds(y)[0] - z*log_bounds(z)[1]/5
    check(gap > 0, 'bare entropy does not certify the critical inverter')
    check(Q(99,100)*Q(41,50) < r and Q(41,50) > th, 'failure of product criterion')
    must_fail(lambda: check(5*t*(5*(1+t))**4 > 12**4, 'inverted bracket'), 'critical sign')
    return {'R':show(r), 'beta':show((1-r)/2), 'T':show(t), 'tau_max':show((1-t)/2),
            'interval_width':'1e-85', 'bare_entropy_gap_lower':show(p*gap),
            'root_brackets':[[show(z,86) for z in pair] for pair in [(r,rh),(t,th)]]}


# Elements of Q(sqrt(7)), with exact comparison to zero.
class Quad:
    def __init__(self, a, b=0):
        self.a, self.b = (a.a, a.b) if isinstance(a, Quad) else (Q(a), Q(b))

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __add__(self, other):
        v = Quad(other)
        return Quad(self.a+v.a, self.b+v.b)

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-x)

    def __rsub__(self, x):
        return -self+x

    def __mul__(self, other):
        v = Quad(other)
        return Quad(self.a*v.a+7*self.b*v.b, self.a*v.b+self.b*v.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = Quad(other)
        return self*Quad(v.a, -v.b)*(1/(v.a**2-7*v.b**2))

    def __pow__(self, n):
        check(n >= 0, 'nonnegative exponent')
        return self*self**(n-1) if n else Quad(1)

    def zero(self):
        return self.a == self.b == 0

    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return not self.zero()
        if min(a,b) == 0 or max(a,b) <= 0:
            return False
        return (a*a > 7*b*b) == (a > 0)


def solve(table):
    # Square invertible matrix with last column a right-hand side.
    n = len(table)
    for k in range(n):
        t = table[k][k]
        table[k] = [e/t for e in table[k]]
        for i in range(n):
            if i != k:
                table[i] = [a-table[i][k]*b for a,b in zip(table[i],table[k])]
    return [v[-1] for v in table]


def diagonal():
    s = Quad(0,1)
    r, c, a = (s-1)/2, (s-2)/3, Q(44,285)+16*s/57
    W = lambda z: 1-a*z**2-z**4/5
    D = lambda z: W(r*(1+2*z-z*z)/2) - r*(1-z)*W(z)
    # Interpolate the residual as a degree-eight polynomial, then divide
    # twice by X+c. This does not use the quotient printed in Lean.
    h = solve([[Q(x)**j for j in range(9)]+[D(Quad(x))] for x in range(9)])
    for _ in range(2):
        v = [h[-1]]
        for u in reversed(h[1:-1]):
            v.append(u-c*v[-1])
        check((h[0]-c*v[-1]).zero(), 'nonzero critical remainder')
        h = v[::-1]
    def piece(lo, hi):
        # Convert power basis to Bernstein coefficients on [lo,hi].
        power = [sum(h[j]*comb(j,i)*lo**(j-i)*(hi-lo)**i for j in range(i,7))
                 for i in range(7)]
        return [sum(power[i]*Q(comb(k,i),comb(6,i)) for i in range(k+1)) for k in range(7)]
    for i in range(-8,8):
        check(all((v-Q(1,10)).positive() for v in piece(Q(i,8),Q(i+1,8))),
              'diagonal quotient <= 1/10')
    check((r*(1+c)-1).zero() and (r*(1-2*c-c*c)/2-c).zero(), 'contact location')
    return {'exact_linear_factors':2, 'quotient_degree':len(h)-1, 'bernstein_tests':112}


def box_value(name, x, y):
    u = Q(63,64)
    high = lambda z: 1-Q(897,1000)*z*z-z**4/5
    low = lambda z: 1-Q(898,1000)*z*z-z**4/5
    up = lambda z: high(u*z)/u
    if name == 'parity':
        return low(x*y)-y*high(u*x)-x*high(u*y)
    if name == 'positive':
        r, a, b, X, Y = Q(823,1000), x, y, up(x), up(y)
    elif name == 'mixed':
        r, a, b, X, Y = Q(823,1000), x, -y, up(x), high(y)
    else:
        r, a, b, X, Y = Q(837,1000), -x, -y, high(x), high(y)
    rho = 1+a+b-a*b
    val = low(r*rho/2)-r*((1-b)*X+(1-a)*Y)/2
    if name == 'mixed':
        val -= Q(19,100)*(y-Q(23,100))**2*(1-x/Q(21,25))**4
    if r == Q(837,1000):
        val += Q(9,100)*rho
    return val


def box_coeffs(name, left, right, bot, top):
    def interp(xs, lo, hi):
        return solve([[(z-lo)**k*(hi-z)**(4-k) for k in range(5)]+[v]
                      for z,v in xs])
    xs = [left+i*(right-left)/4 for i in range(5)]
    ys = [bot+i*(top-bot)/4 for i in range(5)]
    rows = [interp([(y,box_value(name,x,y)-Q(1,10000)) for y in ys],bot,top) for x in xs]
    return [v for row in zip(*(interp(list(zip(xs,col)),left,right) for col in zip(*rows))) for v in row]


def match_chart(got, expected):
    check(len(got)==25 and min(got)>0 and got==expected, 'chart coefficient mismatch')


def charts():
    w = Q(21,50)
    boxes = {k:(0,2*w,0,2*w) for k in ['mixed','positive','parity']}
    boxes.update(lower=(0,w,0,w),cross=(0,w,w,2*w),upper=(w,2*w,w,2*w))
    files = [(LIB/'Windows'/(name+'.lean')).read_text('utf8') for name in ('TiltedWindow','Phase')]
    out = {}
    for name, bounds in boxes.items():
        section = re.search(r'lemma '+name+r' \{x y : ℝ\}.*?\n +chart .*?\n(.*?)\n +/(\d+)', '\n'.join(files), re.S)
        check(section, 'missing certificate: '+name)
        coeff = []
        for row in section[1].splitlines():
            nums = re.search(r'((?:\d+ ){4}\d+)\)$',row)
            check(nums, 'malformed certificate')
            coeff.extend(Q(int(n),int(section[2])) for n in nums[1].split())
        independent = box_coeffs(name,*bounds)
        match_chart(coeff,independent)
        bad = coeff[:]
        bad[9] += Q(1,int(section[2]))
        must_fail(lambda: match_chart(bad,independent), name)
        out[name] = len(coeff)
    return out


def restoration():
    r, t = Q(99,100), Q(41,50)
    noisy_and = lambda x, y: (1-r)/2+r*x*y
    inv = lambda x: (1+t)/2-t*x
    step = lambda x: inv(noisy_and(x, noisy_and(x,x)))
    bias = Q(1)
    for _ in range(8):
        bias = (1-t)/2+t*bias
    cross = lambda x: inv(noisy_and(bias, noisy_and(x,1)))
    start = Q(5938,10000), Q(6943,10000)
    check(cross(Q(4,5)**2) <= start[0] < start[1] <= cross(Q(432,1000)), 'initial gap')
    source = (LIB/'Windows'/'Alternate.lean').read_text('utf8')
    lines = re.findall(r's\.twice \(v:=(\d+)/10000\) \(w:=(\d+)/10000\) '
                       r"\(v':=(\d+)/10000\) \(w':=(\d+)/10000\)",source)
    check(len(lines)==14, 'missing restoration')
    stages = [start]
    for a,b,c,d in lines:
        stages += [(Q(int(x),10000), Q(int(y),10000)) for x,y in ((a,b),(c,d))]
    def verify(stages):
        for (l,h),(ll,hh) in zip(stages,stages[1:]):
            check(0 <= step(h) <= ll < hh <= step(l) <= 1, 'restoring step')
    verify(stages)
    lo, hi = stages[-1]
    check(lo <= Q(432,1000) and hi >= Q(4,5) and 1-2*lo >= Q(1,8), 'restored band')
    must_fail(lambda:verify([start,(0,1)]),'false improvement')
    return dict(iterations=len(stages)-1, lower=str(lo), upper=str(hi))


def mass(bits, probabilities):
    p = Q(1)
    for b,q in zip(bits,probabilities):
        p *= q if b else 1-q
    return p


def truth():
    # True means bit 1, so the expected spin is one minus twice this mass.
    e, f = Q(1,8), Q(1,128)
    r, t = 1-2*e, 1-2*f
    count = 0
    for p,q in product([Q(0),e,f,Q(1,2),1-f,1-e,Q(1)], repeat=2):
        u,v = 1-2*p, 1-2*q
        for is_and in (False, True):
            prob = [p,q,e if is_and else f]
            mean = sum(mass((a,b,c),prob)*(-1)**(c ^ ((a & b) if is_and else (a ^ b)))
                       for a,b,c in product((0,1),repeat=3))
            expected = r*(1+u+v-u*v)/2 if is_and else t*u*v
            check(mean == expected,'truth-table transfer')
            count += 1
    for reuse in (True,False):
        mean = sum(mass((a,b),[e,e])*(-1)**(a ^ (a if reuse else b))
                   for a,b in product((0,1),repeat=2))
        check(mean == (1 if reuse else Q(9,16)), 'shared wire semantics')
    # Sum all fault patterns using an actual shared sample, with and without
    # a noisy two-use buffer. Interpolation covers the full degree-three law.
    patterns = 0
    for buffered in (False,True):
        slope = r*t*(1+2*t**(1+buffered))/2
        check(slope > 1,'gain at zero')
        for x in [Q(-1),Q(-1,4),Q(0),Q(1,3),Q(1)]:
            probs = [(1-x)/2]*3 + [f,f,e,f] + ([f] if buffered else [Q(0)])
            mu = Q(0)
            for bits in product((0,1),repeat=8):
                a,b,c,i,j,k,l,d = bits
                saved = a ^ d
                out = a ^ (((saved ^ b ^ i) & (saved ^ c ^ j)) ^ k) ^ l
                mu += mass(bits,probs)*(-1)**out
                patterns += 1
            check(mu == slope*x-r*t**3*x**3/2, 'majority law')
    z = (r*t*(1+2*t)/2-1)/2
    check(z == Q(1571,32768) and z <= t*z*z*(1+z)**66, 'round upper bound')
    return {'binary_gate_inputs':count,'amplifier_patterns':patterns,'margin':str(z)}


def exhaustion():
    # Two free input labels. Enumerate two noisy computations followed by
    # a third gate which can read either result (including repeated pins).
    # Compare full noise-pattern evaluation with conditional elimination.
    r, t = Q(3,4), Q(63,64)
    def evaluate(g,x,y):
        return (x & y) if g else (x ^ y)
    def alternatives(n):
        return product((0,1), range(n), range(n))
    def forward(pins, diagram):
        outcomes = {pins:Q(1)}
        for g,i,j in diagram:
            nxt = {}
            e = (1-(r if g else t))/2
            for v,p in outcomes.items():
                for b in (0,1):
                    nxt[v+(b,)] = p*((1-e) if b == evaluate(g,v[i],v[j]) else e)
            outcomes = nxt
        return sum(p*(-1)**v[-1] for v,p in outcomes.items())
    def formula(a,b,g):
        return r*(1+a+b-a*b)/2 if g else t*a*b
    def delayed(pins,diagram):
        refs = [sum((i==k)+(j==k) for _,i,j in diagram) for k in (2,3)]
        def go(v, step):
            g,i,j = diagram[step]
            m = formula(v[i],v[j],g)
            if step==2:
                return m
            if refs[step]>1:
                return ((1+m)*go(v+(1,),step+1)+(1-m)*go(v+(-1,),step+1))/2
            return go(v+(m,),step+1)
        return go(tuple((-1)**b for b in pins),0)
    n = 0
    for spec in product(alternatives(2),alternatives(3),alternatives(4)):
        for x in product((0,1), repeat=2):
            check(forward(x,spec)==delayed(x,spec), 'shared-only exposure')
            n += 1
    return {'ordered_three_gate_dags':n//4,'assignments':n}


def elementary_bounds():
    """Rational envelopes used in the entropy, finite-width and cost proofs."""
    B = Q(1,40)
    ll, lh = Q(3249,10000),Q(3252,10000)
    al, ah = B+2-6*lh, B+2-6*ll
    t0,t1 = Q(73398,100000),Q(734,1000)
    f = lambda x: 5*x*(5*(1+x))**4-12**4
    check(f(t0)<0<f(t1),'auxiliary root bound')
    log2, hi2 = log_bounds(Q(2))
    check(log2>Q('0.6931') and hi2<Q('0.6932'), 'log two')
    check(log_bounds(Q(6,5))[1]<Q('.1824'), 'log six fifths')
    check((1+t0)/2*(ll-(1+B)*Q('.1824'))>Q('.119'), 'output end of tile')
    check(((1-ah)*log2+ah*ll)/2>Q('.332'), 'half in tile')
    check((1-ah)*min(3*log2/8,-7*log_bounds(Q(7,8))[1]/8)>Q(1,12),'arc floor')
    for b,limit in [(Q('.232'),Q('.464')), (Q('.1'),Q('1.31'))]:
        check(-1-log_bounds(b)[0]<limit, 'tangent line')
    check(-Q('.05')*log_bounds(Q('.05'))[0]<Q('.15'), 'tiny input')
    check(log2/2-B*lh/2 > t1*Q('.464')+Q(1,10**6),'upper chord')
    for x in (Q(1,8),Q(1,4)):
        check(-x*log_bounds(x)[1] > Q('.17')+Q('.69')*x,'lower chord')
    for s in (Q(0),Q('.16')):
        q = (1-t1)/2+t0*s
        check(Q('.17')+(Q('.69')-B*lh)*q > t1*(Q('.2')+Q('1.11')*s)+Q(1,10**6),
              'same halves')
    check((1-t1)/2+t1*Q('.16')>Q('.25'),'chord range')
    check(Q('.664')-Q('.9')*t1>=Q('.003'),'opposite halves')
    check((t1-Q('.664'))**2 < 2*t1*Q('.0035'),'tiny mixed interval')
    check((1-ah)/2-(1+B)/10>=Q('.35'),'left near')
    check((1+B)*(Q(1,2)-Q(1,10))>=Q('.41') and
          ah+B+B*lh<Q('.109') and B*ll>Q('.00812'),'left next')
    check((1+B)/3-(1-al)/9>=Q('.23'),'right near')
    check((1-ah)/3-(1-al)/9>=Q('.20') and ah+B<Q('.101')
          and al*ll>Q('.0239'),'right previous')
    check(Q(1,1)/(2*Q('2.55'))-(1-al)/Q('6.9')-2*B>=Q('.01'),'right far')
    for a,b,c in [(Q('.41'),Q('.109'),Q('.00812')),(Q('.20'),Q('.101'),Q('.0239'))]:
        check(4*(a-Q('.001'))*c>b*b, 'strict quadratic discriminant')
    check(Q('.734')*Q('.15')+Q('.008') < Q('.119'), 'inverter reserve')
    check(Q('0.897')-Q(4,5)>Q('.09') and
          Q('0.897')+Q(6,5) > Q(5,4)*Q(16,15)**2,'correction at unequal input')
    # Scalar parity residual. Shift by 7/10 and check the exact expansion.
    def scalar(x):
        return Q('.097')*x*x+(1-Q('2.7')*x*x)*(1-x)**2
    z = Q('.7')
    affine = lambda v: scalar(z)-Q('.0106')*v
    for v in map(Q,range(5)):
        check(affine(v)+v*v*(Q('1.799')-Q('2.16')*v-Q('2.7')*v*v)==scalar(z+v),
              'quartic coefficient')
    for v in [-z,1-z]:
        check(affine(v)>Q('.01') and Q('1.799')-Q('2.16')*v-Q('2.7')*v*v>0,
              'quartic lower bound')
    tiny = Q(1,10**45)
    check(2*10**18 < 10**36*Q('.01')**2 and 1+2*10**36*tiny<2,
          'variance absorbs split correction')
    check(3*Q('.001')**2/2+Q('.001')**2/1000 < Q(1,20)**2/400,
          'finite shift paid outside the contact square')
    return {'entropy_envelopes':True,'surplus_cases':5,'quartic_shift':True,
            'split_absorption':True}


def observation_controls():
    """Selected ratios on both branches of binary observations.
    Stress test only. The proof in Lean has arbitrary positive masses."""
    cap = lambda z: min(Q(3),z)
    pieces = 0
    for p,q,r in product([Q(i,8) for i in range(1,8)],
                         [Q(i,8) for i in range(1,8)],
                         [Q(1,100),Q(1,2),Q(1),Q(299,100),Q(3),Q(301,100),Q(18),Q(1000)]):
        a,b = r*q/p,r*(1-q)/(1-p)
        check(p*a+(1-p)*b == r,'ratio expectation')
        check(p*cap(a)+(1-p)*cap(b) <= cap(r),'drift')
        for new in [a,b]:
            check(abs(cap(new)-cap(r)) <= 24*abs(p-q),'cap Lipschitz')
            pieces += 1
    return {'conditional_ratio_cases':pieces}

def fixed_wiring():
    """Independent controls for sampling, power estimates and the last readout."""
    def phi(d, x):
        return 1 + d*(2*d-x)/6

    def halve(x):
        # If 0 < x < 1, 1/x >= 1+(1-x). Bernoulli gives x^j <= 1/2.
        e = 1-x
        j = -(-e.denominator // e.numerator)
        check(0 < e < 1 and 1/x >= 1+e and j*e >= 1 and (j-1)*e < 1,
              'halving certificate')
        return j

    examples = []
    for margin in [Q(1), Q(1,2), Q(1,8), Q(1,1000)]:
        d = margin/4
        b, c, a = phi(d, 4*d), phi(d, 3*d), phi(d/3, d)
        check(0 < b < c < 1 and 2/c <= 4 and a == 1-d*d/54, 'scale relations')
        K = 9*halve(b/c)
        L = (2*K+10)*halve(a)
        # b^K/c^K <= 2^-9 and 2*(2/c)^K*a^L <= 2^(1+2K-(2K+10)).
        check(Q(1,2)**9 + Q(1,2)**(2*K+10-1-2*K) <= Q(1,64), 'moment shares')
        examples.append([str(margin), K, L])

    def mul(xs):
        u = Q(1)
        for a in xs:
            u *= a
        return u

    d = Q(1,8)
    rows = laws = costs = 0
    for m in range(1,5):
        for v in product((-1,1), repeat=m):
            mu = Q(sum(v),m)
            for y in (1,-1):
                for length in range(1,5):
                    seqs = product(range(m),repeat=length)
                    brute = sum(mul(phi(d/3, y*v[i]) for i in seq) for seq in seqs)
                    check(brute == (m*phi(d/3, y*mu))**length, 'sampling with replacement')
                    if y*mu >= d:
                        check(brute <= (m*(1-d*d/54))**length, 'sampling tail')
                    rows += 1
    usable = []
    for op in ('and','xor'):
        # These ideal votes check only the address calculation. They are
        # never counted as primitive gates of the noisy implementation.
        def act(x,y):
            return (x & y) if op == 'and' else (x ^ y)
        def vote(x, addresses):
            return int(sum(x[i] for i in addresses) >= 2)
        cube = list(product((0,1),repeat=3))
        patterns = list(product(range(3),repeat=3))
        good = 0
        for left,right in product(patterns,repeat=2):
            if all(act(vote(x,left),vote(y,right)) == act(int(sum(x)>=2),int(sum(y)>=2))
                   for x,y in product(cube,repeat=2)):
                good += 1
        check(good == 36,'address test')
        usable.append(good)
    for w in range(1,5):
        for mu in product([Q(-1),Q(-1,4),Q(0),Q(2,3),Q(1)],repeat=w):
            # Absorb the intended sign in the means. Enumerate outcomes
            # instead of using the factorization in the proof.
            total = missed = weighted = Q(0)
            for v in product((-1,1),repeat=w):
                mass = mul((1+s*t)/2 for s,t in zip(v,mu))
                total += mass
                weighted += mass * mul(phi(d,t) for t in v)
                if sum(v) < w*d:
                    missed += mass
            check(total == 1 and missed <= weighted == mul(phi(d,t) for t in mu),
                  'nonidentical conditional draws')
            laws += 1
    for w in range(1,1025):
        check(2**(2*(w+1)+2) <= 64**w, 'test count')
    for k in range(13):
        for n in range(1,min(2**k,128)+1):
            for M,c,l in [(1,1,0),(13,2,7),(97,0,1),(10**30,3**50,7**40)]:
                m = M*(min(k,n)+1)
                check(c*m*n+c*m*m+l <= (c*M+2*c*M*M+l+1)*n*(k+1), 'gate bill')
                costs += 1
    return dict(power_examples=examples, sampling_identities=rows,
                conditional_laws=laws, width_tests=1024, bills=costs,
                admissible_address_pairs_of_729=usable)


def main():
    print(json.dumps({'fixed_wiring':fixed_wiring(), 'envelopes':elementary_bounds(),'cap':observation_controls(),
                      'thresholds':roots(), 'diagonal':diagonal(), 'charts':charts(),
                      'restoration':restoration(), 'truth':truth(),'dags':exhaustion(),
                      'rejected_arithmetic_mutations':8}, indent=2, sort_keys=True))


if __name__=='__main__':
    main()
