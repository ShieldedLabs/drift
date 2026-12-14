"""Exact one-stage calculations for FoldingPlan.typ. Python 3.10+, standard library.
Run with no arguments. No access to the network, Lean, or either source project.
List caps and punctured decoding thresholds are inputs, not conclusions.
"""
from fractions import Fraction as R
from functools import lru_cache
from math import comb, isqrt
from itertools import product

Q = 1 << 128
CASES = [414, 256, 414, 546, 768, 957, 1024, 1111, 1280, 1534, 1725,
         2000, 2288, 2904, 3072]
# Reference values from Codex/list-folding-budget.py --pinned and --policies.
CARRY = [75, 64, 75, 86, 104, 119, 124, 134, 145, 165, 180, 204, 227, 275, 289]
RETIRE = [78, 66, 78, 88, 106, 121, 126, 136, 148, 168, 183, 206, 228, 278, 291]
GROUPS = [74, 64, 74, 85, 104, 119, 124, 133, 144, 164, 179, 204, 227, 274, 289]


def stage(bits, price, B, depth=4, exit_dim=14):
    """One nonempty fresh batch per fold. Rigid policies only vary the entry count.
    Compare to arbitrary partial promotions, persistent until the end of the stage.
    price is the reciprocal tag probability. N = 128 * price.
    """
    B = R(B)
    M = exit_dim + depth
    assert 6 <= B < price - 1 and 2 * depth <= 32 and 0 < exit_dim < M < Q
    profile = [bits] * (depth + 1) if isinstance(bits, int) else bits
    assert len(profile) == depth + 1
    lists = [1 << x for x in profile]
    u0 = 1
    while 32 * Q * comb(lists[0], 2) * M**u0 > Q**u0:
        u0 += 1

    @lru_cache(None)
    def cap(i, groups):
        # Same-scalar pairs across all scalar prefixes. Only one final floor.
        pairs = R(Q**i * comb(lists[i], 2))
        for u in groups:
            pairs *= min(1, 32 * Q * R(M - i, Q)**u)
        c = int(pairs)
        k = min(Q * lists[i], Q + c, (Q + isqrt(Q**2 + 8 * Q * c)) // 2)
        return c, k

    @lru_cache(None)
    def credit(i, groups, fresh):
        k = cap(i, groups)[1]
        return 128 * k**3 * R(M - i, Q)**fresh / (3 * B * (B - 1))

    def raw(i, survivors, mix):
        return (B + (R(cap(i, survivors)[1], Q) if mix else 0)) / price

    @lru_cache(None)
    def smallest(i, groups, promote=False):
        reserve = R(1 + 2 * (depth - i), 32) if promote else 0
        z = 1
        while credit(i, groups, z) + reserve > 1:
            z += 1
        return z

    def strict(mode):
        # No cap on extra entry probes. Stop when even one fresh point
        # at every fold cannot improve the current number of fields.
        best = None
        u = u0
        while best is None or (depth + 1) * u + 2 * depth <= best[0]:
            if all(raw(i, (u,), True) <= 1 for i in range(1, depth)):
                z = tuple(smallest(i, (u,)) for i in range(1, depth + 1))
                if mode == "uniform":
                    z = (max(z),) * depth
                if mode == "interior" and depth > 1:
                    z = (max(z[:-1]),) * (depth - 1) + z[-1:]
                plan = ((depth + 1) * u + 2 * sum(z), u, z)
                best = min(best or plan, plan)
            u += 1
        return best

    def promote_search(bound):
        # A retained point costs at least one additional slope per later fold.
        # Enumerate every number of survivors that can strictly beat the incumbent.
        best = bound
        def visit(i, groups, cost, trace):
            nonlocal best
            live, later = sum(groups), depth - i
            cost += live
            if i == depth:
                z = smallest(i, groups)
                if cost + 2*z < best[0]:
                    best = (cost + 2*z, groups[0], trace + ((z, 0),))
                return
            keep = 0
            while cost + 2*max(1, keep) + later*(live + keep + 2) < best[0]:
                nxt = groups + ((keep,) if keep else ())
                z = max(keep, smallest(i, groups, keep > 0))
                if raw(i, nxt, z > keep) <= 1:
                    visit(i+1, nxt, cost + 2*z, trace + ((z, keep),))
                keep += 1
        u = u0
        while (depth + 1)*u + 2*depth < best[0]:
            visit(1, (u,), u, ())
            u += 1
        return best

    def second_only():
        # A fixed rival to entry-only. Promote the entire second batch.
        assert depth == 4
        best, u = None, u0
        while best is None or 5*u + 8 <= best[0]:
            if raw(1, (u,), True) <= 1:
                a = smallest(1, (u,))
                b = smallest(2, (u,), True)
                while best is None or 5*u + 2*a + 4*b + 4 <= best[0]:
                    if raw(3, (u,b), True) <= 1:
                        c, d = (smallest(i, (u,b)) for i in (3,4))
                        plan = (5*u + 2*(a+2*b+c+d), u, (a,b,c,d))
                        best = min(best or plan, plan)
                    b += 1
            u += 1
        return best

    free = strict("variable")
    best = promote_search((free[0], free[1], tuple((z, 0) for z in free[2])))
    fixed = strict("interior")
    uniform = strict("uniform")
    def details(plan):
        _, u, counts = plan
        return [(*cap(i, (u,)), credit(i, (u,), z), raw(i, (u,), i < depth))
                for i, z in enumerate(counts, 1)]
    return best, free, fixed, uniform, details(fixed), second_only() if depth==4 else None


def column_work(plan):
    """Leading cost in passes over the entry table using cached column summaries."""
    _, u, counts = plan
    return u + sum(R(z, 2**i) for i, z in enumerate(counts))


def terminal(n, f, width, t):
    """Worst conditional gain times q for t distinct positions, using width or twice width."""
    A = f + width
    x = min(n, A-1, max(f, t*(A+1)//(t+1)))
    return Q * R((A-x)*comb(x,t), width*comb(n,t)), x


def queries(n, f, w):
    for t in range(1, n+1):
        if terminal(n, f, w, t)[0] <= 1:
            return t
    raise ValueError("Even full inspection does not meet the bound")


def check_small():
    """Exhaust the line inequality for two tiny prime-field repetition codes.
    Translate the reference pair to (0,0). At a child scalar, an alternative
    line may hit this reference. Enumerate multisets since order is immaterial.
    """
    from itertools import combinations_with_replacement
    lines = crossings = failures = 0
    for p, n, f, w in [(5,4,1,2), (3,6,2,3)]:
        F = range(p)
        pairs = list(product(F, repeat=2))
        def at(u, v, r):
            return (u + r*(v-u)) % p
        def ramp(s, base):
            return min(w, max(0, s-base))
        for W in combinations_with_replacement([None]+pairs, n):
            t0 = W.count((0,0))
            if t0 <= f:
                continue
            scores = []
            for r in F:
                word = [at(*x,r) for x in W if x is not None]
                scores.append([ramp(word.count(h), t0 if h == 0 else f) for h in F])
            for u,v in pairs:
                old = ramp(W.count((u,v)), t0 if (u,v) == (0,0) else f)
                gain = sum(max(0, scores[r][at(u,v,r)] - old) for r in F)
                assert gain <= n-f
                lines += 1
                crossings += int(u != v)
    # For a punctured decoder, x-t0 is the number of extra positions.
    for n in range(2,20):
        for f in range(n):
            for w in range(1,n-f+1):
                for t in range(1,n+1):
                    assert terminal(n,f,2*w,t)[0] == max(
                        Q*R(max(0,2*w-max(0,x-f))*comb(x,t), 2*w*comb(n,t))
                        for x in range(n+1))
                for t0 in range(f+1,n+1):
                    for x in range(t0,n+1):
                        for dim in range(1,f+2):
                            if x-t0 > t0-dim:
                                assert 2*(x-t0) >= x-f
                                failures += 1
    print("Tiny checks: valid parent lines, nonreference crossings, decoder failure cases",
          lines, crossings, failures)


def main():
    assert __debug__, "Checks require Python without -O"
    print("log2 L | tag divisor | persistent promotions | entry-only | fixed interior | uniform | promote second | u | fresh counts")
    for j, bits in enumerate(CASES):
        price,B = (512,R(48129,95)) if j==0 else (2048,2045)
        best,free,fixed,uniform,trace,second = stage(bits,price,B)
        assert best[0] == CARRY[j] and fixed[0] == free[0] == RETIRE[j]
        assert second[0] == best[0] + int(j == 3)
        assert all(a <= 1 and b <= 1 for c,k,a,b in trace)
        print(bits,price,best[0],free[0],fixed[0],uniform[0],second[0],fixed[1],fixed[2],sep=" | ")
        if j==0:
            assert best[0]==75 and fixed==(78,10,(3,3,3,5))
            assert second == (75, 9, (3, 3, 3, 3)) and uniform == (79, 11, (3, 3, 3, 3))
            assert (column_work(fixed), column_work(second)) == (R(127,8), R(117,8))
            print("entry-only vs promote second, leading table passes",
                  float(column_work(fixed)), float(column_work(second)))
            print("probe bytes, with cubic and nonce bytes", fixed[0]*16, (fixed[0]+12)*16+8)
            print("best promotions (fields, u, (fresh, promoted) per fold)",best)
            for i,(c,k,a,b) in enumerate(trace,1):
                print("fold",i,"pair cap bits",c.bit_length(),"K/q",f"{float(R(k,Q)):.12g}",
                      "fresh",f"{float(a):.12g}","raw",f"{float(b):.12g}")
            assert R(trace[2][1],Q) <= 1+R(1,2**24)
            assert R(trace[3][1],Q*price) > 1
            assert (1-R(1,512))**65536 < R(1,2**184)
    for name,column in [("persistent",CARRY),("original flexible search",GROUPS)]:
        loss=[x-y for x,y in zip(RETIRE,column)]
        print("Extra fields vs",name, min(loss),max(loss), "sum",sum(loss))

    print("Other stage depths and list profiles")
    for b in (3,4,5,6):
        for bits,P,B in [(414,512,R(48129,95)), (1000,4096,4093)]:
            results = stage(bits,P,B,b)
            print(b,bits,[p[0] for p in results[:4]], results[1], results[2])
            if (b,bits)==(6,414):
                assert results[1] == (126,12,(4,3,3,3,3,5)) and results[2][0]==134
    # Explicit stress tests. A uniform cap at all widths does not follow from a scalar cap.
    for profile in [(828,414,414,414,414), (414,414,414,414,700), (800,800,600,500,400)]:
        results = stage(profile,512,R(48129,95))
        print(profile,[p[0] for p in results[:4]], results[2])

    print("Terminal screen. Ordinary vs centered reference recovery.")
    for n,D,w in [(65536,17408,95), (65536,17408,384),
                  (2**22,39334,2032), (2**22,39334,1016), (2**22,49677,2027)]:
        f = D-1
        t = queries(n,f,w)
        r = queries(n,f,2*w)
        print(n,D,w, "positions", t,r,
              "charge at old count",float(terminal(n,f,2*w,t)[0]),
              "charge at new count",float(terminal(n,f,2*w,r)[0]),
              "previous",float(terminal(n,f,2*w,r-1)[0]))
    assert queries(65536,17407,190)==67
    assert queries(2**22,39333,4064)==20 and queries(2**22,39333,2032)==19
    # Optional independent fair tag drawn jointly with positions on each new exit key.
    tagged = terminal(2**22,39333,4064,19)[0] / 2
    assert tagged <= 1
    print("19 positions with one fair tag bit, gain times q", float(tagged))
    for price,w in [(2048,2032), (3899,1066), (4096,1016)]:
        n, f = 2**22, 39333
        results = stage(1534,price,R(n-f,w))
        _,u,z = results[2]
        assert u==28 and z==(3,3,3,5)
        assert all(a <= 1 and b <= 1 for _,_,a,b in results[4])
        print("Larger case",price,w,"worst raw",float(max(row[3] for row in results[4])),
              "screen at 19",float(terminal(n,f,2*w,19)[0]))
    assert terminal(2**22,39333,2132,19)[0] <= 1 < terminal(2**22,39333,2134,19)[0]
    check_small()


if __name__ == "__main__":
    main()
