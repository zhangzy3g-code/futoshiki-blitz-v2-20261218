# Futoshiki: bitmask domains, queue propagation (singleton peer removal +
# inequality bound trimming), hidden singles on dirty units, MRV branching
# with inequality-degree tie-break and inequality-direction value ordering.
import os, sys

_cache = {}

def _struct(n):
    s = _cache.get(n)
    if s is None:
        nn = n * n
        peers = []
        for i in range(nn):
            r, c = divmod(i, n)
            peers.append(tuple([r * n + j for j in range(n) if j != c] +
                               [j * n + c for j in range(n) if j != r]))
        units = [tuple(r * n + c for c in range(n)) for r in range(n)] + \
                [tuple(r * n + c for r in range(n)) for c in range(n)]
        s = (peers, units)
        _cache[n] = s
    return s

def solve_batch(data):
    nums = list(map(int, data.split()))
    pos = 1
    out = []
    for _ in range(nums[0]):
        n = nums[pos]; k = nums[pos + 1]; pos += 2
        nn = n * n
        giv = nums[pos:pos + nn]; pos += nn
        ineq = []
        for _ in range(k):
            ineq.append((nums[pos] * n + nums[pos + 1],
                         nums[pos + 2] * n + nums[pos + 3]))
            pos += 4
        sol = solve_one(n, giv, ineq)
        for r in range(n):
            out.append(" ".join(map(str, sol[r * n:(r + 1) * n])))
    return "\n".join(out) + "\n"

def solve_one(n, giv, ineq):
    nn = n * n
    full = (1 << (n + 1)) - 2
    dom = [full] * nn
    for i, v in enumerate(giv):
        if v:
            dom[i] = 1 << v
    peers, units = _struct(n)
    lt = [[] for _ in range(nn)]
    gt = [[] for _ in range(nn)]
    for a, b in ineq:
        lt[a].append(b)
        gt[b].append(a)
    deg = [len(lt[i]) + len(gt[i]) for i in range(nn)]

    def propagate(dom, stack):
        changed = list(stack)
        inq = bytearray(nn)
        for i in stack:
            inq[i] = 1
        while stack:
            i = stack.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return None
            if d & (d - 1) == 0:
                for p in peers[i]:
                    if dom[p] & d:
                        dom[p] &= ~d
                        if dom[p] == 0:
                            return None
                        changed.append(p)
                        if not inq[p]:
                            inq[p] = 1; stack.append(p)
            if lt[i]:
                lo = (d & -d).bit_length() - 1
                keep = ~((1 << (lo + 1)) - 1)
                for b in lt[i]:
                    nd = dom[b] & keep
                    if nd != dom[b]:
                        if nd == 0:
                            return None
                        dom[b] = nd
                        changed.append(b)
                        if not inq[b]:
                            inq[b] = 1; stack.append(b)
            if gt[i]:
                hi = d.bit_length() - 1
                keep = (1 << hi) - 1
                for a in gt[i]:
                    nd = dom[a] & keep
                    if nd != dom[a]:
                        if nd == 0:
                            return None
                        dom[a] = nd
                        changed.append(a)
                        if not inq[a]:
                            inq[a] = 1; stack.append(a)
        return changed

    def deduce(dom, unit_ids):
        changed = []
        for uid in unit_ids:
            unit = units[uid]
            once = 0; twice = 0
            for i in unit:
                d = dom[i]
                twice |= once & d
                once |= d
            if once != full:
                return None
            singles = once & ~twice
            if singles:
                for i in unit:
                    d = dom[i]
                    if d & singles and d & (d - 1):
                        nd = d & singles
                        if nd & (nd - 1) == 0:
                            dom[i] = nd
                            changed.append(i)
        return changed

    def settle(dom, stack):
        ch = propagate(dom, stack)
        if ch is None:
            return False
        dirty = set()
        for i in ch:
            r, c = divmod(i, n)
            dirty.add(r); dirty.add(n + c)
        while dirty:
            ch = deduce(dom, dirty)
            if ch is None:
                return False
            if not ch:
                return True
            ch = propagate(dom, ch)
            if ch is None:
                return False
            dirty = set()
            for i in ch:
                r, c = divmod(i, n)
                dirty.add(r); dirty.add(n + c)
        return True

    result = [None]

    def search(dom):
        best = -1; bestc = 99; bestdeg = -1
        for i in range(nn):
            c = dom[i].bit_count()
            if 1 < c < bestc or (c == bestc and deg[i] > bestdeg):
                if c < bestc:
                    bestc = c
                best = i; bestdeg = deg[i]
        if best < 0:
            result[0] = dom[:]
            return True
        d = dom[best]
        bits = []
        while d:
            bit = d & -d
            d ^= bit
            bits.append(bit)
        if len(gt[best]) > len(lt[best]):
            bits.reverse()
        for bit in bits:
            nd = dom[:]
            nd[best] = bit
            if settle(nd, [best]) and search(nd):
                return True
        return False

    if not settle(dom, list(range(nn))):
        raise ValueError("unsat")
    search(dom)
    return [d.bit_length() - 1 for d in result[0]]

if __name__ == "__main__":
    if os.path.isdir("/input"):
        names = os.listdir("/input")
        name = names[0]
        with open(os.path.join("/input", name), "rb") as f:
            data = f.read()
        out = solve_batch(data)
        os.makedirs("/output", exist_ok=True)
        base = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
        with open(os.path.join("/output", base), "w") as f:
            f.write(out)
    else:
        sys.stdout.write(solve_batch(sys.stdin.buffer.read()))
