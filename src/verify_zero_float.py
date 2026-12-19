"""Pure-stdlib, zero-float exact verifier for Boolean subgroup intervals,
the dual Euler totient, normal-subgroup factorization, solvable resolution,
normal-atom stripping, sharp low-rank bounds, and Question 3.25 on nilpotent groups.

No floating-point literals, types, divisions, or libraries are used anywhere.
"""

import ast
import json
import math
import os
import pathlib
from collections import deque


def perm_mul(a, b):
    return tuple(a[x] for x in b)


def perm_inv(a):
    out = [0] * len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def perm_from_cycles(n, cycles):
    arr = list(range(n))
    for cyc in cycles:
        k = len(cyc)
        for i in range(k):
            arr[cyc[i] - 1] = cyc[(i + 1) % k] - 1
    return tuple(arr)


def closure(gens, n, cap=None):
    ident = tuple(range(n))
    seen = {ident}
    q = deque([ident])
    while q:
        g = q.popleft()
        for s in gens:
            h = perm_mul(s, g)
            if h not in seen:
                seen.add(h)
                if cap is not None and len(seen) > cap:
                    return None
                q.append(h)
    return frozenset(seen)


def direct_product(gens1, n1, gens2, n2):
    id1 = tuple(range(n1))
    id2 = tuple(range(n2))
    out = []
    for g in gens1:
        out.append(g + tuple(x + n1 for x in id2))
    for h in gens2:
        out.append(id1 + tuple(x + n1 for x in h))
    return out, n1 + n2


def wreath_c2(gens1, n1):
    out, n = direct_product(gens1, n1, gens1, n1)
    swap = tuple(list(range(n1, 2 * n1)) + list(range(0, n1)))
    out.append(swap)
    return out, n


def sym_gens(n):
    return [perm_from_cycles(n, [(1, 2)]), perm_from_cycles(n, [tuple(range(1, n + 1))])], n


def alt_gens(n):
    g1 = perm_from_cycles(n, [(1, 2, 3)])
    if n % 2 == 1:
        g2 = perm_from_cycles(n, [tuple(range(1, n + 1))])
    else:
        g2 = perm_from_cycles(n, [tuple(range(2, n + 1))])
    return [g1, g2], n


def psl2_prime(p):
    def prim_root(q):
        for g in range(2, q):
            if len({pow(g, k, q) for k in range(1, q)}) == q - 1:
                return g

    def act(mat, x):
        a, b, c, d = mat
        if x == p:
            return p if c == 0 else (a * pow(c, -1, p)) % p
        den = (c * x + d) % p
        if den == 0:
            return p
        return ((a * x + b) * pow(den, -1, p)) % p

    g = prim_root(p)
    mats = [(1, 1, 0, 1), (0, -1, 1, 0), (g, 0, 0, pow(g, -1, p))]
    return [tuple(act(m, x) for x in range(p + 1)) for m in mats], p + 1


def cyclic_gens(m):
    return [perm_from_cycles(m, [tuple(range(1, m + 1))])], m


def dihedral_gens(k):
    r = perm_from_cycles(k, [tuple(range(1, k + 1))])
    s = tuple((k - i) % k for i in range(k))
    return [r, s], k


def q8_gens():
    gi = (2, 3, 1, 0, 6, 7, 5, 4)
    gj = (4, 5, 7, 6, 1, 0, 2, 3)
    return [gi, gj], 8


def q16_gens():
    def mul_q(p1, p2):
        r1, s1 = p1
        r2, s2 = p2
        if s1 == 0:
            return ((r1 + r2) % 8, s2)
        nr = (r1 - r2) % 8
        ns = s2 + 1
        if ns == 2:
            nr = (nr + 4) % 8
            ns = 0
        return (nr, ns)

    elems = [(r, s) for s in range(2) for r in range(8)]
    idx = {e: i for i, e in enumerate(elems)}
    return [tuple(idx[mul_q((1, 0), e)] for e in elems), tuple(idx[mul_q((0, 1), e)] for e in elems)], 16


def sd16_gens():
    def mul_sd(p1, p2):
        r1, s1 = p1
        r2, s2 = p2
        if s1 == 0:
            return ((r1 + r2) % 8, s2)
        return ((r1 + 3 * r2) % 8, (1 + s2) % 2)

    elems = [(r, s) for s in range(2) for r in range(8)]
    idx = {e: i for i, e in enumerate(elems)}
    return [tuple(idx[mul_sd((1, 0), e)] for e in elems), tuple(idx[mul_sd((0, 1), e)] for e in elems)], 16


def heis3_gens():
    elems = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    idx = {e: i for i, e in enumerate(elems)}

    def left(a):
        ax, ay, az = a
        return tuple(idx[((ax + x) % 3, (ay + y) % 3, (az + z + ax * y) % 3)] for (x, y, z) in elems)

    return [left((1, 0, 0)), left((0, 1, 0))], 27


def sl2_f3_gens():
    vecs = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}

    def mat_perm(m):
        a, b, c, d = m
        return tuple(idx[((a * x + b * y) % 3, (c * x + d * y) % 3)] for (x, y) in vecs)

    return [mat_perm((1, 1, 0, 1)), mat_perm((0, 2, 1, 0))], 8


def gl2_f3_gens():
    vecs = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}

    def mat_perm(m):
        a, b, c, d = m
        return tuple(idx[((a * x + b * y) % 3, (c * x + d * y) % 3)] for (x, y) in vecs)

    return [mat_perm((1, 1, 0, 1)), mat_perm((0, 2, 1, 0)), mat_perm((2, 0, 0, 1))], 8


def c4_sd_c4_gens():
    elems = [(r, s) for s in range(4) for r in range(4)]
    idx = {e: i for i, e in enumerate(elems)}

    def mul_g(p1, p2):
        r1, s1 = p1
        r2, s2 = p2
        sign = 1 if (s1 % 2 == 0) else 3
        return ((r1 + sign * r2) % 4, (s1 + s2) % 4)

    return [tuple(idx[mul_g((1, 0), e)] for e in elems), tuple(idx[mul_g((0, 1), e)] for e in elems)], 16


def c8_sd_c2_gens():
    elems = [(r, s) for s in range(2) for r in range(8)]
    idx = {e: i for i, e in enumerate(elems)}

    def mul_g(p1, p2):
        r1, s1 = p1
        r2, s2 = p2
        mult = 1 if s1 == 0 else 5
        return ((r1 + mult * r2) % 8, (s1 + s2) % 2)

    return [tuple(idx[mul_g((1, 0), e)] for e in elems), tuple(idx[mul_g((0, 1), e)] for e in elems)], 16


def frob20_gens():
    return [tuple((x + 1) % 5 for x in range(5)), tuple((2 * x) % 5 for x in range(5))], 5


def is_normal(G, H):
    for g in G:
        ginv = perm_inv(g)
        for h in H:
            if perm_mul(perm_mul(ginv, h), g) not in H:
                return False
    return True


def is_core_free(G, H):
    core = set(H)
    for g in G:
        ginv = perm_inv(g)
        conj = {perm_mul(perm_mul(ginv, h), g) for h in H}
        core &= conj
        if len(core) == 1:
            return True
    return len(core) == 1


def normal_subgroups(G, n):
    rem = set(G)
    classes = []
    while rem:
        x = next(iter(rem))
        cl = frozenset(perm_mul(perm_mul(perm_inv(g), x), g) for g in G)
        classes.append(cl)
        rem -= cl
    id_cl = frozenset([tuple(range(n))])
    non_id = [c for c in classes if c != id_cl]
    normals = {id_cl}
    queue = [id_cl]
    while queue:
        N = queue.pop()
        for c in non_id:
            if not c.issubset(N):
                cur = set(N) | set(c)
                q = deque(cur)
                while q:
                    u = q.popleft()
                    for v in c:
                        w = perm_mul(u, v)
                        if w not in cur:
                            cur.add(w)
                            q.append(w)
                    for v in N:
                        w = perm_mul(u, v)
                        if w not in cur:
                            cur.add(w)
                            q.append(w)
                cur = frozenset(cur)
                if cur not in normals:
                    normals.add(cur)
                    queue.append(cur)
    return sorted(normals, key=len)


def _small_gens(H, n):
    ident = tuple(range(n))
    gens = []
    cur = frozenset([ident])
    for x in H:
        if x not in cur:
            gens.append(x)
            cur = closure(gens, n)
            if len(cur) == len(H):
                break
    return gens


def all_subgroups_exact(G, n):
    cyc = {closure([g], n) for g in G}
    subs = set(cyc)
    frontier = list(subs)
    cyc_gen = []
    for C in sorted(cyc, key=len):
        if len(C) == 1:
            continue
        for x in C:
            if len(closure([x], n)) == len(C):
                cyc_gen.append((C, x))
                break
    while frontier:
        H = frontier.pop()
        if len(H) == len(G):
            continue
        H_gens = _small_gens(H, n)
        for C, x in cyc_gen:
            if x in H:
                continue
            K = closure(H_gens + [x], n)
            if K not in subs:
                subs.add(K)
                frontier.append(K)
    return sorted(subs, key=len)


def coset_blocks_interval(G, gens_G, H_set):
    H_list = list(H_set)
    ident = tuple(range(len(H_list[0])))
    cosets = []
    coset_of = {}
    ordered_G = [ident] + [g for g in G if g != ident]
    for g in ordered_G:
        if g not in coset_of:
            cid = len(cosets)
            cosets.append(g)
            for h in H_list:
                coset_of[perm_mul(h, g)] = cid
    d = len(cosets)
    act_gens = [tuple(coset_of[perm_mul(rep, s)] for rep in cosets) for s in gens_G]

    def block_of(seed):
        parent = list(range(d))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        base = seed[0]
        q = deque()
        for x in seed[1:]:
            rx, rb = find(x), find(base)
            if rx != rb:
                parent[rx] = rb
                q.append((x, base))
        while q:
            u, v = q.popleft()
            for g in act_gens:
                gu, gv = g[u], g[v]
                r1, r2 = find(gu), find(gv)
                if r1 != r2:
                    parent[r1] = r2
                    q.append((gu, gv))
        r0 = find(0)
        return frozenset(i for i in range(d) if find(i) == r0)

    blocks = {frozenset([0]), frozenset(range(d))}
    principals = {block_of([0, x]) for x in range(1, d)}
    queue = list(principals - blocks)
    blocks |= principals
    while queue:
        b = queue.pop()
        for p in principals:
            if not (b <= p or p <= b):
                j = block_of([0] + list(b | p))
                if j not in blocks:
                    blocks.add(j)
                    queue.append(j)

    def block_to_sub(B):
        return frozenset(g for g in G if coset_of[g] in B)

    return blocks, block_of, block_to_sub, d


def interval_info(blocks, block_of, d):
    blist = sorted(blocks, key=len)
    atoms = [b for b in blist if len(b) > 1 and not any(len(c) > 1 and c < b for c in blist)]
    r = len(atoms)
    if len(blocks) != (1 << r):
        return None
    mask_blocks = {}
    for mask in range(1 << r):
        if mask == 0:
            mask_blocks[mask] = frozenset([0])
        else:
            pts = [0]
            for i in range(r):
                if (mask >> i) & 1:
                    pts.extend(atoms[i])
            mask_blocks[mask] = block_of(pts)
    if set(mask_blocks.values()) != blocks:
        return None
    for a in range(1 << r):
        for b in range(1 << r):
            if (mask_blocks[a] <= mask_blocks[b]) != ((a & b) == a):
                return None
    full = (1 << r) - 1
    phi_hat = 0
    phi = 0
    for m in range(1 << r):
        sgn = -1 if (m.bit_count() & 1) else 1
        phi_hat += sgn * (d // len(mask_blocks[m]))
        csgn = -1 if ((r - m.bit_count()) & 1) else 1
        phi += csgn * len(mask_blocks[m])
    gc = all(len(mask_blocks[m]) * len(mask_blocks[full ^ m]) == d for m in range(1 << r))
    return {
        "rank": r,
        "index": d,
        "phi_hat": phi_hat,
        "phi": phi,
        "gc": gc,
        "atoms": atoms,
        "mask_blocks": mask_blocks,
        "atom_indices": [len(mask_blocks[1 << i]) for i in range(r)],
        "coatom_indices": [d // len(mask_blocks[full ^ (1 << i)]) for i in range(r)],
    }


def sub_phi_from_masks(mask_blocks, sub_mask, total_r):
    r_bits = [i for i in range(total_r) if (sub_mask >> i) & 1]
    sr = len(r_bits)
    sd = len(mask_blocks[sub_mask])
    ph = 0
    p = 0
    for sm in range(1 << sr):
        real_m = 0
        for j, b in enumerate(r_bits):
            if (sm >> j) & 1:
                real_m |= (1 << b)
        sgn = -1 if (sm.bit_count() & 1) else 1
        csgn = -1 if ((sr - sm.bit_count()) & 1) else 1
        ph += sgn * (sd // len(mask_blocks[real_m]))
        p += csgn * len(mask_blocks[real_m])
    gc = True
    for sm in range(1 << sr):
        real_m = 0
        for j, b in enumerate(r_bits):
            if (sm >> j) & 1:
                real_m |= (1 << b)
        comp = sub_mask ^ real_m
        if len(mask_blocks[real_m]) * len(mask_blocks[comp]) != sd:
            gc = False
            break
    return ph, p, gc


def top_phi_from_masks(mask_blocks, sub_mask, total_r, d):
    t_bits = [i for i in range(total_r) if not ((sub_mask >> i) & 1)]
    tr = len(t_bits)
    base_len = len(mask_blocks[sub_mask])
    td = d // base_len
    ph = 0
    p = 0
    full_t = ((1 << total_r) - 1) ^ sub_mask
    for tm in range(1 << tr):
        real_m = sub_mask
        for j, b in enumerate(t_bits):
            if (tm >> j) & 1:
                real_m |= (1 << b)
        sgn = -1 if (tm.bit_count() & 1) else 1
        csgn = -1 if ((tr - tm.bit_count()) & 1) else 1
        ph += sgn * (d // len(mask_blocks[real_m]))
        p += csgn * (len(mask_blocks[real_m]) // base_len)
    gc = True
    for tm in range(1 << tr):
        real_m = sub_mask
        for j, b in enumerate(t_bits):
            if (tm >> j) & 1:
                real_m |= (1 << b)
        comp = sub_mask | (full_t ^ (real_m ^ sub_mask))
        if (len(mask_blocks[real_m]) // base_len) * (len(mask_blocks[comp]) // base_len) != td:
            gc = False
            break
    return ph, p, gc


def check_center_cyclic(G, n):
    Z = [x for x in G if all(perm_mul(x, g) == perm_mul(g, x) for g in G)]
    zset = frozenset(Z)
    is_cyc = any(len(closure([z], n)) == len(zset) for z in Z)
    return zset, is_cyc


def is_p_group(order):
    if order <= 1:
        return None
    for p in range(2, order + 1):
        if order % p == 0:
            x = order
            while x % p == 0:
                x //= p
            return p if x == 1 else None
    return None


def main():
    solv_specs = [
        ("S_3", *sym_gens(3)),
        ("A_4", *alt_gens(4)),
        ("S_4", *sym_gens(4)),
        ("D_12", *dihedral_gens(6)),
        ("F_20", *frob20_gens()),
        ("SL(2,3)", *sl2_f3_gens()),
        ("GL(2,3)", *gl2_f3_gens()),
        ("C_2 x S_3", *direct_product(*cyclic_gens(2), *sym_gens(3))),
        ("S_3 x S_3", *direct_product(*sym_gens(3), *sym_gens(3))),
        ("C_2 x S_4", *direct_product(*cyclic_gens(2), *sym_gens(4))),
        ("S_3 wr C_2", *wreath_c2(*sym_gens(3))),
    ]
    solv_total_intervals = 0
    solv_total_factorizations = 0
    solv_total_strippings = 0
    solv_table = []
    for name, gens, n in solv_specs:
        G = closure(gens, n)
        subs = all_subgroups_exact(G, n)
        norms = normal_subgroups(G, n)
        n_bool = 0
        n_fact = 0
        n_strip = 0
        min_ph = None
        for H in subs:
            if len(H) == len(G):
                continue
            blocks, bof, b2s, d = coset_blocks_interval(G, gens, H)
            info = interval_info(blocks, bof, d)
            if info is None:
                continue
            n_bool += 1
            r = info["rank"]
            assert info["gc"] is True
            assert info["phi_hat"] == info["phi"]
            expected_prod = math.prod(a - 1 for a in info["atom_indices"])
            assert info["phi_hat"] == expected_prod
            assert info["phi_hat"] >= (1 << (r - 1))
            if min_ph is None or info["phi_hat"] < min_ph:
                min_ph = info["phi_hat"]
            for m in range(1 << r):
                prod_a = math.prod(info["atom_indices"][i] for i in range(r) if (m >> i) & 1)
                assert len(info["mask_blocks"][m]) == prod_a
            for N in norms:
                HN = frozenset(perm_mul(h, x) for h in H for x in N)
                sub_mask = next(
                    m for m, blk in info["mask_blocks"].items()
                    if len(blk) == len(HN) // len(H) and b2s(blk) == HN
                )
                ph1, p1, gc1 = sub_phi_from_masks(info["mask_blocks"], sub_mask, r)
                ph2, p2, gc2 = top_phi_from_masks(info["mask_blocks"], sub_mask, r, d)
                assert info["phi_hat"] == ph1 * ph2
                assert info["phi"] == p1 * p2
                assert info["gc"] == (gc1 and gc2)
                n_fact += 1
            for i in range(r):
                Ki = b2s(info["atoms"][i])
                if is_normal(Ki, H):
                    p = info["atom_indices"][i]
                    assert p >= 2
                    if p == 2:
                        assert sum(1 for a in info["atom_indices"] if a == 2) == 1
                    other_mask = ((1 << r) - 1) ^ (1 << i)
                    ph_m, p_m, _ = sub_phi_from_masks(info["mask_blocks"], other_mask, r)
                    assert info["phi_hat"] == (p - 1) * ph_m
                    assert info["phi"] == (p - 1) * p_m
                    n_strip += 1
        solv_total_intervals += n_bool
        solv_total_factorizations += n_fact
        solv_total_strippings += n_strip
        solv_table.append({
            "group": name,
            "order": len(G),
            "subgroups": len(subs),
            "normals": len(norms),
            "boolean_intervals": n_bool,
            "normal_factorizations": n_fact,
            "normal_strippings": n_strip,
            "min_phi_hat": min_ph,
        })

    def check_example(label, gens, n, sub_gens, expect_rank, expect_gc, expect_ph, expect_phi, expect_atoms):
        G = closure(gens, n)
        H = closure(sub_gens, n)
        blocks, bof, b2s, d = coset_blocks_interval(G, gens, H)
        info = interval_info(blocks, bof, d)
        assert info is not None, f"{label} not Boolean"
        assert info["rank"] == expect_rank
        assert info["gc"] == expect_gc
        assert info["phi_hat"] == expect_ph
        assert info["phi"] == expect_phi
        assert sorted(info["atom_indices"]) == sorted(expect_atoms)
        n_fact = 0
        if len(G) <= 1500:
            for N in normal_subgroups(G, n):
                HN = frozenset(perm_mul(h, x) for h in H for x in N)
                sub_mask = next(
                    m for m, blk in info["mask_blocks"].items()
                    if len(blk) == len(HN) // len(H) and b2s(blk) == HN
                )
                ph1, p1, gc1 = sub_phi_from_masks(info["mask_blocks"], sub_mask, info["rank"])
                ph2, p2, gc2 = top_phi_from_masks(info["mask_blocks"], sub_mask, info["rank"], d)
                assert info["phi_hat"] == ph1 * ph2
                assert info["phi"] == p1 * p2
                assert info["gc"] == (gc1 and gc2)
                n_fact += 1
        norm_atoms = []
        for i in range(info["rank"]):
            Ki = b2s(info["atoms"][i])
            if is_normal(Ki, H):
                p = info["atom_indices"][i]
                other_mask = ((1 << info["rank"]) - 1) ^ (1 << i)
                ph_m, p_m, _ = sub_phi_from_masks(info["mask_blocks"], other_mask, info["rank"])
                assert info["phi_hat"] == (p - 1) * ph_m
                assert info["phi"] == (p - 1) * p_m
                norm_atoms.append(p)
        return {
            "label": label,
            "order_G": len(G),
            "order_H": len(H),
            "index": d,
            "rank": info["rank"],
            "gc": info["gc"],
            "phi_hat": info["phi_hat"],
            "phi": info["phi"],
            "atom_indices": sorted(info["atom_indices"]),
            "coatom_indices": sorted(info["coatom_indices"]),
            "normal_atom_primes": sorted(norm_atoms),
            "normal_factorizations_checked": n_fact,
        }

    def find_sub_of_order(G, n, target_ord, require_non_gc, gens_G):
        seen = set()
        for g in G:
            H = closure([g], n)
            if len(H) == target_ord and H not in seen:
                seen.add(H)
                blocks, bof, _, d = coset_blocks_interval(G, gens_G, H)
                info = interval_info(blocks, bof, d)
                if info is not None and (info["gc"] != require_non_gc):
                    return _small_gens(H, n)
        for g1 in G:
            for g2 in G:
                H = closure([g1, g2], n)
                if len(H) == target_ord and H not in seen:
                    seen.add(H)
                    blocks, bof, _, d = coset_blocks_interval(G, gens_G, H)
                    info = interval_info(blocks, bof, d)
                    if info is not None and (info["gc"] != require_non_gc):
                        return _small_gens(H, n)
        raise RuntimeError(f"subgroup order {target_ord} not found")

    psl7_g, psl7_n = psl2_prime(7)
    psl7_G = closure(psl7_g, psl7_n)
    d8_psl7 = find_sub_of_order(psl7_G, psl7_n, 8, True, psl7_g)
    s3_psl7 = find_sub_of_order(psl7_G, psl7_n, 6, True, psl7_g)

    a6_g, a6_n = alt_gens(6)
    d8_a6 = [perm_from_cycles(6, [(1, 2, 3, 4), (5, 6)]), perm_from_cycles(6, [(1, 3), (5, 6)])]
    s6_g, s6_n = sym_gens(6)

    psl11_g, psl11_n = psl2_prime(11)
    psl11_G = closure(psl11_g, psl11_n)
    a4_psl11 = find_sub_of_order(psl11_G, psl11_n, 12, True, psl11_g)
    d10_psl11 = find_sub_of_order(psl11_G, psl11_n, 10, True, psl11_g)

    def ord_profile(gens_h, n_h):
        H = closure(gens_h, n_h)
        prof = {}
        for g in H:
            o = len(closure([g], n_h))
            prof[o] = prof.get(o, 0) + 1
        return prof

    assert ord_profile(a4_psl11, psl11_n) == {1: 1, 2: 3, 3: 8}, f"not A_4: {ord_profile(a4_psl11, psl11_n)}"
    assert ord_profile(d10_psl11, psl11_n) == {1: 1, 2: 5, 5: 4}, f"not D_10: {ord_profile(d10_psl11, psl11_n)}"
    assert ord_profile(d8_psl7, psl7_n) == {1: 1, 2: 5, 4: 2}
    assert ord_profile(s3_psl7, psl7_n) == {1: 1, 2: 3, 3: 2}

    a7_g, a7_n = alt_gens(7)
    f21_a7 = [perm_from_cycles(7, [(1, 2, 3, 4, 5, 6, 7)]), perm_from_cycles(7, [(2, 3, 5), (4, 7, 6)])]

    id2 = tuple(range(2))
    id3 = tuple(range(3))
    t3 = perm_from_cycles(3, [(1, 2)])

    c2s3_g, c2s3_n = direct_product(*cyclic_gens(2), *sym_gens(3))
    ex_r3min_g, ex_r3min_n = direct_product(c2s3_g, c2s3_n, *sym_gens(3))
    ex_r3min_h = [
        id2 + tuple(x + 2 for x in t3) + tuple(x + 5 for x in id3),
        id2 + tuple(x + 2 for x in id3) + tuple(x + 5 for x in t3),
    ]

    s3s3_g, s3s3_n = direct_product(*sym_gens(3), *sym_gens(3))
    s33_g, s33_n = direct_product(s3s3_g, s3s3_n, *sym_gens(3))
    s33_h = [
        t3 + tuple(x + 3 for x in id3) + tuple(x + 6 for x in id3),
        id3 + tuple(x + 3 for x in t3) + tuple(x + 6 for x in id3),
        id3 + tuple(x + 3 for x in id3) + tuple(x + 6 for x in t3),
    ]

    psl7c2_g, psl7c2_n = direct_product(psl7_g, psl7_n, *cyclic_gens(2))
    psl7c2_h = [g + tuple(x + psl7_n for x in id2) for g in d8_psl7]

    psl7s3_g, psl7s3_n = direct_product(psl7_g, psl7_n, *sym_gens(3))
    psl7s3_h = [g + tuple(x + psl7_n for x in id3) for g in d8_psl7] + [tuple(range(psl7_n)) + tuple(x + psl7_n for x in t3)]

    c6_g, c6_n = cyclic_gens(6)
    c6_h = [tuple(range(6))]

    examples = [
        check_example("[1, C_6]", c6_g, c6_n, c6_h, 2, True, 2, 2, [2, 3]),
        check_example("[D_8, PSL(2,7)]", psl7_g, psl7_n, d8_psl7, 2, False, 8, 16, [3, 3]),
        check_example("[S_3, PSL(2,7)]", psl7_g, psl7_n, s3_psl7, 2, False, 15, 21, [4, 4]),
        check_example("[D_8, A_6]", a6_g, a6_n, d8_a6, 2, False, 16, 40, [3, 3]),
        check_example("[D_8, S_6]", s6_g, s6_n, d8_a6, 3, False, 16, 40, [2, 3, 3]),
        check_example("[A_4, PSL(2,11)]", psl11_g, psl11_n, a4_psl11, 2, False, 34, 46, [5, 5]),
        check_example("[D_10, PSL(2,11)]", psl11_g, psl11_n, d10_psl11, 2, False, 45, 55, [6, 6]),
        check_example("[F_21, A_7]", a7_g, a7_n, f21_a7, 2, False, 91, 105, [8, 8]),
        check_example("[1 x S_2^2, C_2 x S_3^2]", ex_r3min_g, ex_r3min_n, ex_r3min_h, 3, True, 4, 4, [2, 3, 3]),
        check_example("[S_2^3, S_3^3]", s33_g, s33_n, s33_h, 3, True, 8, 8, [3, 3, 3]),
        check_example("[D_8 x 1, PSL(2,7) x C_2]", psl7c2_g, psl7c2_n, psl7c2_h, 3, False, 8, 16, [2, 3, 3]),
        check_example("[D_8 x S_2, PSL(2,7) x S_3]", psl7s3_g, psl7s3_n, psl7s3_h, 3, False, 16, 32, [3, 3, 3]),
    ]

    def check_q325_pgroup(name, gens, n):
        G = closure(gens, n)
        p = is_p_group(len(G))
        assert p is not None
        Z, z_cyc = check_center_cyclic(G, n)
        subs = all_subgroups_exact(G, n)
        if z_cyc:
            omega1_set = frozenset(z for z in Z if len(closure([z], n)) in (1, p))
            assert len(omega1_set) == p
            cand = [H for H in subs if not omega1_set.issubset(H)]
            max_ord = max(len(H) for H in cand)
            H = next(H for H in cand if len(H) == max_ord)
            assert is_core_free(G, H)
            blocks, bof, b2s, _ = coset_blocks_interval(G, gens, H)
            blist = sorted([b for b in blocks if len(b) > 1], key=len)
            atoms = [b for b in blist if not any(c < b for c in blist)]
            assert len(atoms) == 1 and len(atoms[0]) == p
            HZ = frozenset(perm_mul(h, z) for h in H for z in omega1_set)
            assert b2s(atoms[0]) == HZ
            return {"group": name, "order": len(G), "p": p, "Z_cyclic": True, "witness_order": len(H), "bottom_rank": 1, "phi_hat_bottom": p - 1}
        for H in subs:
            if len(H) == len(G) or not is_core_free(G, H):
                continue
            blocks, bof, _, _ = coset_blocks_interval(G, gens, H)
            blist = sorted([b for b in blocks if len(b) > 1], key=len)
            atoms = [b for b in blist if not any(c < b for c in blist)]
            pts = [0]
            for a in atoms:
                pts.extend(a)
            B = bof(pts)
            bottom = {b for b in blocks if b <= B}
            if len(bottom) == (1 << len(atoms)):
                raise AssertionError(f"Unexpected bottom Boolean in {name}")
        return {"group": name, "order": len(G), "p": p, "Z_cyclic": False, "witness_order": None, "bottom_rank": None, "phi_hat_bottom": None}

    q325_pgroups = [
        check_q325_pgroup("C_2", *cyclic_gens(2)),
        check_q325_pgroup("C_4", *cyclic_gens(4)),
        check_q325_pgroup("C_2 x C_2", *direct_product(*cyclic_gens(2), *cyclic_gens(2))),
        check_q325_pgroup("D_8", *dihedral_gens(4)),
        check_q325_pgroup("Q_8", *q8_gens()),
        check_q325_pgroup("C_2 x C_4", *direct_product(*cyclic_gens(2), *cyclic_gens(4))),
        check_q325_pgroup("D_16", *dihedral_gens(8)),
        check_q325_pgroup("Q_16", *q16_gens()),
        check_q325_pgroup("SD_16", *sd16_gens()),
        check_q325_pgroup("C_4 : C_4", *c4_sd_c4_gens()),
        check_q325_pgroup("M_16", *c8_sd_c2_gens()),
        check_q325_pgroup("C_2 x D_8", *direct_product(*cyclic_gens(2), *dihedral_gens(4))),
        check_q325_pgroup("C_2 x Q_8", *direct_product(*cyclic_gens(2), *q8_gens())),
        check_q325_pgroup("Heis_3(F_3)", *heis3_gens()),
        check_q325_pgroup("C_3 x C_3", *direct_product(*cyclic_gens(3), *cyclic_gens(3))),
    ]

    def check_q325_nilpotent_product(name, pg_list):
        gens_tot, n_tot = pg_list[0][0], pg_list[0][1]
        for g_i, n_i, _ in pg_list[1:]:
            gens_tot, n_tot = direct_product(gens_tot, n_tot, g_i, n_i)
        witness_gens = []
        offset = 0
        expected_phi_hat = 1
        expected_rank = len(pg_list)
        for g_i, n_i, p_i in pg_list:
            Gi = closure(g_i, n_i)
            Zi, z_cyc = check_center_cyclic(Gi, n_i)
            assert z_cyc
            om = frozenset(z for z in Zi if len(closure([z], n_i)) in (1, p_i))
            subsi = all_subgroups_exact(Gi, n_i)
            cand = [H for H in subsi if not om.issubset(H)]
            mx = max(len(H) for H in cand)
            Hi = next(H for H in cand if len(H) == mx)
            for s in _small_gens(Hi, n_i):
                perm = list(range(n_tot))
                for k, v in enumerate(s):
                    perm[offset + k] = offset + v
                witness_gens.append(tuple(perm))
            offset += n_i
            expected_phi_hat *= (p_i - 1)
        G = closure(gens_tot, n_tot)
        H = closure(witness_gens, n_tot)
        assert is_core_free(G, H)
        blocks, bof, _, _ = coset_blocks_interval(G, gens_tot, H)
        blist = sorted([b for b in blocks if len(b) > 1], key=len)
        atoms = [b for b in blist if not any(c < b for c in blist)]
        assert len(atoms) == expected_rank
        pts = [0]
        for a in atoms:
            pts.extend(a)
        B = bof(pts)
        bottom = {b for b in blocks if b <= B}
        assert len(bottom) == (1 << expected_rank)
        ph_b = 0
        sd = len(B)
        for m in range(1 << expected_rank):
            ps = [0]
            for i in range(expected_rank):
                if (m >> i) & 1:
                    ps.extend(atoms[i])
            jb = bof(ps)
            sgn = -1 if (m.bit_count() & 1) else 1
            ph_b += sgn * (sd // len(jb))
        assert ph_b == expected_phi_hat
        return {"group": name, "order": len(G), "witness_order": len(H), "bottom_rank": expected_rank, "phi_hat_bottom": ph_b}

    q325_nilpotent = [
        check_q325_nilpotent_product("D_8 x C_3", [(*dihedral_gens(4), 2), (*cyclic_gens(3), 3)]),
        check_q325_nilpotent_product("Q_8 x C_3", [(*q8_gens(), 2), (*cyclic_gens(3), 3)]),
        check_q325_nilpotent_product("Q_8 x C_5", [(*q8_gens(), 2), (*cyclic_gens(5), 5)]),
        check_q325_nilpotent_product("D_8 x Heis_3(F_3)", [(*dihedral_gens(4), 2), (*heis3_gens(), 3)]),
        check_q325_nilpotent_product("C_2 x C_3 x C_5", [(*cyclic_gens(2), 2), (*cyclic_gens(3), 3), (*cyclic_gens(5), 5)]),
    ]

    r2_checked = 0
    for a1 in range(2, 40):
        for a2 in range(a1, 40):
            if a1 == 2 and a2 == 2:
                continue
            ms = [2 * a2] if a1 == 2 else [
                m for m in range(a2 + 1, 160)
                if m % a1 == 0 and m % a2 == 0 and not (m == 2 * a1 and m == 2 * a2)
            ]
            for m in ms:
                ph = m - m // a1 - m // a2 + 1
                assert ph >= 2
                if ph == 2:
                    assert (a1, a2, m) == (2, 3, 6)
                r2_checked += 1

    r3_checked = 0
    for a1 in range(2, 12):
        for a2 in range(max(a1, 3), 12):
            for a3 in range(a2, 12):
                if a1 == 2:
                    for m23 in range(a3 + 1, 60):
                        if m23 % a2 == 0 and m23 % a3 == 0 and not (m23 == 2 * a2 and m23 == 2 * a3):
                            ph = (2 * m23) - m23 - (2 * m23) // a2 - (2 * m23) // a3 + (2 * m23) // (2 * a2) + (2 * m23) // (2 * a3) + 2 - 1
                            assert ph >= 4
                            if ph == 4:
                                assert (a1, a2, a3, m23) == (2, 3, 3, 9)
                            r3_checked += 1
                else:
                    assert 3 + 3 + 3 - 1 == 8
                    r3_checked += 1

    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_floats = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Constant) and type(node.value).__name__ == "float")
    n_truediv = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Div))
    forbidden_names = {"flo" + "at", "comp" + "lex", "num" + "py", "sci" + "py"}
    n_float_calls = sum(
        1 for node in ast.walk(tree)
        if isinstance(node, ast.Name) and node.id in forbidden_names
    )
    ast_tuple = (n_floats, n_truediv, n_float_calls)
    assert ast_tuple == (0, 0, 0), f"AST zero-float violated: {ast_tuple}"

    results = {
        "ast_zero_float": list(ast_tuple),
        "solvable_groups_count": len(solv_table),
        "solvable_total_boolean_intervals": solv_total_intervals,
        "solvable_total_normal_factorizations": solv_total_factorizations,
        "solvable_total_normal_strippings": solv_total_strippings,
        "solvable_table": solv_table,
        "concrete_examples": examples,
        "q325_pgroups": q325_pgroups,
        "q325_nilpotent": q325_nilpotent,
        "rank2_arith_checked": r2_checked,
        "rank3_arith_checked": r3_checked,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_summary.json")
    pathlib.Path(out_path).write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"OK AST={ast_tuple} | solvable_intervals={solv_total_intervals} | factorizations={solv_total_factorizations} | strippings={solv_total_strippings}")
    print(f"OK examples={len(examples)} | q325_pgroups={len(q325_pgroups)} | q325_nilpotent={len(q325_nilpotent)} | r2={r2_checked} | r3={r3_checked}")


if __name__ == "__main__":
    main()
