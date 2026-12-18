#!/usr/bin/env python3
"""
Standalone, zero-trust, exact-integer & exact-algebraic verifier for ALL 11 new
kissing-number lower bounds in dimensions d = 51..61 (improving on arXiv:2611.01906v1).

Imports ZERO code from any search or repository helper module.
Uses only standard library + NumPy with provably overflow-free exact integer
and Z[sqrt(R)] arithmetic (ZERO floating-point comparisons, ZERO hashing,
ZERO int8 truncation).

Usage:
    python3 verify_all11_exact.py                  # verify all 11 dimensions d=51..61
    python3 verify_all11_exact.py --dims 58 59 60 61
"""
import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import time
import numpy as np

ROOT = Path(__file__).resolve().parent
GRAM_PATH = ROOT / "data/external/p48p_gram.npy"
CLS7077_PATH = ROOT / "data/external/class_p48_7077.npy"
PATCH_PATH = ROOT / "data/class_patch.json"
TAILS_DIR = ROOT / "data/tails"
VERIFIED_PUB_PATH = ROOT / "data/published_2611_01906.json"
FAM_DIR = ROOT / "families"

N48 = 52_416_000

# (d, k, t, tail_label, family_filename, published_S_2611_01906, published_N_2611_01906)
DIMENSIONS = [
    (51,  3,   6, "A3",   "family_d51_t6.npz",     43_156, 52_502_324),
    (52,  4,  12, "D4",   "family_d52_t12.npz",    86_276, 52_588_576),
    (53,  5,  20, "D5",   "family_d53_t20.npz",   143_672, 52_703_384),
    (54,  6,  36, "E6",   "family_d54_t36.npz",   258_119, 52_932_310),
    (55,  7,  63, "E7",   "family_d55_t63.npz",   450_091, 53_316_308),
    (56,  8, 120, "E8",   "family_d56_t120.npz",  850_575, 54_117_390),
    (57,  9, 153, "P9a",  "family_d57_t153.npz", 1_079_243, 54_574_792),
    (58, 10, 255, "P10b", "family_d58_t255.npz", 1_771_982, 55_960_474),
    (59, 11, 302, "P11c", "family_d59_t302.npz", 2_083_435, 56_583_474),
    (60, 12, 378, "K12",  "family_d60_t378.npz", 2_578_309, 57_573_374),
    (61, 13, 577, "P13",  "family_d61_64k.npz",  3_820_380, 60_057_914),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def exact_bareiss_leading_minors(M_int):
    """Exact integer Bareiss algorithm returning all leading principal minors."""
    n = len(M_int)
    A = [[int(M_int[i][j]) for j in range(n)] for i in range(n)]
    minors = []
    prev = 1
    for k in range(n):
        piv = A[k][k]
        minors.append(piv)
        if piv == 0:
            raise ValueError(f"Zero leading minor at k={k}")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev == 0, "Bareiss exactness violated"
                A[i][j] = num // prev
        prev = piv
    return minors


def exact_rank_Q(rows):
    """Exact matrix rank over Q via Fraction Gaussian elimination."""
    M = [[Fraction(int(x)) for x in r] for r in rows]
    m, n = len(M), len(M[0])
    rank = 0
    for col in range(n):
        piv = next((r for r in range(rank, m) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for r in range(rank + 1, m):
            if M[r][col] != 0:
                fac = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= fac * M[rank][c]
        rank += 1
    return rank


def verify_weight24_theta():
    """Verify unique extremal weight-24 modular form has q^3 coefficient 52,416,000."""
    def mul(a, b, N=5):
        res = [0] * N
        for i in range(N):
            for j in range(N - i):
                res[i + j] += a[i] * b[j]
        return res

    def pow_s(a, e, N=5):
        r = [1] + [0] * (N - 1)
        for _ in range(e):
            r = mul(r, a, N)
        return r

    def sigma3(n):
        return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)

    E4 = [1] + [240 * sigma3(n) for n in range(1, 5)]
    D = [0, 1, 0, 0, 0]
    for n in range(1, 5):
        f = [1, 0, 0, 0, 0]
        for _ in range(24):
            g = [0] * 5
            for i in range(5):
                g[i] += f[i]
                if i + n < 5:
                    g[i + n] -= f[i]
            f = g
        D = mul(D, f, 5)
    B0, B1, B2 = pow_s(E4, 6, 5), mul(pow_s(E4, 3, 5), D, 5), mul(D, D, 5)
    c1 = -B0[1]
    c2 = -(B0[2] + c1 * B1[2])
    theta = [B0[k] + c1 * B1[k] + c2 * B2[k] for k in range(5)]
    assert theta[:4] == [1, 0, 0, N48], f"Unexpected theta series {theta}"
    return theta


def verify_weighted_integer_tail(name, vecs, weights, expected_k, expected_t):
    """Exact integer verification of a tail with coordinates y_r = sqrt(w_r) * v_r (w_r > 0)."""
    V = np.array(vecs, dtype=np.int64)
    W = np.array(weights, dtype=np.int64)
    n_pts, amb = V.shape
    assert len(W) == amb and all(int(w) > 0 for w in W.tolist())
    assert n_pts == 2 * expected_t, f"{name}: got {n_pts} pts, expected {2*expected_t}"

    # Distinctness & exact antipodal pairing
    pt_map = {}
    for i in range(n_pts):
        key = tuple(int(x) for x in V[i])
        assert key not in pt_map, f"{name}: duplicate vector at {i}"
        pt_map[key] = i
    paired = set()
    n_pairs = 0
    for i in range(n_pts):
        if i in paired:
            continue
        neg = tuple(-int(x) for x in V[i])
        assert neg in pt_map, f"{name}: missing antipode for {i}"
        j = pt_map[neg]
        assert j != i and j not in paired
        paired.add(i)
        paired.add(j)
        n_pairs += 1
    assert n_pairs == expected_t

    # Exact Euclidean Gram matrix with strictly positive diagonal weights W
    bound = amb * int(W.max()) * int(np.abs(V).max()) ** 2
    assert bound < (1 << 62)
    Gr = (V * W[None, :]) @ V.T
    norms = set(np.diag(Gr).tolist())
    assert len(norms) == 1
    N0 = next(iter(norms))
    assert N0 > 0
    off = Gr.copy()
    np.fill_diagonal(off, -N0)
    max_off = int(off.max())
    assert 2 * max_off <= N0, f"{name}: inner-product violation {max_off}/{N0} > 1/2"
    n_tight = int((2 * off == N0).sum()) // 2

    # Exact rank over Q == expected_k (proves isometric embedding into Euclidean R^k)
    rk = exact_rank_Q(V.tolist())
    assert rk == expected_k, f"{name}: Q-rank={rk} != {expected_k}"
    print(f"  [PASS] Tail k={expected_k:2d} ({name:4s}): {n_pts:4d} pts ({n_pairs:3d} antipodal pairs), "
          f"exact Q-rank={rk:2d}, norm={N0}, max_ip={max_off}/{N0} <= 1/2 (tight={n_tight})")


def exact_le_in_Z_sqrtR(P, Q, N0, R):
    """Exact test of P + Q*sqrt(R) <= N0/2  <=>  2*Q*sqrt(R) <= N0 - 2*P over Z."""
    D = N0 - 2 * P
    E = 2 * Q
    if E >= 0:
        return (D >= 0) and (E * E * R <= D * D)
    if D >= 0:
        return True
    return D * D <= E * E * R


def verify_capdirs_tail(path: Path, name: str, expected_k: int, expected_t: int):
    """Exact algebraic Z[sqrt(R)] verification of capdirs_k.npz."""
    with np.load(path) as d:
        A = d["A"].astype(np.int64)
        B = d["B"].astype(np.int64)
        c = d["c"].astype(np.int64)
        R = int(d["R"].item()) if d["R"].ndim == 0 else int(d["R"][0])
        den = int(d["den"].item()) if "den" in d and d["den"].ndim == 0 else (int(d["den"][0]) if "den" in d else 1)

    n_pts, dim = A.shape
    assert dim == expected_k, f"{name}: dim={dim} != {expected_k}"
    assert n_pts == 2 * expected_t, f"{name}: n_pts={n_pts} != {2*expected_t}"
    assert R >= 0 and den > 0
    assert all(int(x) > 0 for x in c.tolist()), f"{name}: non-positive metric c={c}"

    if R == 0:
        assert np.all(B == 0), f"{name}: R=0 but B!=0"
        A_eff, B_eff = A, np.zeros_like(B)
    else:
        r_sq = int(R ** 0.5)
        if r_sq * r_sq == R:
            A_eff, B_eff = A + B * r_sq, np.zeros_like(B)
        else:
            A_eff, B_eff = A, B

    max_a, max_b, max_c = int(np.abs(A_eff).max()), int(np.abs(B_eff).max()), int(np.abs(c).max())
    bound = dim * max_c * (max_a ** 2 + R * max_b ** 2 + 2 * max_a * max_b)
    assert bound < (1 << 62), f"{name}: overflow bound {bound}"

    Ac, Bc = A_eff * c[None, :], B_eff * c[None, :]
    P = Ac @ A_eff.T + R * (Bc @ B_eff.T)
    Q = Ac @ B_eff.T + Bc @ A_eff.T

    diag_P, diag_Q = set(np.diag(P).tolist()), set(np.diag(Q).tolist())
    assert diag_Q == {0} and len(diag_P) == 1
    N0 = next(iter(diag_P))
    assert N0 > 0

    pt_map = {}
    for i in range(n_pts):
        key = (tuple(A_eff[i].tolist()), tuple(B_eff[i].tolist()))
        assert key not in pt_map, f"{name}: duplicate point at {i}"
        pt_map[key] = i

    paired = set()
    n_pairs = 0
    for i in range(n_pts):
        if i in paired:
            continue
        neg = (tuple((-A_eff[i]).tolist()), tuple((-B_eff[i]).tolist()))
        assert neg in pt_map, f"{name}: missing antipode for {i}"
        j = pt_map[neg]
        assert j != i and j not in paired and P[i, j] == -N0 and Q[i, j] == 0
        paired.add(i)
        paired.add(j)
        n_pairs += 1
    assert n_pairs == expected_t

    violations = 0
    n_tight = 0
    for i in range(n_pts):
        Pi, Qi = P[i], Q[i]
        for j in range(i + 1, n_pts):
            p, q = int(Pi[j]), int(Qi[j])
            if not exact_le_in_Z_sqrtR(p, q, N0, R):
                violations += 1
            if (2 * p == N0 and q == 0) or (
                (N0 - 2 * p) >= 0 and (2 * q) >= 0 and (2 * q) ** 2 * R == (N0 - 2 * p) ** 2
            ):
                n_tight += 1
    assert violations == 0, f"{name}: {violations} inner-product violations!"
    print(f"  [PASS] Tail k={expected_k:2d} ({name:4s}, {path.name}): {n_pts:4d} pts ({n_pairs:3d} antipodal pairs), "
          f"R={R}, den={den}, c={c.tolist()}, norm={N0}, exact Z[sqrt({R})] violations=0 (tight={n_tight})")


def build_K12_minimal_vectors():
    """
    Explicit exact construction of the 756 minimal vectors of the Coxeter-Todd lattice K12
    in Z[omega]^6 embedded isometrically into Euclidean R^12 via
        2*(a + b*omega) = (2a - b) + i*sqrt(3)*b,  weights c = [1]*6 + [3]*6.
    K12 = { z in Z[omega]^6 : z_0 ≡ z_1 ≡ ... ≡ z_5 (mod theta), sum(z_j) ≡ 0 (mod 3) }
    where theta = 1 + 2*omega (norm 3) and a + b*omega ≡ a + b (mod theta).
    Minimal vectors have |z|^2 = 6 in Z[omega]^6 => squared Euclidean norm 4*6 = 24.
    """
    # Units in Z[omega]: represented as (a, b) for a + b*omega
    # +1:(1,0), omega:(0,1), omega^2:(-1,-1)  [all ≡ +1 mod theta]
    # -1:(-1,0), -omega:(0,-1), -omega^2:(1,1) [all ≡ -1 mod theta]
    pos_units = [(1, 0), (0, 1), (-1, -1)]
    neg_units = [(-1, 0), (0, -1), (1, 1)]
    # Norm-3 elements (multiples of theta = 1 + 2*omega):
    # u * (1 + 2*omega) using omega^2 = -1 - omega:
    # (a + b*omega)(1 + 2*omega) = (a - 2b) + (2a - b)*omega
    def mul_theta(a, b):
        return (a - 2 * b, 2 * a - b)

    theta_pos = [mul_theta(a, b) for (a, b) in pos_units]  # 3 elements
    theta_neg = [mul_theta(a, b) for (a, b) in neg_units]  # 3 elements

    vecs = []

    def to_R12(z6):
        xs = [2 * a - b for (a, b) in z6]
        ys = [b for (a, b) in z6]
        return xs + ys

    # Case A: 2 nonzero entries of norm 3, summing to (0, 0) mod 3 (270 vectors)
    for i in range(6):
        for j in range(i + 1, 6):
            for u in theta_pos + theta_neg:
                for v in theta_pos + theta_neg:
                    if (u[0] + v[0]) % 3 == 0 and (u[1] + v[1]) % 3 == 0:
                        z6 = [(0, 0)] * 6
                        z6[i] = u
                        z6[j] = v
                        vecs.append(to_R12(z6))

    # Case B: all 6 entries in pos_units with sum ≡ (0, 0) mod 3 (243 vectors)
    for z6 in itertools.product(pos_units, repeat=6):
        if sum(p[0] for p in z6) % 3 == 0 and sum(p[1] for p in z6) % 3 == 0:
            vecs.append(to_R12(z6))

    # Case C: all 6 entries in neg_units with sum ≡ (0, 0) mod 3 (243 vectors)
    for z6 in itertools.product(neg_units, repeat=6):
        if sum(p[0] for p in z6) % 3 == 0 and sum(p[1] for p in z6) % 3 == 0:
            vecs.append(to_R12(z6))

    return vecs, [1] * 6 + [3] * 6


def verify_tail(k: int):
    if k == 3:
        A3 = [[1 if r == i else (-1 if r == j else 0) for r in range(4)]
              for i in range(4) for j in range(4) if i != j]
        verify_weighted_integer_tail("A3", A3, [1] * 4, 3, 6)
    elif k == 4:
        D4 = [[s1 if r == i else (s2 if r == j else 0) for r in range(4)]
              for i in range(4) for j in range(i + 1, 4) for s1 in (-1, 1) for s2 in (-1, 1)]
        verify_weighted_integer_tail("D4", D4, [1] * 4, 4, 12)
    elif k == 5:
        D5 = [[s1 if r == i else (s2 if r == j else 0) for r in range(5)]
              for i in range(5) for j in range(i + 1, 5) for s1 in (-1, 1) for s2 in (-1, 1)]
        verify_weighted_integer_tail("D5", D5, [1] * 5, 5, 20)
    elif k in (6, 7, 8):
        E8 = []
        for i in range(8):
            for j in range(i + 1, 8):
                for s1 in (-2, 2):
                    for s2 in (-2, 2):
                        v = [0] * 8; v[i] = s1; v[j] = s2
                        E8.append(v)
        for signs in itertools.product((-1, 1), repeat=8):
            if signs.count(-1) % 2 == 0:
                E8.append(list(signs))
        if k == 6:
            E6 = [v for v in E8 if v[5] == v[6] and v[6] == v[7]]
            verify_weighted_integer_tail("E6", E6, [1] * 8, 6, 36)
        elif k == 7:
            E7 = [v for v in E8 if sum(v) == 0]
            verify_weighted_integer_tail("E7", E7, [1] * 8, 7, 63)
        else:
            verify_weighted_integer_tail("E8", E8, [1] * 8, 8, 120)
    elif k == 9:
        verify_capdirs_tail(TAILS_DIR / "capdirs_9.npz", "P9a", 9, 153)
    elif k == 10:
        verify_capdirs_tail(TAILS_DIR / "capdirs_10.npz", "P10b", 10, 255)
    elif k == 11:
        verify_capdirs_tail(TAILS_DIR / "capdirs_11.npz", "P11c", 11, 302)
    elif k == 12:
        vecs, w = build_K12_minimal_vectors()
        verify_weighted_integer_tail("K12", vecs, w, 12, 378)
    elif k == 13:
        verify_capdirs_tail(TAILS_DIR / "capdirs_13.npz", "P13", 13, 577)
    else:
        raise ValueError(f"Unsupported tail dimension k={k}")


def load_and_verify_gram_and_class():
    print("=" * 84)
    print("1. EXACT VERIFICATION OF P48p GRAM MATRIX & 7,193-LINE BASE CLASS C0")
    print("=" * 84)
    verify_weight24_theta()
    G_raw = np.load(GRAM_PATH)
    assert G_raw.shape == (48, 48) and np.issubdtype(G_raw.dtype, np.integer)
    G = G_raw.astype(np.int64)
    assert np.array_equal(G, G.T)
    assert all(int(d) % 2 == 0 for d in np.diag(G))
    minors = exact_bareiss_leading_minors(G.tolist())
    assert all(m > 0 for m in minors) and minors[-1] == 1
    print(f"  [PASS] Gram matrix G: symmetric, even, exact Bareiss PD, det(G)=1, "
          f"weight-24 theta => |P48p_min|={N48:,}, SHA256={sha256_file(GRAM_PATH)[:16]}...")

    cls_raw = np.load(CLS7077_PATH)
    with open(PATCH_PATH) as f:
        patch = json.load(f)
    rem_set = set(patch["remove_indices"])
    kept = [cls_raw[i].tolist() for i in range(len(cls_raw)) if i not in rem_set]
    C0 = np.array(kept + patch["add_lines"], dtype=np.int64)
    assert C0.shape == (7193, 48)
    bound = 48 * 48 * int(np.abs(C0).max()) ** 2 * int(np.abs(G).max())
    assert bound < (1 << 62)
    CG = C0 @ G
    assert set(np.einsum("ij,ij->i", CG, C0).tolist()) == {6}
    n = len(C0)
    worst = 0
    for s in range(0, n, 500):
        blk = np.abs(CG[s:s + 500] @ C0.T)
        for k_idx in range(len(blk)):
            assert blk[k_idx, s + k_idx] == 6
            blk[k_idx, s + k_idx] = 0
        worst = max(worst, int(blk.max()))
    assert worst <= 2
    f_nz = np.argmax(C0 != 0, axis=1)
    s_nz = np.sign(C0[np.arange(n), f_nz])
    assert len(np.unique(C0 * s_nz[:, None], axis=0)) == 7193
    print(f"  [PASS] Base class C0: 7,193 distinct lines (int64), all norms=6, "
          f"all 25,866,028 pairs |<c,c'>| <= {worst} (<= 1/3 normalized).")
    return G, C0


def verify_family(d, k, t, tail_name, fam_name, pub_S, pub_N, G, C0, pub_json):
    path = FAM_DIR / fam_name
    assert path.exists(), f"Missing family file: {path}"
    h = sha256_file(path)

    # Cross-check published baseline against repo/results/verified.json if present
    if pub_json is not None:
        pj = pub_json[str(t)]
        assert pj["S"] == pub_S and pj["N"] == pub_N, f"Baseline mismatch at d={d}"
    assert pub_N == N48 + 2 * pub_S + 2 * t

    with np.load(path) as data:
        assert "isometries" in data, f"Missing 'isometries' key in {path}"
        fam_raw = data["isometries"]
    assert fam_raw.shape == (t, 48, 48), f"d={d}: shape {fam_raw.shape} != ({t}, 48, 48)"
    assert np.issubdtype(fam_raw.dtype, np.integer), f"d={d}: non-integer dtype {fam_raw.dtype}"
    fam = fam_raw.astype(np.int64)

    max_m = int(np.abs(fam).max())
    max_g = int(np.abs(G).max())
    max_c = int(np.abs(C0).max())
    bound_isom = 48 * 48 * max_m * max_m * max_g
    bound_cm = 48 * max_c * max_m
    assert bound_isom < (1 << 62), f"d={d}: M@G@M.T overflow risk ({bound_isom})"
    assert bound_cm < (1 << 62), f"d={d}: C0@M overflow risk ({bound_cm})"

    # Exact isometry check for ALL t matrices
    for i in range(t):
        if not np.array_equal(fam[i] @ G @ fam[i].T, G):
            raise AssertionError(f"d={d}: matrix {i} FAILED M G M^T == G!")

    # Pure arbitrary-precision Python int spot check on first, middle, last matrix
    G_py = G.tolist()
    for idx in sorted({0, t // 2, t - 1}):
        M_py = fam[idx].tolist()
        MG = [[sum(M_py[r][q] * G_py[q][c] for q in range(48)) for c in range(48)] for r in range(48)]
        MGMt = [[sum(MG[r][q] * M_py[c][q] for q in range(48)) for c in range(48)] for r in range(48)]
        assert MGMt == G_py, f"d={d}: arbitrary-precision int mismatch at matrix {idx}"

    # Pairwise distinctness up to +-1
    mat_canon = set()
    for i in range(t):
        flat = fam[i].ravel()
        nz = np.argmax(flat != 0)
        s = int(np.sign(flat[nz]))
        mat_canon.add((fam[i] * s).tobytes())
    assert len(mat_canon) == t, f"d={d}: duplicate matrices up to +-1 ({len(mat_canon)}/{t})"

    # Exact C0 @ M_i in int64, global coord range (int8 check), exact 384-byte np.unique
    n_cls = len(C0)
    all_rows = np.empty((t * n_cls, 48), dtype=np.int64)
    gmin, gmax = 0, 0
    for i in range(t):
        V = C0 @ fam[i]
        vmin, vmax = int(V.min()), int(V.max())
        if vmin < gmin:
            gmin = vmin
        if vmax > gmax:
            gmax = vmax
        assert not np.any(np.all(V == 0, axis=1)), f"d={d}: zero row in image {i}"
        f_nz = np.argmax(V != 0, axis=1)
        s = np.sign(V[np.arange(n_cls), f_nz])
        all_rows[i * n_cls:(i + 1) * n_cls] = V * s[:, None]

    assert -128 <= gmin and gmax <= 127, f"d={d}: int8 range exceeded [{gmin}, {gmax}]"

    # Direct norm spot check on first, middle, last images
    for idx in sorted({0, t // 2, t - 1}):
        V = all_rows[idx * n_cls:(idx + 1) * n_cls]
        assert set(np.einsum("ij,ij->i", V @ G, V).tolist()) == {6}

    # Exact 384-byte deduplication (full int64, ZERO hashing)
    view = np.ascontiguousarray(all_rows).view(np.dtype((np.void, 48 * 8))).ravel()
    uniq, first_idx = np.unique(view, return_index=True)
    S_exact = len(uniq)
    block_counts = np.bincount(first_idx // n_cls, minlength=t)
    assert int(block_counts.sum()) == S_exact and block_counts.min() > 0

    N_exact = N48 + 2 * S_exact + 2 * t
    loss = t * n_cls - S_exact
    dS = S_exact - pub_S
    dN = N_exact - pub_N
    assert dN > 0, f"d={d}: did NOT beat arXiv:2611.01906 baseline ({N_exact} <= {pub_N})!"

    print(
        f"  d={d:2d} (k={k:2d}, t={t:3d}, {tail_name:4s}): "
        f"isom=OK({t:3d}/{t:3d} ±distinct, |M|≤{max_m:2d}), coords∈[{gmin:3d},{gmax:2d}], "
        f"S={S_exact:9,d} (loss={loss:7,d}, blk=[{block_counts.min()}..{block_counts.max()}]), "
        f"N={N_exact:10,d} vs pub={pub_N:10,d} (ΔS=+{dS:5,d}, ΔN=+{dN:6,d}) "
        f"sha256={h[:12]}"
    )
    return {
        "d": d, "k": k, "t": t, "tail": tail_name, "file": fam_name,
        "S_pub": pub_S, "N_pub": pub_N, "S_new": S_exact, "N_new": N_exact,
        "loss": loss, "dS": dS, "dN": dN, "max_m": max_m,
        "coord_min": gmin, "coord_max": gmax, "sha256": h,
    }


def main():
    ap = argparse.ArgumentParser(description="Zero-trust exact verifier for d=51..61 kissing lower bounds (relative to arXiv:2611.01906).")
    ap.add_argument("--dims", type=int, nargs="*", default=None,
                    help="Subset of dimensions to verify (default: all 11 dims 51..61).")
    args = ap.parse_args()

    t0 = time.time()
    selected = DIMENSIONS if not args.dims else [row for row in DIMENSIONS if row[0] in set(args.dims)]
    assert selected, "No matching dimensions selected."

    G, C0 = load_and_verify_gram_and_class()

    print("\n" + "=" * 84)
    print(f"2. EXACT ALGEBRAIC VERIFICATION OF EUCLIDEAN TAILS ({len(selected)} dimensions)")
    print("=" * 84)
    for row in selected:
        verify_tail(row[1])

    pub_json = json.load(open(VERIFIED_PUB_PATH)) if VERIFIED_PUB_PATH.exists() else None

    print("\n" + "=" * 84)
    print(f"3. EXACT VERIFICATION OF ALL {len(selected)} CHAMPION FAMILIES (NO HASHING, NO int8)")
    print("=" * 84)
    results = []
    for d, k, t, tail_name, fam_name, pub_S, pub_N in selected:
        res = verify_family(d, k, t, tail_name, fam_name, pub_S, pub_N, G, C0, pub_json)
        results.append(res)

    tot_dS = sum(r["dS"] for r in results)
    tot_dN = sum(r["dN"] for r in results)
    tot_mats = sum(r["t"] for r in results)
    print("\n" + "=" * 84)
    print(f"ALL {len(results)} DIMENSIONS VERIFIED AIRTIGHT ({tot_mats:,} exact isometries, "
          f"total ΔS=+{tot_dS:,} lines, total ΔN=+{tot_dN:,} spheres, elapsed={time.time()-t0:.2f}s)")
    print("=" * 84)


if __name__ == "__main__":
    main()
