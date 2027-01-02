// Exact three-direction full-section & near-full capacity prover for OEIS A399138.
// Proves a(n) <= n * (2n - 1) (or target T > n * (2n - 1)) with zero floating-point
// arithmetic and zero symmetry assumptions on the point set S.
//
// Features:
//   - Grid16 dual row/column bitboard + precomputed line_grid masks (8x uint64_t per update)
//   - Precomputed gcd3_lut[16][16][16] for fast 3D primitive ray-stepping
//   - Exact B_3 centrality reduction: 0 <= x0 <= y0 <= z0 <= (n-1)/2
//   - Exact Stab_{B_3}(x0, y0, z0) canonical ordering on (A, B, C) (up to 48x cut)
//   - Row+Col MRV + Forced-Cell Unit Propagation NearFullSolver
//   - L(n) 1-hit POSSIBLE filter + exact L_far case-split (0-DFS killing of f=2)
//   - Pooled 3-direction iterative deepening prioritizing one-shot kills and tightest slices
//
// Compile: g++ -O3 -std=c++20 -Wall -Wextra -fopenmp -march=native three_axis_ub.cpp -o three_axis_ub

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Mask256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline bool test(int idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }
    inline void bor(const Mask256& o) {
        w[0] |= o.w[0];
        w[1] |= o.w[1];
        w[2] |= o.w[2];
        w[3] |= o.w[3];
    }
    inline bool disjoint(const Mask256& o) const {
        return ((w[0] & o.w[0]) | (w[1] & o.w[1]) | (w[2] & o.w[2]) | (w[3] & o.w[3])) == 0ULL;
    }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline int and_popcount(const Mask256& o) const {
        return __builtin_popcountll(w[0] & o.w[0]) + __builtin_popcountll(w[1] & o.w[1]) +
               __builtin_popcountll(w[2] & o.w[2]) + __builtin_popcountll(w[3] & o.w[3]);
    }
    inline bool operator<(const Mask256& o) const {
        for (int i = 0; i < 4; ++i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    inline bool operator==(const Mask256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
};

struct Grid16 {
    uint64_t rw[4] = {0, 0, 0, 0};
    uint64_t cw[4] = {0, 0, 0, 0};

    inline uint16_t get_row(int r) const {
        return static_cast<uint16_t>(rw[r >> 2] >> ((r & 3) * 16));
    }
    inline uint16_t get_col(int c) const {
        return static_cast<uint16_t>(cw[c >> 2] >> ((c & 3) * 16));
    }
    inline void set_rc(int r, int c) {
        rw[r >> 2] |= (1ULL << (((r & 3) * 16) + c));
        cw[c >> 2] |= (1ULL << (((c & 3) * 16) + r));
    }
    inline void clr_rc(int r, int c) {
        rw[r >> 2] &= ~(1ULL << (((r & 3) * 16) + c));
        cw[c >> 2] &= ~(1ULL << (((c & 3) * 16) + r));
    }
    inline bool test_rc(int r, int c) const {
        return (rw[r >> 2] >> (((r & 3) * 16) + c)) & 1ULL;
    }
    inline void clear_row(int r) {
        rw[r >> 2] &= ~(0xFFFFULL << ((r & 3) * 16));
        uint64_t m = 1ULL << r;
        m |= (m << 16) | (m << 32) | (m << 48);
        cw[0] &= ~m; cw[1] &= ~m; cw[2] &= ~m; cw[3] &= ~m;
    }
    inline void clear_col(int c) {
        cw[c >> 2] &= ~(0xFFFFULL << ((c & 3) * 16));
        uint64_t m = 1ULL << c;
        m |= (m << 16) | (m << 32) | (m << 48);
        rw[0] &= ~m; rw[1] &= ~m; rw[2] &= ~m; rw[3] &= ~m;
    }
    inline void andnot(const Grid16& m) {
        rw[0] &= ~m.rw[0]; rw[1] &= ~m.rw[1]; rw[2] &= ~m.rw[2]; rw[3] &= ~m.rw[3];
        cw[0] &= ~m.cw[0]; cw[1] &= ~m.cw[1]; cw[2] &= ~m.cw[2]; cw[3] &= ~m.cw[3];
    }
};

static inline int igcd(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { int t = a % b; a = b; b = t; }
    return a;
}

static uint8_t g_gcd3_lut[16][16][16];
static uint8_t g_d4_comp[8][8];

// D_4 code: g = (trans << 2) | (flip_r << 1) | flip_c
static inline void d4_apply_pt(int g, int r, int c, int n, int& rr, int& cc) {
    if (g & 2) r = n - 1 - r;
    if (g & 1) c = n - 1 - c;
    if (g & 4) { rr = c; cc = r; }
    else { rr = r; cc = c; }
}

static void init_global_luts() {
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            for (int c = 0; c < 16; ++c)
                g_gcd3_lut[a][b][c] = static_cast<uint8_t>(igcd(igcd(a, b), c));

    // Identify unique composition a(b(r,c)) on a 4x4 grid using test points (0,1) and (0,2)
    for (int a = 0; a < 8; ++a) {
        for (int b = 0; b < 8; ++b) {
            int r1, c1, r2, c2;
            d4_apply_pt(b, 0, 1, 4, r1, c1);
            d4_apply_pt(a, r1, c1, 4, r1, c1);
            d4_apply_pt(b, 0, 2, 4, r2, c2);
            d4_apply_pt(a, r2, c2, 4, r2, c2);
            int found = -1;
            for (int k = 0; k < 8; ++k) {
                int kr1, kc1, kr2, kc2;
                d4_apply_pt(k, 0, 1, 4, kr1, kc1);
                d4_apply_pt(k, 0, 2, 4, kr2, kc2);
                if (kr1 == r1 && kc1 == c1 && kr2 == r2 && kc2 == c2) {
                    found = k;
                    break;
                }
            }
            if (found < 0) {
                std::cerr << "FATAL: d4_comp build failed!\n";
                std::exit(2);
            }
            g_d4_comp[a][b] = static_cast<uint8_t>(found);
        }
    }
}

struct Pt2 { int r, c; };
struct Pt3 { int u, v, w; };

struct TripleOp {
    uint8_t src[3];
    uint8_t d4[3];
    bool operator<(const TripleOp& o) const {
        for (int i = 0; i < 3; ++i) if (src[i] != o.src[i]) return src[i] < o.src[i];
        for (int i = 0; i < 3; ++i) if (d4[i] != o.d4[i]) return d4[i] < o.d4[i];
        return false;
    }
};

static TripleOp compose_op(const TripleOp& op2, const TripleOp& op1) {
    // apply op1 first, then op2
    TripleOp out;
    for (int i = 0; i < 3; ++i) {
        int s = op2.src[i];
        out.src[i] = op1.src[s];
        out.d4[i] = g_d4_comp[op2.d4[i]][op1.d4[s]];
    }
    return out;
}

static std::vector<TripleOp> build_stab_ops(int n, int x0, int y0, int z0) {
    std::vector<TripleOp> gens;
    if (x0 == y0) gens.push_back({{1, 0, 2}, {0, 0, 4}}); // (B, A, T(C))
    if (y0 == z0) gens.push_back({{0, 2, 1}, {4, 0, 0}}); // (T(A), C, B)
    if ((n & 1) == 1) {
        int half = (n - 1) / 2;
        if (x0 == half) gens.push_back({{0, 1, 2}, {0, 2, 2}}); // (A, R(B), R(C))
        if (y0 == half) gens.push_back({{0, 1, 2}, {2, 0, 1}}); // (R(A), B, K(C))
        if (z0 == half) gens.push_back({{0, 1, 2}, {1, 1, 0}}); // (K(A), K(B), C)
    }
    TripleOp id{{0, 1, 2}, {0, 0, 0}};
    std::set<TripleOp> S;
    S.insert(id);
    std::vector<TripleOp> q = {id};
    while (!q.empty()) {
        TripleOp cur = q.back();
        q.pop_back();
        for (const auto& g : gens) {
            TripleOp n1 = compose_op(cur, g);
            if (S.insert(n1).second) q.push_back(n1);
            TripleOp n2 = compose_op(g, cur);
            if (S.insert(n2).second) q.push_back(n2);
        }
    }
    std::vector<TripleOp> res;
    for (const auto& op : S) {
        if (op.src[0] == 0 && op.src[1] == 1 && op.src[2] == 2 &&
            op.d4[0] == 0 && op.d4[1] == 0 && op.d4[2] == 0) continue;
        res.push_back(op);
    }
    return res;
}

struct LayerDB {
    int n = 0;
    int N = 0;
    int M = 0;
    int num_pairs = 0;
    uint8_t pt_r[256] = {0};
    uint8_t pt_c[256] = {0};
    std::vector<int> pair_idx_lut;
    std::vector<Mask256> line_mask;
    std::vector<Grid16> line_grid;

    std::vector<std::vector<Pt2>> pts;
    std::vector<Mask256> masks;
    std::vector<std::array<int, 8>> d4_id;
    std::vector<std::array<int, 16>> row_pid;
    std::vector<std::array<int, 16>> col_pid;
    std::vector<std::array<std::array<int, 2>, 16>> row_cols;
    std::vector<std::array<std::array<int, 2>, 16>> col_rows;

    std::vector<std::vector<int>> by_row;
    std::vector<int> rc_off;
    std::vector<int> rc_data;

    inline int pair_id(int a, int b) const {
        if (a > b) std::swap(a, b);
        return pair_idx_lut[a * n + b];
    }

    inline const Mask256& get_line_mask(int r1, int c1, int r2, int c2) const {
        return line_mask[(r1 * n + c1) * N + (r2 * n + c2)];
    }

    inline const Grid16& get_line_grid(int p1, int p2) const {
        return line_grid[p1 * N + p2];
    }

    inline std::pair<const int*, int> lookup_rc(int r, int c, int pid_r, int pid_c) const {
        size_t base = (static_cast<size_t>(r * n + c) * num_pairs + pid_r) * num_pairs + pid_c;
        int s = rc_off[base];
        int e = rc_off[base + 1];
        return {rc_data.data() + s, e - s};
    }

    void init_tables(int n_) {
        init_global_luts();
        n = n_;
        N = n * n;
        for (int r = 0; r < n; ++r)
            for (int c = 0; c < n; ++c) {
                pt_r[r * n + c] = static_cast<uint8_t>(r);
                pt_c[r * n + c] = static_cast<uint8_t>(c);
            }
        num_pairs = n * (n - 1) / 2;
        pair_idx_lut.assign(N, -1);
        int id = 0;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                pair_idx_lut[a * n + b] = id++;

        line_mask.assign(static_cast<size_t>(N) * N, Mask256{});
        line_grid.assign(static_cast<size_t>(N) * N, Grid16{});
        for (int r1 = 0; r1 < n; ++r1) {
            for (int c1 = 0; c1 < n; ++c1) {
                int p1 = r1 * n + c1;
                for (int r2 = 0; r2 < n; ++r2) {
                    for (int c2 = 0; c2 < n; ++c2) {
                        int p2 = r2 * n + c2;
                        if (p1 == p2) continue;
                        Mask256& lm = line_mask[p1 * N + p2];
                        Grid16& lg = line_grid[p1 * N + p2];
                        int dr = r2 - r1, dc = c2 - c1;
                        int g = igcd(dr, dc);
                        int sr = dr / g, sc = dc / g;
                        for (int rr = r1 - sr, cc = c1 - sc; rr >= 0 && rr < n && cc >= 0 && cc < n; rr -= sr, cc -= sc) {
                            lm.set(rr * n + cc);
                            lg.set_rc(rr, cc);
                        }
                        for (int k = 1; k < g; ++k) {
                            int rr = r1 + k * sr, cc = c1 + k * sc;
                            lm.set(rr * n + cc);
                            lg.set_rc(rr, cc);
                        }
                        for (int rr = r2 + sr, cc = c2 + sc; rr >= 0 && rr < n && cc >= 0 && cc < n; rr += sr, cc += sc) {
                            lm.set(rr * n + cc);
                            lg.set_rc(rr, cc);
                        }
                    }
                }
            }
        }
    }

    bool load_layers(const std::string& path) {
        std::ifstream ifs(path);
        if (!ifs) {
            std::cerr << "Cannot open layers file: " << path << "\n";
            return false;
        }
        pts.clear(); masks.clear(); d4_id.clear();
        row_pid.clear(); col_pid.clear();
        row_cols.clear(); col_rows.clear();

        std::string line;
        while (std::getline(ifs, line)) {
            if (line.empty()) continue;
            std::vector<Pt2> v;
            Mask256 m;
            std::array<std::vector<int>, 16> rc_tmp, cr_tmp;
            std::stringstream ss(line);
            std::string tok;
            while (ss >> tok) {
                size_t comma = tok.find(',');
                if (comma == std::string::npos) return false;
                int r = std::stoi(tok.substr(0, comma));
                int c = std::stoi(tok.substr(comma + 1));
                if (r < 0 || r >= n || c < 0 || c >= n || m.test(r * n + c)) return false;
                v.push_back({r, c});
                m.set(r * n + c);
                rc_tmp[r].push_back(c);
                cr_tmp[c].push_back(r);
            }
            if (static_cast<int>(v.size()) != 2 * n) return false;
            std::array<int, 16> rpid{}, cpid{};
            std::array<std::array<int, 2>, 16> rcs{}, crs{};
            for (int i = 0; i < n; ++i) {
                if (rc_tmp[i].size() != 2 || cr_tmp[i].size() != 2) return false;
                std::sort(rc_tmp[i].begin(), rc_tmp[i].end());
                std::sort(cr_tmp[i].begin(), cr_tmp[i].end());
                rcs[i] = {rc_tmp[i][0], rc_tmp[i][1]};
                crs[i] = {cr_tmp[i][0], cr_tmp[i][1]};
                rpid[i] = pair_id(rcs[i][0], rcs[i][1]);
                cpid[i] = pair_id(crs[i][0], crs[i][1]);
            }
            int sz = static_cast<int>(v.size());
            for (int i = 0; i < sz; ++i) {
                for (int j = i + 1; j < sz; ++j) {
                    if (!m.disjoint(get_line_mask(v[i].r, v[i].c, v[j].r, v[j].c))) {
                        std::cerr << "Collinear triple in layer!\n";
                        return false;
                    }
                }
            }
            pts.push_back(std::move(v));
            masks.push_back(m);
            row_pid.push_back(rpid);
            col_pid.push_back(cpid);
            row_cols.push_back(rcs);
            col_rows.push_back(crs);
        }
        M = static_cast<int>(pts.size());
        build_d4_map();
        build_indices();
        return true;
    }

    void build_d4_map() {
        std::vector<std::pair<Mask256, int>> sorted;
        sorted.reserve(M);
        for (int i = 0; i < M; ++i) sorted.emplace_back(masks[i], i);
        std::sort(sorted.begin(), sorted.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        for (int i = 1; i < M; ++i) {
            if (sorted[i].first == sorted[i - 1].first) {
                std::cerr << "ERROR: duplicate layer in input file!\n";
                std::exit(2);
            }
        }
        d4_id.assign(M, {});
        for (int i = 0; i < M; ++i) {
            for (int g = 0; g < 8; ++g) {
                Mask256 tm;
                for (const auto& p : pts[i]) {
                    int rr, cc;
                    d4_apply_pt(g, p.r, p.c, n, rr, cc);
                    tm.set(rr * n + cc);
                }
                auto it = std::lower_bound(sorted.begin(), sorted.end(), tm,
                    [](const std::pair<Mask256, int>& e, const Mask256& val) { return e.first < val; });
                if (it == sorted.end() || !(it->first == tm)) {
                    std::cerr << "ERROR: D4 transform not closed at layer " << i << " g=" << g << "\n";
                    std::exit(2);
                }
                d4_id[i][g] = it->second;
            }
        }
    }

    void build_indices() {
        by_row.assign(static_cast<size_t>(n) * num_pairs, {});
        for (int L = 0; L < M; ++L)
            for (int r = 0; r < n; ++r)
                by_row[r * num_pairs + row_pid[L][r]].push_back(L);

        size_t total_buckets = static_cast<size_t>(N) * num_pairs * num_pairs;
        rc_off.assign(total_buckets + 1, 0);
        for (int L = 0; L < M; ++L) {
            for (int r = 0; r < n; ++r) {
                int pr = row_pid[L][r];
                for (int c = 0; c < n; ++c) {
                    int pc = col_pid[L][c];
                    rc_off[(static_cast<size_t>(r * n + c) * num_pairs + pr) * num_pairs + pc + 1]++;
                }
            }
        }
        for (size_t i = 0; i < total_buckets; ++i) rc_off[i + 1] += rc_off[i];
        rc_data.assign(rc_off[total_buckets], 0);
        std::vector<int> cur(rc_off.begin(), rc_off.end() - 1);
        for (int L = 0; L < M; ++L) {
            for (int r = 0; r < n; ++r) {
                int pr = row_pid[L][r];
                for (int c = 0; c < n; ++c) {
                    int pc = col_pid[L][c];
                    size_t base = (static_cast<size_t>(r * n + c) * num_pairs + pr) * num_pairs + pc;
                    rc_data[cur[base]++] = L;
                }
            }
        }
    }
};

static inline void project_pair_3d(
    int n, int u1, int v1, int w1, int u2, int v2, int w2, Mask256* forb
) {
    if (w1 == w2) return;
    if (w1 > w2) {
        std::swap(u1, u2);
        std::swap(v1, v2);
        std::swap(w1, w2);
    }
    int du = u2 - u1;
    int dv = v2 - v1;
    int dw = w2 - w1;
    int g = g_gcd3_lut[du < 0 ? -du : du][dv < 0 ? -dv : dv][dw];
    int su = du / g;
    int sv = dv / g;
    int sw = dw / g;
    for (int u = u1 - su, v = v1 - sv, w = w1 - sw;
         w >= 0 && u >= 0 && u < n && v >= 0 && v < n;
         u -= su, v -= sv, w -= sw) {
        forb[w].set(u * n + v);
    }
    for (int k = 1; k < g; ++k) {
        forb[w1 + k * sw].set((u1 + k * su) * n + (v1 + k * sv));
    }
    for (int u = u2 + su, v = v2 + sv, w = w2 + sw;
         w < n && u >= 0 && u < n && v >= 0 && v < n;
         u += su, v += sv, w += sw) {
        forb[w].set(u * n + v);
    }
}

struct NearFullSolver {
    const LayerDB& db;
    int n;
    int target_pts;
    mutable uint64_t nodes = 0;
    mutable uint64_t max_nodes = 0;
    mutable bool aborted = false;
    mutable std::vector<Pt2>* witness_out = nullptr;

    struct State {
        Grid16 g;
        uint8_t placed[32];
        uint8_t rc[16];
        uint8_t cc[16];
        int np;
    };

    inline bool place_point(State& s, int p) const {
        int r = db.pt_r[p];
        int c = db.pt_c[p];
        if (!s.g.test_rc(r, c)) return false;
        s.g.clr_rc(r, c);
        for (int i = 0; i < s.np; ++i) {
            s.g.andnot(db.get_line_grid(s.placed[i], p));
        }
        s.placed[s.np++] = static_cast<uint8_t>(p);
        if (++s.rc[r] == 2) s.g.clear_row(r);
        if (++s.cc[c] == 2) s.g.clear_col(c);
        return true;
    }

    inline bool quick_feasible(const State& s) const {
        int rs = 0;
        for (int r = 0; r < n; ++r) {
            int need = 2 - s.rc[r];
            if (need > 0) {
                int cnt = __builtin_popcount(s.g.get_row(r));
                if (cnt < need) {
                    rs += need - cnt;
                    if (rs > 1) return false;
                }
            }
        }
        int cs = 0;
        for (int c = 0; c < n; ++c) {
            int need = 2 - s.cc[c];
            if (need > 0) {
                int cnt = __builtin_popcount(s.g.get_col(c));
                if (cnt < need) {
                    cs += need - cnt;
                    if (cs > 1) return false;
                }
            }
        }
        return true;
    }

    bool dfs(State s) const {
        if (max_nodes > 0 && ++nodes > max_nodes) {
            aborted = true;
            return false;
        }
        uint16_t r_av[16], c_av[16];
        int r_short = 0, c_short = 0;

        while (true) {
            if (s.np >= target_pts) {
                if (witness_out) {
                    witness_out->clear();
                    for (int i = 0; i < s.np; ++i)
                        witness_out->push_back({db.pt_r[s.placed[i]], db.pt_c[s.placed[i]]});
                }
                return true;
            }
            r_short = 0; c_short = 0;
            int r_di = -1, c_di = -1;
            for (int r = 0; r < n; ++r) {
                int need = 2 - s.rc[r];
                if (need <= 0) continue;
                uint16_t m = s.g.get_row(r);
                int cnt = __builtin_popcount(m);
                r_av[r] = m;
                if (cnt < need) {
                    r_short += (need - cnt);
                    if (r_short > 1) return false;
                    r_di = r;
                }
            }
            for (int c = 0; c < n; ++c) {
                int need = 2 - s.cc[c];
                if (need <= 0) continue;
                uint16_t m = s.g.get_col(c);
                int cnt = __builtin_popcount(m);
                c_av[c] = m;
                if (cnt < need) {
                    c_short += (need - cnt);
                    if (c_short > 1) return false;
                    c_di = c;
                }
            }

            int fp = -1;
            if (r_di != -1 && r_av[r_di] != 0) {
                fp = r_di * n + __builtin_ctz(r_av[r_di]);
            } else if (c_di != -1 && c_av[c_di] != 0) {
                fp = __builtin_ctz(c_av[c_di]) * n + c_di;
            } else if (r_short == 1) {
                for (int r = 0; r < n; ++r) {
                    if (r == r_di || s.rc[r] >= 2) continue;
                    if (__builtin_popcount(r_av[r]) == 2 - s.rc[r]) {
                        fp = r * n + __builtin_ctz(r_av[r]);
                        break;
                    }
                }
            } else if (c_short == 1) {
                for (int c = 0; c < n; ++c) {
                    if (c == c_di || s.cc[c] >= 2) continue;
                    if (__builtin_popcount(c_av[c]) == 2 - s.cc[c]) {
                        fp = __builtin_ctz(c_av[c]) * n + c;
                        break;
                    }
                }
            }
            if (fp != -1) {
                if (!place_point(s, fp)) return false;
                continue;
            }
            break;
        }

        if (s.np >= target_pts) {
            if (witness_out) {
                witness_out->clear();
                for (int i = 0; i < s.np; ++i)
                    witness_out->push_back({db.pt_r[s.placed[i]], db.pt_c[s.placed[i]]});
            }
            return true;
        }

        // Row + Column MRV selection (prefer need==2 on tie)
        bool best_is_row = true;
        int best_idx = -1;
        int best_score = 100000000;
        int best_need = 0;
        uint16_t best_mask = 0;
        bool best_allow = false;

        for (int r = 0; r < n; ++r) {
            int need = 2 - s.rc[r];
            if (need <= 0) continue;
            uint16_t m = r_av[r];
            int cnt = __builtin_popcount(m);
            if (cnt == 0) continue;
            bool allow = (r_short == 0);
            int score = (need == 1) ? (cnt + (allow ? 1 : 0)) : (cnt * (cnt - 1) / 2 + (allow ? cnt : 0));
            if (score < best_score || (score == best_score && need > best_need)) {
                best_score = score; best_is_row = true; best_idx = r;
                best_need = need; best_mask = m; best_allow = allow;
            }
        }
        for (int c = 0; c < n; ++c) {
            int need = 2 - s.cc[c];
            if (need <= 0) continue;
            uint16_t m = c_av[c];
            int cnt = __builtin_popcount(m);
            if (cnt == 0) continue;
            bool allow = (c_short == 0);
            int score = (need == 1) ? (cnt + (allow ? 1 : 0)) : (cnt * (cnt - 1) / 2 + (allow ? cnt : 0));
            if (score < best_score || (score == best_score && need > best_need)) {
                best_score = score; best_is_row = false; best_idx = c;
                best_need = need; best_mask = m; best_allow = allow;
            }
        }

        if (best_idx == -1) return false;

        int cells[16];
        int nc = 0;
        uint16_t tm = best_mask;
        while (tm) {
            int b = __builtin_ctz(tm);
            cells[nc++] = best_is_row ? (best_idx * n + b) : (b * n + best_idx);
            tm &= tm - 1;
        }

        auto clear_line = [&](Grid16& gx) {
            if (best_is_row) gx.clear_row(best_idx);
            else gx.clear_col(best_idx);
        };

        if (best_need == 1) {
            for (int i = 0; i < nc; ++i) {
                State s2 = s;
                if (place_point(s2, cells[i])) {
                    clear_line(s2.g);
                    if (dfs(s2)) return true;
                    if (aborted) return false;
                }
            }
            if (best_allow) {
                State s2 = s;
                clear_line(s2.g);
                if (dfs(s2)) return true;
            }
        } else {
            for (int i = 0; i < nc; ++i) {
                State s1 = s;
                if (!place_point(s1, cells[i])) continue;
                if (!quick_feasible(s1)) continue;
                for (int j = i + 1; j < nc; ++j) {
                    int p2 = cells[j];
                    if (!s1.g.test_rc(db.pt_r[p2], db.pt_c[p2])) continue;
                    State s2 = s1;
                    if (place_point(s2, p2)) {
                        clear_line(s2.g);
                        if (dfs(s2)) return true;
                        if (aborted) return false;
                    }
                }
            }
            if (best_allow) {
                for (int i = 0; i < nc; ++i) {
                    State s2 = s;
                    if (place_point(s2, cells[i])) {
                        clear_line(s2.g);
                        if (dfs(s2)) return true;
                        if (aborted) return false;
                    }
                }
            }
        }
        return false;
    }

    // Returns 0 = IMPOSSIBLE (<=2n-2), 1 = POSSIBLE (>=2n-1), 2 = DEFERRED (hit node_cap)
    int solve_near_full(const Pt2* req, int nreq, const Mask256& fh, uint64_t node_cap,
                        std::vector<Pt2>* wit = nullptr) const {
        nodes = 0;
        max_nodes = node_cap;
        aborted = false;
        witness_out = wit;

        State s{};
        for (int i = 0; i < nreq; ++i) {
            int r = req[i].r, c = req[i].c;
            if (fh.test(r * n + c)) return 0;
            if (s.rc[r] >= 2 || s.cc[c] >= 2) return 0;
            s.rc[r]++; s.cc[c]++;
            s.placed[s.np++] = static_cast<uint8_t>(r * n + c);
        }
        for (int r = 0; r < n; ++r) {
            if (s.rc[r] >= 2) continue;
            for (int c = 0; c < n; ++c) {
                if (s.cc[c] >= 2) continue;
                int idx = r * n + c;
                if (!fh.test(idx)) s.g.set_rc(r, c);
            }
        }
        for (int i = 0; i < s.np; ++i) {
            int p = s.placed[i];
            s.g.clr_rc(db.pt_r[p], db.pt_c[p]);
        }
        for (int i = 0; i < s.np; ++i) {
            for (int j = i + 1; j < s.np; ++j) {
                s.g.andnot(db.get_line_grid(s.placed[i], s.placed[j]));
            }
        }

        bool ok = dfs(s);
        if (ok) return 1;
        return aborted ? 2 : 0;
    }
};

struct DirStats {
    uint64_t near_calls = 0;
    uint64_t near_pass = 0;
    uint64_t near_deferred = 0;
    uint64_t lfar_splits = 0;
    uint64_t lfar_instant_kills = 0;
};

struct DirState {
    int f = 1;
    int b = 0;
    uint16_t base_dead_mask = 0;
    bool use_lfar = false;
    int surv_far_cnt = 0;
    uint16_t surv_far_masks[32];
    int status = 0; // 1=REJECTED, -1=NON_REJECTING, 0=ACTIVE
    struct Uncertain {
        int h;
        int forb_cnt;
        Pt2 req[4];
        int nreq;
        Mask256 fh;
        uint8_t state; // 2=untouched/deferred, 1=possible, 0=impossible
    };
    Uncertain unc[16];
    int n_unc = 0;

    inline bool is_rejected_with_mask(uint16_t dm, int target_excess) const {
        int db = __builtin_popcount(dm);
        if (!use_lfar) return (f - db < target_excess);
        if (db < 1) return false;
        for (int i = 0; i < surv_far_cnt; ++i) {
            if (__builtin_popcount(surv_far_masks[i] | dm) < 2) return false;
        }
        return true;
    }

    inline bool is_rejected(int target_excess) const {
        return is_rejected_with_mask(base_dead_mask, target_excess);
    }

    inline bool can_ever_reject(int target_excess) const {
        uint16_t max_dm = base_dead_mask;
        for (int i = 0; i < n_unc; ++i) {
            if (unc[i].state == 2) max_dm |= static_cast<uint16_t>(1U << unc[i].h);
        }
        return is_rejected_with_mask(max_dm, target_excess);
    }
};

static bool init_dir_state(
    DirState& ds,
    const LayerDB& db,
    int fixed_h,
    int fixed_u,
    int fixed_v,
    int L_fixed,
    const std::array<std::array<int, 2>, 16>& row_v_at_w,
    const std::array<std::array<int, 2>, 16>& col_u_at_w,
    int target_excess,
    bool use_centrality,
    bool use_lfar_opt,
    DirStats& st
) {
    int n = db.n;
    ds.f = 1;
    ds.b = 0;
    ds.base_dead_mask = 0;
    ds.use_lfar = false;
    ds.surv_far_cnt = 0;
    ds.n_unc = 0;
    ds.status = 0;

    Mask256 forb[16];
    const auto& fix_pts = db.pts[L_fixed];
    for (const auto& fp : fix_pts) {
        int u1 = fp.r, v1 = fp.c;
        for (int w2 = 0; w2 < n; ++w2) {
            if (w2 == fixed_h) continue;
            project_pair_3d(n, u1, v1, fixed_h, fixed_u, row_v_at_w[w2][0], w2, forb);
            project_pair_3d(n, u1, v1, fixed_h, fixed_u, row_v_at_w[w2][1], w2, forb);
            project_pair_3d(n, u1, v1, fixed_h, col_u_at_w[w2][0], fixed_v, w2, forb);
            project_pair_3d(n, u1, v1, fixed_h, col_u_at_w[w2][1], fixed_v, w2, forb);
        }
    }
    for (int w1 = 0; w1 < n; ++w1) {
        if (w1 == fixed_h) continue;
        for (int w2 = 0; w2 < n; ++w2) {
            if (w2 == fixed_h || w2 == w1) continue;
            for (int i = 0; i < 2; ++i) {
                int v1 = row_v_at_w[w1][i];
                for (int j = 0; j < 2; ++j) {
                    project_pair_3d(n, fixed_u, v1, w1, col_u_at_w[w2][j], fixed_v, w2, forb);
                }
            }
        }
    }

    NearFullSolver solver{db, n, 2 * n - 1};
    int other_full_cnt = 0;
    int h_far = -1;
    int far_cands[32];
    int far_cands_cnt = 0;
    bool far_overflow = false;

    for (int h = 0; h < n; ++h) {
        if (h == fixed_h) continue;
        Pt2 req[4];
        int nreq = 0;
        auto add_req = [&](int r, int c) {
            for (int k = 0; k < nreq; ++k) if (req[k].r == r && req[k].c == c) return;
            req[nreq++] = {r, c};
        };
        add_req(fixed_u, row_v_at_w[h][0]);
        add_req(fixed_u, row_v_at_w[h][1]);
        add_req(col_u_at_w[h][0], fixed_v);
        add_req(col_u_at_w[h][1], fixed_v);

        for (int k = 0; k < nreq; ++k) {
            if (forb[h].test(req[k].r * n + req[k].c)) {
                ds.status = 1;
                return true;
            }
        }

        Mask256 fh = forb[h];
        for (int c = 0; c < n; ++c)
            if (c != row_v_at_w[h][0] && c != row_v_at_w[h][1]) fh.set(fixed_u * n + c);
        for (int r = 0; r < n; ++r)
            if (r != col_u_at_w[h][0] && r != col_u_at_w[h][1]) fh.set(r * n + fixed_v);
        for (int i = 0; i < nreq; ++i)
            for (int j = i + 1; j < nreq; ++j)
                fh.bor(db.get_line_mask(req[i].r, req[i].c, req[j].r, req[j].c));

        bool forbidden_full_by_center = use_centrality && (fixed_h < h && h < n - 1 - fixed_h);
        bool can_full = false;
        bool can_near_L = false;
        int pr = db.pair_id(row_v_at_w[h][0], row_v_at_w[h][1]);
        int pc = db.pair_id(col_u_at_w[h][0], col_u_at_w[h][1]);
        auto [ptr, cnt] = db.lookup_rc(fixed_u, fixed_v, pr, pc);
        int local_full_cnt = 0;
        for (int i = 0; i < cnt; ++i) {
            int hits = db.masks[ptr[i]].and_popcount(forb[h]);
            if (hits == 0) {
                can_near_L = true;
                if (!forbidden_full_by_center) {
                    can_full = true;
                    if (other_full_cnt == 0) {
                        if (local_full_cnt < 32) far_cands[local_full_cnt++] = ptr[i];
                        else far_overflow = true;
                    }
                } else {
                    break;
                }
            } else if (hits == 1) {
                can_near_L = true;
                if (forbidden_full_by_center) break;
            }
        }
        if (can_full) {
            ds.f++;
            if (other_full_cnt == 0) {
                h_far = h;
                far_cands_cnt = local_full_cnt;
            }
            other_full_cnt++;
            continue;
        }

        // Tier-1 + Unit Propagation (node_cap = 1, 0 branching!)
        int t1 = solver.solve_near_full(req, nreq, fh, 1, nullptr);
        if (t1 == 0) {
            ds.base_dead_mask |= static_cast<uint16_t>(1U << h);
            ds.b++;
            continue;
        }
        if (t1 == 1 || can_near_L) {
            continue;
        }
        auto& u = ds.unc[ds.n_unc++];
        u.h = h;
        u.forb_cnt = fh.popcount();
        u.nreq = nreq;
        for (int k = 0; k < nreq; ++k) u.req[k] = req[k];
        u.fh = fh;
        u.state = 2;
    }

    if (ds.f - ds.b < target_excess) {
        ds.status = 1;
        return true;
    }

    // Exact L_far case-split when target_excess == 1 and ds.f == 2
    if (use_lfar_opt && target_excess == 1 && ds.f == 2 && other_full_cnt == 1 && !far_overflow && far_cands_cnt > 0) {
        ds.use_lfar = true;
        ds.surv_far_cnt = 0;
        st.lfar_splits++;
        for (int fi = 0; fi < far_cands_cnt; ++fi) {
            int L_far = far_cands[fi];
            Mask256 forb2[16];
            for (int h = 0; h < n; ++h) forb2[h] = forb[h];
            for (const auto& p2 : db.pts[L_far]) {
                int u2 = p2.r, v2 = p2.c;
                for (const auto& p1 : fix_pts) {
                    project_pair_3d(n, p1.r, p1.c, fixed_h, u2, v2, h_far, forb2);
                }
                for (int w1 = 0; w1 < n; ++w1) {
                    if (w1 == fixed_h || w1 == h_far) continue;
                    project_pair_3d(n, fixed_u, row_v_at_w[w1][0], w1, u2, v2, h_far, forb2);
                    project_pair_3d(n, fixed_u, row_v_at_w[w1][1], w1, u2, v2, h_far, forb2);
                    project_pair_3d(n, col_u_at_w[w1][0], fixed_v, w1, u2, v2, h_far, forb2);
                    project_pair_3d(n, col_u_at_w[w1][1], fixed_v, w1, u2, v2, h_far, forb2);
                }
            }
            bool req_hit = false;
            uint16_t dm = ds.base_dead_mask;
            for (int h = 0; h < n; ++h) {
                if (h == fixed_h || h == h_far) continue;
                Pt2 req[4];
                int nreq = 0;
                auto add_req = [&](int r, int c) {
                    for (int k = 0; k < nreq; ++k) if (req[k].r == r && req[k].c == c) return;
                    req[nreq++] = {r, c};
                };
                add_req(fixed_u, row_v_at_w[h][0]);
                add_req(fixed_u, row_v_at_w[h][1]);
                add_req(col_u_at_w[h][0], fixed_v);
                add_req(col_u_at_w[h][1], fixed_v);
                for (int k = 0; k < nreq; ++k) {
                    if (forb2[h].test(req[k].r * n + req[k].c)) {
                        req_hit = true;
                        break;
                    }
                }
                if (req_hit) break;
                if ((dm >> h) & 1U) continue;
                Mask256 fh2 = forb2[h];
                for (int c = 0; c < n; ++c)
                    if (c != row_v_at_w[h][0] && c != row_v_at_w[h][1]) fh2.set(fixed_u * n + c);
                for (int r = 0; r < n; ++r)
                    if (r != col_u_at_w[h][0] && r != col_u_at_w[h][1]) fh2.set(r * n + fixed_v);
                for (int i = 0; i < nreq; ++i)
                    for (int j = i + 1; j < nreq; ++j)
                        fh2.bor(db.get_line_mask(req[i].r, req[i].c, req[j].r, req[j].c));
                if (solver.solve_near_full(req, nreq, fh2, 1, nullptr) == 0) {
                    dm |= static_cast<uint16_t>(1U << h);
                    if (__builtin_popcount(dm) >= 2) break;
                }
            }
            if (!req_hit && __builtin_popcount(dm) < 2) {
                ds.surv_far_masks[ds.surv_far_cnt++] = dm;
            }
        }
        if (ds.is_rejected(target_excess)) {
            st.lfar_instant_kills++;
            ds.status = 1;
            return true;
        }
    }

    if (!ds.can_ever_reject(target_excess)) {
        ds.status = -1;
        return false;
    }
    return false;
}

static void extract_z_src(const LayerDB& db, int A, int B,
    std::array<std::array<int, 2>, 16>& rv, std::array<std::array<int, 2>, 16>& cu) {
    rv = db.col_rows[A]; cu = db.col_rows[B];
}
static void extract_x_src(const LayerDB& db, int B, int C,
    std::array<std::array<int, 2>, 16>& rv, std::array<std::array<int, 2>, 16>& cu) {
    rv = db.row_cols[B]; cu = db.row_cols[C];
}
static void extract_y_src(const LayerDB& db, int A, int C,
    std::array<std::array<int, 2>, 16>& rv, std::array<std::array<int, 2>, 16>& cu) {
    rv = db.row_cols[A]; cu = db.col_rows[C];
}

static bool triple_union_valid_3d_bruteforce(const LayerDB& db, int x0, int y0, int z0, int A, int B, int C) {
    std::vector<Pt3> pts;
    auto add = [&](int x, int y, int z) {
        for (const auto& p : pts) if (p.u == x && p.v == y && p.w == z) return;
        pts.push_back({x, y, z});
    };
    for (const auto& p : db.pts[A]) add(x0, p.r, p.c);
    for (const auto& p : db.pts[B]) add(p.r, y0, p.c);
    for (const auto& p : db.pts[C]) add(p.r, p.c, z0);
    int k = static_cast<int>(pts.size());
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            int dx1 = pts[j].u - pts[i].u, dy1 = pts[j].v - pts[i].v, dz1 = pts[j].w - pts[i].w;
            for (int l = j + 1; l < k; ++l) {
                int dx2 = pts[l].u - pts[i].u, dy2 = pts[l].v - pts[i].v, dz2 = pts[l].w - pts[i].w;
                if (dy1 * dz2 - dz1 * dy2 == 0 && dz1 * dx2 - dx1 * dz2 == 0 && dx1 * dy2 - dy1 * dx2 == 0)
                    return false;
            }
        }
    }
    return true;
}

static bool verify_2d_witness(int n, const std::vector<Pt2>& wit, const Pt2* req, int nreq, const Mask256& fh) {
    if (static_cast<int>(wit.size()) < 2 * n - 1) return false;
    Mask256 seen;
    for (const auto& p : wit) {
        if (p.r < 0 || p.r >= n || p.c < 0 || p.c >= n) return false;
        int idx = p.r * n + p.c;
        if (fh.test(idx) || seen.test(idx)) return false;
        seen.set(idx);
    }
    for (int i = 0; i < nreq; ++i) {
        if (!seen.test(req[i].r * n + req[i].c)) return false;
    }
    int k = static_cast<int>(wit.size());
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            int dr1 = wit[j].r - wit[i].r, dc1 = wit[j].c - wit[i].c;
            for (int l = j + 1; l < k; ++l) {
                int dr2 = wit[l].r - wit[i].r, dc2 = wit[l].c - wit[i].c;
                if (dr1 * dc2 == dc1 * dr2) return false;
            }
        }
    return true;
}

struct SolveOptions {
    bool use_centrality = true;
    bool use_stab = true;
    bool use_lfar = true;
    bool verbose = true;
    int start_idx = 1;
    int end_idx = 0;
};

static int solve_instance(const LayerDB& db, int target, const SolveOptions& opt) {
    int n = db.n;
    int target_excess = target - n * (2 * n - 1);
    auto t0 = std::chrono::steady_clock::now();

    int half = (n - 1) / 2;
    struct Htriple { int x0, y0, z0; };
    std::vector<Htriple> htriples;
    for (int x0 = 0; x0 <= half; ++x0)
        for (int y0 = x0; y0 <= half; ++y0)
            for (int z0 = y0; z0 <= half; ++z0)
                htriples.push_back({x0, y0, z0});

    int n_tri = static_cast<int>(htriples.size());
    int lo_idx = std::max(1, opt.start_idx);
    int hi_idx = (opt.end_idx <= 0 || opt.end_idx > n_tri) ? n_tri : opt.end_idx;
    if (lo_idx > hi_idx) {
        std::cerr << "Invalid triple range: " << lo_idx << ".." << hi_idx << " (total=" << n_tri << ")\n";
        return 1;
    }

    if (opt.verbose) {
        std::cout << "[n=" << n << "] Loaded & validated " << db.M << " layers; proving a(" << n
                  << ") <= " << (target - 1) << " (target=" << target << ", excess=" << target_excess
                  << ", range=" << lo_idx << ".." << hi_idx << "/" << n_tri
                  << ", centrality=" << opt.use_centrality << ", stab=" << opt.use_stab
                  << ", lfar=" << opt.use_lfar << ", threads=" << omp_get_max_threads() << ")" << std::endl;
    }

    uint64_t tot_matched = 0, tot_sym_skipped = 0, tot_valid = 0;
    uint64_t tot_px = 0, tot_py = 0, tot_pz = 0, tot_unres = 0;
    uint64_t tot_nc = 0, tot_np = 0, tot_nd = 0, tot_lfs = 0, tot_lfk = 0;

    static const std::pair<uint64_t, int> tiers[6] = {
        {500, 3}, {3000, 6}, {15000, 6}, {80000, 6}, {400000, 12}, {0, 100}
    };

    for (size_t ti = static_cast<size_t>(lo_idx - 1); ti < static_cast<size_t>(hi_idx); ++ti) {
        int x0 = htriples[ti].x0, y0 = htriples[ti].y0, z0 = htriples[ti].z0;
        std::vector<TripleOp> stab_ops = opt.use_stab ? build_stab_ops(n, x0, y0, z0) : std::vector<TripleOp>{};

        uint64_t matched = 0, sym_skipped = 0, valid = 0;
        uint64_t px = 0, py = 0, pz = 0, unres = 0;
        uint64_t nc = 0, np = 0, nd = 0, lfs = 0, lfk = 0;
        int bins_done = 0;
        int next_pct = 10;
        double last_report_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double tri_start_s = last_report_s;

        #pragma omp parallel reduction(+:matched,sym_skipped,valid,px,py,pz,unres,nc,np,nd,lfs,lfk)
        {
            DirStats st;
            NearFullSolver nfs{db, n, 2 * n - 1};
            #pragma omp for schedule(dynamic, 1)
            for (int pid_z = 0; pid_z < db.num_pairs; ++pid_z) {
                const auto& As = db.by_row[y0 * db.num_pairs + pid_z];
                const auto& Bs = db.by_row[x0 * db.num_pairs + pid_z];
                if (!As.empty() && !Bs.empty()) {
                    for (int A : As) {
                        int pr_C = db.col_pid[A][z0];
                        for (int B : Bs) {
                            if (opt.use_stab && x0 == y0 && B < A) continue;
                            int pc_C = db.col_pid[B][z0];
                            auto [cptr, ccnt] = db.lookup_rc(x0, y0, pr_C, pc_C);
                            if (ccnt == 0) continue;

                            bool forb_built = false;
                            Mask256 forb_C;
                            std::array<std::array<int, 2>, 16> rv_z, cu_z;

                            for (int ci = 0; ci < ccnt; ++ci) {
                                int C = cptr[ci];
                                matched++;
                                if (!stab_ops.empty()) {
                                    int cur[3] = {A, B, C};
                                    bool non_canon = false;
                                    for (const auto& op : stab_ops) {
                                        int i0 = db.d4_id[cur[op.src[0]]][op.d4[0]];
                                        if (i0 < A) { non_canon = true; break; }
                                        if (i0 > A) continue;
                                        int i1 = db.d4_id[cur[op.src[1]]][op.d4[1]];
                                        if (i1 < B) { non_canon = true; break; }
                                        if (i1 > B) continue;
                                        int i2 = db.d4_id[cur[op.src[2]]][op.d4[2]];
                                        if (i2 < C) { non_canon = true; break; }
                                    }
                                    if (non_canon) { sym_skipped++; continue; }
                                }
                                if (!forb_built) {
                                    forb_built = true;
                                    for (const auto& pa : db.pts[A]) {
                                        int yp = pa.r, zp = pa.c;
                                        if (zp == z0) continue;
                                        for (const auto& pb : db.pts[B]) {
                                            int xq = pb.r, zq = pb.c;
                                            if (zq == z0 || zq == zp) continue;
                                            int dz = zq - zp, num = z0 - zp;
                                            if (dz < 0) { dz = -dz; num = -num; }
                                            int dx = (xq - x0) * num, dy = (y0 - yp) * num;
                                            if (dx % dz == 0 && dy % dz == 0) {
                                                int xc = x0 + dx / dz, yc = yp + dy / dz;
                                                if (xc >= 0 && xc < n && yc >= 0 && yc < n) forb_C.set(xc * n + yc);
                                            }
                                        }
                                    }
                                    extract_z_src(db, A, B, rv_z, cu_z);
                                }
                                if (!db.masks[C].disjoint(forb_C)) continue;
                                valid++;

                                DirState dirs[3];
                                std::array<std::array<int, 2>, 16> rv_x, cu_x, rv_y, cu_y;
                                extract_x_src(db, B, C, rv_x, cu_x);
                                if (init_dir_state(dirs[0], db, x0, y0, z0, A, rv_x, cu_x, target_excess, opt.use_centrality, opt.use_lfar, st)) {
                                    px++; continue;
                                }
                                extract_y_src(db, A, C, rv_y, cu_y);
                                if (init_dir_state(dirs[1], db, y0, x0, z0, B, rv_y, cu_y, target_excess, opt.use_centrality, opt.use_lfar, st)) {
                                    py++; continue;
                                }
                                if (init_dir_state(dirs[2], db, z0, x0, y0, C, rv_z, cu_z, target_excess, opt.use_centrality, opt.use_lfar, st)) {
                                    pz++; continue;
                                }

                                // Pooled iterative deepening across active directions
                                struct PoolItem { uint8_t one_shot; uint8_t fc; uint8_t d; uint8_t ui; };
                                PoolItem pool[48];
                                int npool = 0;
                                for (int d = 0; d < 3; ++d) {
                                    if (dirs[d].status != 0) continue;
                                    for (int ui = 0; ui < dirs[d].n_unc; ++ui) {
                                        uint16_t dm_try = dirs[d].base_dead_mask | static_cast<uint16_t>(1U << dirs[d].unc[ui].h);
                                        uint8_t osk = dirs[d].is_rejected_with_mask(dm_try, target_excess) ? 1 : 0;
                                        pool[npool++] = {osk, static_cast<uint8_t>(dirs[d].unc[ui].forb_cnt),
                                                         static_cast<uint8_t>(d), static_cast<uint8_t>(ui)};
                                    }
                                }
                                std::sort(pool, pool + npool, [](const PoolItem& a, const PoolItem& b) {
                                    if (a.one_shot != b.one_shot) return a.one_shot > b.one_shot;
                                    return a.fc > b.fc;
                                });

                                bool rejected = false;
                                for (int tr = 0; tr < 6 && !rejected; ++tr) {
                                    uint64_t bgt = tiers[tr].first;
                                    int lim = std::min(npool, tiers[tr].second);
                                    for (int pi = 0; pi < lim; ++pi) {
                                        int d = pool[pi].d;
                                        if (dirs[d].status != 0) continue;
                                        auto& u = dirs[d].unc[pool[pi].ui];
                                        if (u.state != 2) continue;
                                        st.near_calls++;
                                        int res = nfs.solve_near_full(u.req, u.nreq, u.fh, bgt, nullptr);
                                        if (res == 1) {
                                            st.near_pass++;
                                            u.state = 1;
                                            if (!dirs[d].can_ever_reject(target_excess)) dirs[d].status = -1;
                                        } else if (res == 0) {
                                            u.state = 0;
                                            dirs[d].base_dead_mask |= static_cast<uint16_t>(1U << u.h);
                                            dirs[d].b++;
                                            if (dirs[d].is_rejected(target_excess)) {
                                                dirs[d].status = 1;
                                                if (d == 0) px++;
                                                else if (d == 1) py++;
                                                else pz++;
                                                rejected = true;
                                                break;
                                            }
                                        } else {
                                            st.near_deferred++;
                                        }
                                    }
                                }
                                if (!rejected) {
                                    unres++;
                                    #pragma omp critical
                                    std::cout << "  [UNRESOLVED] (" << x0 << "," << y0 << "," << z0
                                              << ") A=" << A << " B=" << B << " C=" << C << std::endl;
                                }
                            }
                        }
                    }
                }
                if (opt.verbose) {
                    #pragma omp critical
                    {
                        bins_done++;
                        double now = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        int pct = (bins_done * 100) / db.num_pairs;
                        if ((now - tri_start_s >= 10.0) && (pct >= next_pct || now - last_report_s >= 15.0)) {
                            std::cout << "    .. (" << x0 << "," << y0 << "," << z0 << ") "
                                      << bins_done << "/" << db.num_pairs << " (" << pct << "%) "
                                      << "t=" << std::fixed << std::setprecision(1) << (now - tri_start_s) << "s"
                                      << std::endl;
                            while (next_pct <= pct) next_pct += 10;
                            last_report_s = now;
                        }
                    }
                }
            }
            nc += st.near_calls;
            np += st.near_pass;
            nd += st.near_deferred;
            lfs += st.lfar_splits;
            lfk += st.lfar_instant_kills;
        }

        tot_matched += matched; tot_sym_skipped += sym_skipped; tot_valid += valid;
        tot_px += px; tot_py += py; tot_pz += pz; tot_unres += unres;
        tot_nc += nc; tot_np += np; tot_nd += nd; tot_lfs += lfs; tot_lfk += lfk;

        if (opt.verbose) {
            double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "  [" << (ti + 1) << "/" << htriples.size() << "] "
                      << "(" << x0 << "," << y0 << "," << z0 << ") "
                      << "match=" << matched << " skip=" << sym_skipped << " valid=" << valid
                      << " px=" << px << " py=" << py << " pz=" << pz
                      << " unres=" << unres << " near=" << nc << "/" << np << "/" << nd
                      << " lfar=" << lfk << "/" << lfs
                      << " dt=" << std::fixed << std::setprecision(2) << (elapsed - tri_start_s) << "s"
                      << " t=" << elapsed << "s" << std::endl;
        }
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (opt.verbose) {
        std::cout << "[SUMMARY n=" << n << " range=" << lo_idx << ".." << hi_idx << "/" << n_tri << "] matched=" << tot_matched
                  << " sym_skipped=" << tot_sym_skipped
                  << " valid=" << tot_valid
                  << " pruned_x=" << tot_px << " pruned_y=" << tot_py << " pruned_z=" << tot_pz
                  << " near_calls=" << tot_nc << " near_pass=" << tot_np << " near_deferred=" << tot_nd
                  << " lfar_instant=" << tot_lfk << "/" << tot_lfs
                  << " unresolved=" << tot_unres
                  << " total_s=" << std::fixed << std::setprecision(3) << total_s << std::endl;
        if (tot_unres == 0) {
            if (lo_idx == 1 && hi_idx == n_tri)
                std::cout << "PASS a(" << n << ") <= " << (target - 1) << std::endl;
            else
                std::cout << "PASS_RANGE " << lo_idx << ".." << hi_idx << "/" << n_tri
                          << " a(" << n << ") <= " << (target - 1) << std::endl;
        } else {
            std::cout << "UNRESOLVED (" << tot_unres << " surviving triples)" << std::endl;
        }
    }
    return tot_unres == 0 ? 0 : 2;
}

static int run_selftest(const std::string& layers9_path) {
    std::cout << "=== Running three_axis_ub selftests ===" << std::endl;
    // Test 1: n=2 target=7 survives all 3 directions
    {
        LayerDB db2;
        db2.init_tables(2);
        std::string tmp = "/tmp/selftest_layers_n2.txt";
        { std::ofstream ofs(tmp); ofs << "0,0 0,1 1,0 1,1\n"; }
        if (!db2.load_layers(tmp)) return 1;
        std::remove(tmp.c_str());
        DirStats st;
        std::array<std::array<int, 2>, 16> rv, cu;
        for (int dir = 0; dir < 3; ++dir) {
            if (dir == 0) extract_z_src(db2, 0, 0, rv, cu);
            else if (dir == 1) extract_x_src(db2, 0, 0, rv, cu);
            else extract_y_src(db2, 0, 0, rv, cu);
            DirState ds;
            if (init_dir_state(ds, db2, 0, 0, 0, 0, rv, cu, 1, true, true, st)) {
                std::cerr << "FAIL Test 1: n=2 target=7 falsely rejected on dir=" << dir << "\n";
                return 1;
            }
        }
        std::cout << "  [PASS] Test 1: n=2 target=7 survives all 3 directions." << std::endl;
    }

    LayerDB db9;
    db9.init_tables(9);
    if (!db9.load_layers(layers9_path)) return 1;

    // Test 2: n=9 union & all-3-dir projections match brute-force
    {
        int n = 9, x0 = 0, y0 = 0, z0 = 0;
        int tested = 0, mismatches = 0, valid_found = 0;
        for (int pid_z = 0; pid_z < db9.num_pairs && tested < 200; ++pid_z) {
            const auto& As = db9.by_row[y0 * db9.num_pairs + pid_z];
            const auto& Bs = db9.by_row[x0 * db9.num_pairs + pid_z];
            for (int A : As) {
                if (tested >= 200) break;
                for (int B : Bs) {
                    if (tested >= 200) break;
                    auto [cptr, ccnt] = db9.lookup_rc(x0, y0, db9.col_pid[A][z0], db9.col_pid[B][z0]);
                    if (ccnt == 0) continue;
                    Mask256 forb_C;
                    for (const auto& pa : db9.pts[A]) {
                        int yp = pa.r, zp = pa.c;
                        if (zp == z0) continue;
                        for (const auto& pb : db9.pts[B]) {
                            int xq = pb.r, zq = pb.c;
                            if (zq == z0 || zq == zp) continue;
                            int dz = zq - zp, num = z0 - zp;
                            if (dz < 0) { dz = -dz; num = -num; }
                            int dx = (xq - x0) * num, dy = (y0 - yp) * num;
                            if (dx % dz == 0 && dy % dz == 0) {
                                int xc = x0 + dx / dz, yc = yp + dy / dz;
                                if (xc >= 0 && xc < n && yc >= 0 && yc < n) forb_C.set(xc * n + yc);
                            }
                        }
                    }
                    for (int ci = 0; ci < ccnt && tested < 200; ++ci) {
                        int C = cptr[ci];
                        bool fast_ok = db9.masks[C].disjoint(forb_C);
                        bool bf_ok = triple_union_valid_3d_bruteforce(db9, x0, y0, z0, A, B, C);
                        if (fast_ok != bf_ok) mismatches++;
                        if (fast_ok) valid_found++;
                        if (fast_ok && valid_found <= 10) {
                            std::vector<Pt3> uni;
                            auto add_u = [&](int x, int y, int z) {
                                for (const auto& q : uni) if (q.u == x && q.v == y && q.w == z) return;
                                uni.push_back({x, y, z});
                            };
                            for (const auto& p : db9.pts[A]) add_u(x0, p.r, p.c);
                            for (const auto& p : db9.pts[B]) add_u(p.r, y0, p.c);
                            for (const auto& p : db9.pts[C]) add_u(p.r, p.c, z0);
                            for (int dir = 0; dir < 3; ++dir) {
                                int fh = (dir == 0 ? z0 : (dir == 1 ? x0 : y0));
                                int fu = (dir == 0 ? x0 : (dir == 1 ? y0 : x0));
                                int fv = (dir == 0 ? y0 : (dir == 1 ? z0 : z0));
                                int Lf = (dir == 0 ? C : (dir == 1 ? A : B));
                                std::array<std::array<int, 2>, 16> rv, cu;
                                if (dir == 0) extract_z_src(db9, A, B, rv, cu);
                                else if (dir == 1) extract_x_src(db9, B, C, rv, cu);
                                else extract_y_src(db9, A, C, rv, cu);
                                Mask256 forb[16];
                                for (const auto& fp : db9.pts[Lf]) {
                                    for (int w2 = 0; w2 < n; ++w2) {
                                        if (w2 == fh) continue;
                                        project_pair_3d(n, fp.r, fp.c, fh, fu, rv[w2][0], w2, forb);
                                        project_pair_3d(n, fp.r, fp.c, fh, fu, rv[w2][1], w2, forb);
                                        project_pair_3d(n, fp.r, fp.c, fh, cu[w2][0], fv, w2, forb);
                                        project_pair_3d(n, fp.r, fp.c, fh, cu[w2][1], fv, w2, forb);
                                    }
                                }
                                for (int w1 = 0; w1 < n; ++w1) {
                                    if (w1 == fh) continue;
                                    for (int w2 = 0; w2 < n; ++w2) {
                                        if (w2 == fh || w2 == w1) continue;
                                        for (int i = 0; i < 2; ++i)
                                            for (int j = 0; j < 2; ++j)
                                                project_pair_3d(n, fu, rv[w1][i], w1, cu[w2][j], fv, w2, forb);
                                    }
                                }
                                for (int w = 0; w < n; ++w) {
                                    if (w == fh) continue;
                                    for (int u = 0; u < n; ++u) {
                                        for (int v = 0; v < n; ++v) {
                                            if (u == fu || v == fv) continue;
                                            int x = (dir == 0 ? u : (dir == 1 ? w : u));
                                            int y = (dir == 0 ? v : (dir == 1 ? u : w));
                                            int z = (dir == 0 ? w : (dir == 1 ? v : v));
                                            bool bf_forb = false;
                                            for (size_t p1 = 0; p1 < uni.size() && !bf_forb; ++p1) {
                                                int dx1 = uni[p1].u - x, dy1 = uni[p1].v - y, dz1 = uni[p1].w - z;
                                                for (size_t p2 = p1 + 1; p2 < uni.size(); ++p2) {
                                                    int dx2 = uni[p2].u - x, dy2 = uni[p2].v - y, dz2 = uni[p2].w - z;
                                                    if (dy1 * dz2 - dz1 * dy2 == 0 && dz1 * dx2 - dx1 * dz2 == 0 && dx1 * dy2 - dy1 * dx2 == 0) {
                                                        int w1 = (dir == 0 ? uni[p1].w : (dir == 1 ? uni[p1].u : uni[p1].v));
                                                        int w2 = (dir == 0 ? uni[p2].w : (dir == 1 ? uni[p2].u : uni[p2].v));
                                                        if (w1 == w && w2 == w) continue;
                                                        bf_forb = true;
                                                        break;
                                                    }
                                                }
                                            }
                                            if (forb[w].test(u * n + v) != bf_forb) {
                                                std::cerr << "FAIL Test 2 dir=" << dir << " (" << x << "," << y << "," << z << ")\n";
                                                return 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        tested++;
                    }
                }
            }
        }
        if (mismatches != 0 || valid_found == 0) return 1;
        std::cout << "  [PASS] Test 2: n=9 union & all-3-dir projections match brute-force ("
                  << tested << " triples, " << valid_found << " valid, 0 mismatches)." << std::endl;
    }

    // Test 3: NearFullSolver exhaustive 2n/2n-1/2n-2 + 50 real n=9 slice witnesses verified
    {
        NearFullSolver nfs{db9, 9, 17};
        int fu = 0, fv = 0;
        Pt2 req[4];
        int nreq = 0;
        auto add = [&](int r, int c) {
            for (int k = 0; k < nreq; ++k) if (req[k].r == r && req[k].c == c) return;
            req[nreq++] = {r, c};
        };
        add(fu, db9.row_cols[0][fu][0]); add(fu, db9.row_cols[0][fu][1]);
        add(db9.col_rows[0][fv][0], fv); add(db9.col_rows[0][fv][1], fv);
        Mask256 forb_only_layer;
        for (int r = 0; r < 9; ++r)
            for (int c = 0; c < 9; ++c)
                if (!db9.masks[0].test(r * 9 + c)) forb_only_layer.set(r * 9 + c);
        std::vector<Pt2> wit;
        if (nfs.solve_near_full(req, nreq, forb_only_layer, 0, &wit) != 1 || !verify_2d_witness(9, wit, req, nreq, forb_only_layer)) {
            std::cerr << "FAIL Test 3a\n"; return 1;
        }
        std::vector<int> non_req;
        for (const auto& p : db9.pts[0]) if (p.r != fu && p.c != fv) non_req.push_back(p.r * 9 + p.c);
        for (int cell : non_req) {
            Mask256 f1 = forb_only_layer; f1.set(cell);
            if (nfs.solve_near_full(req, nreq, f1, 0, &wit) != 1 || !verify_2d_witness(9, wit, req, nreq, f1)) {
                std::cerr << "FAIL Test 3b on cell " << cell << "\n"; return 1;
            }
        }
        for (size_t i = 0; i < non_req.size(); ++i) {
            for (size_t j = i + 1; j < non_req.size(); ++j) {
                Mask256 f2 = forb_only_layer; f2.set(non_req[i]); f2.set(non_req[j]);
                if (nfs.solve_near_full(req, nreq, f2, 0, nullptr) != 0) {
                    std::cerr << "FAIL Test 3c\n"; return 1;
                }
            }
        }
        // Check 50 real n=9 uncertain slices (verify every SAT witness and cross-check UNSAT/SAT)
        int checked_slices = 0, sat_verified = 0, unsat_seen = 0;
        DirStats st;
        for (int pid_z = 0; pid_z < db9.num_pairs && checked_slices < 50; ++pid_z) {
            const auto& As = db9.by_row[0 * db9.num_pairs + pid_z];
            const auto& Bs = db9.by_row[0 * db9.num_pairs + pid_z];
            for (int A : As) {
                if (checked_slices >= 50) break;
                for (int B : Bs) {
                    if (checked_slices >= 50) break;
                    auto [cptr, ccnt] = db9.lookup_rc(0, 0, db9.col_pid[A][0], db9.col_pid[B][0]);
                    if (ccnt == 0) continue;
                    std::array<std::array<int, 2>, 16> rv, cu;
                    extract_z_src(db9, A, B, rv, cu);
                    DirState ds;
                    init_dir_state(ds, db9, 0, 0, 0, cptr[0], rv, cu, 1, true, false, st);
                    for (int ui = 0; ui < ds.n_unc && checked_slices < 50; ++ui) {
                        auto& u = ds.unc[ui];
                        int res = nfs.solve_near_full(u.req, u.nreq, u.fh, 0, &wit);
                        if (res == 1) {
                            if (!verify_2d_witness(9, wit, u.req, u.nreq, u.fh)) {
                                std::cerr << "FAIL Test 3d: invalid 2d witness!\n"; return 1;
                            }
                            sat_verified++;
                        } else if (res == 0) {
                            unsat_seen++;
                        } else {
                            std::cerr << "FAIL Test 3d: unexpected deferral\n"; return 1;
                        }
                        checked_slices++;
                    }
                }
            }
        }
        std::cout << "  [PASS] Test 3: NearFullSolver exhaustive 2n/2n-1/2n-2 ("
                  << non_req.size() << " single, " << (non_req.size() * (non_req.size() - 1) / 2)
                  << " pair) + " << checked_slices << " real n=9 slices ("
                  << sat_verified << " SAT witnesses verified, " << unsat_seen << " UNSAT)." << std::endl;
    }

    // Test 4: Stab_{B_3}(x0, y0, z0) exact 3D point-set bijection verification on n=9
    {
        int n = 9;
        auto check_stab = [&](int x0, int y0, int z0, int expect_ord) {
            auto ops = build_stab_ops(n, x0, y0, z0);
            if (static_cast<int>(ops.size()) + 1 != expect_ord) {
                std::cerr << "FAIL Test 4: |Stab(" << x0 << "," << y0 << "," << z0 << ")|="
                          << (ops.size() + 1) << " expected " << expect_ord << "\n";
                return false;
            }
            // Find one matched triple (A,B,C) at (x0,y0,z0)
            int A = -1, B = -1, C = -1;
            for (int pid_z = 0; pid_z < db9.num_pairs && C == -1; ++pid_z) {
                const auto& As = db9.by_row[y0 * db9.num_pairs + pid_z];
                const auto& Bs = db9.by_row[x0 * db9.num_pairs + pid_z];
                for (int a : As) {
                    if (C != -1) break;
                    for (int b : Bs) {
                        auto [cptr, ccnt] = db9.lookup_rc(x0, y0, db9.col_pid[a][z0], db9.col_pid[b][z0]);
                        if (ccnt > 0) { A = a; B = b; C = cptr[0]; break; }
                    }
                }
            }
            if (C == -1) { std::cerr << "FAIL Test 4: no matched triple\n"; return false; }
            auto collect_pts = [&](int a, int b, int c) {
                std::set<std::array<int, 3>> S;
                for (const auto& p : db9.pts[a]) S.insert({x0, p.r, p.c});
                for (const auto& p : db9.pts[b]) S.insert({p.r, y0, p.c});
                for (const auto& p : db9.pts[c]) S.insert({p.r, p.c, z0});
                return S;
            };
            auto S0 = collect_pts(A, B, C);
            int cur[3] = {A, B, C};
            // Verify every op maps S0 onto collect_pts(op(A,B,C)) under some B_3 isometry fixing (x0,y0,z0)
            std::vector<std::pair<std::array<int, 3>, std::array<int, 3>>> b3;
            std::array<int, 3> p = {0, 1, 2};
            do {
                for (int fm = 0; fm < 8; ++fm) {
                    std::array<int, 3> f = {(fm >> 2) & 1, (fm >> 1) & 1, fm & 1};
                    int c0[3] = {x0, y0, z0};
                    int o0[3];
                    for (int i = 0; i < 3; ++i) o0[i] = f[i] ? (n - 1 - c0[p[i]]) : c0[p[i]];
                    if (o0[0] == x0 && o0[1] == y0 && o0[2] == z0) b3.push_back({p, f});
                }
            } while (std::next_permutation(p.begin(), p.end()));
            for (const auto& op : ops) {
                int i0 = db9.d4_id[cur[op.src[0]]][op.d4[0]];
                int i1 = db9.d4_id[cur[op.src[1]]][op.d4[1]];
                int i2 = db9.d4_id[cur[op.src[2]]][op.d4[2]];
                auto S1 = collect_pts(i0, i1, i2);
                bool matched_b3 = false;
                for (const auto& [perm, fl] : b3) {
                    std::set<std::array<int, 3>> Simg;
                    for (const auto& q : S0) {
                        std::array<int, 3> r;
                        for (int i = 0; i < 3; ++i) r[i] = fl[i] ? (n - 1 - q[perm[i]]) : q[perm[i]];
                        Simg.insert(r);
                    }
                    if (Simg == S1) { matched_b3 = true; break; }
                }
                if (!matched_b3) {
                    std::cerr << "FAIL Test 4: op failed B3 bijection at (" << x0 << "," << y0 << "," << z0 << ")\n";
                    return false;
                }
            }
            return true;
        };
        if (!check_stab(0, 0, 0, 6) || !check_stab(0, 0, 4, 4) || !check_stab(4, 4, 4, 48)) return 1;
        std::cout << "  [PASS] Test 4: Stab_{B_3} verified exact (|Stab|=6, 4, 48 on n=9)." << std::endl;
    }

    // Test 5: Full n=9 cross-check across default, --no-stab, --no-lfar
    {
        SolveOptions o1{true, true, true, false, 1, 0};
        SolveOptions o2{true, false, true, false, 1, 0};
        SolveOptions o3{true, true, false, false, 1, 0};
        if (solve_instance(db9, 154, o1) != 0 ||
            solve_instance(db9, 154, o2) != 0 ||
            solve_instance(db9, 154, o3) != 0) {
            std::cerr << "FAIL Test 5: n=9 cross-check failed!\n";
            return 1;
        }
        std::cout << "  [PASS] Test 5: n=9 passes a(9)<=153 with default, --no-stab, and --no-lfar." << std::endl;
    }
    return 0;
}

int main(int argc, char** argv) {
    int n = 0;
    int target = -1;
    bool selftest = false;
    SolveOptions opt;
    std::string layers_path;
    std::string layers9_path = "./upper_bounds/layers_n9.txt";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--target" && i + 1 < argc) target = std::stoi(argv[++i]);
        else if (a == "--layers" && i + 1 < argc) layers_path = argv[++i];
        else if (a == "--layers9" && i + 1 < argc) layers9_path = argv[++i];
        else if (a == "--start-idx" && i + 1 < argc) opt.start_idx = std::stoi(argv[++i]);
        else if (a == "--end-idx" && i + 1 < argc) opt.end_idx = std::stoi(argv[++i]);
        else if (a == "--selftest") selftest = true;
        else if (a == "--no-centrality") opt.use_centrality = false;
        else if (a == "--no-stab") opt.use_stab = false;
        else if (a == "--no-lfar") opt.use_lfar = false;
        else { std::cerr << "Unknown arg: " << a << "\n"; return 1; }
    }

    if (selftest) return run_selftest(layers9_path);
    if (n < 2 || n > 16 || layers_path.empty()) {
        std::cerr << "Usage: three_axis_ub --n N --layers PATH [--target T] [--start-idx S] [--end-idx E] [--no-centrality] [--no-stab] [--no-lfar]\n";
        return 1;
    }
    if (target < 0) target = n * (2 * n - 1) + 1;
    if (target < n * (2 * n - 1) + 1) {
        std::cerr << "Target must be >= n*(2n-1)+1 = " << (n * (2 * n - 1) + 1) << "\n";
        return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    LayerDB db;
    db.init_tables(n);
    if (!db.load_layers(layers_path)) return 1;
    double t_load = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[n=" << n << "] Loaded & validated " << db.M << " layers in "
              << std::fixed << std::setprecision(3) << t_load << "s" << std::endl;
    return solve_instance(db, target, opt);
}
