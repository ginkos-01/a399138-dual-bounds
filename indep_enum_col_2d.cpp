// Independent column-axis exhaustive enumerator for 2n-point 2D NTIL layers.
// Shares NO code, data structures, or D_4 symmetry with full_layer_ub.cpp:
//   - Branches column-by-column (MRV column selection with forced-row propagation)
//     rather than row-by-row.
//   - Uses a 32-byte column-packed ColMask bitboard populated directly from the
//     exact 2D integer cross product (r2 - r1)*(c3 - c1) == (c2 - c1)*(r3 - r1)
//     (zero gcd, zero division).
//   - Exhaustively post-verifies every enumerated layer via 2D integer cross products
//     and checks exact 1-to-1 set equality against layers_n{N}.txt plus D_4 orbits.
//
// Compile: g++ -O3 -std=c++20 -Wall -Wextra -fopenmp -march=native indep_enum_col_2d.cpp -o indep_enum_col_2d
// Run:     ./indep_enum_col_2d 13 ./upper_bounds/layers_n13.txt

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Pt {
    int r, c;
    bool operator<(const Pt& o) const { return r != o.r ? r < o.r : c < o.c; }
    bool operator==(const Pt& o) const { return r == o.r && c == o.c; }
};

struct ColMask {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int r, int c) { w[c >> 2] |= (1ULL << (((c & 3) * 16) + r)); }
    inline uint16_t col(int c) const { return static_cast<uint16_t>(w[c >> 2] >> ((c & 3) * 16)); }
    inline void bor(const ColMask& o) {
        w[0] |= o.w[0];
        w[1] |= o.w[1];
        w[2] |= o.w[2];
        w[3] |= o.w[3];
    }
};

struct Tables {
    int n = 0;
    int N = 0;
    uint16_t all_rows = 0;
    std::array<ColMask, 16> row_full_mask{};
    std::vector<ColMask> line_cm;

    void init(int n_) {
        n = n_;
        N = n * n;
        all_rows = static_cast<uint16_t>((1U << n) - 1U);
        for (int r = 0; r < n; ++r) {
            uint64_t m = (1ULL << r) | (1ULL << (r + 16)) | (1ULL << (r + 32)) | (1ULL << (r + 48));
            row_full_mask[r].w[0] = m;
            row_full_mask[r].w[1] = m;
            row_full_mask[r].w[2] = m;
            row_full_mask[r].w[3] = m;
        }
        line_cm.assign(static_cast<size_t>(N) * N, ColMask{});
        for (int r1 = 0; r1 < n; ++r1) {
            for (int c1 = 0; c1 < n; ++c1) {
                int p1 = r1 * n + c1;
                for (int r2 = 0; r2 < n; ++r2) {
                    for (int c2 = 0; c2 < n; ++c2) {
                        int p2 = r2 * n + c2;
                        if (p1 == p2) continue;
                        int dr = r2 - r1;
                        int dc = c2 - c1;
                        ColMask& cm = line_cm[static_cast<size_t>(p1) * N + p2];
                        for (int r3 = 0; r3 < n; ++r3) {
                            int dr3 = r3 - r1;
                            for (int c3 = 0; c3 < n; ++c3) {
                                if (dr * (c3 - c1) == dc * dr3) {
                                    cm.set(r3, c3);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    inline bool cols_viable(const ColMask& f, uint16_t done_mask) const {
        for (int cc = 0; cc < n; ++cc) {
            if (done_mask & (1U << cc)) continue;
            uint16_t av = static_cast<uint16_t>((~f.col(cc)) & all_rows);
            if (__builtin_popcount(av) < 2) return false;
        }
        return true;
    }

    inline void place_into(int p_new, const std::array<uint8_t, 32>& placed, int cur_np, ColMask& f) const {
        const size_t Nsz = static_cast<size_t>(N);
        for (int idx = 0; idx < cur_np; ++idx) {
            f.bor(line_cm[static_cast<size_t>(placed[idx]) * Nsz + p_new]);
        }
    }
};

static inline bool is_collinear(Pt a, Pt b, Pt c) {
    int dr1 = b.r - a.r, dc1 = b.c - a.c;
    int dr2 = c.r - a.r, dc2 = c.c - a.c;
    return dr1 * dc2 - dc1 * dr2 == 0;
}

static void col_dfs(
    const Tables& tbl,
    uint16_t col_done,
    int done_cnt,
    std::array<int, 16>& row_cnt,
    std::array<uint8_t, 32>& placed,
    int np,
    const ColMask& forb,
    std::vector<std::vector<Pt>>& out
) {
    const int n = tbl.n;
    if (done_cnt == n) {
        std::vector<Pt> sol;
        sol.reserve(np);
        for (int i = 0; i < np; ++i) {
            sol.push_back({placed[i] / n, placed[i] % n});
        }
        std::sort(sol.begin(), sol.end());
        out.push_back(std::move(sol));
        return;
    }

    uint16_t avail[16];
    uint8_t row_avail_cnt[16] = {0};

    for (int cc = 0; cc < n; ++cc) {
        if (col_done & (1U << cc)) continue;
        uint16_t av = static_cast<uint16_t>((~forb.col(cc)) & tbl.all_rows);
        if (__builtin_popcount(av) < 2) return;
        avail[cc] = av;
        uint16_t tm = av;
        while (tm) {
            row_avail_cnt[__builtin_ctz(tm)]++;
            tm &= static_cast<uint16_t>(tm - 1);
        }
    }

    uint16_t forced_mask[16] = {0};
    for (int r = 0; r < n; ++r) {
        int need = 2 - row_cnt[r];
        if (need <= 0) continue;
        if (row_avail_cnt[r] < need) return;
        if (row_avail_cnt[r] == need) {
            for (int cc = 0; cc < n; ++cc) {
                if (!(col_done & (1U << cc)) && ((avail[cc] >> r) & 1U)) {
                    forced_mask[cc] |= static_cast<uint16_t>(1U << r);
                }
            }
        }
    }

    int best_c = -1;
    int best_branches = 1000000;
    int best_nf = 0;
    for (int cc = 0; cc < n; ++cc) {
        if (col_done & (1U << cc)) continue;
        int nf = __builtin_popcount(forced_mask[cc]);
        if (nf > 2) return;
        int cnt = __builtin_popcount(avail[cc]);
        int branches = (nf == 2) ? 1 : (nf == 1 ? (cnt - 1) : (cnt * (cnt - 1) / 2));
        if (branches < best_branches) {
            best_branches = branches;
            best_c = cc;
            best_nf = nf;
            if (branches == 1) break;
        }
    }

    const int c = best_c;
    const int nf = best_nf;
    const uint16_t fm = forced_mask[c];
    const uint16_t next_col_done = static_cast<uint16_t>(col_done | (1U << c));

    if (nf == 2) {
        int r1 = __builtin_ctz(fm);
        int r2 = __builtin_ctz(fm & (fm - 1));
        int p1 = r1 * n + c;
        int p2 = r2 * n + c;
        ColMask f1 = forb;
        tbl.place_into(p1, placed, np, f1);
        row_cnt[r1]++;
        if (row_cnt[r1] == 2) f1.bor(tbl.row_full_mask[r1]);
        placed[np] = static_cast<uint8_t>(p1);
        tbl.place_into(p2, placed, np + 1, f1);
        row_cnt[r2]++;
        if (row_cnt[r2] == 2) f1.bor(tbl.row_full_mask[r2]);
        placed[np + 1] = static_cast<uint8_t>(p2);
        col_dfs(tbl, next_col_done, done_cnt + 1, row_cnt, placed, np + 2, f1, out);
        row_cnt[r2]--;
        row_cnt[r1]--;
        return;
    }

    if (nf == 1) {
        int r1 = __builtin_ctz(fm);
        int p1 = r1 * n + c;
        ColMask f1 = forb;
        tbl.place_into(p1, placed, np, f1);
        row_cnt[r1]++;
        if (row_cnt[r1] == 2) f1.bor(tbl.row_full_mask[r1]);
        placed[np] = static_cast<uint8_t>(p1);
        if (tbl.cols_viable(f1, next_col_done)) {
            uint16_t rem = static_cast<uint16_t>(avail[c] & ~(1U << r1));
            while (rem) {
                int r2 = __builtin_ctz(rem);
                rem &= static_cast<uint16_t>(rem - 1);
                int p2 = r2 * n + c;
                ColMask f2 = f1;
                tbl.place_into(p2, placed, np + 1, f2);
                row_cnt[r2]++;
                if (row_cnt[r2] == 2) f2.bor(tbl.row_full_mask[r2]);
                placed[np + 1] = static_cast<uint8_t>(p2);
                col_dfs(tbl, next_col_done, done_cnt + 1, row_cnt, placed, np + 2, f2, out);
                row_cnt[r2]--;
            }
        }
        row_cnt[r1]--;
        return;
    }

    int vr[16];
    int nvr = 0;
    uint16_t tm = avail[c];
    while (tm) {
        vr[nvr++] = __builtin_ctz(tm);
        tm &= static_cast<uint16_t>(tm - 1);
    }

    for (int i = 0; i < nvr; ++i) {
        int r1 = vr[i];
        int p1 = r1 * n + c;
        ColMask f1 = forb;
        tbl.place_into(p1, placed, np, f1);
        row_cnt[r1]++;
        if (row_cnt[r1] == 2) f1.bor(tbl.row_full_mask[r1]);
        placed[np] = static_cast<uint8_t>(p1);
        if (tbl.cols_viable(f1, next_col_done)) {
            for (int j = i + 1; j < nvr; ++j) {
                int r2 = vr[j];
                int p2 = r2 * n + c;
                ColMask f2 = f1;
                tbl.place_into(p2, placed, np + 1, f2);
                row_cnt[r2]++;
                if (row_cnt[r2] == 2) f2.bor(tbl.row_full_mask[r2]);
                placed[np + 1] = static_cast<uint8_t>(p2);
                col_dfs(tbl, next_col_done, done_cnt + 1, row_cnt, placed, np + 2, f2, out);
                row_cnt[r2]--;
            }
        }
        row_cnt[r1]--;
    }
}

static std::vector<std::vector<Pt>> load_reference(const std::string& path, int n) {
    std::ifstream ifs(path);
    if (!ifs) {
        std::cerr << "Cannot open reference file: " << path << "\n";
        std::exit(1);
    }
    std::vector<std::vector<Pt>> ref;
    std::string line;
    while (std::getline(ifs, line)) {
        if (line.empty()) continue;
        std::vector<Pt> v;
        std::stringstream ss(line);
        std::string tok;
        while (ss >> tok) {
            size_t comma = tok.find(',');
            v.push_back({std::stoi(tok.substr(0, comma)), std::stoi(tok.substr(comma + 1))});
        }
        if (static_cast<int>(v.size()) != 2 * n) {
            std::cerr << "Bad layer size in reference\n";
            std::exit(1);
        }
        std::sort(v.begin(), v.end());
        ref.push_back(std::move(v));
    }
    std::sort(ref.begin(), ref.end());
    return ref;
}

static int count_d4_orbits(const std::vector<std::vector<Pt>>& sols, int n) {
    std::set<std::vector<Pt>> reps;
    for (const auto& pts : sols) {
        std::vector<Pt> best;
        for (int rot = 0; rot < 4; ++rot) {
            for (int flip = 0; flip < 2; ++flip) {
                std::vector<Pt> cur;
                cur.reserve(pts.size());
                for (const auto& p : pts) {
                    int rr = p.r, cc = flip ? (n - 1 - p.c) : p.c;
                    for (int k = 0; k < rot; ++k) {
                        int nr = cc, nc = n - 1 - rr;
                        rr = nr; cc = nc;
                    }
                    cur.push_back({rr, cc});
                }
                std::sort(cur.begin(), cur.end());
                if (best.empty() || cur < best) best = std::move(cur);
            }
        }
        reps.insert(std::move(best));
    }
    return static_cast<int>(reps.size());
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: indep_enum_col_2d N reference_layers.txt [--start-pair S] [--end-pair E] [--dump PATH]\n";
        return 1;
    }
    int n = std::stoi(argv[1]);
    std::string ref_path = argv[2];
    if (n < 2 || n > 16) return 1;

    std::vector<std::pair<int, int>> c0_pairs;
    for (int r1 = 0; r1 < n; ++r1)
        for (int r2 = r1 + 1; r2 < n; ++r2)
            c0_pairs.emplace_back(r1, r2);

    size_t start_pair = 0;
    size_t end_pair = c0_pairs.size();
    std::string dump_path;
    for (int i = 3; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--start-pair" && i + 1 < argc) {
            start_pair = static_cast<size_t>(std::stoul(argv[++i]));
        } else if (a == "--end-pair" && i + 1 < argc) {
            end_pair = static_cast<size_t>(std::stoul(argv[++i]));
        } else if (a == "--dump" && i + 1 < argc) {
            dump_path = argv[++i];
        } else {
            std::cerr << "Unknown arg: " << a << "\n";
            return 1;
        }
    }
    if (end_pair > c0_pairs.size()) end_pair = c0_pairs.size();
    if (start_pair >= end_pair) {
        std::cerr << "Invalid pair range: " << start_pair << ".." << end_pair
                  << " (total=" << c0_pairs.size() << ")\n";
        return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    Tables tbl;
    tbl.init(n);

    size_t span = end_pair - start_pair;
    std::vector<std::vector<std::vector<Pt>>> local(span);
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t k = 0; k < span; ++k) {
        size_t i = start_pair + k;
        int r1 = c0_pairs[i].first, r2 = c0_pairs[i].second;
        std::array<int, 16> row_cnt{};
        row_cnt[r1] = 1;
        row_cnt[r2] = 1;
        std::array<uint8_t, 32> placed{};
        placed[0] = static_cast<uint8_t>(r1 * n);
        placed[1] = static_cast<uint8_t>(r2 * n);
        ColMask forb{};
        col_dfs(tbl, 1U, 1, row_cnt, placed, 2, forb, local[k]);
    }

    std::vector<std::vector<Pt>> sols;
    for (auto& v : local) {
        sols.insert(sols.end(), std::make_move_iterator(v.begin()), std::make_move_iterator(v.end()));
    }
    std::sort(sols.begin(), sols.end());
    sols.erase(std::unique(sols.begin(), sols.end()), sols.end());

    // Exhaustive 2D cross-product post-check of every enumerated layer.
    int bad_sols = 0;
    #pragma omp parallel for reduction(+:bad_sols)
    for (size_t idx = 0; idx < sols.size(); ++idx) {
        const auto& s = sols[idx];
        int m = static_cast<int>(s.size());
        bool ok = true;
        for (int a = 0; a < m && ok; ++a)
            for (int b = a + 1; b < m && ok; ++b)
                for (int c = b + 1; c < m && ok; ++c)
                    if (is_collinear(s[a], s[b], s[c])) ok = false;
        if (!ok) bad_sols++;
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    if (!dump_path.empty()) {
        std::ofstream ofs(dump_path);
        if (!ofs) {
            std::cerr << "Cannot write dump file: " << dump_path << "\n";
            return 1;
        }
        for (const auto& s : sols) {
            for (size_t i = 0; i < s.size(); ++i) {
                if (i) ofs << ' ';
                ofs << s[i].r << ',' << s[i].c;
            }
            ofs << '\n';
        }
        std::cout << "[indep_col n=" << n << " pairs=" << start_pair << ".." << end_pair
                  << "/" << c0_pairs.size() << "] enumerated=" << sols.size()
                  << " bad_sols=" << bad_sols
                  << " dump=" << dump_path
                  << " elapsed_s=" << dt << std::endl;
        return bad_sols == 0 ? 0 : 1;
    }

    auto ref = load_reference(ref_path, n);
    bool exact_match = (sols == ref) && (bad_sols == 0);
    int orbits = count_d4_orbits(sols, n);

    std::cout << "[indep_col n=" << n << "] enumerated=" << sols.size()
              << " ref=" << ref.size()
              << " D4_orbits=" << orbits
              << " bad_sols=" << bad_sols
              << " exact_set_match=" << (exact_match ? "TRUE" : "FALSE")
              << " elapsed_s=" << dt << std::endl;
    return exact_match ? 0 : 1;
}
