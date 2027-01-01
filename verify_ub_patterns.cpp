// Standalone, minimal, auditable C++20 verifier for OEIS A399138 forbidden patterns.
// Shares NO code with full_layer_ub.cpp.
// Reads layers_n{N}.txt and verifies directly by exact integer arithmetic
// (NO D4 symmetry reduction!) that EVERY minimal forbidden pattern listed in
// ub_report_n{N}.json has ZERO valid full-layer assignments.
//
// Compile: g++ -O3 -std=c++20 -fopenmp verify_ub_patterns.cpp -o verify_ub_patterns
// Run:     ./verify_ub_patterns ./upper_bounds

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

struct Bits256 {
    uint64_t w[4] = {0, 0, 0, 0};
    void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    bool disjoint(const Bits256& o) const {
        return ((w[0] & o.w[0]) | (w[1] & o.w[1]) | (w[2] & o.w[2]) | (w[3] & o.w[3])) == 0ULL;
    }
    void bor(const Bits256& o) {
        w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3];
    }
};

struct Pt { int r, c; };

static int igcd(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static bool has_2_per_row_col(const Bits256& forb, int n) {
    uint32_t all = (1U << n) - 1U;
    uint8_t col_free[16] = {0};
    for (int r = 0; r < n; ++r) {
        int st = r * n, wi = st >> 6, off = st & 63;
        uint64_t v = forb.w[wi] >> off;
        if (off + n > 64) v |= forb.w[wi + 1] << (64 - off);
        uint32_t avail = (~static_cast<uint32_t>(v)) & all;
        if (__builtin_popcount(avail) < 2) return false;
        while (avail) {
            col_free[__builtin_ctz(avail)]++;
            avail &= avail - 1;
        }
    }
    for (int c = 0; c < n; ++c) {
        if (col_free[c] < 2) return false;
    }
    return true;
}

// Direct exact integer collinearity mask for height ht given (layer la at ha, layer lb at hb).
static Bits256 direct_forbid(const std::vector<Pt>& pa, int ha, const std::vector<Pt>& pb, int hb, int ht, int n) {
    if (ha > hb) return direct_forbid(pb, hb, pa, ha, ht, n);
    Bits256 f;
    if (ht < ha) {
        int d1 = ha - ht, d2 = hb - ha, g = igcd(d1, d2);
        int a = d1 / g, b = d2 / g, s = a + b;
        for (const auto& q1 : pa) {
            for (const auto& q2 : pb) {
                int nr = s * q1.r - a * q2.r;
                if (nr < 0 || nr >= b * n || nr % b != 0) continue;
                int nc = s * q1.c - a * q2.c;
                if (nc < 0 || nc >= b * n || nc % b != 0) continue;
                f.set((nr / b) * n + (nc / b));
            }
        }
    } else if (ht < hb) {
        int d1 = ht - ha, d2 = hb - ht, g = igcd(d1, d2);
        int a = d1 / g, b = d2 / g, s = a + b;
        for (const auto& q0 : pa) {
            for (const auto& q2 : pb) {
                int nr = b * q0.r + a * q2.r;
                if (nr % s != 0) continue;
                int nc = b * q0.c + a * q2.c;
                if (nc % s != 0) continue;
                f.set((nr / s) * n + (nc / s));
            }
        }
    } else {
        int d1 = hb - ha, d2 = ht - hb, g = igcd(d1, d2);
        int a = d1 / g, b = d2 / g, s = a + b;
        for (const auto& q0 : pa) {
            for (const auto& q1 : pb) {
                int nr = s * q1.r - b * q0.r;
                if (nr < 0 || nr >= a * n || nr % a != 0) continue;
                int nc = s * q1.c - b * q0.c;
                if (nc < 0 || nc >= a * n || nc % a != 0) continue;
                f.set((nr / a) * n + (nc / a));
            }
        }
    }
    return f;
}

static bool load_layers(const std::string& path, int n, std::vector<std::vector<Pt>>& pts, std::vector<Bits256>& masks) {
    std::ifstream ifs(path);
    if (!ifs) return false;
    std::string line;
    while (std::getline(ifs, line)) {
        if (line.empty()) continue;
        std::vector<Pt> v;
        Bits256 m;
        std::stringstream ss(line);
        std::string tok;
        while (ss >> tok) {
            size_t comma = tok.find(',');
            int r = std::stoi(tok.substr(0, comma));
            int c = std::stoi(tok.substr(comma + 1));
            v.push_back({r, c});
            m.set(r * n + c);
        }
        if (static_cast<int>(v.size()) != 2 * n) return false;
        pts.push_back(std::move(v));
        masks.push_back(m);
    }
    return true;
}

// Parse "minimal_forbidden_patterns" from ub_report_n{N}.json without external libs.
static std::vector<std::vector<int>> parse_patterns_from_json(const std::string& path) {
    std::ifstream ifs(path);
    std::string text((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    size_t pos = text.find("\"minimal_forbidden_patterns\"");
    if (pos == std::string::npos) return {};
    pos = text.find('[', pos);
    if (pos == std::string::npos) return {};
    std::vector<std::vector<int>> out;
    int depth = 0;
    std::vector<int> cur;
    std::string num;
    for (size_t i = pos; i < text.size(); ++i) {
        char ch = text[i];
        if (ch == '[') {
            depth++;
            if (depth == 2) { cur.clear(); num.clear(); }
        } else if (ch == ']') {
            if (depth == 2) {
                if (!num.empty()) { cur.push_back(std::stoi(num)); num.clear(); }
                if (!cur.empty()) out.push_back(cur);
            }
            depth--;
            if (depth == 0) break;
        } else if (depth == 2) {
            if (ch >= '0' && ch <= '9') num.push_back(ch);
            else if (ch == ',' && !num.empty()) { cur.push_back(std::stoi(num)); num.clear(); }
        }
    }
    return out;
}

// Parse "sharpness_witness.heights" from ub_report_n{N}.json without external libs.
static std::vector<int> parse_sharpness_heights_from_json(const std::string& path) {
    std::ifstream ifs(path);
    std::string text((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    size_t pos = text.find("\"sharpness_witness\"");
    if (pos == std::string::npos) return {};
    pos = text.find("\"heights\"", pos);
    if (pos == std::string::npos) return {};
    pos = text.find('[', pos);
    if (pos == std::string::npos) return {};
    std::vector<int> out;
    std::string num;
    for (size_t i = pos + 1; i < text.size(); ++i) {
        char ch = text[i];
        if (ch >= '0' && ch <= '9') {
            num.push_back(ch);
        } else if (ch == ',' || ch == ']') {
            if (!num.empty()) { out.push_back(std::stoi(num)); num.clear(); }
            if (ch == ']') break;
        }
    }
    return out;
}

using Triple = std::array<int, 3>;

static std::vector<Triple> precompute_ratio_triples_no_sym(
    int n,
    const std::vector<std::vector<Pt>>& pts,
    const std::vector<Bits256>& masks,
    int a,
    int b
) {
    int M = static_cast<int>(pts.size());
    int s = a + b;
    std::vector<std::vector<Triple>> local(M);
    #pragma omp parallel for schedule(dynamic, 16)
    for (int i0 = 0; i0 < M; ++i0) {
        auto& out = local[i0];
        // Bucket layer i0 by (b*r % s, b*c % s)
        int cnt[16] = {0};
        uint8_t br[16][32];
        uint8_t bc[16][32];
        for (const auto& q0 : pts[i0]) {
            int k = ((b * q0.r) % s) * s + ((b * q0.c) % s);
            int t = cnt[k]++;
            br[k][t] = static_cast<uint8_t>(q0.r);
            bc[k][t] = static_cast<uint8_t>(q0.c);
        }
        for (int i2 = 0; i2 < M; ++i2) {
            Bits256 fm;
            for (const auto& q2 : pts[i2]) {
                int kr = (s - ((a * q2.r) % s)) % s;
                int kc = (s - ((a * q2.c) % s)) % s;
                int k = kr * s + kc;
                int csz = cnt[k];
                if (!csz) continue;
                int ar2 = a * q2.r, ac2 = a * q2.c;
                for (int t = 0; t < csz; ++t) {
                    fm.set(((b * br[k][t] + ar2) / s) * n + ((b * bc[k][t] + ac2) / s));
                }
            }
            if (!has_2_per_row_col(fm, n)) continue;
            for (int i1 = 0; i1 < M; ++i1) {
                if (masks[i1].disjoint(fm)) {
                    out.push_back({i0, i1, i2});
                }
            }
        }
    }
    std::vector<Triple> all;
    for (auto& v : local) {
        all.insert(all.end(), v.begin(), v.end());
    }
    return all;
}

static bool verify_pattern_forbidden_no_symmetry(
    int n,
    const std::vector<std::vector<Pt>>& pts,
    const std::vector<Bits256>& masks,
    const std::vector<int>& H,
    const std::vector<Triple>& t11,
    const std::vector<Triple>& t12
) {
    int M = static_cast<int>(pts.size());
    int k = static_cast<int>(H.size());
    // Pick tightest seed triple (si, sj, sl) minimizing (a+b, reversed_flag)
    int si = 0, sj = 1, sl = 2, best_s = 1e9, seed_a = 1, seed_b = 1;
    bool seed_rev = false;
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            for (int l = j + 1; l < k; ++l) {
                int d1 = H[j] - H[i], d2 = H[l] - H[j], g = igcd(d1, d2);
                int a = d1 / g, b = d2 / g, s = a + b;
                if (s < best_s || (s == best_s && a < b)) {
                    best_s = s; si = i; sj = j; sl = l;
                    seed_a = a; seed_b = b;
                    seed_rev = (a == 2 && b == 1);
                }
            }

    std::vector<int> used(k, 0), order;
    used[si] = used[sj] = used[sl] = 1;
    for (int i = 0; i < k; ++i) if (!used[i]) order.push_back(i);
    std::vector<int> placed = {si, sj, sl};
    std::vector<int> final_order;
    while (!order.empty()) {
        int best_idx = 0, best_sc = 1e9;
        for (size_t oi = 0; oi < order.size(); ++oi) {
            int u = order[oi], mn = 1e9;
            for (size_t x = 0; x < placed.size(); ++x)
                for (size_t y = x + 1; y < placed.size(); ++y) {
                    int z[3] = {H[placed[x]], H[placed[y]], H[u]};
                    std::sort(z, z + 3);
                    int g = igcd(z[1] - z[0], z[2] - z[1]);
                    mn = std::min(mn, (z[2] - z[0]) / g);
                }
            if (mn < best_sc) { best_sc = mn; best_idx = static_cast<int>(oi); }
        }
        int pick = order[best_idx];
        order.erase(order.begin() + best_idx);
        final_order.push_back(pick);
        placed.push_back(pick);
    }

    const std::vector<Triple>* seed_list = nullptr;
    if (seed_a == 1 && seed_b == 1) seed_list = &t11;
    else if ((seed_a == 1 && seed_b == 2) || (seed_a == 2 && seed_b == 1)) seed_list = &t12;

    if (k == 3 && seed_list != nullptr) {
        return seed_list->empty();
    }

    std::atomic<bool> found{false};
    if (seed_list != nullptr) {
        int64_t total = static_cast<int64_t>(seed_list->size());
        #pragma omp parallel
        {
            std::vector<int> assign(k, -1);
            std::function<void(size_t)> dfs = [&](size_t step) {
                if (found.load(std::memory_order_relaxed)) return;
                if (step == final_order.size()) {
                    found.store(true, std::memory_order_relaxed);
                    return;
                }
                int u = final_order[step];
                Bits256 forb;
                std::vector<int> prev = {si, sj, sl};
                for (size_t t = 0; t < step; ++t) prev.push_back(final_order[t]);
                for (size_t x = 0; x < prev.size(); ++x) {
                    for (size_t y = x + 1; y < prev.size(); ++y) {
                        Bits256 fm = direct_forbid(pts[assign[prev[x]]], H[prev[x]], pts[assign[prev[y]]], H[prev[y]], H[u], n);
                        forb.bor(fm);
                    }
                }
                if (!has_2_per_row_col(forb, n)) return;
                for (int lu = 0; lu < M; ++lu) {
                    if (found.load(std::memory_order_relaxed)) return;
                    if (masks[lu].disjoint(forb)) {
                        assign[u] = lu;
                        dfs(step + 1);
                    }
                }
            };

            #pragma omp for schedule(dynamic, 256)
            for (int64_t idx = 0; idx < total; ++idx) {
                if (found.load(std::memory_order_relaxed)) continue;
                const auto& tr = (*seed_list)[idx];
                // t12 stores (bottom, mid, top) for ratio 1:2; if pattern has ratio 2:1, reverse!
                if (!seed_rev) {
                    assign[si] = tr[0];
                    assign[sj] = tr[1];
                    assign[sl] = tr[2];
                } else {
                    assign[si] = tr[2];
                    assign[sj] = tr[1];
                    assign[sl] = tr[0];
                }
                dfs(0);
            }
        }
        return !found.load();
    }

    // Fallback: direct double loop with NO symmetry reduction
    int64_t total = static_cast<int64_t>(M) * M;
    #pragma omp parallel
    {
        std::vector<int> assign(k, -1);
        std::function<void(size_t)> dfs = [&](size_t step) {
            if (found.load(std::memory_order_relaxed)) return;
            if (step == final_order.size()) {
                found.store(true, std::memory_order_relaxed);
                return;
            }
            int u = final_order[step];
            Bits256 forb;
            std::vector<int> prev = {si, sj, sl};
            for (size_t t = 0; t < step; ++t) prev.push_back(final_order[t]);
            for (size_t x = 0; x < prev.size(); ++x) {
                for (size_t y = x + 1; y < prev.size(); ++y) {
                    Bits256 fm = direct_forbid(pts[assign[prev[x]]], H[prev[x]], pts[assign[prev[y]]], H[prev[y]], H[u], n);
                    forb.bor(fm);
                }
            }
            if (!has_2_per_row_col(forb, n)) return;
            for (int lu = 0; lu < M; ++lu) {
                if (found.load(std::memory_order_relaxed)) return;
                if (masks[lu].disjoint(forb)) {
                    assign[u] = lu;
                    dfs(step + 1);
                }
            }
        };

        #pragma omp for schedule(dynamic, 64)
        for (int64_t idx = 0; idx < total; ++idx) {
            if (found.load(std::memory_order_relaxed)) continue;
            int li = static_cast<int>(idx / M);
            int ll = static_cast<int>(idx % M);
            Bits256 fmid = direct_forbid(pts[li], H[si], pts[ll], H[sl], H[sj], n);
            if (!has_2_per_row_col(fmid, n)) continue;
            assign[si] = li;
            assign[sl] = ll;
            for (int lj = 0; lj < M; ++lj) {
                if (found.load(std::memory_order_relaxed)) break;
                if (masks[lj].disjoint(fmid)) {
                    assign[sj] = lj;
                    dfs(0);
                }
            }
        }
    }
    return !found.load();
}

int main(int argc, char** argv) {
    std::string dir = (argc >= 2) ? argv[1] : "./upper_bounds";
    std::vector<int> ns;
    for (int i = 2; i < argc; ++i) ns.push_back(std::stoi(argv[i]));
    if (ns.empty()) {
        for (int n = 8; n <= 14; ++n) {
            std::ifstream test(dir + "/ub_report_n" + std::to_string(n) + ".json");
            if (test.good()) ns.push_back(n);
        }
    }
    bool all_ok = true;
    for (int n : ns) {
        std::vector<std::vector<Pt>> pts;
        std::vector<Bits256> masks;
        if (!load_layers(dir + "/layers_n" + std::to_string(n) + ".txt", n, pts, masks)) {
            std::cerr << "FAIL loading layers for n=" << n << "\n";
            return 1;
        }
        auto pats = parse_patterns_from_json(dir + "/ub_report_n" + std::to_string(n) + ".json");
        auto t0 = std::chrono::steady_clock::now();
        auto t11 = precompute_ratio_triples_no_sym(n, pts, masks, 1, 1);
        auto t12 = precompute_ratio_triples_no_sym(n, pts, masks, 1, 2);
        double t_pre = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[verify n=" << n << "] |L|=" << pts.size()
                  << " |t11|=" << t11.size() << " |t12|=" << t12.size()
                  << " (precompute " << t_pre << "s, NO D4 symmetry). Checking "
                  << pats.size() << " forbidden patterns..." << std::endl;
        for (const auto& p : pats) {
            bool ok = verify_pattern_forbidden_no_symmetry(n, pts, masks, p, t11, t12);
            std::cout << "  pattern [";
            for (size_t i = 0; i < p.size(); ++i) std::cout << (i ? "," : "") << p[i];
            std::cout << "]: " << (ok ? "CONFIRMED FORBIDDEN (0 solutions)" : "REFUTED!!") << std::endl;
            if (!ok) all_ok = false;
        }
        auto sharp_h = parse_sharpness_heights_from_json(dir + "/ub_report_n" + std::to_string(n) + ".json");
        if (sharp_h.empty()) {
            std::cerr << "  positive control sharpness heights: MISSING in report JSON!" << std::endl;
            all_ok = false;
        } else {
            auto t_pos = std::chrono::steady_clock::now();
            bool forb = verify_pattern_forbidden_no_symmetry(n, pts, masks, sharp_h, t11, t12);
            double dt_pos = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_pos).count();
            std::cout << "  positive control sharpness heights [";
            for (size_t i = 0; i < sharp_h.size(); ++i) std::cout << (i ? "," : "") << sharp_h[i];
            std::cout << "]: " << (!forb ? "CONFIRMED FEASIBLE" : "FALSELY FORBIDDEN!!")
                      << " (" << dt_pos << "s)" << std::endl;
            if (forb) all_ok = false;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[verify n=" << n << "] done in " << dt << "s" << std::endl;
    }
    if (!all_ok) {
        std::cerr << "OVERALL: FAIL\n";
        return 1;
    }
    std::cout << "OVERALL: ALL FORBIDDEN PATTERNS AND POSITIVE CONTROLS CONFIRMED (NO SYMMETRY REDUCTION)\n";
    return 0;
}
