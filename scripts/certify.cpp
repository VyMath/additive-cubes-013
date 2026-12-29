#include <iostream>
#include <vector>
#include <array>
#include <string>
#include <complex>
#include <cmath>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <queue>
#include <iomanip>
#include <cassert>

using namespace std;

using Vec4 = array<int, 4>;
using Cplx = complex<double>;

struct Vec4Hash {
    size_t operator()(const Vec4& v) const noexcept {
        size_t h = 1469598103934665603ULL;
        for (int i = 0; i < 4; ++i) {
            h ^= (uint64_t)(v[i] + 1000003);
            h *= 1099511628211ULL;
        }
        return h;
    }
};

struct PairHash {
    size_t operator()(const pair<int,int>& p) const noexcept {
        return ((uint64_t)(uint32_t)(p.first + 1000000) << 32) ^ (uint32_t)(p.second + 1000000);
    }
};

// M matrix for CCSS morphism: 0->03, 1->43, 3->1, 4->01
// Index mapping: 0->0, 1->1, 2->3, 3->4
inline Vec4 mat_mul(const Vec4& v) {
    return {
        v[0] + v[3],
        v[2] + v[3],
        v[0] + v[1],
        v[1]
    };
}

inline Vec4 vec_add(const Vec4& a, const Vec4& b) {
    return {a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3]};
}

inline Vec4 vec_sub(const Vec4& a, const Vec4& b) {
    return {a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3]};
}

struct QEdge {
    int target;
    Vec4 label_psi;
};

struct SpectralData {
    double lambda1, lambda2;
    Cplx lambda3;
    Cplx Q[4][4];
    Cplx Qinv[4][4];
    double theta1[4], theta2[4];
    Cplx theta3[4];
    double C3;
    double kappa1, kappa2;
    vector<QEdge> Q_edges[4];

    static bool invert4x4(const Cplx A_in[4][4], Cplx inv_out[4][4]) {
        Cplx A[4][8];
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                A[i][j] = A_in[i][j];
                A[i][j+4] = (i == j) ? Cplx(1.0, 0.0) : Cplx(0.0, 0.0);
            }
        for (int col = 0; col < 4; ++col) {
            int piv = col;
            for (int r = col + 1; r < 4; ++r)
                if (abs(A[r][col]) > abs(A[piv][col])) piv = r;
            if (abs(A[piv][col]) < 1e-15) return false;
            if (piv != col)
                for (int j = 0; j < 8; ++j) swap(A[col][j], A[piv][j]);
            Cplx d = A[col][col];
            for (int j = 0; j < 8; ++j) A[col][j] /= d;
            for (int r = 0; r < 4; ++r) {
                if (r == col) continue;
                Cplx f = A[r][col];
                for (int j = 0; j < 8; ++j) A[r][j] -= f * A[col][j];
            }
        }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                inv_out[i][j] = A[i][j+4];
        return true;
    }

    static Cplx poly(Cplx x) {
        return x*x*x*x - x*x*x - 2.0*x*x + 2.0*x - 1.0;
    }
    static Cplx dpoly(Cplx x) {
        return 4.0*x*x*x - 3.0*x*x - 4.0*x + 2.0;
    }
    static Cplx newton(Cplx x0) {
        Cplx x = x0;
        for (int it = 0; it < 100; ++it) {
            Cplx dx = poly(x) / dpoly(x);
            x -= dx;
            if (abs(dx) < 1e-15) break;
        }
        return x;
    }

    static array<Cplx, 4> right_eigvec(Cplx lam) {
        Cplx v0(1.0, 0.0);
        Cplx v3 = (lam - 1.0) * v0;
        Cplx v1 = lam * v3;
        Cplx v2 = (v0 + v1) / lam;
        double nrm = sqrt(norm(v0) + norm(v1) + norm(v2) + norm(v3));
        return {v0 / nrm, v1 / nrm, v2 / nrm, v3 / nrm};
    }

    void init() {
        lambda1 = newton(Cplx(1.7, 0.0)).real();
        lambda2 = newton(Cplx(-1.5, 0.0)).real();
        lambda3 = newton(Cplx(0.4, 0.5));
        Cplx lams[4] = { Cplx(lambda1, 0), Cplx(lambda2, 0), lambda3, conj(lambda3) };
        for (int j = 0; j < 4; ++j) {
            auto v = right_eigvec(lams[j]);
            for (int i = 0; i < 4; ++i) Q[i][j] = v[i];
        }
        bool ok = invert4x4(Q, Qinv);
        assert(ok);
        for (int i = 0; i < 4; ++i) {
            theta1[i] = Qinv[0][i].real();
            theta2[i] = Qinv[1][i].real();
            theta3[i] = Qinv[2][i];
        }

        Vec4 zero = {0,0,0,0};
        Vec4 e0 = {1,0,0,0};
        Vec4 e4 = {0,0,0,1};
        Q_edges[0] = {{0, zero}, {2, e0}};
        Q_edges[1] = {{3, zero}, {2, e4}};
        Q_edges[2] = {{1, zero}};
        Q_edges[3] = {{0, zero}, {1, e0}};

        vector<pair<int, Vec4>> cur, nxt;
        for (int v = 0; v < 4; ++v) cur.push_back({v, zero});
        for (int step = 0; step < 9; ++step) {
            nxt.clear();
            for (auto& [v, s] : cur) {
                Vec4 ms = mat_mul(s);
                for (auto& e : Q_edges[v]) {
                    nxt.push_back({e.target, vec_add(ms, e.label_psi)});
                }
            }
            cur.swap(nxt);
        }
        unordered_set<Vec4, Vec4Hash> D9_set;
        for (auto& [v, s] : cur) D9_set.insert(s);
        vector<Cplx> th3_D9;
        th3_D9.reserve(D9_set.size());
        for (auto& s : D9_set) th3_D9.push_back(eval_theta3(s));

        double max_diff = 0.0;
        for (size_t i = 0; i < th3_D9.size(); ++i)
            for (size_t j = i + 1; j < th3_D9.size(); ++j)
                max_diff = max(max_diff, abs(th3_D9[i] - th3_D9[j]));

        Vec4 A_vecs[3] = {zero, e0, e4};
        double C_star = 0.0;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                C_star = max(C_star, abs(eval_theta3(vec_sub(A_vecs[i], A_vecs[j]))));

        double r3 = abs(lambda3);
        C3 = 2.0 * (max_diff + C_star * pow(r3, 9) / (1.0 - r3));

        vector<Vec4> D_vecs;
        unordered_set<Vec4, Vec4Hash> D_set, E_set;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                D_set.insert(vec_sub(A_vecs[i], A_vecs[j]));
        for (auto& a : D_set) D_vecs.push_back(a);
        for (auto& a : D_vecs)
            for (auto& b : D_vecs)
                E_set.insert(vec_sub(a, b));
        kappa1 = kappa2 = 0.0;
        for (auto& rho : E_set) {
            kappa1 = max(kappa1, fabs(eval_theta1(rho)));
            kappa2 = max(kappa2, fabs(eval_theta2(rho)));
        }

        C3 *= (1.0 + 1e-9);
        kappa1 *= (1.0 + 1e-9);
        kappa2 *= (1.0 + 1e-9);
    }

    inline double eval_theta1(const Vec4& z) const {
        return theta1[0]*z[0] + theta1[1]*z[1] + theta1[2]*z[2] + theta1[3]*z[3];
    }
    inline double eval_theta2(const Vec4& z) const {
        return theta2[0]*z[0] + theta2[1]*z[1] + theta2[2]*z[2] + theta2[3]*z[3];
    }
    inline Cplx eval_theta3(const Vec4& z) const {
        return theta3[0]*(double)z[0] + theta3[1]*(double)z[1] + theta3[2]*(double)z[2] + theta3[3]*(double)z[3];
    }
};

bool has_additive_cube_word(const vector<int>& w) {
    int n = (int)w.size();
    vector<int> P(n + 1, 0);
    for (int i = 0; i < n; ++i) P[i+1] = P[i] + w[i];
    for (int i = 0; i < n; ++i) {
        for (int k = 1; i + 3*k <= n; ++k) {
            int s1 = P[i+k] - P[i];
            int s2 = P[i+2*k] - P[i+k];
            if (s1 == s2 && s2 == P[i+3*k] - P[i+2*k]) return true;
        }
    }
    return false;
}

bool invert4x4_real(const double A_in[4][4], double inv_out[4][4], double& det_out) {
    double A[4][8];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            A[i][j] = A_in[i][j];
            A[i][j+4] = (i == j) ? 1.0 : 0.0;
        }
    det_out = 1.0;
    for (int col = 0; col < 4; ++col) {
        int piv = col;
        for (int r = col + 1; r < 4; ++r)
            if (fabs(A[r][col]) > fabs(A[piv][col])) piv = r;
        if (fabs(A[piv][col]) < 1e-12) { det_out = 0.0; return false; }
        if (piv != col) {
            for (int j = 0; j < 8; ++j) swap(A[col][j], A[piv][j]);
            det_out = -det_out;
        }
        double d = A[col][col];
        det_out *= d;
        for (int j = 0; j < 8; ++j) A[col][j] /= d;
        for (int r = 0; r < 4; ++r) {
            if (r == col) continue;
            double f = A[r][col];
            for (int j = 0; j < 8; ++j) A[r][j] -= f * A[col][j];
        }
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            inv_out[i][j] = A[i][j+4];
    return true;
}

struct CertResult {
    bool h0_ok = false;
    bool t_ok = false;
    bool certified = false;
    double det_phi = 0.0;
    int S_size = 0;
    int F0_size = 0;
    int U_size = 0;
    int R_size = 0;
    int max_depth = 0;
    double C1 = 0, C2 = 0;
};

CertResult certify_morphism(const SpectralData& sp, const array<vector<int>, 4>& tau) {
    CertResult res;
    for (int c = 0; c < 4; ++c) {
        if (tau[c].empty() || has_additive_cube_word(tau[c])) {
            res.h0_ok = false;
            return res;
        }
    }
    res.h0_ok = true;

    int ell[4], sm[4];
    vector<int> h[4];
    for (int c = 0; c < 4; ++c) {
        ell[c] = (int)tau[c].size();
        h[c].assign(ell[c] + 1, 0);
        for (int r = 0; r < ell[c]; ++r) h[c][r+1] = h[c][r] + tau[c][r];
        sm[c] = h[c][ell[c]];
    }

    double Phi[4][4], PhiInv[4][4];
    for (int j = 0; j < 4; ++j) {
        Phi[0][j] = ell[j];
        Phi[1][j] = sm[j];
        Phi[2][j] = sp.theta3[j].real();
        Phi[3][j] = sp.theta3[j].imag();
    }
    double det_phi = 0.0;
    if (!invert4x4_real(Phi, PhiInv, det_phi) || fabs(det_phi) < 1e-7) {
        res.t_ok = false;
        res.det_phi = det_phi;
        return res;
    }
    res.t_ok = true;
    res.det_phi = det_phi;

    unordered_set<pair<int,int>, PairHash> P_set;
    for (int c = 0; c < 4; ++c)
        for (int r = 0; r < ell[c]; ++r)
            P_set.insert({r, h[c][r]});
    vector<pair<int,int>> P_vec(P_set.begin(), P_set.end());

    unordered_set<pair<int,int>, PairHash> P2_set;
    for (auto& a : P_vec)
        for (auto& b : P_vec)
            P2_set.insert({a.first + b.first, a.second + b.second});
    vector<pair<int,int>> P2_vec(P2_set.begin(), P2_set.end());

    unordered_set<pair<int,int>, PairHash> S_set, S1_set;
    for (auto& p1 : P_vec) {
        int a1 = 2 * p1.first, b1 = 2 * p1.second;
        for (auto& s02 : P2_vec) {
            pair<int,int> val = {a1 - s02.first, b1 - s02.second};
            S1_set.insert(val);
            S_set.insert(val);
        }
    }
    for (auto& s12 : P2_vec) {
        for (auto& s03 : P2_vec) {
            S_set.insert({s12.first - s03.first, s12.second - s03.second});
        }
    }
    res.S_size = (int)S_set.size();

    int colA = -1, colB = -1, colC = -1, colD = -1;
    int det2 = 0;
    for (int i = 0; i < 4 && colA == -1; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            int d = ell[i] * sm[j] - ell[j] * sm[i];
            if (d != 0) {
                colA = i; colB = j; det2 = d;
                for (int k = 0; k < 4; ++k) {
                    if (k != colA && k != colB) {
                        if (colC == -1) colC = k; else colD = k;
                    }
                }
                break;
            }
        }
    }
    assert(colA != -1);

    double rad[4];
    for (int k = 0; k < 4; ++k) {
        rad[k] = sp.C3 * sqrt(PhiInv[k][2]*PhiInv[k][2] + PhiInv[k][3]*PhiInv[k][3]) + 1e-7;
    }

    unordered_set<Vec4, Vec4Hash> F0_set;
    double max_th1_F0 = 0.0, max_th2_F0 = 0.0;
    for (auto& t : S_set) {
        double cC = PhiInv[colC][0]*t.first + PhiInv[colC][1]*t.second;
        double cD = PhiInv[colD][0]*t.first + PhiInv[colD][1]*t.second;
        int loC = (int)floor(cC - rad[colC]);
        int hiC = (int)ceil(cC + rad[colC]);
        int loD = (int)floor(cD - rad[colD]);
        int hiD = (int)ceil(cD + rad[colD]);
        for (int zC = loC; zC <= hiC; ++zC) {
            for (int zD = loD; zD <= hiD; ++zD) {
                int rhs0 = t.first - ell[colC]*zC - ell[colD]*zD;
                int rhs1 = t.second - sm[colC]*zC - sm[colD]*zD;
                int numA = rhs0 * sm[colB] - rhs1 * ell[colB];
                int numB = ell[colA] * rhs1 - sm[colA] * rhs0;
                if (numA % det2 != 0 || numB % det2 != 0) continue;
                Vec4 z;
                z[colA] = numA / det2;
                z[colB] = numB / det2;
                z[colC] = zC;
                z[colD] = zD;
                if (abs(sp.eval_theta3(z)) <= sp.C3) {
                    if (F0_set.insert(z).second) {
                        max_th1_F0 = max(max_th1_F0, fabs(sp.eval_theta1(z)));
                        max_th2_F0 = max(max_th2_F0, fabs(sp.eval_theta2(z)));
                    }
                }
            }
        }
    }
    res.F0_size = (int)F0_set.size();

    double C1 = max(max_th1_F0, sp.kappa1 / (fabs(sp.lambda1) - 1.0)) * (1.0 + 1e-9);
    double C2 = max(max_th2_F0, sp.kappa2 / (fabs(sp.lambda2) - 1.0)) * (1.0 + 1e-9);
    res.C1 = C1;
    res.C2 = C2;

    int B[4];
    for (int k = 0; k < 4; ++k) {
        double bound = abs(sp.Q[k][0])*C1 + abs(sp.Q[k][1])*C2 + 2.0*abs(sp.Q[k][2])*sp.C3;
        B[k] = (int)ceil(bound) + 1;
    }
    vector<Vec4> U_vec;
    unordered_map<Vec4, int, Vec4Hash> U_id;
    for (int z0 = -B[0]; z0 <= B[0]; ++z0)
      for (int z1 = -B[1]; z1 <= B[1]; ++z1)
        for (int z2 = -B[2]; z2 <= B[2]; ++z2)
          for (int z3 = -B[3]; z3 <= B[3]; ++z3) {
              Vec4 z = {z0, z1, z2, z3};
              if (fabs(sp.eval_theta1(z)) <= C1 &&
                  fabs(sp.eval_theta2(z)) <= C2 &&
                  abs(sp.eval_theta3(z)) <= sp.C3) {
                  int id = (int)U_vec.size();
                  U_vec.push_back(z);
                  U_id[z] = id;
              }
          }
    res.U_size = (int)U_vec.size();
    int NU = res.U_size;

    vector<pair<int,int>> Gamma_U(NU);
    vector<uint8_t> in_S1(NU, 0);
    for (int i = 0; i < NU; ++i) {
        const Vec4& z = U_vec[i];
        int g0 = ell[0]*z[0] + ell[1]*z[1] + ell[2]*z[2] + ell[3]*z[3];
        int g1 = sm[0]*z[0] + sm[1]*z[1] + sm[2]*z[2] + sm[3]*z[3];
        Gamma_U[i] = {g0, g1};
        if (S1_set.count({g0, g1})) in_S1[i] = 1;
    }

    auto in_Ztau = [&](int c0, int c1, int c2, int c3, int uid, int vid) -> bool {
        if (!in_S1[uid] || !in_S1[vid]) return false;
        auto [tu0, tu1] = Gamma_U[uid];
        auto [tv0, tv1] = Gamma_U[vid];
        for (int r1 = 0; r1 < ell[c1]; ++r1) {
            int h1 = h[c1][r1];
            for (int r2 = 0; r2 < ell[c2]; ++r2) {
                int r0 = -tu0 + 2*r1 - r2;
                if (r0 < 0 || r0 >= ell[c0]) continue;
                int h2 = h[c2][r2];
                if (h[c0][r0] - 2*h1 + h2 != -tu1) continue;
                int r3 = -tv0 + 2*r2 - r1;
                if (r3 < 0 || r3 >= ell[c3]) continue;
                if (h1 - 2*h2 + h[c3][r3] == -tv1) return true;
            }
        }
        return false;
    };

    vector<Vec4> MU(NU);
    for (int i = 0; i < NU; ++i) MU[i] = mat_mul(U_vec[i]);

    auto label_id = [](const Vec4& v) -> int {
        if (v[0] == 1) return 1;
        if (v[3] == 1) return 2;
        return 0;
    };
    Vec4 A3[3] = {{0,0,0,0}, {1,0,0,0}, {0,0,0,1}};
    vector<array<int, 27>> trans_U(NU);
    for (int i = 0; i < NU; ++i) {
        for (int a0 = 0; a0 < 3; ++a0)
          for (int a1 = 0; a1 < 3; ++a1)
            for (int a2 = 0; a2 < 3; ++a2) {
                Vec4 nxt = {
                    MU[i][0] + A3[a0][0] - 2*A3[a1][0] + A3[a2][0],
                    MU[i][1] + A3[a0][1] - 2*A3[a1][1] + A3[a2][1],
                    MU[i][2] + A3[a0][2] - 2*A3[a1][2] + A3[a2][2],
                    MU[i][3] + A3[a0][3] - 2*A3[a1][3] + A3[a2][3]
                };
                auto it = U_id.find(nxt);
                trans_U[i][a0*9 + a1*3 + a2] = (it == U_id.end()) ? -1 : it->second;
            }
    }

    struct Seed { int x, y; Vec4 px; };
    Seed seeds[3] = {
        {0, 2, {1,0,0,0}},
        {3, 2, {0,0,0,1}},
        {0, 1, {1,0,0,0}}
    };
    Vec4 zero = {0,0,0,0};

    auto pack = [](int c0, int c1, int c2, int c3, int uid, int vid) -> uint64_t {
        uint64_t cpack = (c0) | (c1 << 2) | (c2 << 4) | (c3 << 6);
        return (cpack << 44) | ((uint64_t)uid << 22) | (uint64_t)vid;
    };

    unordered_set<uint64_t> visited;
    visited.reserve(200000);
    queue<pair<uint64_t, int>> q;

    auto try_push = [&](int c0, int c1, int c2, int c3, const Vec4& u, const Vec4& v, int depth) -> bool {
        auto iu = U_id.find(u);
        if (iu == U_id.end()) return false;
        auto iv = U_id.find(v);
        if (iv == U_id.end()) return false;
        if (U_id.find(vec_add(u, v)) == U_id.end()) return false;
        uint64_t key = pack(c0, c1, c2, c3, iu->second, iv->second);
        if (visited.insert(key).second) {
            if (in_Ztau(c0, c1, c2, c3, iu->second, iv->second)) return true;
            q.push({key, depth});
        }
        return false;
    };

    for (auto& s : seeds) {
        Vec4 neg_px = {-s.px[0], -s.px[1], -s.px[2], -s.px[3]};
        if (try_push(s.x, s.x, s.x, s.y, zero, s.px, 0)) { res.certified = false; return res; }
        if (try_push(s.x, s.x, s.y, s.y, s.px, neg_px, 0)) { res.certified = false; return res; }
        if (try_push(s.x, s.y, s.y, s.y, neg_px, zero, 0)) { res.certified = false; return res; }
    }

    struct SimpleEdge { int tgt; int lid; };
    vector<SimpleEdge> SE[4];
    for (int c = 0; c < 4; ++c)
        for (auto& e : sp.Q_edges[c])
            SE[c].push_back({e.target, label_id(e.label_psi)});

    int max_d = 0;
    while (!q.empty()) {
        auto [key, d] = q.front(); q.pop();
        if (d > max_d) max_d = d;
        int vid = (int)(key & ((1ULL << 22) - 1));
        int uid = (int)((key >> 22) & ((1ULL << 22) - 1));
        int cpack = (int)(key >> 44);
        int c0 = cpack & 3, c1 = (cpack >> 2) & 3, c2 = (cpack >> 4) & 3, c3 = (cpack >> 6) & 3;

        for (auto& e0 : SE[c0]) {
            for (auto& e1 : SE[c1]) {
                for (auto& e2 : SE[c2]) {
                    int nuid = trans_U[uid][e0.lid*9 + e1.lid*3 + e2.lid];
                    if (nuid < 0) continue;
                    for (auto& e3 : SE[c3]) {
                        int nvid = trans_U[vid][e1.lid*9 + e2.lid*3 + e3.lid];
                        if (nvid < 0) continue;
                        if (U_id.find(vec_add(U_vec[nuid], U_vec[nvid])) == U_id.end()) continue;
                        uint64_t nkey = pack(e0.tgt, e1.tgt, e2.tgt, e3.tgt, nuid, nvid);
                        if (visited.insert(nkey).second) {
                            if (in_Ztau(e0.tgt, e1.tgt, e2.tgt, e3.tgt, nuid, nvid)) {
                                res.R_size = (int)visited.size();
                                res.max_depth = d + 1;
                                res.certified = false;
                                return res;
                            }
                            q.push({nkey, d + 1});
                        }
                    }
                }
            }
        }
    }

    res.R_size = (int)visited.size();
    res.max_depth = max_d;
    res.certified = true;
    return res;
}

vector<int> parse_word(const string& s) {
    vector<int> w;
    if (s.find(',') != string::npos) {
        size_t pos = 0;
        while (pos < s.size()) {
            size_t nxt = s.find(',', pos);
            if (nxt == string::npos) nxt = s.size();
            w.push_back(stoi(s.substr(pos, nxt - pos)));
            pos = nxt + 1;
        }
    } else {
        for (char c : s) if (c >= '0' && c <= '9') w.push_back(c - '0');
    }
    return w;
}

int main(int argc, char** argv) {
    SpectralData sp;
    sp.init();
    if (argc == 5) {
        array<vector<int>, 4> tau = {
            parse_word(argv[1]), parse_word(argv[2]), parse_word(argv[3]), parse_word(argv[4])
        };
        auto r = certify_morphism(sp, tau);
        cout << fixed << setprecision(4);
        cout << "H0=" << r.h0_ok << " T=" << r.t_ok
             << " detPhi=" << r.det_phi
             << " |S|=" << r.S_size
             << " |F0|=" << r.F0_size
             << " |U|=" << r.U_size
             << " |R|=" << r.R_size
             << " depth=" << r.max_depth
             << " CERTIFIED=" << (r.certified ? "YES" : "NO") << endl;
        return r.certified ? 0 : 1;
    }

    cout << fixed << setprecision(6);
    cout << "C3=" << sp.C3 << " kappa1=" << sp.kappa1 << " kappa2=" << sp.kappa2 << endl;

    struct TestCase { string name; array<vector<int>, 4> tau; };
    vector<TestCase> tests = {
        {"JR26_tau1",  {{ {2,1}, {1,0,0}, {3}, {2,3} }} },
        {"JR26_tau5",  {{ {0,2,1}, {0,0,1}, {3,2,3}, {3,2,1} }} },
        {"Jamet26_bar_tau_1_4",  {{ {4,1,4,1,1,0}, {4,1,4,4,0}, {0,1,0}, {4,0,0,1} }} },
        {"Jamet26_tau_1_10",  {{ {0,1,0,1,1,10}, {0,1,0,0,10}, {10,1,10}, {0,10,10,1} }} },
        {"Jamet26_tau_1_4_FAIL",  {{ {0,1,0,1,1,4}, {0,1,0,0,4}, {4,1,4}, {0,4,4,1} }} },
    };
    for (auto& tc : tests) {
        auto r = certify_morphism(sp, tc.tau);
        cout << tc.name << ": detPhi=" << setprecision(2) << r.det_phi
             << " |S|=" << r.S_size << " |F0|=" << r.F0_size
             << " |U|=" << r.U_size << " |R|=" << r.R_size
             << " depth=" << r.max_depth
             << " CERTIFIED=" << (r.certified ? "YES" : "NO") << endl;
    }
    return 0;
}
