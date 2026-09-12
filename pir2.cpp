#include <iostream>
#include <vector>
#include <chrono>
#include <algorithm>
#include <intrin.h> // For MSVC

using namespace std;

const int m = 12;
const int n = (1 << m) - 1;
const size_t WORDS = (n + 64) / 64;

// Global memory for PIR 
uint64_t adj_bitset[n + 1][WORDS];
int degree[n + 1];
uint64_t p_stack[200][WORDS];
uint64_t x_stack[200][WORDS];

class PIR_Final {
    uint64_t node_count = 0;
    uint64_t clique_count = 0;

public:
    int choosePivot(const uint64_t* P, const uint64_t* X) {
        int best_u = -1;
        int max_intersect = -1;
        auto find = [&](const uint64_t* set) {
            for (size_t k = 0; k < WORDS; k++) {
                uint64_t bits = set[k];
                while (bits) {
                    unsigned long b; _BitScanForward64(&b, bits);
                    int u = (int)(k << 6) + (int)b;
                    if (u > n) break;
                    int count = 0;
                    for (size_t i = 0; i < WORDS; i++) 
                        count += (int)__popcnt64(adj_bitset[u][i] & P[i]);
                    if (count > max_intersect) { max_intersect = count; best_u = u; }
                    bits &= (bits - 1);
                }
            }
        };
        find(P); find(X);
        return (best_u == -1) ? 0 : best_u;
    }

    void refine(int depth, uint64_t* P, uint64_t* X) {
        node_count++;
        bool p_empty = true;
        for (size_t i = 0; i < WORDS; i++) if (P[i]) { p_empty = false; break; }
        
        if (p_empty) {
            for (size_t i = 0; i < WORDS; i++) if (X[i]) return;
            clique_count++;
            return;
        }

        int u_pivot = choosePivot(P, X);
        for (size_t i = 0; i < WORDS; i++) {
            uint64_t candidates = P[i] & ~adj_bitset[u_pivot][i];
            while (candidates) {
                unsigned long b; _BitScanForward64(&b, candidates);
                int v = (int)(i << 6) + (int)b;
                for (size_t k = 0; k < WORDS; k++) {
                    p_stack[depth + 1][k] = P[k] & adj_bitset[v][k];
                    x_stack[depth + 1][k] = X[k] & adj_bitset[v][k];
                }
                refine(depth + 1, p_stack[depth + 1], x_stack[depth + 1]);
                P[i] &= ~(1ULL << b);
                X[i] |= (1ULL << b);
                candidates &= (candidates - 1);
            }
        }
    }

    void solve() {
        // Implementing Vertex Ordering (Degeneracy-like)
        vector<int> verts;
        for(int i=1; i<=n; i++) verts.push_back(i);
        sort(verts.begin(), verts.end(), [](int a, int b){ return degree[a] < degree[b]; });

        uint64_t P[WORDS] = {0}, X[WORDS] = {0};
        for (int v : verts) P[v >> 6] |= (1ULL << (v & 63));

        auto start = chrono::high_resolution_clock::now();
        refine(0, P, X);
        auto end = chrono::high_resolution_clock::now();

        cout << "Maximal Cliques: " << clique_count << endl;
        cout << "Nodes Visited:   " << node_count << endl;
        cout << "Time: " << chrono::duration<double>(end - start).count() << "s" << endl;
    }
};

int main() {
    // Faster Build logic for G(m)
    for (int i = 1; i <= n; i++) {
        for (int j = i + 1; j <= n; j++) {
            if ((i & j) == 0) {
                adj_bitset[i][j >> 6] |= (1ULL << (j & 63));
                adj_bitset[j][i >> 6] |= (1ULL << (i & 63));
                degree[i]++; degree[j]++;
            }
        }
    }
    PIR_Final().solve();
    return 0;
}