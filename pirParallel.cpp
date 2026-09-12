#include <iostream>
#include <vector>
#include <chrono>
#include <algorithm>
#include <intrin.h> 
#include <omp.h> 

using namespace std;

const int m = 12;
const int n = (1 << m) - 1;
const size_t WORDS = (n + 64) / 64;

// Global adjacency matrix: shared and read-only for PIR scalability
uint64_t adj_bitset[n + 1][WORDS];
int degree[n + 1];

class PIR_Engine {
public:
    // Min-Conflict Pivot Selection as per Bouneb (2025a)
    int choosePivot(const uint64_t* P, const uint64_t* X) {
        int best_u = -1;
        int max_intersect = -1;
        auto find_best = [&](const uint64_t* set) {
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
        find_best(P); find_best(X);
        return (best_u == -1) ? 0 : best_u;
    }

    // Stateless refinement logic (The PIR "Atomic Work-Unit")
    void refine(int depth, uint64_t* P, uint64_t* X, uint64_t* p_stack, uint64_t* x_stack, uint64_t& thread_cliques, uint64_t& thread_nodes) {
        thread_nodes++;
        
        bool p_empty = true;
        for (size_t i = 0; i < WORDS; i++) if (P[i]) { p_empty = false; break; }
        
        if (p_empty) {
            // Local exclusion logic natively resolves the anti-chain problem
            for (size_t i = 0; i < WORDS; i++) if (X[i]) return;
            thread_cliques++; 
            return;
        }

        int u_pivot = choosePivot(P, X);
        
        for (size_t i = 0; i < WORDS; i++) {
            uint64_t candidates = P[i] & ~adj_bitset[u_pivot][i];
            while (candidates) {
                unsigned long b; _BitScanForward64(&b, candidates);
                int v = (int)(i << 6) + (int)b;

                // Point to thread-local stack memory (Spatial partitioning)
                uint64_t* next_p = &p_stack[(depth + 1) * WORDS];
                uint64_t* next_x = &x_stack[(depth + 1) * WORDS];

                for (size_t k = 0; k < WORDS; k++) {
                    next_p[k] = P[k] & adj_bitset[v][k];
                    next_x[k] = X[k] & adj_bitset[v][k];
                }

                refine(depth + 1, next_p, next_x, p_stack, x_stack, thread_cliques, thread_nodes);

                P[i] &= ~(1ULL << b); // Update P for next refinement step
                X[i] |= (1ULL << b); // Move v to X to prevent redundant cliques
                candidates &= (candidates - 1);
            }
        }
    }

    void solve() {
        // Phase III: Pre-sort vertices to prevent "Node Inflation" in parallel execution
        vector<int> verts;
        for(int i=1; i<=n; i++) verts.push_back(i);
        sort(verts.begin(), verts.end(), [](int a, int b){ return degree[a] < degree[b]; });

        uint64_t total_cliques = 0;
        uint64_t total_nodes = 0;
        
        auto start = chrono::high_resolution_clock::now();

        // SHARED-NOTHING PARALLEL REGION
        #pragma omp parallel reduction(+:total_cliques, total_nodes)
        {
            // Each core manages its own manual stack (Bypassing system recursion)
            uint64_t* local_p_stack = new uint64_t[150 * WORDS];
            uint64_t* local_x_stack = new uint64_t[150 * WORDS];
            uint64_t t_cliques = 0;
            uint64_t t_nodes = 0;

            #pragma omp for schedule(dynamic, 1)
            for (int i = 0; i < (int)verts.size(); i++) {
                int v = verts[i];
                uint64_t P[WORDS] = {0}, X[WORDS] = {0};
                
                // Construct initial disjoint partition based on order
                for (int j = 0; j < i; j++) {
                    int prev_v = verts[j];
                    if ((v & prev_v) == 0) X[prev_v >> 6] |= (1ULL << (prev_v & 63));
                }
                for (int j = i + 1; j < (int)verts.size(); j++) {
                    int next_v = verts[j];
                    if ((v & next_v) == 0) P[next_v >> 6] |= (1ULL << (next_v & 63));
                }

                refine(0, P, X, local_p_stack, local_x_stack, t_cliques, t_nodes);
            }
            
            total_cliques = t_cliques;
            total_nodes = t_nodes;
            delete[] local_p_stack;
            delete[] local_x_stack;
        }

        auto end = chrono::high_resolution_clock::now();
        cout << "PIR Parallel Maximal Cliques: " << total_cliques << endl;
        cout << "Total Nodes (Work Efficiency): " << total_nodes << endl;
        cout << "Time: " << chrono::duration<double>(end - start).count() << "s" << endl;
    }
};

int main() {
    // Build G(12) with O(1) adjacency verification via NAM
    for (int i = 1; i <= n; i++) {
        for (int j = i + 1; j <= n; j++) {
            if ((i & j) == 0) {
                adj_bitset[i][j >> 6] |= (1ULL << (j & 63));
                adj_bitset[j][i >> 6] |= (1ULL << (i & 63));
                degree[i]++; degree[j]++;
            }
        }
    }
    PIR_Engine().solve();
    return 0;
}