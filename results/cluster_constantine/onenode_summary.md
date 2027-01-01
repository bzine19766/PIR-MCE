# Constantine one-node results: jobs 5479, 5480, 5482, 5485, 5496 (1 January 2027)

Machine: compute29, 2x Xeon E5-2660, 16 cores, exclusive. PIR build: PIR-MCE commit 5f15254, unmodified, g++ 12.4.0, -O3 -march=native. Times are t_enum in seconds. Every PIR run (all jobs) gives the same count and fingerprint as every other run of its graph in the same job.

- 5479 (job5479_spread_grain_ckpt_failures.jsonl), 10 repetitions: spread and grain (`pir`, threads 1 and 16, `--leaf` 0 to 256, shuffled order); checkpoints (`ckpt` at 25, 50, 75 % of the configurations then `resume`, 16 threads, file on the shared home); failures (`dist`, 16 worker processes on one node over Unix sockets, quantum 1,000,000, default chunk n/64, SIGKILL to one random worker every T seconds).
- 5482 (job5482_two_workers.jsonl), 10 repetitions, interleaved: `pir --threads 2` against `dist --threads 2 --quantum 1000000 --kill 0 / 3`. These kills come right after a lease is issued, so they lose little work.
- 5480 (job5480_parmce.txt): the ParMCE authors' program on and12 without and with a pendant edge at its isolated vertex.

The tables and numbers in the paper are computed from the raw rows by ../../src/onenode_tables.py. Job 5485 holds two rows per point, and one for DSJC500_5 with 1, 4 and 16 roots per lease, not three.

Reading notes: checkpoint overhead = (time to the stop + time after resume) / uninterrupted - 1. It excludes reading the graph again, shown separately. Seconds lost per reissue = (median time with failures - median without) / failures; it is a difference of medians, so it is imprecise when there are few failures.

```
DIST2 rows 120
egoTwitter.pir dist --threads 2 --quantum 1000000 --kill 0 10 med 2.8771 min 2.8599 max 2.8931 cv 0.4% leases {295} MB 0.079 re {0} ids 1
egoTwitter.pir dist --threads 2 --quantum 1000000 --kill 3 10 med 2.8678 min 2.8588 max 2.8749 cv 0.2% leases {298} MB 0.079 re {3} ids 1
egoTwitter.pir pir --threads 2 10 med 2.0000 min 1.9982 max 2.0034 cv 0.1% leases {None} MB 0.0 re {None} ids 1
keller4.pir dist --threads 2 --quantum 1000000 --kill 0 10 med 0.2565 min 0.2559 max 0.2568 cv 0.1% leases {95} MB 0.012 re {0} ids 1
keller4.pir dist --threads 2 --quantum 1000000 --kill 3 10 med 0.2581 min 0.2579 max 0.2593 cv 0.2% leases {98} MB 0.012 re {3} ids 1
keller4.pir pir --threads 2 10 med 0.2535 min 0.2534 max 0.2539 cv 0.1% leases {None} MB 0.0 re {None} ids 1
p_hat300-2.pir dist --threads 2 --quantum 1000000 --kill 0 10 med 4.6770 min 4.6217 max 4.7402 cv 0.9% leases {529} MB 0.167 re {0} ids 1
p_hat300-2.pir dist --threads 2 --quantum 1000000 --kill 3 10 med 4.6517 min 4.6244 max 4.6948 cv 0.4% leases {532} MB 0.167 re {3} ids 1
p_hat300-2.pir pir --threads 2 10 med 4.5839 min 4.5817 max 4.5888 cv 0.1% leases {None} MB 0.0 re {None} ids 1
youtube.pir dist --threads 2 --quantum 1000000 --kill 0 10 med 0.5874 min 0.5560 max 0.6412 cv 5.8% leases {67} MB 0.008 re {0} ids 1
youtube.pir dist --threads 2 --quantum 1000000 --kill 3 10 med 0.5760 min 0.5684 max 0.5870 cv 1.0% leases {70} MB 0.008 re {3} ids 1
youtube.pir pir --threads 2 10 med 0.4198 min 0.4147 max 0.4246 cv 0.9% leases {None} MB 0.0 re {None} ids 1
EXTRA rows 2020 inexact 0 Counter({'time': 1680, 'ckpt_resume': 180, 'failures': 100, 'ckpt_full': 60})
SPREAD  graph | 1 thr | 16 thr | speedup
DSJC500_5      med 25.5932 min 25.5700 max 25.6982 cv 0.2% | med 1.7810 min 1.7797 max 1.7830 cv 0.1% | 14.37
G600_05        med 90.2934 min 90.2001 max 91.7053 cv 0.5% | med 6.2776 min 6.2746 max 6.2942 cv 0.1% | 14.38
MANN_a9        med 0.0224 min 0.0223 max 0.0226 cv 0.6% | med 0.0036 min 0.0030 max 0.0045 cv 12.9% | 6.22
and12          med 0.3787 min 0.3779 max 0.3812 cv 0.3% | med 0.0285 min 0.0282 max 0.0299 cv 1.7% | 13.31
brock200_4     med 3.1086 min 3.0949 max 3.1202 cv 0.2% | med 0.2175 min 0.2169 max 0.2183 cv 0.2% | 14.29
caAstroPh      med 0.0529 min 0.0527 max 0.0535 cv 0.4% | med 0.0062 min 0.0058 max 0.0064 cv 3.2% | 8.61
citHepTh       med 0.1512 min 0.1510 max 0.1518 cv 0.2% | med 0.0132 min 0.0126 max 0.0140 cv 3.8% | 11.41
dblp           med 0.1689 min 0.1679 max 0.1702 cv 0.4% | med 0.0196 min 0.0185 max 0.0212 cv 4.7% | 8.62
egoTwitter     med 3.9812 min 3.9754 max 3.9923 cv 0.1% | med 0.2822 min 0.2811 max 0.2872 cv 0.8% | 14.11
emailEnron     med 0.0725 min 0.0722 max 0.0729 cv 0.3% | med 0.0088 min 0.0074 max 0.0107 cv 12.2% | 8.29
hamming8-4     med 4.4111 min 4.4095 max 4.4644 cv 0.4% | med 0.3086 min 0.3084 max 0.3093 cv 0.1% | 14.29
johnson16-2-4  med 0.4307 min 0.4296 max 0.4330 cv 0.3% | med 0.0319 min 0.0317 max 0.0324 cv 0.8% | 13.48
keller4        med 0.5064 min 0.5060 max 0.5070 cv 0.1% | med 0.0371 min 0.0365 max 0.0391 cv 1.9% | 13.65
kellerG4       med 17.7701 min 17.7573 max 17.8598 cv 0.2% | med 1.2316 min 1.2313 max 1.2326 cv 0.0% | 14.43
moonmoser42    med 0.1548 min 0.1544 max 0.1563 cv 0.4% | med 0.0176 min 0.0158 max 0.0193 cv 5.5% | 8.8
p_hat1000-1    med 2.3212 min 2.3179 max 2.3332 cv 0.2% | med 0.1633 min 0.1628 max 0.1636 cv 0.2% | 14.21
p_hat300-2     med 9.1623 min 9.1513 max 9.1842 cv 0.1% | med 0.6385 min 0.6378 max 0.6390 cv 0.1% | 14.35
sanr400_0.5    med 5.4212 min 5.4017 max 5.4299 cv 0.2% | med 0.3778 min 0.3771 max 0.3913 cv 1.1% | 14.35
slashdot       med 0.1563 min 0.1563 max 0.1582 cv 0.4% | med 0.0156 min 0.0147 max 0.0166 cv 3.5% | 10.02
webGoogle      med 0.9767 min 0.9467 max 1.0093 cv 2.2% | med 0.0990 min 0.0968 max 0.1027 cv 1.9% | 9.87
youtube        med 0.8026 min 0.7858 max 0.8130 cv 0.9% | med 0.0751 min 0.0744 max 0.0763 cv 1.1% | 10.69
GRAIN median(t)/median(t at 32), 16 threads
DSJC500_5      [1.09, 1.042, 1.018, 0.994, 0.993, 0.993]
G600_05        [1.075, 1.044, 1.017, 0.994, 0.996, 0.996]
MANN_a9        [1.0, 1.0, 0.861, 1.611, 1.611, 1.667]
and12          [1.237, 1.081, 1.021, 1.005, 1.0, 0.995]
brock200_4     [1.191, 1.06, 1.017, 0.996, 0.995, 0.996]
caAstroPh      [0.967, 0.992, 0.959, 1.073, 1.049, 1.016]
citHepTh       [0.996, 1.019, 1.011, 1.011, 1.019, 1.011]
dblp           [0.972, 1.01, 1.01, 0.987, 1.0, 1.005]
egoTwitter     [1.226, 1.052, 1.003, 1.017, 1.085, 1.083]
emailEnron     [0.943, 0.989, 0.983, 0.954, 0.989, 0.994]
hamming8-4     [1.206, 1.077, 1.023, 0.993, 0.992, 0.991]
johnson16-2-4  [1.36, 1.156, 1.031, 0.998, 1.003, 0.998]
keller4        [1.288, 1.146, 1.059, 1.027, 1.205, 1.205]
kellerG4       [1.186, 1.091, 1.039, 0.995, 0.994, 0.995]
moonmoser42    [0.892, 0.75, 0.71, 3.043, 3.037, 3.071]
p_hat1000-1    [1.062, 1.038, 1.015, 0.985, 0.983, 0.98]
p_hat300-2     [1.305, 1.07, 1.011, 1.019, 1.023, 1.023]
sanr400_0.5    [1.074, 1.05, 1.022, 0.992, 0.988, 0.989]
slashdot       [1.048, 1.01, 1.006, 0.997, 0.994, 1.01]
webGoogle      [1.009, 1.001, 1.012, 1.002, 1.009, 1.009]
youtube        [1.019, 1.011, 1.011, 1.013, 1.016, 1.002]
geo/median over graphs [1.074, 1.042, 1.012, 0.998, 1.0, 1.002]
CKPT (save at frac + resume) vs uninterrupted
DSJC500_5.pir    0.25 n 10 full 1.7805 overhead% med 7.13 ms 127.0 restart load+order ms 16.4 bytes 7116 full cv% 0.05
DSJC500_5.pir    0.5 n 10 full 1.7805 overhead% med 7.41 ms 131.9 restart load+order ms 16.4 bytes 9596 full cv% 0.05
DSJC500_5.pir    0.75 n 10 full 1.7805 overhead% med 6.79 ms 120.8 restart load+order ms 16.4 bytes 10668 full cv% 0.05
G600_05.pir      0.25 n 10 full 6.2767 overhead% med 2.33 ms 146.5 restart load+order ms 19.5 bytes 10512 full cv% 0.08
G600_05.pir      0.5 n 10 full 6.2767 overhead% med 2.31 ms 145.0 restart load+order ms 19.7 bytes 10020 full cv% 0.08
G600_05.pir      0.75 n 10 full 6.2767 overhead% med 2.14 ms 134.5 restart load+order ms 15.8 bytes 13424 full cv% 0.08
egoTwitter.pir   0.25 n 10 full 0.2823 overhead% med 36.57 ms 103.3 restart load+order ms 175.0 bytes 17028 full cv% 0.29
egoTwitter.pir   0.5 n 10 full 0.2823 overhead% med 40.06 ms 113.1 restart load+order ms 174.8 bytes 5556 full cv% 0.29
egoTwitter.pir   0.75 n 10 full 0.2823 overhead% med 37.56 ms 106.0 restart load+order ms 174.8 bytes 4728 full cv% 0.29
hamming8-4.pir   0.25 n 10 full 0.3086 overhead% med 34.3 ms 105.8 restart load+order ms 10.8 bytes 6256 full cv% 0.16
hamming8-4.pir   0.5 n 10 full 0.3086 overhead% med 35.32 ms 109.0 restart load+order ms 11.0 bytes 5200 full cv% 0.16
hamming8-4.pir   0.75 n 10 full 0.3086 overhead% med 39.87 ms 123.0 restart load+order ms 11.1 bytes 6540 full cv% 0.16
kellerG4.pir     0.25 n 10 full 1.2318 overhead% med 8.96 ms 110.4 restart load+order ms 11.2 bytes 6976 full cv% 0.13
kellerG4.pir     0.5 n 10 full 1.2318 overhead% med 10.39 ms 128.0 restart load+order ms 7.2 bytes 8188 full cv% 0.13
kellerG4.pir     0.75 n 10 full 1.2318 overhead% med 9.37 ms 115.4 restart load+order ms 11.0 bytes 8988 full cv% 0.13
p_hat300-2.pir   0.25 n 10 full 0.6384 overhead% med 16.2 ms 103.5 restart load+order ms 7.9 bytes 5736 full cv% 0.05
p_hat300-2.pir   0.5 n 10 full 0.6384 overhead% med 16.85 ms 107.6 restart load+order ms 7.9 bytes 8540 full cv% 0.05
p_hat300-2.pir   0.75 n 10 full 0.6384 overhead% med 15.95 ms 101.8 restart load+order ms 8.7 bytes 10504 full cv% 0.05
FAILURES
DSJC500_5.pir  every 0s n 10 med 1.8303 min 1.8257 max 1.8479 cv 0.4% kills 0.0 reissued 0.0 slowdown% 0.0 Mconf/s 156.2 s lost per reissue 
DSJC500_5.pir  every 0.1s n 10 med 1.8927 min 1.8779 max 1.9453 cv 1.3% kills 18.0 reissued 18.0 slowdown% 3.41 Mconf/s 151.1 s lost per reissue 0.0035
DSJC500_5.pir  every 0.25s n 10 med 1.8781 min 1.8382 max 1.8949 cv 1.0% kills 7.0 reissued 7.0 slowdown% 2.61 Mconf/s 152.3 s lost per reissue 0.0068
DSJC500_5.pir  every 0.5s n 10 med 1.8528 min 1.8361 max 1.8748 cv 0.7% kills 3.0 reissued 3.0 slowdown% 1.23 Mconf/s 154.3 s lost per reissue 0.0075
G600_05.pir    every 0s n 10 med 6.4070 min 6.3971 max 6.4976 cv 0.5% kills 0.0 reissued 0.0 slowdown% 0.0 Mconf/s 141.7 s lost per reissue 
G600_05.pir    every 0.1s n 10 med 6.7037 min 6.6129 max 6.8932 cv 1.2% kills 66.5 reissued 66.0 slowdown% 4.63 Mconf/s 135.4 s lost per reissue 0.0045
G600_05.pir    every 0.25s n 10 med 6.4855 min 6.4420 max 6.5231 cv 0.4% kills 25.0 reissued 25.0 slowdown% 1.22 Mconf/s 139.9 s lost per reissue 0.0031
G600_05.pir    every 0.5s n 10 med 6.4390 min 6.4275 max 6.5578 cv 0.6% kills 12.0 reissued 12.0 slowdown% 0.5 Mconf/s 140.9 s lost per reissue 0.0027
G600_05.pir    every 1s n 10 med 6.4228 min 6.4030 max 6.4827 cv 0.4% kills 6.0 reissued 6.0 slowdown% 0.25 Mconf/s 141.3 s lost per reissue 0.0026
G600_05.pir    every 2s n 10 med 6.4116 min 6.4033 max 6.4261 cv 0.1% kills 3.0 reissued 3.0 slowdown% 0.07 Mconf/s 141.6 s lost per reissue 0.0015
```

## Vertex order (job 5496) and lease size (jobs 5496 and 5485)

3 repetitions, 16 threads or 16 worker processes on one node, build 5f15254. Raw rows: job5496_vertex_order.jsonl, job5485_lease_size.jsonl. The two com-YouTube failures (id, revdegree) are the expected 4,096-candidate limit.

```
chunk egoTwitter dist --threads 16 --quantum 1000000 | [2.3506, 2.3536, 2.3552] exact True configs {79907723}  
chunk egoTwitter dist --threads 16 --quantum 1000000 --chunk 32 | [0.5794, 0.5795, 0.5904] exact True configs {79907723}  
chunk keller4 dist --threads 16 --quantum 1000000 | [0.0522, 0.0534, 0.0527] exact True configs {14344744}  
chunk keller4 dist --threads 16 --quantum 1000000 --chunk 32 | [0.331, 0.3353, 0.3318] exact True configs {14344744}  
chunk slashdot dist --threads 16 --quantum 1000000 | [0.095, 0.097, 0.0945] exact True configs {1874523}  
chunk slashdot dist --threads 16 --quantum 1000000 --chunk 32 | [0.0527, 0.0551, 0.054] exact True configs {1874523}  
chunk youtube dist --threads 16 --quantum 1000000 | [0.3956, 0.4071, 0.3948] exact True configs {6302616}  
chunk youtube dist --threads 16 --quantum 1000000 --chunk 32 | [0.3608, 0.3493, 0.3709] exact True configs {6302616}  
order egoTwitter pir --threads 16 --order degen | [0.2822, 0.2814, 0.2821] exact True configs {79907723}  
order egoTwitter pir --threads 16 --order degree | [0.2751, 0.2762, 0.2769] exact True configs {77574485}  
order egoTwitter pir --threads 16 --order id | [0.7193, 0.7179, 0.7202] exact True configs {82238911}  
order egoTwitter pir --threads 16 --order revdegree | [1.6077, 1.6018, 1.601] exact True configs {81262669}  
order emailEnron pir --threads 16 --order degen | [0.0084, 0.0083, 0.0085] exact True configs {670175}  
order emailEnron pir --threads 16 --order degree | [0.0078, 0.0076, 0.0084] exact True configs {680268}  
order emailEnron pir --threads 16 --order id | [0.0207, 0.0201, 0.0196] exact True configs {740748}  
order emailEnron pir --threads 16 --order revdegree | [0.034, 0.0342, 0.0344] exact True configs {733701}  
order keller4 pir --threads 16 --order degen | [0.0378, 0.0377, 0.0391] exact True configs {14344744}  
order keller4 pir --threads 16 --order degree | [0.0373, 0.0368, 0.039] exact True configs {14323867}  
order keller4 pir --threads 16 --order id | [0.0381, 0.0385, 0.0374] exact True configs {14369960}  
order keller4 pir --threads 16 --order revdegree | [0.039, 0.0395, 0.0395] exact True configs {14415739}  
order p_hat1000-1 pir --threads 16 --order degen | [0.1634, 0.1644, 0.1639] exact True configs {27456129}  
order p_hat1000-1 pir --threads 16 --order degree | [0.1635, 0.1627, 0.1633] exact True configs {27465891}  
order p_hat1000-1 pir --threads 16 --order id | [0.2139, 0.2143, 0.2142] exact True configs {28862000}  
order p_hat1000-1 pir --threads 16 --order revdegree | [0.2478, 0.2483, 0.2481] exact True configs {31014761}  
order slashdot pir --threads 16 --order degen | [0.0165, 0.0153, 0.0182] exact True configs {1874523}  
order slashdot pir --threads 16 --order degree | [0.0178, 0.0167, 0.0171] exact True configs {1941861}  
order slashdot pir --threads 16 --order id | [0.0329, 0.0345, 0.033] exact True configs {1947745}  
order slashdot pir --threads 16 --order revdegree | [0.0548, 0.0545, 0.055] exact True configs {1947127}  
order youtube pir --threads 16 --order degen | [0.075, 0.0754, 0.0768] exact True configs {6302616}  
order youtube pir --threads 16 --order degree | [0.0709, 0.072, 0.0701] exact True configs {6349054}  
order youtube pir --threads 16 --order id | [] exact True configs set() FAILED {(1, 'error: subproblem too large for this build (p>4096)')}
order youtube pir --threads 16 --order revdegree | [] exact True configs set() FAILED {(1, 'error: subproblem too large for this build (p>4096)')}
CHUNK (0 = default), dist 16 processes
DSJC500_5 0 med 1.837 leases 793 MB 0.31 exact True
DSJC500_5 1 med 1.7963 leases 980 MB 0.27 exact True
DSJC500_5 4 med 1.862 leases 805 MB 0.3 exact True
DSJC500_5 16 med 1.9939 leases 789 MB 0.32 exact True
DSJC500_5 64 med 5.2997 leases 783 MB 0.33 exact True
DSJC500_5 256 med 14.8802 leases 783 MB 0.33 exact True
egoTwitter 0 med 2.3488499999999997 leases 295 MB 0.08 exact True
egoTwitter 1 med 0.89935 leases 81319 MB 9.11 exact True
egoTwitter 4 med 0.51545 leases 20380 MB 2.29 exact True
egoTwitter 16 med 0.54815 leases 5217 MB 0.61 exact True
egoTwitter 64 med 0.89365 leases 1437 MB 0.19 exact True
egoTwitter 256 med 0.99325 leases 537 MB 0.11 exact True
slashdot 0 med 0.0998 leases 67 MB 0.01 exact True
slashdot 1 med 0.5445 leases 82168 MB 9.2 exact True
slashdot 4 med 0.1607 leases 20542 MB 2.3 exact True
slashdot 16 med 0.0701 leases 5136 MB 0.58 exact True
slashdot 64 med 0.06290000000000001 leases 1284 MB 0.14 exact True
slashdot 256 med 0.07395 leases 321 MB 0.04 exact True
webGoogle 0 med 0.17075 leases 65 MB 0.01 exact True
webGoogle 1 med 5.56465 leases 875711 MB 98.08 exact True
webGoogle 4 med 1.5237 leases 218928 MB 24.52 exact True
webGoogle 16 med 0.5016 leases 54732 MB 6.13 exact True
webGoogle 64 med 0.2874 leases 13683 MB 1.53 exact True
webGoogle 256 med 0.21925 leases 3421 MB 0.38 exact True
youtube 0 med 0.39915 leases 67 MB 0.01 exact True
youtube 1 med 7.141500000000001 leases 1134890 MB 127.11 exact True
youtube 4 med 1.90695 leases 283723 MB 31.78 exact True
youtube 16 med 0.57005 leases 70931 MB 7.94 exact True
youtube 64 med 0.25525 leases 17733 MB 1.99 exact True
youtube 256 med 0.18605 leases 4434 MB 0.5 exact True
```

## Coordinator state and recovery (jobs 5492 and 5494)

Build 92ce8b8 (the branch that adds `--state`, `--save`, `--resume` and `--timeout`), compute29, `dist` with 16 worker processes, state file on the shared home filesystem, 5 repetitions, 240 rows, all exact. Made by ../../src/ft_state_sweep.py; raw rows: job5494_coordinator_recovery.csv. Its log, job5494_coordinator_recovery.txt, begins with a trial of one repetition, which is not in the csv. Failure tests: job5492_failure_tests.txt, 73 scenarios, 0 bad.
