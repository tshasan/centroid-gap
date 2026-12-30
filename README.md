# centroid-gap

IVF indexes are one of the two main ways to search vectors at scale, in Faiss, Milvus, LanceDB and pgvector's `ivfflat`. Each query scores lists by their centroids and scans a fixed number of them. The obvious improvement is to stop each query as soon as its answer is provably found. When the snapvec project tried this for IVF-PQ, the exact early stop ran at 0.32–0.98× the speed of not stopping, and they [parked it](https://stffns.github.io/snapvec/adr/0002-early-stop-for-ivf-probing-parked/). This repo, accompanying the paper *The Price of Exactness in IVF Search: Exact Early Termination Can Cost a Full Scan*, gives a sharp worst-case limit for exact stopping from IVF list summaries and measures what is left. Snapvec's richer code-level metadata is outside that theorem.

No exact stopping rule built on IVF list summaries is cheap on every index. For every k ≥ 3 there are k² points in R^k on which every deterministic exact rule, even one that knows each list's mean, exact radius and which points belong where, and opens lists in any adaptive order, opens all k lists while one would do: (1+√N)/2 times the work. The instance has dimension k = √N, so this is a high-dimensional worst case. On seven public benchmarks (240k–1.13M base vectors: NYTimes 240k, SIFT 950k, GloVe 1.13M, and four at 1M), exact summary-based stops reached recall 1.0 but scanned 46–100% of the stored vectors. At recall 1.0 a fixed count is a full scan; against that baseline, five of the seven saved essentially no work (DEEP saved about one sixth and SIFT about one half). A fixed list count at 95% recall is a lower-recall baseline, not an equal-recall comparison. Randomness doesn't escape it: a rule allowed to fail with probability δ on every input still opens k(1−δ) lists in expectation (proved in Lean; the lifting is standard, and our contribution is the explicit IVF instance and its exact constants). This is a worst case. It does not cover average-case recall guarantees (DARTH+, [PQR-Search](https://arxiv.org/abs/2611.07579)), exact rules on richer metadata (code-level bounds such as snapvec's, multiple pivots, sorted projections), or typical-case behaviour. Those are the routes left open. The stoppers that do save work today (LAET, DARTH, Quake) give up exactness.

The headroom is in when to stop. A query that knew its own best stopping point would do 52–77% fewer distance computations at 95% recall@10. Simple rules without a certificate get part of it back:

1. Stop a query once its top 10 hasn't changed for a few lists: the existing patience rule of [Busolin et al. (CIKM 2024)](https://arxiv.org/abs/2408.04981). I measure it; I did not invent it. 6–26% fewer distance computations on all seven datasets, never worse than a fixed list count.
2. Add one learned number to each list's score ([ivf-tune](https://github.com/tshasan/ivf-tune)), 4 bytes per list: 18–21% together with patience on the three datasets where it's kept.
3. A LAET-style learned per-query budget does more, 8–43% fewer, but at 99% recall on MS Turing it did 7% more work than the fixed count.

On 10M Text-to-Image vectors with 8-bit codes, bias plus patience cut batched search time (12 threads, batches of 10,000 queries) by 13% at 95% recall@10. One query at a time on one core, both are slower than plain Faiss, because the stop runs outside Faiss's scan loop. Reimplementations of DARTH and Quake's adaptive scan on NYTimes and MS Turing recover at most 56% of the oracle's saving (DARTH-style ties the learned budget on NYTimes and is weakest on Turing, where patience plus bias is best). Every theorem is checked in Lean 4, using only the standard axioms.

Routing has a matching limit (a secondary result), and better clustering does not remove it. With N points, the unique optimal spherical k-means index can cost about √N/2 times the work of the same lists with one representative changed, within 1/(4√N) of the most any balanced index can lose. On the real benchmarks the best routing change on fixed lists saves at most 12%.

The same price of exactness holds for sparse attention over a KV cache, where the τ→0 limit is IVF routing ([taugap](https://github.com/tshasan/kv-gap), package name `taugap`).

[`IndexRecall/Headline.lean`](IndexRecall/Headline.lean) states the paper's main theorems in plain Mathlib terms, each proved by a reference into the development. Read it to check that the Lean says what the paper says.

[Paper](https://tshasan.github.io/centroid-gap/paper/main.pdf) · [Interactive demo](https://tshasan.github.io/centroid-gap/) · Not yet peer reviewed.

Work counts distance computations. Time was measured at 1M for the bias (it follows the work) and at 10M, above, with 8-bit scalar codes. With 4-bit fast-scan PQ the work still drops but the time goes up (the bias by 21%, patience to about 6× Faiss's time), because a list scan is so cheap there that the stop has to live inside Faiss's scan loop.

## Documentation

| | |
|---|---|
| [Interactive demo](https://tshasan.github.io/centroid-gap/) | Start here: route a query through k-means lists and watch where the work goes |
| [Paper](https://tshasan.github.io/centroid-gap/paper/main.pdf) | Why exact early stopping can cost a full scan, the routing limit, the proofs and the measurements |
| [REPRODUCE.md](REPRODUCE.md) | How to check the proofs (a 5-minute path and the full build) and rerun every measurement |
| [REFERENCE.md](REFERENCE.md) | Every result, its Lean declarations, the audit, the layout and the tags |
| [ivf-tune](https://github.com/tshasan/ivf-tune) | The tool: one learned bias per list for an existing Faiss IVF index |

## License and citing

Code and proofs: [Apache-2.0](LICENSE). Paper: [CC BY 4.0](paper/LICENSE). To cite, see [CITATION.cff](CITATION.cff).

## How this was made

I did this work with the coding agents Claude, Codex and Pi, and with language models including Neon, Fable, Opus and ChatGPT. I directed it and checked the results. The [axiom audit](REFERENCE.md#axiom-audit) lets anyone check the proofs without trusting me or them.
