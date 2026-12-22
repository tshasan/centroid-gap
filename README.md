# centroid-gap

IVF indexes are one of the two main ways to search vectors at scale, in Faiss, Milvus, LanceDB and pgvector's `ivfflat`. Each query scans a fixed number of lists, the ones whose centroids are closest. I wanted to know how much work that wastes.

**A lot, and you can get some of it back without rebuilding the index.** On 10 million Text-to-Image vectors, two small changes to a stock Faiss index cut search time by 12% at 95% recall@10 and by 16% at 99%:

1. Stop a query once its top 10 hasn't changed for a few lists, instead of always scanning the same number. This is the patience rule of [Busolin et al. (CIKM 2024)](https://arxiv.org/abs/2408.04981); I measure it, I didn't invent it.
2. Add one learned number to each list's score ([ivf-tune](https://github.com/tshasan/ivf-tune)). That's 4 bytes per list.

Across seven public benchmarks of 1M vectors, the first change alone did 6–26% fewer distance computations on every dataset, at the same recall. A query that knew its own best stopping point would do 52–77% fewer, so there's still a lot left to get.

**Why the waste happens.** A centroid is the middle of a list, and a query's nearest neighbor is often near the edge. I proved how bad this gets. With N points, the unique optimal spherical k-means index can cost about √N/2 times the work of the same lists with one representative changed. That's within 1/(4√N) of the most any balanced index can lose. Every result is checked in Lean 4, using only the standard axioms.

[**Paper**](https://tshasan.github.io/centroid-gap/paper/main.pdf) · [**Interactive demo**](https://tshasan.github.io/centroid-gap/) · Not yet peer reviewed.

Work counts distance computations; the only timed run is the 10M one above, with 8-bit scalar codes. With 4-bit fast-scan PQ the work still drops but the time doesn't yet, because the stop runs outside Faiss's scan loop.

## Documentation

| | |
|---|---|
| [Interactive demo](https://tshasan.github.io/centroid-gap/) | Start here: route a query through k-means lists and watch where the work goes |
| [Paper](https://tshasan.github.io/centroid-gap/paper/main.pdf) | Why centroid routing fails, what the proofs say, and the measurements |
| [REPRODUCE.md](REPRODUCE.md) | How to check the proofs and rerun every measurement |
| [REFERENCE.md](REFERENCE.md) | Every result, its Lean declarations, the audit, the layout and the tags |
| [ivf-tune](https://github.com/tshasan/ivf-tune) | The tool: one learned bias per list for an existing Faiss IVF index |

## License and citing

Code and proofs: [Apache-2.0](LICENSE). Paper: [CC BY 4.0](paper/LICENSE). To cite, see [CITATION.cff](CITATION.cff).

## How this was made

I did this work with the coding agents Claude, Codex and Pi, and with language models including Neon, Fable, Opus and ChatGPT. I directed it and checked the results. The [axiom audit](REFERENCE.md#axiom-audit) lets anyone check the proofs without trusting me or them.
