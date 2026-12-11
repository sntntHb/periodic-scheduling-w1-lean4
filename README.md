# FORM-20504: Complete Resolution of Henning Fernau's Periodic Scheduling Open Problems (Dagstuhl Seminar 09511)

[![unsolved-science PR #4866](https://img.shields.io/badge/unsolved--science-PR%20%234866-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4866)
[![Verify Lean 4](https://github.com/sntntHb/periodic-scheduling-w1-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/periodic-scheduling-w1-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076010.svg)](https://doi.org/10.5281/zenodo.25076010)

This directory contains a complete, machine-verified resolution of **Henning Fernau's Periodic Scheduling open problems** (Versions 1 and 3) from:

> Erik D. Demaine, MohammadTaghi Hajiaghayi, and Dániel Marx (eds.),
> *Open Problems from Dagstuhl Seminar 09511: Parameterized Complexity and Approximation Algorithms*,
> Dagstuhl Seminar Proceedings 09511, 2010, pp. 9–10.
> DOI: `10.4230/DagSemProc.09511.3`.

## Summary of Results

In the Periodic Scheduling setup, we are given $n$ customers with positive integer periods $p_1, \dots, p_n \in \mathbb{Z}^+$. A subset of customers can be served by a single car if there exist starting days $s_i$ such that $s_i + x p_i \ne s_j + y p_j$ for all distinct $i, j$ in the subset and all $x, y$.

1. **Version 1 (Maximize Happy Customers, parameterized by $k$) — $\mathrm{W}[1]$-complete (YES to "is it in $\mathrm{W}[1]$?")**:
   - We prove **Version 1 $\in \mathrm{W}[1]$** via an exact FPT reduction to **$k$-Clique** on a graph $H$ with $n \cdot Q_k = f(k) \cdot n$ vertices, where $Q_k = \prod_{q < k \text{ prime}} q^{k-1}$.
   - The core mathematical ingredients are:
     - Bézout collision characterization: $\forall x, y,\ s_i + x p_i \ne s_j + y p_j \iff \gcd(p_i, p_j) \nmid (s_i - s_j)$;
     - **Free-pair detection**: any pair whose $\gcd(p_i, p_j)$ has a prime factor $q \ge k$ is automatically separable by CRT (detectable in polynomial time by stripping primes $< k$);
     - **$q$-adic Tree Compression Lemma**: for every prime $q < k$, any $k$ integers $s_1, \dots, s_k \in \mathbb{Z}$ can be compressed into $r_1, \dots, r_k \in \{0, \dots, q^{k-1}-1\}$ preserving all $q$-power non-divisibilities up to exponent $k - 1$.
   - We also formalize the polynomial-time prime-product reduction from **$k$-Independent Set** showing **$\mathrm{W}[1]$-hardness**, establishing **$\mathrm{W}[1]$-completeness**.

2. **Version 3 (Minimize Cars, parameterized by $k'$) — $\mathrm{para}\text{-}\mathrm{NP}$-complete (NO to "is it in $\mathrm{W}[1]$?" unless $\mathrm{P} = \mathrm{NP}$)**:
   - **With given start days $(s_i)$**: Every simple graph $G = (V, E)$ on $n$ vertices is the exact conflict graph of a polynomial-time CRT-constructed instance $\{(s_v, p_v)\}_{v \in V}$ (bit-size $O(n^2 \log n)$), giving a polynomial-time reduction from **$k'$-Coloring** for every fixed $k' \ge 1$. In particular, for $k' = 3$, Version 3 with given start days is $\mathrm{NP}$-complete, hence **$\mathrm{para}\text{-}\mathrm{NP}$-complete** and **not in $\mathrm{W}[1]$ (nor $\mathrm{XP}$) unless $\mathrm{P} = \mathrm{NP}$**.
   - **Without given start days**: Assigning $p_v = 3 \cdot \prod_{\{u, v\} \notin E} q_{\{u,v\}}$ (distinct primes $q_e > 3$) gives a polynomial-time reduction from **$(3k')$-Coloring** to $k'$-car Version 3 for every fixed $k' \ge 1$. In particular, for **$k' = 1$ car**, $3$-Coloring reduces directly to Version 3 without start days, so it is **$\mathrm{para}\text{-}\mathrm{NP}$-complete** and **not in $\mathrm{W}[1]$ (nor $\mathrm{XP}$) unless $\mathrm{P} = \mathrm{NP}$**.

## Files

- `PeriodicScheduling.lean` — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, complete proof, standard axioms only) formalizing all definitions, the $q$-adic Tree Compression Lemma, and Main Theorems A–D.
- `verify_all.py` — Portable Python 3 standard-library verification script independently testing `qadic_compress`, the Version 1 FPT reduction to $k$-Clique, and both Version 3 reductions.
- `REPORT.md` — Full mathematical report, literature audit through December 2026, and formalization details.

## Verification

```powershell
# Lean 4 verification (v4.36.0, Init-only)
lean PeriodicScheduling.lean

# Independent Python verification (stdlib-only)
python verify_all.py
```
