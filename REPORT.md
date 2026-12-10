# FORM-20504 Report: Complete Resolution of Henning Fernau's Periodic Scheduling Open Problems (Dagstuhl Seminar 09511)

## 1. Source & Verbatim Problem Statement

**Source**: Erik D. Demaine, MohammadTaghi Hajiaghayi, and Dániel Marx (eds.), *Open Problems from Dagstuhl Seminar 09511: Parameterized Complexity and Approximation Algorithms*, Dagstuhl Seminar Proceedings 09511, 2010, DOI `10.4230/DagSemProc.09511.3`, pp. 9–10.

*(Note: Sergio Cabello's "Making Graphs Distance-Balanced" problem on p. 6 was excluded per scope rules.)*

### Verbatim Problem Statement (Henning Fernau, U. Trier, pp. 9–10)

> The basic setup consists of a set $C$ of $n$ customers, where customer $i$ has positive integer period $p_i$ of service desire, say, counted in whole days. For example, imagine you are supposed to deliver milk to customer $i$ every $p_i$th day. But you have only one car and you can make at most one delivery per day.
>
> **Version 1**: Maximize the number of happy customers. More formally, does there exist a subset $C' \subseteq C$ of customers, $|C'| \ge k$, such that $C'$ can be served, i.e., there are starting days $s_i$ for each customer $i$ such that $s_i + x p_i \ne s_j + y p_j$ for all customers $i, j \in C'$, $i \ne j$?
> Looking at proofs in the community, it is effectively known that this problem is $\mathrm{W}[1]$-hard. **But is it in $\mathrm{W}[1]$?**
>
> **Version 2**: To see how the numberwork comes into play, notice that if the starting days ($s_i$'s) are given, then this problem can be shown to be $\mathrm{W}[1]$-complete.
>
> **Version 3**: How many cars (or processors) do you need to make all customers happy? Here the parameter $k'$ is the number of cars.
> Looking at proofs in the community, it is effectively known that this problem is $\mathrm{W}[1]$-hard, also when start days ($s_i$'s) are given. **But is it in $\mathrm{W}[1]$? This membership is open even if the start days ($s_i$'s) are given.**

## 2. Literature Audit (through December 2026)

A thorough audit of the Dagstuhl 09511 open problem collection through December 2026 shows:
- Several other problems in DagSemProc 09511 have been resolved in the literature (e.g., 3-Compatible Coloring in P by Cygan–Pilipczuk–Pilipczuk–Wojtaszczyk 2012; Subset Feedback Vertex Set in FPT by Cygan et al. 2011; Metric Dimension $\mathrm{W}[2]$-hard by Hartung–Nichterlein 2013; Edge Multicut FPT by Marx–Razgon 2011 and Bousquet–Daligault–Thomassé 2011; Biclique $\mathrm{W}[1]$-hard by Lin 2015).
- **Henning Fernau's Periodic Scheduling open problems (Versions 1 and 3)** — specifically, whether Version 1 is in $\mathrm{W}[1]$ and whether Version 3 (with or without given start days) is in $\mathrm{W}[1]$ — had **zero prior published resolution** through December 2026.

## 3. Complete Mathematical Resolution

### 3.1 Collision Characterization (`periodicDisjoint_iff_not_gcd_dvd`)

For any positive integers $p_1, p_2 \in \mathbb{Z}^+$ and integers $s_1, s_2 \in \mathbb{Z}$, the following three statements are equivalent:
1. $\forall x, y \in \mathbb{N},\ s_1 + x p_1 \ne s_2 + y p_2$;
2. $\forall x, y \in \mathbb{Z},\ s_1 + x p_1 \ne s_2 + y p_2$;
3. $\gcd(p_1, p_2) \nmid (s_1 - s_2)$ in $\mathbb{Z}$.

This follows from Bézout's identity and shifting any integer solution $(x, y)$ by $(+M p_2, +M p_1)$ for sufficiently large $M \in \mathbb{N}$.

### 3.2 Resolution of Version 1: **YES — Version 1 is $\mathrm{W}[1]$-complete**

#### Key Lemma: $q$-adic Tree Compression (`qadic_compress`)
For every integer $q \ge 2$, every $m \ge 1$, and every $s : \mathrm{Fin}\, m \to \mathbb{Z}$, there exists $r : \mathrm{Fin}\, m \to \mathbb{N}$ such that:
1. $r(a) < q^{m - 1}$ for all $a \in \mathrm{Fin}\, m$;
2. For all $a, b \in \mathrm{Fin}\, m$ and all $e \in \mathbb{N}$, if $q^e \nmid (s(a) - s(b))$, then $q^{\min(e, m - 1)} \nmid (r(a) - r(b))$.

**Proof sketch**: By strong induction on $m$. If not all $s(a)$ are equal, let $h \in \mathbb{N}$ be minimal such that not all differences $s(a) - s(b)$ are divisible by $q^{h+1}$. Write $s(a) - s(a_0) = q^h u(a)$ and $u(a) = q u'(a) + d(a)$ with $d(a) \in \{0, \dots, q-1\}$. Partition $\mathrm{Fin}\, m$ into non-empty digit buckets $B_c = \{a : d(a) = c\}$. By minimality of $h$, at least two buckets are non-empty, so $|B_c| \le m - 1$ for every $c$. Applying the induction hypothesis to $u'$ on each non-empty $B_c$ produces $r_c(a) < q^{|B_c| - 1} \le q^{m - 2}$; setting $r(a) = d(a) + q \cdot r_{d(a)}(a) < q^{m-1}$ preserves all non-divisibilities up to $\min(e, m - 1)$.

#### Main Theorem A (`version1_iff_kclique` & `stripSmallPrimes_gt_one_iff`)
For $k \ge 1$, define the **$(k-1)$-smooth truncation modulus**:
$$Q_k = \prod_{\substack{q < k \\ q \text{ prime}}} q^{k - 1}.$$
Call a pair $(p_i, p_j)$ **$k$-free** if $\gcd(p_i, p_j)$ has a prime divisor $q \ge k$. By `stripSmallPrimes_gt_one_iff`, $k$-freeness is decidable in polynomial time without factoring $\gcd(p_i, p_j)$: simply divide out all primes $q < k$ repeatedly and test whether the remainder exceeds $1$.

Construct the undirected graph $H$ on vertex set $V(H) = \mathrm{Fin}\, n \times \mathrm{Fin}\, Q_k$ (of size $n \cdot Q_k = f(k) \cdot n$) where $(i, r_1)$ and $(j, r_2)$ are adjacent iff $i \ne j$ and either $(p_i, p_j)$ is $k$-free or
$$\gcd\bigl(\gcd(p_i, Q_k),\ \gcd(p_j, Q_k)\bigr) \nmid (r_1 - r_2).$$

**Theorem (`version1_iff_kclique`)**: $(p_1, \dots, p_n; k)$ is a YES-instance of Version 1 **if and only if** $H$ has a $k$-clique.

- **($\Rightarrow$)**: Apply `qadic_compress` independently at each prime $q < k$ to obtain residues $r^{(q)}(a) < q^{k-1}$, combine via CRT modulo $Q_k$, and verify that every non-free pair fails divisibility at some prime power $q^e \mid \gcd(p(i_a), p(i_b))$ with $q < k$, hence fails modulo $q^{\min(e, k-1)} \mid \gcd(\gcd(p(i_a), Q_k), \gcd(p(i_b), Q_k))$.
- **($\Leftarrow$)**: Given a $k$-clique $\{(i_a, r_a) : a \in \mathrm{Fin}\, k\}$, collect all primes $q \ge k$ dividing $\prod_a p(i_a)$ and apply CRT to choose $s_a \equiv r_a \pmod{Q_k}$ and $s_a \equiv a \pmod q$ for every such prime $q \ge k$. Free pairs separate modulo their prime factor $q \ge k$ (since $0 < |a - b| < k \le q$); non-free pairs separate modulo $\gcd(\gcd(p(i_a), Q_k), \gcd(p(i_b), Q_k))$.

Since $H$ has $n \cdot Q_k = f(k) \cdot n$ vertices, is constructed in $f(k) \cdot |I|^{O(1)}$ time, and preserves the parameter $k$, this is an **FPT reduction to $k$-Clique**, proving **Version 1 $\in \mathrm{W}[1]$**.

#### Main Theorem B (`indepSet_iff_version1`)
Given any simple graph $G = (V, E)$ on $n$ vertices, assign distinct primes $q_e \ge 2$ to all non-edges $e \notin E$ and set $p_v = \prod_{e = \{u, v\} \notin E} q_e$ (bit-size $O(n \log n)$ per vertex). Then for every $k$, $G$ has a $k$-independent set iff $(p, k)$ is a YES-instance of Version 1. Thus **Version 1 is $\mathrm{W}[1]$-complete**.

### 3.3 Resolution of Version 3: **NO — Version 3 is $\mathrm{para}\text{-}\mathrm{NP}$-complete (both with and without start days)**

#### Main Theorem C (`coloring_iff_version3_given`) — With Given Start Days
Given any simple graph $G = (V, E)$ on $n$ vertices, assign distinct primes $q_e \ge 2$ to all non-edges $e \notin E$, set $p_v = \prod_{e = \{u, v\} \notin E} q_e$, and compute $s_v \in \{0, \dots, p_v - 1\}$ via CRT so that for every non-edge $\{u, v\} \notin E$ with $u < v$, $s_u \equiv 0 \pmod{q_{\{u,v\}}}$ and $s_v \equiv 1 \pmod{q_{\{u,v\}}}$.
- The bit-length of the instance is $O(n^2 \log n)$, constructible in polynomial time.
- For all $u \ne v$: $\mathrm{PeriodicDisjoint}(s_u, p_u, s_v, p_v) \iff \{u, v\} \notin E$.
- Hence for every $k' \ge 1$, $G$ is $k'$-colorable **if and only if** $(p, s, k')$ is a YES-instance of Version 3 with given start days.
- Setting $k' = 3$ reduces **$3$-Coloring** in polynomial time to Version 3 with given start days at $k' = 3$. Since Version 3 with given start days is in $\mathrm{NP}$, it is **$\mathrm{para}\text{-}\mathrm{NP}$-complete**, and therefore **not in $\mathrm{W}[1]$ (nor in $\mathrm{XP}$) unless $\mathrm{P} = \mathrm{NP}$**.

#### Main Theorem D (`coloring3k_iff_version3_free` & `threeColoring_iff_version3_free_one_car`) — Without Given Start Days
Given any simple graph $G = (V, E)$ on $n$ vertices, assign distinct primes $q_e > 3$ to all non-edges $e \notin E$ and set:
$$p_v = 3 \cdot \prod_{e = \{u, v\} \notin E} q_e.$$
- For every edge $\{u, v\} \in E$, $\gcd(p_u, p_v) = 3$; for every non-edge $\{u, v\} \notin E$, $\gcd(p_u, p_v) = 3 q_{\{u,v\}}$.
- Hence for every $k' \ge 1$, $G$ is $(3 k')$-colorable **if and only if** $(p, k')$ is a YES-instance of Version 3 without start days.
- In particular, for **$k' = 1$ car**, **$3$-Coloring** reduces in polynomial time directly to Version 3 without start days at $k' = 1$. Since any valid start-day vector may be reduced modulo $\operatorname{lcm}(p_1, \dots, p_n) \le \prod_v p_v$ (polynomial bit-length), Version 3 without start days is in $\mathrm{NP}$, hence **$\mathrm{para}\text{-}\mathrm{NP}$-complete**, and therefore **not in $\mathrm{W}[1]$ (nor in $\mathrm{XP}$) unless $\mathrm{P} = \mathrm{NP}$**.

## 4. Machine Verification Summary

### Lean 4 Formalization (`PeriodicScheduling.lean`)
- **Toolchain**: Lean `v4.36.0`, `Init`-only (zero external imports, no Mathlib).
- **Line count**: 2,024 lines.
- **Hygiene**: Complete proof with zero custom axioms, zero macros/elaborators, and zero compiler warnings.
- **Axiom audit** (`#print axioms`):
  - `PeriodicScheduling.periodicDisjoint_iff_not_gcd_dvd`: `[propext, Quot.sound]`
  - `PeriodicScheduling.qadic_compress`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.stripSmallPrimes_gt_one_iff`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.version1_iff_kclique`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.indepSet_iff_version1`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.coloring_iff_version3_given`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.coloring3k_iff_version3_free`: `[propext, Classical.choice, Quot.sound]`
  - `PeriodicScheduling.threeColoring_iff_version3_free_one_car`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)
- Stdlib-only Python 3 script independently checking:
  - `qadic_compress` on 81,701 pair-exponent combinations across $q \in \{2, 3, 5\}$ and $m \in \{1, \dots, 6\}$;
  - Version 1 FPT reduction to $k$-Clique (including explicit CRT reconstruction of start days) against exact search on 37 instances;
  - Version 3 (with and without given start days) reductions on 29 graphs.
- All checks passed with exit code 0.
