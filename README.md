# The covering number C(54, 28, 3)

[![Verification](https://github.com/CarbonKryptonide/cover54-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/CarbonKryptonide/cover54-lean4/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.1476065859.svg)](https://doi.org/10.5281/zenodo.24638093)


```math
C(54,28,3)=14.
```

A $(54,28,3)$ covering is a family of 28-element subsets of a 54-point set such that every triple lies in at least one block. [Cover54.lean](Cover54.lean) formally verifies both the upper bound (`cover_54_28_3_le_14`) and the lower bound (`cover_54_28_3_gt_13`) in Lean 4.19.0 with zero `sorry`, zero `native_decide`, zero LP certificates, and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. The lower-bound argument passes to the ordinary family of distinct blocks, so repeated blocks cannot evade it.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. The project pins Lean and Mathlib 4.19.0. From the project root run

```sh
python3 -B verify_all.py
lake exe cache get
lake build
lake env lean Cover54.lean
```

The Lean development checks the complete proof from the covering hypotheses across all 48 project `.lean` files. The independent Python replay (`verify_all.py`, standard library only, exact integer and rational arithmetic) verifies both explicit coverings and the complete finite case analysis. The CI workflow checks the two locked theorem dependency lists against [.github/expected-axioms.txt](.github/expected-axioms.txt) and scans all tracked Lean sources for forbidden declarations and tactics.

## Proof overview

### 1. Upper bound and degree floor

Partition the 54 points into eight parts of sizes $(7,7,7,7,7,7,6,6)$ indexed by $`\mathbb{F}_2^3`$. Each of the 14 affine planes yields a union of size at most 28; padding to 28 gives 14 blocks covering all 24,804 triples ([Cover54Upper.lean](Cover54Upper.lean)).

For a $(53,27,2)$ pair covering, five blocks have $5\cdot 27 = 135 < 3\cdot 53 = 159$ incidences, forcing a degree-2 point whose two blocks partition the remaining 52 points into exclusive 26-sets; three residual blocks cover at most $3\cdot\lfloor 27^2/4\rfloor = 546 < 676$ cross-pairs. Pairwise unions of parts of sizes $(14,13,13,13)$ padded to 27 give 6 blocks covering all 1,378 pairs, so $C(53,27,2)=6$. Deleting any point therefore gives minimum degree 6. For 13 blocks, degree balance yields $`|L|=14+\eta`$, where $L$ is the set of degree-6 points and $\eta$ is the total degree excess above 7 among high points.

### 2. Excluding saturated pairs (pair multiplicity 2)

Fix a saturated pair sharing precisely two blocks ([Cover54SaturationLocal.lean](Cover54SaturationLocal.lean), [Cover54SaturationBoards.lean](Cover54SaturationBoards.lean), [Cover54Saturation.lean](Cover54Saturation.lean)). Its two supporting blocks partition the remaining 52 points into exclusive 26-sets $X,Y$ requiring $3\cdot 26^2 = 2028$ cross incidences. Endpoint-only blocks contribute at most $13\cdot 14 = 182$ and neither-endpoint blocks at most $14^2 = 196$. At most 12 blocks give capacity at most $1864 < 2028$. For 13 blocks, matching and saturated-pair separation leave at most 4 saturated cross-pairs ($\le 5$ globally) and only $(u,w)=(4,4)$ ($n=3, D\le 20$) and $(4,5)$ ($n=2, D\le 6$).

At least $14 - 10 = 4$ degree-6 points have no saturated partner; each contributes at least $3\cdot 26 = 78$ opposite-side incidences across its five residual blocks. Exact local profile enumeration gives minimum losses $22,20,18,16$ for $0,1,2,3$ neither blocks, excluding $(4,5)$ immediately ($18 > 6$). Every tight profile with $D\le 20$ has all five opposite traces in $\{14,15,16,17\}$ with at most one $14$ among neither blocks, forcing all four unpartnered degree-6 points to lie on the same side. Exhausting all 228 global trace boards with $D\le 20$ shows none can accommodate four such points, closing $(4,4)$.

### 3. Low-row rank budget and small coranks (coranks 2, 3, 4)

With all distinct pairs sharing at least three blocks, the low-row incidence matrix $R$ satisfies $`RR^{\mathsf{T}} = 3I + E + 3J`$ with row excess sum $6\cdot 27 - 3\cdot 53 = 3$ ([Cover54Rank.lean](Cover54Rank.lean), [Cover54Low.lean](Cover54Low.lean)). At most 12 blocks would force at least 42 low points, exceeding $2\cdot 12 = 24$. For 13 blocks with corank $`u = 13 - \mathrm{rank}\,R \ge 1`$, the rank budget is $`p + 2u + \eta \le 12`$, degree-7 identical-support fibres satisfy $g \le 8$ (with external excess budget $34 - 4g$), and the regular high set $F$ satisfies $`|F| \ge 40 - 2\eta - 3p`$.

- **Corank 2** ([Cover54Corank2.lean](Cover54Corank2.lean), [Cover54Gram.lean](Cover54Gram.lean)): Tight rank yields 11 low and 2 high supports; the $13\times 13$ Gram matrix gives all-ones squared norm $`d^{\mathsf{T}}G^{-1}d = 12 \neq 13`$.
- **Corank 3** ([Cover54Corank3.lean](Cover54Corank3.lean)): Four-support configurations close by binary-square low-incidence counting; three-support candidates ($22 \le |F| \le 24$) have tight rank (10 low + 3 high supports) and yield Gram norms $421/34$ or $657/53 \neq 13$.
- **Corank 4** ([Cover54Corank4.lean](Cover54Corank4.lean)): Rank slack 1 forces an isolated zero-deficit low point sending all 3 excess units to positive-deficit lows ($\sum \delta_x \le 3p - 3$), ruling out $(4,0,3)$ and $(4,1,2)$. Tight-rank four-support configurations yield Gram norms $`\neq 13`$ (`51/4, 1084/85, 778/61, 319/25, 166/13, 1602/127`). The sole common-block candidate $(4,0,4,28)$ has a $t=0, a=28$ column excluded by a direct spectral-trace lower bound on its fixed-center variance.

### 4. Corank 5 (tight and non-tight, zero LP)

- **Non-tight corank 5** ([Cover54Corank5NonTight.lean](Cover54Corank5NonTight.lean)): Slack-1 charging closes $(5,0,1)$ and $(5,1,0)$. For $(5,0,0,40)$ (slack 2, zero deficits), nullity 6 on 14 vertices forces five twin pairs and one 4-vertex balanced bipartite component $A+B=C+D$ with cross-weights $1,2,2,1$, guaranteeing an $AC$-only column whose fixed-center variance satisfies $`V \ge 91/10 > 51/10 \ge 34q`$.
- **Tight corank 5** ([Cover54Covariance.lean](Cover54Covariance.lean), [Cover54Corank5TightSetup.lean](Cover54Corank5TightSetup.lean), [Cover54Corank5TightM0.lean](Cover54Corank5TightM0.lean), [Cover54Corank5.lean](Cover54Corank5.lean)): Allowing mutual excess $m \in \{0,1,2\}$ between two positive-deficit low singletons, the 8 distinct low supports determine the exact fixed-center 4D perpendicular projector and row-sum cap 34. Exact covariance bounds, exception-profile bounds, cluster-coordinate exclusions ($m=0,2$), and the normal-row variance bound with integer Cauchy–Schwarz ($m=1$) close all tight branches without LP certificates.

### 5. Corank 6 closure (22 canonical low matrices, zero LP)

At $(u,\eta,p,|F|)=(6,0,0,40)$, the 14 low points form seven twin pairs whose distinct incidence matrix $L$ satisfies $`LL^{\mathsf{T}} = 3I + 3J`$ and covers every triple of low rows.

- **Low-matrix classification** ([Cover54Corank6Data.lean](Cover54Corank6Data.lean), [Cover54Corank6Classify.lean](Cover54Corank6Classify.lean)): Normalizing the first two low rows to $\{0,1,2,3,4,5\}$ and $\{0,1,2,6,7,8\}$ restricts every subsequent row to 274 quadrant-generated masks. Inductive column-signature classification through ranks $2 \to 3 \to 4 \to 5 \to 6 \to 7$ reduces every admissible $7\times 13$ low matrix to one of **22** canonical representatives (`Cover54.reps7`).
- **Zero-LP exclusion of all 22 classes** ([Cover54Corank6.lean](Cover54Corank6.lean)): Relative to the first two normalized low rows, every regular high row belongs to 271 quadrant-generated weight-7 candidates. Filtering against `reps7 idx` gives the exact admissible high-row set `validHighs idx`:
  - **19 representatives** (`idx` $\notin \{0,2,3\}$) violate the single-column 8-fibre cap ($a_c = 28 - 2t_c \le 8 h_1$ or $40 - a_c = 12 + 2t_c \le 8 h_0$) at column 12 or column 0.
  - **3 representatives** (`idx` $\in \{0,2,3\}$) have two zero columns $(11,12)$ ($a_{11} = a_{12} = 28$) and 12 valid high rows with $H_{00} = \emptyset$, $|H_{11}| = |H_{10}| = 4$, pairwise intersection 4 on $H_{11}$, and an injective conflict pairing $H_{10} \to H_{11}$ with dot product $< 3$ (forbidden by pair multiplicity $\ge 3$). With fibre cap $\le 8$, $n_{10} = 12 > 8$ forces at least two occupied rows in $H_{10}$, forbidding at least two rows in $H_{11}$ and forcing the remaining two rows in $H_{11}$ to carry full size-8 fibres covering $n_{11} = 16$ points. Since they meet in 4 blocks, their pair charge satisfies $4\cdot 8 + 8\cdot(4-3) = 40 > 34$, a contradiction.

The independent Python script [verify_all.py](verify_all.py) also confirms corank 6 via moment-multiset enumeration (25 multisets, 265 column-signature matrices: 243 rational Farkas certificates and 22 Paley biplane-complement exclusions).

## Attribution

The structural Lean foundations follow Rob Gardiner's MIT-licensed [covering-design development](https://github.com/renidrag/covering/tree/d9886e4709b3987974e6920d98cb4df5345ef922) at v1.2.0, via the Lean 4.19.0 ports in [cover58-lean4](https://github.com/CarbonKryptonide/cover58-lean4) and [cover56-lean4](https://github.com/CarbonKryptonide/cover56-lean4). The notices for all three are preserved in [LICENSE](LICENSE). The exact numerical audit and formalization were developed with AI assistance.

## 中文摘要

本仓库给出覆盖数 $C(54,28,3)=14$ 的完整 Lean 4.19.0 形式化证明与独立 Python 精确算术复现脚本。上界通过 $\mathbb{F}_2^3$ 的 14 个仿射平面构造；下界依次排除饱和点对（含 $(4,4)$ 四点同侧 228 个全局迹板）以及非饱和 Corank 2–6 全部情形（含 Corank 5 紧/非紧分支与 Corank 6 全部 22 类标准低权矩阵），**全程零 `sorry`、零 `native_decide`、零 LP 证书**，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。
