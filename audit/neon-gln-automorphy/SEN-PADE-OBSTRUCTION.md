# Companion to Local De Rham Identity: The Sen–Padé Obstruction (`Transport.exists_series`)

> **Companion to:** [LOCAL-DE-RHAM-IDENTITY.md](./LOCAL-DE-RHAM-IDENTITY.md) (unfolding its deep non-admissibility input `Transport.exists_series`).
> **Pinned upstream commit:** `constantterm/gln` at [`9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451) (all source links below point to this commit in `jawest/gln-verification`).
> **Scope:** Mathematical reconstruction of [`PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L20-L100), [`Pade.lean`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L106-L187), [`FirstPole.lean`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L51-L162), and [`SenPolynomial.lean`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L15-L180). The global pairing contradiction and the Bézout / elementary-modification argument are not revisited here.

---

## Mathematical Idea

On the cyclotomic-analytic module $D = \mathrm{span}\ T.n\ (T.Q\ 0)$ filtered by powers of the period $t_I$ ($F_k = \{v \in D \mid t_I^k \mid v\}$), the infinitesimal cyclotomic derivative $N$ satisfies the shift commutator $N(t_I^k v) = t_I^k(N + k)v$ and is annihilated modulo $F_1$ by a single nonzero Sen polynomial $b \in \mathbb{Q}_p[X]$, giving $b(N - k)(F_k) \subseteq F_{k+1}$ on every filtration step. The Padé dichotomy (`pade_filtered_dichotomy`) forces a sharp alternative: either the shifted binomial operators $\binom{N + a}{w + k}$ map all of $D$ into $F_k$ — in which case binomial projectors assemble $t_I$-adically convergent eigenbases of the twisted representation `twist ρ a`, proving `IsDeRhamRepresentation ρ` — or else some element of $D$ is annihilated modulo some $F_{o+1}$ by a polynomial coprime to all higher shifts $b(X - l)$ ($l > o$) yet by **no** split integer-root polynomial $\prod_{c \in S}(X - c)$. In the latter (non-de Rham) case, Padé approximation of the binomial series in the finite-dimensional quotient $\mathbb{Q}_p[X]/I$, pushed deeper into the filtration by the Bézout shift factor, produces for any prescribed $\Delta_0$ a convolution sequence $s(k) = \sum_{x_1+x_2=k} \binom{N}{x_1}(z(x_2))$ supported on $z(j) = 0$ ($j > W$) that vanishes into $F_P$ for all $W < k < P$ while failing to lie in $F_{o+1}$ at $k = P$, with $W + o + \Delta_0 \le P$. Clearing the $t_I^{-j}$ shifts by multiplying by $t_I^W$ and taking the **first** bad filtration index $r \le o$ where $s(P) \in F_r \setminus F_{r+1}$ yields $S_P = t_I^{W + r} \omega = t_I^{P - \Delta} \omega$ with deficit $\Delta = P - (W + r) \ge \Delta_0$ and at least one entry satisfying $\theta_I(\omega_{k_0}) \neq 0$ (otherwise $t_I \mid \Omega$ would push $s(P)$ into $F_{r+1}$).

---

## Filtration Schematic

```text
  D = F_0 ⊇ F_1 ⊇ ··· ⊇ F_r ⊋ F_{r+1} ⊇ ··· ⊇ F_{o+1} ⊇ ··· ⊇ F_P
                          ▲      ▲               ▲               ▲
                          │      │               │               │
         s(P) ∈ F_r ──────┘      │               │               │
         s(P) ∉ F_{r+1} ─────────┘   (r ≤ o)     │               │
         s(P) ∉ F_{o+1} (from Padé) ─────────────┘               │
         s(k) ∈ F_P for all W < k < P ───────────────────────────┘

  Multiply by denominator-clearing factor t_I^W  (S_k := t_I^W · s(k)):
    • k ≤ W       : t_I^k | t_I^W        ⟹  t_I^k | S_k
    • W < k < P   : s(k) ∈ F_P ⊆ F_k     ⟹  t_I^k | S_k
    • k = P       : s(P) = t_I^r · Ω     ⟹  S_P = t_I^{W + r} · ω = t_I^{P - Δ} · ω

  Deficit:  Δ := P - (W + r)  ≥  P - (W + o)  ≥  Δ_0,   with  θ_I(ω_{k_0}) ≠ 0.
```

---

## Source Map: Reconstructed Steps

### 1. Filtration, Sen commutator, and Sen polynomial (`SenPolynomial.lean`)

- **Filtration ([`SenPolynomial.lean:24-39`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L24-L39)):** On $D := \mathrm{span}\ T.n\ (T.Q\ 0)$, define `fil n Q k := (tSub p d k).comap (span n Q).subtype` (matrices in $D$ all of whose entries are divisible by $t_I^k$). Then `fil_zero : F 0 = ⊤`, `fil_anti : Antitone F`, and every $v \in F_k$ factors as $v = \mathrm{mulPeriodPow}\ n\ Q\ k\ w = t_I^k \cdot w$ for some $w \in D$ (`exists_eq_mulPeriodPow_of_mem_fil`).
- **Shift commutator and stability ([`SenPolynomial.lean:73-115`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L73-L115)):** Given `hN : IsNabla ρ N δ` (the $\mathbb{Q}_p$-linear derivative satisfying $\mathrm{star}\ \rho\ g\ v = \sum_i (\chi(g)-1)^i \binom{N}{i}(v)$ for $\|\chi(g)-1\|_p \le \delta$), comparing the degree-$1$ coefficients of $\mathrm{star}\ \rho\ g\ (t_I v) = (1 + (\chi(g)-1)) t_I \cdot \mathrm{star}\ \rho\ g\ v$ gives `map_mulPeriodPow_one`: $N(t_I v) = t_I (N v + v)$, and by induction `map_mulPeriodPow`:
  $$N(t_I^k v) = t_I^k \bigl(N v + k \cdot v\bigr).$$
  Consequently $N$ preserves $F_k$ (`IsNabla.stable`).
- **Existence of the Sen polynomial $b \neq 0$ ([`SenPolynomial.lean:117-144`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L117-L144)):** The linear map $\varphi : v \mapsto (\theta_I((v \cdot Q)_{ij}))$ takes values in the finite-dimensional $\mathbb{Q}_p$-space $M_d(\mathbb{Q}_p(\zeta_{p^{n+2}}))$, and $\ker \varphi \subseteq F_1$ (since $\theta_I((v Q)_{ij}) = 0 \iff t_I \mid (v Q)_{ij}$ and $v = (v Q) Y$). The imported linear-algebra lemma `exists_aeval_mem` produces a nonzero $b \in \mathbb{Q}_p[X]$ with $b(N)(D) \subseteq F_1$. Conjugating by `mulPeriodPow n Q k` via $N(t_I^k w) = t_I^k(N + k)w$ gives the **Sen shift law**:
  $$\forall k \in \mathbb{N},\; \forall v \in F_k,\qquad \mathrm{aeval}\ (N - k)\ b\ v \in F_{k+1}.$$

### 2. Both branches of `pade_filtered_dichotomy` (`Pade.lean:106-187`)

Given $(D, N, F, b)$ with $F_0 = \top$, $F$ antitone and $N$-stable, $b \neq 0$, and $b(N - k)(F_k) \subseteq F_{k+1}$, [`pade_filtered_dichotomy`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L106-L187) splits classically on the condition $H$:
$$\forall o\ z\ s,\quad s \neq 0 \land s \in \mathrm{ann}_{F_{o+1}}(z) \land \bigl(\forall l > o,\; \mathrm{IsCoprime}(s,\, b(X - l))\bigr) \implies \exists S : \mathrm{Finset}\ \mathbb{Z},\; \prod_{c \in S}(X - c) \in \mathrm{ann}_{F_{o+1}}(z).$$

- **Good branch ($H$ holds, [`Pade.lean:109, 117-155`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L109-L155)):**
  $$\exists a, w \in \mathbb{N},\quad \forall k \in \mathbb{N},\; \forall v \in D,\qquad \mathrm{bin}\ p\ (N + a)\ (w + k)\ v \in F_k.$$
  *Proof:* Choose $a \in \mathbb{N}$ bounding $|c|$ for all integer roots $c \in \mathbb{Z}$ of $b$ (`int_roots`), and set $w := 2a + 1$. Since $\mathrm{shifts}(b, 0, n) := \prod_{j < n} b(X - j)$ sends $F_0 \to F_n$ (`shifts_mem`), for any $k$ pick $J$ (`eventually_coprime`) so $\mathrm{shifts}(b, 0, k)$ is coprime to $b(X - l)$ for all $l > J$, and factor $\mathrm{shifts}(b, 0, J + k + 1) \mid \mathrm{shifts}(b, 0, k)^n \cdot t$ with $t$ coprime to $\mathrm{shifts}(b, 0, k)$ (`exists_coprime_part`). Applying $H$ to $z = t(N) v$ at level $o = J + k$ and canceling $t$ via `mem_of_coprime` yields a split integer-root annihilator $\prod_{c \in S}(X - c) \in \mathrm{ann}_{F_k}(v)$. Every factor $X - c$ with $c \notin \{-a, \dots, a + k\}$ is coprime to $\mathrm{shifts}(b, 0, k)$ (since $b(c - j) = 0$ with $0 \le j < k$ forces $|c - j| \le a$, hence $-a \le c \le a + k$) and cancels by `mem_of_coprime`, leaving $\binom{X + a}{2a + 1 + k} \in \mathrm{ann}_{F_k}(v)$.

- **Bad branch ($\neg H$ holds, [`Pade.lean:110-112, 156-187`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L110-L112)):**
  $$\forall \Delta_0 \in \mathbb{N},\; \exists W, P, o \in \mathbb{N},\; \exists z : \mathbb{N} \to D,\quad W + o + \Delta_0 \le P \;\land\; (\forall k > W,\; z(k) = 0) \;\land\;$$
  $$\Bigl(\forall k \in (W, P),\; \sum_{x_1+x_2=k} \mathrm{bin}\ p\ N\ x_1\ (z\ x_2) \in F_P\Bigr) \;\land\; \sum_{x_1+x_2=P} \mathrm{bin}\ p\ N\ x_1\ (z\ x_2) \notin F_{o+1}.$$
  *Proof:* Take a counterexample $(o, z, s)$ to $H$ and set $I := \mathrm{ann}_{F_{o+1}}(z)$. Because $s \in I$ is nonzero, $\mathbb{Q}_p[X]/I$ is finite-dimensional over $\mathbb{Q}_p$, and $\overline{X} \in \mathbb{Q}_p[X]/I$ is annihilated by no split integer-root polynomial. The imported Padé theorem `exists_pade_binomialSeries` produces $W, P$ with $W + (o + 1 + \Delta_0) \le P$ (write $P = o + 1 + n$) and scalars $q_k \in \mathbb{Q}_p$ ($q_k = 0$ for $k > W$) such that $c_k := \sum_{t_1+t_2=k} q_{t_2} \binom{X}{t_1}$ lies in $I$ for $W < k < P$ and $c_P \notin I$. Since $s$ is coprime to $\mathrm{shifts}(b, o + 1, n)$, write $u s + v \cdot \mathrm{shifts}(b, o + 1, n) = 1$ and set $z'(k) := q_k \cdot (v \cdot \mathrm{shifts}(b, o + 1, n))(N) z$. For $W < k < P$, $c_k(N) z \in F_{o+1}$ is pushed by `shifts_mem` all the way into $F_{o+1+n} = F_P$; at $k = P$, if $c_P(N) (v \cdot \mathrm{shifts}(b, o + 1, n))(N) z \in F_{o+1}$, coprimality with $s \in I$ (`mem_of_coprime`) would force $c_P \in I$, contradiction!

### 3. Why the good branch contradicts non-de Rhamness (`FirstPole.lean` & `SenPolynomial.lean`)

If Branch 1 of `pade_filtered_dichotomy` holds, [`HighOrderPole.lean:38`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L38) applies [`IsNabla.hasWeightsIn`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L161-L180) to $y = T.c(0, 0) \in D$ (with $T.Q(0) \cdot y = 1$) to conclude `HasWeightsIn (twist ρ a) w`, contradicting `h : ¬ IsDeRhamRepresentation ρ`:
1. Using the **binomial projectors** `proj (N + a) y k (w + K)` ([`FirstPole.lean:77-115`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L77-L115)), the difference between consecutive levels $K$ and $K + 1$ is a scalar multiple of $\mathrm{bin}\ p\ (N + a)\ (w + K)\ y \in F_K$.
2. By [`apply_proj`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L80-L92), $(N + a - k)(\mathrm{proj}_k) \in F_K$. Multiplying by $t_I^a$ converts $(N + a)(z)$ into $N(t_I^a z) \bmod F_{a+K}$; applying [`IsNabla.star_sub_mem`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L146-L159) and [`star_twist`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L52-L62) then cancels $t_I^a$ (`dvd_of_pow_mul`) to show $\mathrm{star}(\mathrm{twist}\ \rho\ a, g)(\mathrm{proj}_k) \equiv (1 + (\chi(g)-1))^k \mathrm{proj}_k \pmod{t_I^K}$.
3. By [`sum_proj`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L95-L112), $\sum_{k=0}^w \mathrm{proj}_k = y$, whose $\theta_I$-determinant is nonzero because $T.Q(0) \cdot y = 1$.
4. The imported descent lemma `hasWeightsIn_of_eigen` turns this approximate eigenbasis into `HasWeightsIn (twist ρ a) w`, hence `IsDeRhamRepresentation ρ` — ruling out Branch 1.

### 4. Tracking $W$, the first bad index $r$, $\Delta = P - (W + r)$, and the surviving $\theta_I$-coordinate (`HighOrderPole.lean:39-99`)

Branch 2 therefore holds for the requested $\Delta_0$, giving $(W, P, o, z)$ with $W + o + \Delta_0 \le P$, $z(j) = 0$ for $j > W$, $s(k) := \sum_{x_1+x_2=k} \mathrm{bin}\ p\ N\ x_1\ (z\ x_2) \in F_P$ for $W < k < P$, and $s(P) \notin F_{o+1}$:

1. **Denominator-clearing exponent $W$ ([`HighOrderPole.lean:40-63`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L40-L63)):** For each $j \le W$, writing $z(j) = (z(j) \cdot T.Q(0)) \cdot T.c(0, 0)$ and applying `Expands.leibniz` produces Robba matrices $e_j(l)$ expanding $\mathrm{bin}\ p\ N\ k\ (z\ j)$ against `T.c 0`. To turn the shifted index $y_1 + j$ into a pure nonnegative $t_I$-power inside the antidiagonal convolution with $T.c(0, y_2)$, we scale by **$t_I^W$** (since $W - j \ge 0$ for every nonzero $z(j)$!). Setting $S_k := \text{row } i \text{ of } t_I^W \cdot s(k)$ satisfies:
   - the exact convolution $S_k = \sum_{x_1+x_2=k} t_I^{x_1} (u_{x_1} \cdot T.c(0, x_2))$,
   - $t_I^k \mid S_k$ for **every** $k < P$ (if $k \le W$, $t_I^k \mid t_I^W$; if $W < k < P$, $s(k) \in F_P \subseteq F_k$, so $t_I^k \mid s(k)$).
2. **First bad filtration index $r$ ([`HighOrderPole.lean:67-77`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L67-L77)):** Since $s(P) \notin F_{o+1}$, the set $\{r' \in \mathbb{N} \mid s(P) \notin F_{r'+1}\}$ is nonempty. Define
   $$r := \mathrm{Nat.find}\bigl(\exists r',\; s(P) \notin F_{r'+1}\bigr).$$
   By minimality of $r$: **$r \le o$**, **$s(P) \in F_r$**, and **$s(P) \notin F_{r+1}$**.
3. **Why some $\theta_I$-coordinate survives ([`HighOrderPole.lean:78-84`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L78-L84)):** Since $s(P) \in F_r$, [`exists_eq_smul`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L118-L121) writes $s(P) = t_I^r \cdot \Omega$ for some matrix $\Omega \in M_d(\mathrm{ExtendedRobbaInterval}\ p)$. If $\theta_I(\Omega_{ij}) = 0$ for all $(i, j)$, then [`thetaI_eq_zero`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/FirstPole.lean#L114-L115) ($\theta_I(b) = 0 \iff t_I \mid b$) gives $t_I \mid \Omega_{ij}$ for all $(i, j)$, hence $t_I^{r+1} \mid s(P)_{ij}$ for all $(i, j)$, contradicting $s(P) \notin F_{r+1}$! Picking an entry with $\theta_I(\Omega_{ij}) \neq 0$ sets $\omega := \text{row } i \text{ of } \Omega$ and $k_0 := j$.
4. **The exact deficit $\Delta = P - (W + r)$ ([`HighOrderPole.lean:85-97`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L85-L97)):** Multiplying $s(P) = t_I^r \cdot \Omega$ by $t_I^W$ gives
   $$S_P = t_I^{W + r} \cdot \omega = t_I^{P - \Delta} \cdot \omega, \qquad \Delta := P - (W + r).$$
   Because $r \le o$ and $W + o + \Delta_0 \le P$, we have $W + r + \Delta_0 \le P$, hence **$\Delta_0 \le \Delta \le P$**!

---

## Imported Lemmas (Not Unpacked Here)

The steps reconstructed above rely on five imported lemmas from outside these four files:

| Imported Lemma | Pinned Location | Exact Role |
|---|---|---|
| **`exists_pade_binomialSeries`** *(first deeper input still unexplained)* | [`SenTheory/PadeBinomial.lean:109`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L109) (consumed at [`Pade.lean:165`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L165)) | Given $x$ in a finite-dimensional $\mathbb{Q}_p$-algebra $A$ killed by no split integer-root product $\prod_{c \in S}(x - c)$, produces for any gap $M = o + 1 + \Delta_0$ a Padé binomial series $(W, P, q)$ with $W + M \le P$, $q_k = 0$ ($k > W$), vanishing for $W < k < P$, and nonvanishing at $k = P$. |
| `exists_nabla_span` | [`LocallyAnalytic/AnalyticVectors.lean:199`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L199) (consumed at [`HighOrderPole.lean:34`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L34)) | Constructs the infinitesimal cyclotomic derivative $N : \mathrm{End}_{\mathbb{Q}_p}(\mathrm{span}\ T.n\ (T.Q\ 0))$ and radius $\delta > 0$ satisfying `IsNabla ρ N δ`. |
| `Expands.leibniz` | [`LocallyAnalytic/Taylor.lean:114`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/Taylor.lean#L114) (consumed at [`HighOrderPole.lean:46`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L46)) | Expands the product of `z j * T.Q 0` with `T.c 0 0` into a $t_I$-weighted convolution $\sum_{y_1+y_2=k} t_I^{y_1} (e_j(y_1) \cdot T.c(0, y_2))$. |
| `hasWeightsIn_of_eigen` | [`PeriodRings/Descent.lean:33`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L33) (consumed at [`SenPolynomial.lean:163`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L163)) | Converts the $t_I$-adically Cauchy sequence of approximate eigenvectors `proj (N + a) y k (w + K)` (summing to $y$ with $\theta_I(\det y) \neq 0$) into `HasWeightsIn (twist ρ a) w`. |
| `exists_aeval_mem` | [`SenTheory/BinomialProjectors.lean:144`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/BinomialProjectors.lean#L144) (consumed at [`SenPolynomial.lean:132`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L132)) | Produces a nonzero polynomial $b \in \mathbb{Q}_p[X]$ with $b(N)(D) \subseteq F_1$ from a linear map $\varphi : D \to D'$ into a finite-dimensional $\mathbb{Q}_p$-space whose kernel lies in $F_1$. |
