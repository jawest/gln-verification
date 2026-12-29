# Local De Rham Proof Guide: From a Continuous Representation to the Source/Target Cyclotomic Dichotomy

> **Part of the GLₙ Reciprocity Proof Guide:** Standalone exposition of the local $p$-adic Hodge-theoretic engine (`DeRhamLocal.loc p`) feeding into [Chapter 4B (GEOMETRIC-UPGRADE.md)](./GEOMETRIC-UPGRADE.md).
> **Detailed reference appendices (not copied here):**
> - [LOCAL-DE-RHAM-IDENTITY.md](./LOCAL-DE-RHAM-IDENTITY.md) — Robba-to-$A_{\mathrm{inf}}$ truncation, quantifier order, and the `XiProduct` budget in `LocalIdentity/Main.lean` and `LocalToGlobal/Main.lean`.
> - [SEN-PADE-OBSTRUCTION.md](./SEN-PADE-OBSTRUCTION.md) — `HighOrderPole.lean`, `Pade.lean`, `FirstPole.lean`, and `SenPolynomial.lean` filtration details.
> - [DE-RHAM-CONTRADICTION.md](./DE-RHAM-CONTRADICTION.md) — How the global pairing contradiction consumes `DeRhamLocal.loc p` (kept separate from the local construction here).
>
> **Pinned upstream commit:** `constantterm/gln` at [`9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451) (all source links below point to this commit in `jawest/gln-verification`).

---

## 0. Theorem Statement and Roadmap

### Main Local Theorem (`DeRhamLocal.loc p`)

Let $p$ be a prime, let $d$ be a finite index set, and let $\rho : G_{\mathbb{Q}_p} \to \mathrm{GL}_d(\mathbb{Z}_p)$ be a continuous homomorphism (formalized as a monoid homomorphism into $M_d(\mathbb{Z}_p)$, hence automatically valued in $\mathrm{GL}_d(\mathbb{Z}_p)$). Suppose $\rho$ is **not** $B_{\mathrm{dR}}$-admissible — that is, there do not exist $M, N \in M_d(B_{\mathrm{dR}})$ with $MN = I_d$ such that $\rho(g) \cdot \varphi(M) = M$ for every $g \in G_{\mathbb{Q}_p}$ and every filtration-preserving lift $\varphi : B_{\mathrm{dR}} \to B_{\mathrm{dR}}$ of $g$ ([`LocalToGlobal/Statement.lean:16-20`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Statement.lean#L16-L20)).

Then for every prescribed slope $C \in \mathbb{N}$ and annulus depth $m_0 \in \mathbb{N}$, there exist integers $P, Q \in \mathbb{N}$ with $C < Q$, a real rate $\varepsilon_0 \in (0, 1/Q)$, and a precision threshold $K_0 \in \mathbb{N}$ such that for every precision $K \ge K_0$ (with $i = \lfloor \varepsilon_0 K \rfloor$ and $\kappa = \lceil K^{1/3} \rceil$), there exist a cyclotomic base level $n \ge 1$ ($n + i \le K$) and families of small $A_{\mathrm{inf}}$-matrices $(\Psi_a, s_a, h_a, R'_a)_{a \le P}$ which are invariant modulo $\mathrm{modulus}(p, K) = \langle p^K, [\tilde{p}] \rangle$ when $\|\chi_{\mathrm{cyc}}(g) - 1\|_p \le p^{-3K}$, and whose twisted combinations
$$A(g) = \sum_{a=0}^P h_a \cdot \bigl(g(\Psi_a) \rho(g^{-1})\bigr), \qquad A'(g) = \sum_{a=0}^P g(s_a) \cdot R'_a \in M_{(\mathrm{Option}\ d) \times d}(A_{\mathrm{inf}})$$
exhibit a **source/target cyclotomic dichotomy** inside the common cyclotomic bound $\|\chi_{\mathrm{cyc}}(g) - 1\|_p \le p^{-n}$ ([`LocalToGlobal/Statement.lean:26-44`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Statement.lean#L26-L44), proved at [`LocalToGlobal/Main.lean:25-97`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Main.lean#L25-L97)):

1. **Top block (on all of $\|\chi_{\mathrm{cyc}}(g) - 1\|_p \le p^{-n}$):** $A_{\mathrm{some}}(g) \equiv A'_{\mathrm{some}}(g) \equiv p^{K - Qi} u \cdot I_d \pmod{\mathrm{modulus}(p, K)}$ for a thin element $u$ of index $i + \kappa$.
2. **Source regime ($\|\chi_{\mathrm{cyc}}(g) - 1\|_p \le p^{-(n+i)}$):** $A_{\mathrm{none}}(g) \equiv A'_{\mathrm{none}}(g) \pmod{\mathrm{modulus}(p, K)}$.
3. **Target regime ($p^{-(n+m_0)} < \|\chi_{\mathrm{cyc}}(g) - 1\|_p \le p^{-n}$):** some $\mathbb{Z}$-linear combination $\sum_{e \in d} (A_{\mathrm{none}, e}(g) - A'_{\mathrm{none}, e}(g))\,\omega_e$ is congruent modulo $\mathrm{modulus}(p, K)$ to $u \cdot f$, where $u$ is thin of index $i + \kappa$, $f \equiv p^j \pmod{\mathrm{small}\ p}$, and $j + (C + 1) i \le K$.

### Roadmap of the Local Proof

```text
  Continuous ρ : G_{ℚ_p} → GL_d(ℤ_p)
      │
      │  [Imported input: exists_overconvergent_integral]
      ▼
  [§1 Common Setup]  FrobeniusTransport.lean + AnalyticVectors.lean
      • Overconvergent integral basis Y, inverse Q (QY = 1), fixed by H_{ℚ_p} = ker χ_p
      • ψ-iteration builds Frobenius-compatible cyclotomic Taylor tower T : Transport ρ
      • Banach module D = span n Q carries bounded Sen derivative N (IsNabla ρ N δ)
      • Period filtration F_k = {t_I^k | ·}, shift law N(t_I^k v) = t_I^k(N + k)v,
        and nonzero Sen polynomial b ∈ ℚ_p[X] with b(N - k)(F_k) ⊆ F_{k+1}
      │
      │  [pade_filtered_dichotomy  (SenTheory/Pade.lean)]
      ├───────────────────────────────────────────┐
      ▼                                           ▼
  [§3 Good Branch]                            [§2 Bad Branch]
  ∃ a w, bin(N + a, w + k)(D) ⊆ F_k           ∀ Δ₀, Padé binomial series in ℚ_p[X]/I
      │                                           │  (PadeBinomial.lean: dim count + Euler ODE
      │  Binomial projectors give compatible      │   + unit-only cancellation; worked x = 1/2)
      │  approx. eigenvectors in Robba interval   ▼
      ▼                                       First bad filtration index r ≤ o, clear t_I^W
  Push forward via j : Robba → B_dR^+         → deficit Δ = P - (W + r) ≥ Δ₀, θ_I(ω_{k₀}) ≠ 0
  • Limits z_k exist in B_dR^+ (complete)         │
  • Exact eigenvectors on finite-index            │  [Detailed in LOCAL-DE-RHAM-IDENTITY.md]
    stabilizer U = stab(ε_m)                      │  Elem. modifications → Robba chains
  • K = 1 residue det checks det(∑ z_k) ∈ (B_dR^+)ˣ   → Witt truncation to small A_inf
  • Hensel root ζ + finite descent + DVR          ▼
    lattice extraction → M' N = t^w I_d       Surviving bottom-row congruence mod (p^K, [p̃])
  • Invert t, j(t_I) in B_dR & untwist        → Source kills y^P; Target clears unit & splits
    → IsAdmissible ρ  (CONTRADICTION!)          XiProduct into thin u · (f ≡ p^j mod small p)
```

---

## 1. The Common Setup: Overconvergent Basis, Frobenius Transport, and the Infinitesimal Generator $N$

**Sources:** [`TateSen/IntegralOverconvergence.lean:51-53`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/TateSen/IntegralOverconvergence.lean#L51-L53), [`LocallyAnalytic/FrobeniusTransport.lean:15-189`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/FrobeniusTransport.lean#L15-L189), and [`LocallyAnalytic/AnalyticVectors.lean:112-212`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L112-L212).

Let $\mathrm{ExtendedRobbaInterval}\ p$ be the Banach ring of functions on the standard Robba annulus, equipped with the restriction map $\mathrm{res}\ p$ and Frobenius map $\mathrm{frob}\ p$ into $\mathrm{ExtendedRobbaField}\ p$ (with norm $\|x\| = \max(\|\mathrm{res}(x)\|, \|\mathrm{frob}(x)\|)$), the continuous Galois action $g \mapsto g \cdot b$, the left inverse $\psi$ of Frobenius on the integral subring $\mathrm{IntegralIntervalSubring}\ p$ ($\mathrm{frob}(\psi(b)) = \mathrm{res}(b)$), and the cyclotomic layer subrings $\mathrm{Lam}\ p\ n \subseteq \mathrm{ExtendedRobbaInterval}\ p$ fixed pointwise by $H_{\mathbb{Q}_p} := \ker(\chi_p)$. For any matrix $Z \in M_d(\mathrm{ExtendedRobbaInterval}\ p)$, define the **twisted Galois action**
$$\mathrm{star}\ \rho\ g\ Z := g(Z) \cdot \rho(g^{-1}),$$
where $g(Z)$ acts entrywise and $\rho(g^{-1}) \in M_d(\mathbb{Z}_p)$ acts via $\mathbb{Z}_p \hookrightarrow \mathbb{Q}_p \hookrightarrow \mathrm{ExtendedRobbaInterval}\ p$. (This is a left action: $\mathrm{star}\ \rho\ (gh)\ Z = \mathrm{star}\ \rho\ g\ (\mathrm{star}\ \rho\ h\ Z)$.)

### 1.1 Where integral overconvergence enters (imported input)

The single Tate–Sen geometric input to the entire common setup is the imported theorem [`exists_overconvergent_integral`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/TateSen/IntegralOverconvergence.lean#L51-L53). Given only `cont : Continuous ρ`, it supplies a cyclotomic level $n \in \mathbb{N}$ and a pair of matrices $Y, Q \in M_d(\mathrm{ExtendedRobbaInterval}\ p)$ such that:
1. $Q Y = I_d$ (hence also $Y Q = I_d$ over the commutative ring $\mathrm{ExtendedRobbaInterval}\ p$),
2. **Decompletion on $H_{\mathbb{Q}_p}$:** $\mathrm{star}\ \rho\ h\ Y = Y$ for every $h \in \ker(\chi_p)$,
3. **Cyclotomic cocycle:** $(\mathrm{star}\ \rho\ g\ Y) \cdot Q \in M_d(\mathrm{Lam}\ p\ (n + 1))$ for all $g \in G_{\mathbb{Q}_p}$,
4. **Integrality:** all entries of $Y$ and $Q$ lie in $\mathrm{IntegralIntervalSubring}\ p$ (so $\psi$ applies to them),
5. **Frobenius-step compatibility:** $Y \cdot \psi(Q) \in M_d(\mathrm{Lam}\ p\ (n + 2))$.

### 1.2 What the basis $Y$, its inverse $Q$, and the cyclotomic radius do

- **Role of the basis $Y$:** Because $\mathrm{star}\ \rho\ h\ Y = Y$ on $H_{\mathbb{Q}_p} = \ker(\chi_p)$, changing basis by $Y$ kills the wild $H_{\mathbb{Q}_p}$-action and reduces the Galois representation to a **one-parameter cyclotomic action** of $\Gamma_{\mathbb{Q}_p} = G_{\mathbb{Q}_p} / \ker(\chi_p) \cong \mathbb{Z}_p^\times$.
- **Role of its inverse $Q$:** Define the coordinate module ([`AnalyticVectors.lean:131-135`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L131-L135)):
  $$D := \mathrm{span}\ n\ Q := \bigl\{Z \in M_d(\mathrm{ExtendedRobbaInterval}\ p) \;\big|\; \forall i, j,\; (Z Q)_{ij} \in \mathrm{Lam}\ p\ (n + 1)\bigr\}.$$
  Using $Q Y = I_d$, the identity [`star_eq`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L145-L147),
  $$\mathrm{star}\ \rho\ g\ Z = g(Z Q) \cdot \mathrm{star}\ \rho\ g\ Y,$$
  shows three things simultaneously:
  1. $D$ is **$G_{\mathbb{Q}_p}$-stable** (`star_mem`, lines 150–153), because $g(Z Q) \in M_d(\mathrm{Lam}\ p\ (n+1))$ and $(\mathrm{star}\ \rho\ g\ Y) Q \in M_d(\mathrm{Lam}\ p\ (n+1))$;
  2. $D$ is **fixed pointwise by $\ker(\chi_p)$**, because $\ker(\chi_p)$ fixes both $\mathrm{Lam}\ p\ (n+1)$ (`smul_eq_of_mem_Lam`) and $Y$;
  3. $D$ is a **closed**, hence **complete**, $\mathbb{Q}_p$-Banach space (`isClosed_span`, lines 140–143).
- **Role of the cyclotomic radius (in both `nonempty_transport` and `exists_nabla_span`):**
  1. **Building the Frobenius-compatible Taylor tower `Transport ρ` ([`FrobeniusTransport.lean:78-187`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/FrobeniusTransport.lean#L78-L187)):** Continuity of $g \mapsto \mathrm{star}\ \rho\ g\ Y \cdot Q$ at $g = 1$ (where it equals $Y Q = I_d$) provides a single cyclotomic element $\gamma \in G_{\mathbb{Q}_p}$ with $\|\chi_p(\gamma) - 1\|_p = p^{-k}$ ($k \ge 2$) and
     $$\|\mathrm{star}\ \rho\ \gamma\ Y \cdot Q - I_d\| \le p^{-p^{-(n+3)}}.$$
     This initial datum satisfies the inductive predicate `Good ρ γ (p^b) n Y Q` ([`exists_good`, lines 134–144](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/FrobeniusTransport.lean#L134-L144)). Iterating $\psi$ entrywise (`iter Y m`, `iter Q m`) preserves `Good` at level $n + m$ ([`Good.succ`, lines 89–107](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/FrobeniusTransport.lean#L89-L107)): the uniform norm bound $B = p^b \ge 1$ never grows (`norm_map_psi`, since $B^{1/p} \le B$), while the nearness bound improves at the exact rate $p^{-p^{-(n+m+3)}}$ required by [`BasisExpansion.exists_series`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/BasisExpansion.lean#L136-L140). Applying `exists_series` at every $m$ produces Taylor coefficients `c m i` with:
     - $c_m(0) = \mathrm{iter}\ Y\ m$ and $(\mathrm{iter}\ Q\ m) \cdot c_m(0) = I_d$,
     - growth bound $\|c_m(i)\| \le p^{a + (a + m) i}$ (where $a = b + k + n + 5$),
     - convergence $\sum_{i=0}^\infty (\chi_p(g) - 1)^i \cdot c_m(i) = \mathrm{star}\ \rho\ g\ (c_m(0))$ on the **shrinking cyclotomic radius** $\|\chi_p(g) - 1\|_p \le p^{-(a + m + 1)}$,
     - Frobenius compatibility $\mathrm{frob}(c_{m+1}(i)) = \mathrm{res}(c_m(i))$ (deduced by comparing both power series on the common disc $\|\chi_p(g) - 1\|_p \le p^{-(a + m + 2)}$ via `eq_zero_of_hasSum`, lines 173–183),
     - level-change convolution $c_0(k) = \sum_{x_1+x_2=k} t_I^{x_1} (e_{x_1} c_m(x_2))$ via `Good.mul_iter` (showing $Y \cdot \mathrm{iter}\ Q\ m \in M_d(\mathrm{Lam}\ p\ (n + m + 1))$) and `Expands.leibniz` (lines 185–188).
  2. **Building the bounded Sen derivative $N$ on $D = \mathrm{span}\ n\ Q$ ([`exists_nabla_span`, `AnalyticVectors.lean:199-212`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L199-L212)):** Using `star_eq`, [`eventually_star`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L175-L197) proves uniform operator continuity near $1$: for any $\eta > 0$, there is a neighborhood of $1$ in $G_{\mathbb{Q}_p}$ on which $\|\mathrm{star}\ \rho\ g\ Z - Z\| \le \eta \|Z\|$ for **all** $Z \in D$ simultaneously. Setting $\eta = p^{-2}$ feeds `analyticVectorsAction` into the abstract locally analytic Banach-space lemma [`Actions.exists_nabla`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/Actions.lean#L137-L141), which returns $N \in \mathrm{End}_{\mathbb{Q}_p}(D)$, a growth constant $C \ge 1$, and a **cyclotomic analyticity radius** $\delta > 0$ with $C \delta < 1$ such that
     $$\bigl\|\mathrm{bin}\ p\ N\ i\ v\bigr\| \le C^i \|v\| \quad\text{and}\quad \sum_{i=0}^\infty (\chi_p(g) - 1)^i \cdot \mathrm{bin}\ p\ N\ i\ v = \mathrm{star}\ \rho\ g\ v \quad \text{whenever } \|\chi_p(g) - 1\|_p \le \delta.$$

### 1.3 Period filtration and the Sen polynomial

Filtering $D$ by powers of the Robba-interval period $t_I$ ($F_k := \{v \in D \mid \forall i, j,\; t_I^k \mid v_{ij}\}$), comparing linear terms in $\mathrm{star}\ \rho\ g\ (t_I^k v) = (1 + (\chi_p(g) - 1))^k t_I^k \mathrm{star}\ \rho\ g\ v$ gives the commutator law $N(t_I^k v) = t_I^k (N + k) v$, so $N$ preserves every $F_k$. Because $v \mapsto \theta_I(v Q)$ lands in the finite-dimensional $\mathbb{Q}_p$-space $M_d(\mathbb{Q}_p(\zeta_{p^{n+2}}))$ with kernel inside $F_1$, `exists_aeval_mem` produces a nonzero **Sen polynomial** $b \in \mathbb{Q}_p[X]$ satisfying $b(N)(D) \subseteq F_1$, hence by the commutator law
$$\forall k \in \mathbb{N},\; \forall v \in F_k,\qquad b(N - k)(v) \in F_{k+1}$$
([`SenPolynomial.lean:117-144`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L117-L144); detailed in [SEN-PADE-OBSTRUCTION.md](./SEN-PADE-OBSTRUCTION.md)). Applying [`pade_filtered_dichotomy`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L106-L187) to $(D, N, F, b)$ splits the proof into the **bad branch** (§2) and the **good branch** (§3).

---

## 2. Finishing the Bad Branch: The Padé Binomial Lemma and Its Connection to the Surviving Bottom Row

### 2.1 The abstract Padé binomial lemma (`PadeBinomial.lean`)

In the bad branch of `pade_filtered_dichotomy` ([`Pade.lean:156-187`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L156-L187)), we have a finite-dimensional commutative $\mathbb{Q}_p$-algebra $A = \mathbb{Q}_p[X] / I$ (where $I = \mathrm{ann}_{F_{o+1}}(z)$ contains a nonzero polynomial $s$, so $\dim_{\mathbb{Q}_p} A < \infty$) and an element $x = \overline{X} \in A$ that is **not** annihilated by any split integer-root product:
$$\forall S : \mathrm{Finset}\ \mathbb{Z},\qquad \prod_{c \in S} (x - c) \neq 0 \quad \text{in } A.$$
Notice that $A$ is a general finite-dimensional commutative $\mathbb{Q}_p$-algebra: **it need not be a field or even an integral domain** — it can have both zero divisors and nilpotents.

**Theorem ([`exists_pade_binomialSeries`, `PadeBinomial.lean:109-154`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L109-L154)).** *For any prescribed gap $M \in \mathbb{N}$, there exist $W, P \in \mathbb{N}$ and coefficients $q : \mathbb{N} \to \mathbb{Q}_p$ such that:*
1. *$W + M \le P$,*
2. *$q(k) = 0$ for all $k > W$,*
3. *$\sum_{t_1 + t_2 = k} q(t_2) \cdot \binom{x}{t_1} = 0$ in $A$ for all $W < k < P$,*
4. *$\sum_{t_1 + t_2 = P} q(t_2) \cdot \binom{x}{t_1} \neq 0$ in $A$.*

#### Proof (complete reconstruction of `PadeBinomial.lean:29-154`)

**Step 1 — Dimension count gives a nonzero Padé denominator ([lines 113-125](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L113-L125)).**
Set $W := \dim_{\mathbb{Q}_p}(A^M) = M \cdot \dim_{\mathbb{Q}_p}(A)$, and consider the $\mathbb{Q}_p$-linear map
$$L : \mathbb{Q}_p[X]_{< W+1} \longrightarrow A^M, \qquad q \longmapsto \Bigl(\sum_{t_1 + t_2 = W + 1 + i} q_{t_2} \cdot \binom{x}{t_1}\Bigr)_{i = 0}^{M - 1}.$$
Because $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p[X]_{< W+1}) = W + 1 > W = \dim_{\mathbb{Q}_p}(A^M)$, `LinearMap.ker_ne_bot_of_finrank_lt` produces a **nonzero** polynomial $q \in \mathbb{Q}_p[X]$ of degree $e := \deg(q) \le W$ lying in $\ker L$. Let
$$B(X) := \sum_{k=0}^\infty \binom{x}{k} X^k \in A\llbracket X \rrbracket, \qquad Q(X) := \sum_{k=0}^e q_k X^k \in A\llbracket X \rrbracket.$$
By construction, $q \in \ker L$ forces $\mathrm{coeff}_k(B \cdot Q) = 0$ for all $k \in \{W + 1, \dots, W + M\}$.

**Step 2 — Euler equation and top-coefficient induction rule out an eventually zero tail ([`prod_eq_zero`, lines 61–101](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L61-L101)).**
Suppose for contradiction that $\mathrm{coeff}_k(B \cdot Q) = 0$ for **all** $k \ge W + 1$. We prove by induction on $n \in \mathbb{N}$ that for **any** multiplier $u \in A$:
$$\bigl(\forall k \ge n,\; u \cdot \mathrm{coeff}_k(B \cdot Q) = 0\bigr) \implies u \cdot \prod_{j=0}^{n-1} \bigl(x - (j - e)\bigr) = 0 \quad \text{in } A.$$

- **Base case $n = 0$ ([lines 65-72](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L65-L72)):** The hypothesis says $B \cdot (u Q) = 0$ in $A\llbracket X \rrbracket$. Because $\mathrm{coeff}_0(B) = \binom{x}{0} = 1$, $B$ is a **unit** in $A\llbracket X \rrbracket$ (`isUnit_iff_constantCoeff`), so $u Q = 0$. Taking the degree-$e$ coefficient gives $u \cdot q_e = 0$. Because $q \in \mathbb{Q}_p[X] \setminus \{0\}$ has coefficients in the **field** $\mathbb{Q}_p$, its leading coefficient $q_e \in \mathbb{Q}_p^\times$ maps to a **unit** in $A$ (`IsUnit (coeff e Q)`), so unit cancellation gives $u = 0$.
- **Inductive step $n \to n + 1$ ([lines 73-96](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L73-L96)):** Set $R := u \cdot B \cdot Q \in A\llbracket X \rrbracket$. By hypothesis, $r_k := \mathrm{coeff}_k(R) = 0$ for all $k > n$, and $q_k = 0$ for all $k > e$. The binomial series satisfies the formal **Euler differential equation** ([`euler_bin`, lines 51–59](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L51-L59)):
  $$(1 + X) B'(X) = x B(X) \qquad \Bigl(\text{since } (k+1)\binom{x}{k+1} + k\binom{x}{k} = (x - k + k)\binom{x}{k} = x \binom{x}{k}\Bigr).$$
  Applying Leibniz's rule to $R = u B Q$ eliminates $B'$:
  $$(1 + X) R' \cdot Q \;-\; R \cdot (1 + X) Q' \;=\; u Q^2 \cdot (1 + X) B' \;=\; x \cdot R Q.$$
  Both $(1+X)R'$ and $R$ have degree $\le n$, and both $(1+X)Q'$ and $Q$ have degree $\le e$, with $\mathrm{coeff}_k((1+X)F') = (k+1)f_{k+1} + k f_k$ ([`coeff_euler`, lines 44–47](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L44-L47)). Extracting the **top coefficient** at degree $n + e$ ([`coeff_top`, lines 29–42](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L29-L42)) gives
  $$(n \cdot r_n) q_e \;-\; r_n (e \cdot q_e) \;=\; x \cdot r_n q_e \implies \bigl(x - (n - e)\bigr) \cdot r_n \cdot q_e = 0.$$
  **Separating unit cancellation from zero divisors in $A$:**
  - We cancel **$q_e$** legitimately because $q_e \in \mathbb{Q}_p^\times$ is a **unit** in $A$, obtaining $(x - (n - e)) \cdot r_n = 0$.
  - We do **not** attempt to cancel $r_n$ or $x - (n - e)$ (either of which can be a zero divisor in $A$!). Instead, we **absorb** $x - (n - e)$ into the multiplier $u$: setting $u' := u \cdot (x - (n - e))$, we now have $u' \cdot \mathrm{coeff}_k(B Q) = 0$ for **all** $k \ge n$ (at $k = n$ this is $(x - (n - e)) r_n = 0$; for $k > n$ it follows from $u \cdot \mathrm{coeff}_k(B Q) = 0$). Applying the inductive hypothesis to $u'$ at level $n$ yields $u \cdot \prod_{j=0}^n (x - (j - e)) = 0$!

Applying `prod_eq_zero` at $n = W + 1$ with $u = 1$ gives $\prod_{c \in \{-e, \dots, W - e\}} (x - c) = 0$ in $A$, contradicting `hx`. Hence the set $\{P > W \mid \mathrm{coeff}_P(B Q) \neq 0\}$ is nonempty, and its least element $P := \mathrm{Nat.find}\ \mathrm{hex}$ automatically satisfies $P \ge W + M$ (since $L(q) = 0$ kills $W + 1, \dots, W + M$). $\square$

#### Worked control: $x = 1/2$ (with $p \neq 2$, $A = \mathbb{Q}_p$, $M = 1$)

Here $\dim_{\mathbb{Q}_p}(A^1) = 1$, so $W = 1$, and
$$B(X) = (1 + X)^{1/2} = 1 + \tfrac{1}{2} X - \tfrac{1}{8} X^2 + \tfrac{1}{16} X^3 - \tfrac{5}{128} X^4 + \cdots$$
- **Dimension count ($L : \mathbb{Q}_p[X]_{< 2} \to \mathbb{Q}_p$):** killing the $k = W + 1 = 2$ coefficient of $(q_0 + q_1 X) B(X)$ solves
  $$q_0 \binom{1/2}{2} + q_1 \binom{1/2}{1} = -\tfrac{1}{8} q_0 + \tfrac{1}{2} q_1 = 0 \implies Q(X) = 4 + X \quad (e = 1,\; q_1 = 1 \in \mathbb{Q}_p^\times).$$
- **Direct multiplication:**
  $$(4 + X)\bigl(1 + \tfrac{1}{2} X - \tfrac{1}{8} X^2 + \tfrac{1}{16} X^3 - \cdots\bigr) = 4 + 3 X + 0 \cdot X^2 + \tfrac{1}{8} X^3 - \cdots$$
  The first nonzero tail coefficient occurs at $P = 3 \ge W + M = 2$, with $\mathrm{coeff}_3 = \frac{1}{8} \neq 0$.
- **Why the Euler induction forbids a vanishing tail:** if $\mathrm{coeff}_k((4+X)B(X)) = 0$ for all $k \ge 2$, `prod_eq_zero` at $n = 2, e = 1$ would force $\prod_{j=0}^{1} (x - (j - 1)) = (x + 1) x = 0$, whereas $(\frac{1}{2} + 1)\cdot\frac{1}{2} = \frac{3}{4} \neq 0$.

### 2.2 From the first nonzero coefficient $P$ to the Sen deficit and surviving bottom row

Once `exists_pade_binomialSeries` (with $M = o + 1 + \Delta_0$) hands back $(W, P, q)$ with $W + o + 1 + \Delta_0 \le P$, the rest of the bad branch flows in two modular stages already detailed in the companion appendices:
1. **Sen filtration deficit ([SEN-PADE-OBSTRUCTION.md](./SEN-PADE-OBSTRUCTION.md)):** Multiplying $z$ by the Bézout shift factor $v \cdot \mathrm{shifts}(b, o+1, P - o - 1)$ pushes every vanishing step $W < k < P$ from $F_{o+1}$ down into $F_P$ while preserving $s(P) \notin F_{o+1}$ (`Pade.lean:170-187`). Clearing the $t_I^{-j}$ convolution shifts by $t_I^W$ (`S_k := t_I^W s(k)`) and choosing the least $r \le o$ with $s(P) \in F_r \setminus F_{r+1}$ yields $S_P = t_I^{W+r} \omega = t_I^{P - \Delta} \omega$ with **deficit $\Delta = P - (W + r) \ge \Delta_0$** and some $\theta_I(\omega_{k_0}) \neq 0$ (`HighOrderPole.lean:39-99`).
2. **Robba-to-$A_{\mathrm{inf}}$ truncation and surviving bottom row ([LOCAL-DE-RHAM-IDENTITY.md](./LOCAL-DE-RHAM-IDENTITY.md)):** Elementary modifications on the $i$ legs $[i+1, 2i]$ absorb $t_I^\Delta$ with an $A_{\mathrm{inf}}$ vector $R$ obeying $R_k \equiv p^v \pmod{\mathrm{small}\ p}$ and $|d| v + \Delta i \le |d|(\Delta i)$; solving the Robba convolution and truncating the normalized Frobenius chains via `trunc` produces small $A_{\mathrm{inf}}$ matrices $(\Psi_a, s_a, h_a, R'_a)$ whose bottom row satisfies
   $$A_{\mathrm{none}, e} - A'_{\mathrm{none}, e} \;\equiv\; p^{K - P(n+i)} z_W(\chi_p(g) - 1)^P \sigma g(\sigma) \mathrm{XiProduct}_{P,\Delta,i} R_e \pmod{\mathrm{modulus}(p, K)}.$$
   Inside $p^n \mid y := \chi_p(g) - 1$, $p^{n+i} \mid y$ kills this term completely (**source**), whereas $p^{n+m_0} \nmid y$ clears the unit part of $y^P$ and splits $\mathrm{XiProduct}$ into thin $u$ times $f \equiv p^j \pmod{\mathrm{small}\ p}$ with $j + (C+1)i \le K$ (**target**).

---

## 3. Finishing the Good Branch: From Approximate Robba Eigenvectors to an Invertible $B_{\mathrm{dR}}$-Period Matrix

**Sources:** [`PeriodRings/Descent.lean:33-112`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L33-L112), [`PeriodRings/PeriodMatrix.lean:11-94`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L11-L94), [`PeriodRings/GaloisDescentLattices.lean:9-159`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L9-L159), and [`LocalToGlobal/DeRhamEndomorphisms.lean:35-96`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/DeRhamEndomorphisms.lean#L35-L96).

Suppose the good branch of `pade_filtered_dichotomy` holds: there exist $a, w \in \mathbb{N}$ such that $\mathrm{bin}\ p\ (N + a)\ (w + k)\ v \in F_k$ for all $k \in \mathbb{N}$ and all $v \in D$. To rule out this branch from $\neg \mathrm{IsAdmissible}\ \rho$, we must construct an invertible $B_{\mathrm{dR}}$-period matrix for $\rho$. This happens across **three distinct rings**, and keeping them separate is essential (earlier prose loosely spoke of a "convergent eigenbasis in the Robba module" — in reality, **no limit is taken in `ExtendedRobbaInterval p`**).

### Stage 1: Compatible approximate eigenvectors over `ExtendedRobbaInterval p` (`SenPolynomial.lean:161-180`)

Apply the binomial projectors `proj (N + a) y k (w + K)` (`FirstPole.lean:77-115`) to $y := T.c(0, 0) \in D$ (with $Q y = I_d$), and set
$$Z_k(K) := \bigl(\mathrm{proj}\ (N + a)\ y\ k\ (w + K)\bigr).1 \in M_d(\mathrm{ExtendedRobbaInterval}\ p) \qquad (0 \le k \le w,\; K \in \mathbb{N}).$$
Over `ExtendedRobbaInterval p`, these matrices satisfy only **finite-order divisibility congruences** (they do **not** converge to a limit inside `ExtendedRobbaInterval p`):
1. **Compatibility (`cauchy`):** $t_I^K \mid (Z_k(K+1) - Z_k(K))_{ij}$ for all $k, K, i, j$;
2. **Approximate eigenvector congruence (`eigen`):** for all $g \in G_{\mathbb{Q}_p}$ with $\|\chi_p(g) - 1\|_p \le \delta$ and all $k, K$,
   $$t_I^K \;\Big|\; \Bigl(\mathrm{star}(\mathrm{twist}\ \rho\ a, g)(Z_k(K)) - (1 + (\chi_p(g) - 1))^k \cdot Z_k(K)\Bigr)_{ij}$$
   (proved via $N(t_I^a z) = t_I^a(N+a)z$, `star_sub_mem`, `star_twist`, and canceling $t_I^a$ via `dvd_of_pow_mul`);
3. **Residue determinant at $K = 1$ (`unit`):** because `sum_proj` (`FirstPole.lean:95`) gives $\sum_{k=0}^w Z_k(1) = y$ and $Q y = I_d$, we have $\theta_I\bigl(\det \sum_{k=0}^w Z_k(1)\bigr) = \theta_I(\det y) \neq 0$.

### Stage 2: Actual eigenvectors in $B_{\mathrm{dR}}^+$ on the finite-index cyclotomic stabilizer (`Descent.lean:33-112`)

Now [`hasWeightsIn_of_eigen`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L33-L112) passes from `ExtendedRobbaInterval p` to $B_{\mathrm{dR}}^+ := \mathrm{DeRhamPeriodRingPlus}\ p$ using the imported ring homomorphism package [`exists_hom_to_deRhamPeriodRingPlus`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/DeRhamPeriodRing.lean#L158-L161):
- $j : \mathrm{ExtendedRobbaInterval}\ p \to B_{\mathrm{dR}}^+$ compatible with $\iota : A_{\mathrm{inf}} \to B_{\mathrm{dR}}^+$ and the unique Galois lifts $\varphi_g : B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}}^+$,
- $\theta : B_{\mathrm{dR}}^+ \to \mathbb{C}_p$ with $\theta \circ j = \theta_I$, $\ker \theta = \mathrm{filOne}\ p = (t)$ where $t := j(t_I) \in \mathrm{nonZeroDivisors}(B_{\mathrm{dR}}^+)$,
- **$t$-adic completeness (`IsAdicComplete (Ideal.span {t}) B_dR^+`)** and the local-ring unit criterion **`∀ x, θ x ≠ 0 → IsUnit x`** (which by `exists_associated` makes $B_{\mathrm{dR}}^+$ a discrete valuation ring with uniformizer $t$!).

Four concrete steps now produce actual eigenvectors in $B_{\mathrm{dR}}^+$:

1. **Passage to actual limits $z_k \in M_d(B_{\mathrm{dR}}^+)$ ([lines 57-59](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L57-L59)):** Pushing `cauchy` forward along $j$ gives $t^K \mid j(Z_k(K+1)_{ab}) - j(Z_k(K)_{ab})$. By $t$-adic completeness (`exists_lim`, [`GaloisDescentLattices.lean:137-147`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L137-L147)), each entry has a limit $z_{k, ab} \in B_{\mathrm{dR}}^+$ with $t^K \mid j(Z_k(K)_{ab}) - z_{k, ab}$ for all $K \in \mathbb{N}$.
2. **The finite-index cyclotomic stabilizer $U$ ([lines 60-72](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L60-L72)):** Choose $m \in \mathbb{N}$ with $p^{-m} \le \delta$ (`exists_pow_le`), and let
   $$U := \mathrm{stabilizer}_{G_{\mathbb{Q}_p}}(\varepsilon_m) \le G_{\mathbb{Q}_p},$$
   where $\varepsilon_m \in \mathcal{O}_{\overline{\mathbb{Q}}_p}$ is the chosen primitive $p^m$-th root of unity. Because the $G_{\mathbb{Q}_p}$-orbit of $\varepsilon_m$ is finite (`finite_orbit_padicAlgClIntegers`), $U$ has **finite index** in $G_{\mathbb{Q}_p}$, and every $u \in U$ satisfies $\|\chi_p(u) - 1\|_p \le p^{-m} \le \delta$ (`smul_eps_eq_iff`).
3. **Exact eigenvector equations on $U$ ([lines 83-101](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L83-L101)):** Write $R_{\mathrm{tw}}(g) := (\iota \circ z_W)(\mathrm{twist}\ \rho\ a\ g)$ and $c(g) := (\iota \circ z_W)(\chi_p(g))$. For every $u \in U$ and every $K \in \mathbb{N}$, pushing `eigen` forward along $j$ and replacing $j(Z_k(K))$ by $z_k$ modulo $t^K$ (valid because $\varphi_u(t^K) = c(u)^K t^K$ is divisible by $t^K$) shows $t^K \mid (\varphi_u(z_k) R_{\mathrm{tw}}(u^{-1}) - c(u)^k z_k)_{ab}$ for **all** $K$. By $t$-adic Hausdorffness (`eq_zero_of_dvd`, [`GaloisDescentLattices.lean:132-135`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L132-L135)), we obtain exact equality in $M_d(B_{\mathrm{dR}}^+)$:
   $$\varphi_u(z_k) \cdot R_{\mathrm{tw}}(u^{-1}) = c(u)^k \cdot z_k \qquad \forall u \in U,\; \forall k \in \{0, \dots, w\}.$$
4. **Why the residue determinant is checked at $K = 1$ ([lines 102-111](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L102-L111)):** To invert $\sum_{k=0}^w z_k$ in $M_d(B_{\mathrm{dR}}^+)$, we need $\det\bigl(\sum_{k=0}^w z_k\bigr)$ to be a **unit** in $B_{\mathrm{dR}}^+$. Because $x \in B_{\mathrm{dR}}^+$ is a unit iff $\theta(x) \neq 0$ and $\ker \theta = (t)$, two matrices in $M_d(B_{\mathrm{dR}}^+)$ that are congruent modulo $t^1$ have the **exact same image under $\theta$**. The $K = 1$ congruence $t^1 \mid j(Z_k(1)) - z_k$ therefore forces $\theta(z_k) = \theta(j(Z_k(1))) = \theta_I(Z_k(1))$, so
   $$\theta\Bigl(\det\sum_{k=0}^w z_k\Bigr) = \theta_I\Bigl(\det\sum_{k=0}^w Z_k(1)\Bigr) = \theta_I(\det y) \neq 0 \implies \mathrm{IsUnit}\Bigl(\det\sum_{k=0}^w z_k\Bigr).$$
   Checking higher $K$ would be redundant (and only at $K = 1$ does `sum_proj` collapse $\sum_{k=0}^w \mathrm{proj}(k, w + 1)$ cleanly to $y$).

### Stage 3: Finite Galois descent, DVR lattice extraction, and the invertible $B_{\mathrm{dR}}$-period matrix

1. **Hensel lift of the primitive $p^m$-th root of unity ([`Descent.lean:62-81`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L62-L81), [`PeriodMatrix.lean:72-94`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L72-L94)):** Since $B_{\mathrm{dR}}^+$ is $(\ker \theta)$-adically complete (hence Henselian) and $\theta(j([\tilde{\varepsilon}_m])) = \varepsilon_m$ is a simple root of $X^{p^m} - 1$ in characteristic $0$ (`derivative = p^m X^{p^m - 1} ≠ 0`), [`exists_root_lift`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L72-L79) lifts it to an exact root of unity $\zeta \in B_{\mathrm{dR}}^+$ with $\zeta^{p^m} = 1$ and $\theta(\zeta) = \varepsilon_m$. By [`root_lift_unique`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L81-L94):
   - every $u \in U$ fixes $\zeta$ ($\varphi_u(\zeta) = \zeta$, since both are $p^m$-th roots of unity with the same $\theta$-image $\varepsilon_m$);
   - every $g \notin U$ satisfies $\mathrm{IsUnit}(\zeta - \varphi_g(\zeta))$ (since $\theta(\zeta - \varphi_g(\zeta)) = \varepsilon_m - g(\varepsilon_m) \neq 0$).
2. **Finite descent from $U$-invariants to $G_{\mathbb{Q}_p}$-invariants ([`exists_period_matrix`, `PeriodMatrix.lean:11-68`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L11-L68), [`mem_span_fixed`, `GaloisDescentLattices.lean:9-55`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L9-L55)):** Define the semilinear left action on rows $v \in (B_{\mathrm{dR}}^+)^d$:
   $$a(g)(v) := c(g^{-1})^w \cdot \bigl(\varphi_g(v) \cdot R_{\mathrm{tw}}(g^{-1})\bigr).$$
   For each $0 \le k \le w$ and each row $i$, multiplying $z_{k, i}$ by $t^{w-k}$ makes $t^{w-k} z_{k, i}$ **$U$-invariant** under $a$ (since $\varphi_u(t^{w-k}) = c(u)^{w-k} t^{w-k}$ combines with $c(u)^k$ and $c(u^{-1})^w$ to give $1$). Now `mem_span_fixed` descends any $U$-invariant vector $v$ into $\operatorname{span}_{B_{\mathrm{dR}}^+}(\{s \mid \forall g,\; a(g)(s) = s\})$: for every $n \in \mathbb{N}$, the coset trace $\sum_{x \in G/U} a(x.\mathrm{out})(\zeta^n v) = \sum_{x \in G/U} \varphi_{x.\mathrm{out}}(\zeta)^n a(x.\mathrm{out})(v)$ is $G_{\mathbb{Q}_p}$-invariant; taking the Lagrange polynomial $P(X) = \prod_{y \in (G/U)\setminus\{1\}} (X - \varphi_{y.\mathrm{out}}(\zeta))$ kills every $x \neq 1$ coset and leaves $P(\zeta) \cdot v$, where $P(\zeta) = \prod_{y \neq 1}(\zeta - \varphi_{y.\mathrm{out}}(\zeta))$ is a **unit** in $B_{\mathrm{dR}}^+$! Multiplying by $t^k$ and summing over $k \le w$ puts every row of $A := t^w \sum_{k=0}^w z_k$ inside the $B_{\mathrm{dR}}^+$-span of $G_{\mathbb{Q}_p}$-invariant rows.
3. **DVR lattice extraction ([`exists_rows_span`, `GaloisDescentLattices.lean:87-124`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L87-L124)):** Because $\det A = t^{dw} \det(\sum_k z_k) \neq 0$, `exists_det_ne_zero` finds a matrix of $G_{\mathbb{Q}_p}$-invariant rows with nonzero determinant. Because $B_{\mathrm{dR}}^+$ is a DVR with uniformizer $t$, choose a matrix $N \in M_d(B_{\mathrm{dR}}^+)$ of $G_{\mathbb{Q}_p}$-invariant rows whose determinant has **minimal $t$-valuation** ($\det N \sim t^r$, hence $\det N \in \mathrm{nonZeroDivisors}(B_{\mathrm{dR}}^+)$). By Cramer's rule, for any $G_{\mathbb{Q}_p}$-invariant row $s$, every entry of $\mathrm{cramer}(N^T, s)$ is the determinant of $N$ with one row replaced by $s$, hence divisible by $\det N$ by minimality! Thus $N$'s rows span **every** $G_{\mathbb{Q}_p}$-invariant row, giving $M \in M_d(B_{\mathrm{dR}}^+)$ with $M N = A = t^w \sum_k z_k$. Setting $M' := (\sum_k z_k)^{-1} M$ gives:
   $$M' N = t^w \cdot I_d, \qquad R_{\mathrm{tw}}(g) \cdot \varphi_g(M') = M' \quad (\text{by right-canceling } N \text{ via } \det N \in \mathrm{nonZeroDivisors}),$$
   which is precisely `HasWeightsIn (twist ρ a) w` (`Descent.lean:112`).
4. **Inverting in $B_{\mathrm{dR}} = \mathrm{Frac}(B_{\mathrm{dR}}^+)$ and untwisting `twist ρ a` ([`LocMainAux.isAdmissible`, `DeRhamEndomorphisms.lean:53-96`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/DeRhamEndomorphisms.lean#L53-L96)):** Let $f : B_{\mathrm{dR}}^+ \hookrightarrow B_{\mathrm{dR}} = \mathrm{Frac}(B_{\mathrm{dR}}^+)$ be the fraction-field embedding. Because $j(t_I) \in \mathrm{nonZeroDivisors}(B_{\mathrm{dR}}^+)$ and $(t) = \mathrm{filOne}\ p = (j(t_I))$ gives $t \mid j(t_I)$, both $f(j(t_I))$ and $f(t)$ are invertible in $B_{\mathrm{dR}}$ with inverses $T' := f(j(t_I))^{-1}$ and $t' := f(t)^{-1}$, and $T'$ transforms by $\varphi(T') = \chi_p(g)^{-1} T'$. Every filtration-preserving lift $\varphi : B_{\mathrm{dR}} \to B_{\mathrm{dR}}$ of $g$ restricts uniquely to an `IsLift g ψ` on $B_{\mathrm{dR}}^+$ ([`exists_isLift`, lines 35–49](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/DeRhamEndomorphisms.lean#L35-L49), decomposing any $x \in B_{\mathrm{dR}}^+$ as $\iota(a) p^{-k} + y$ with $y \in \mathrm{filOne}\ p$ in `exists_sub_mem`). Setting
   $$M_{\mathrm{dR}} := (T')^a \cdot f(M'), \qquad N_{\mathrm{dR}} := \bigl(f(j(t_I))^a \cdot (t')^w\bigr) \cdot f(N) \in M_d(B_{\mathrm{dR}})$$
   satisfies $M_{\mathrm{dR}} N_{\mathrm{dR}} = I_d$ (avoiding any negative exponent even when $w > a$ and accommodating any generator $t$ of $\mathrm{filOne}\ p$), and the $\chi_p(g)^{-a}$ factor from $\varphi((T')^a)$ matches the $\chi_p(g)^{-a}$ factor in `twist ρ a g`, giving $\rho(g) \cdot \varphi(M_{\mathrm{dR}}) = M_{\mathrm{dR}}$ — i.e., `IsAdmissible ρ`, contradicting $\neg \mathrm{IsAdmissible}\ \rho$!

---

## 4. Audit of Ring Transitions, Invertibility, Signs, and Remaining Deep Inputs

### 4.1 Audit of ring transitions, invertibility, and sign normalizations

Every step across the local proof was audited directly against the Lean code at `9924a353b78b2920c20fdf585ae0e302d6206451`:

1. **Ring transitions (all checked):**
   - $\mathbb{Z}_p \xrightarrow{z_W} A_{\mathrm{inf}} \xrightarrow{\mathrm{ainfToRobbaInterval}} \mathrm{ExtendedRobbaInterval}\ p \xrightarrow{\mathrm{res}, \mathrm{frob}} \mathrm{ExtendedRobbaField}\ p$: norm compatibility $\|\mathrm{res}(x)\| \le \|x\|$, $\mathrm{res} \circ \mathrm{ainfToRobbaInterval} = \mathrm{ainfToRobbaField}$, and `jI_zW_eq_algebraMap` are exact.
   - $\mathrm{ExtendedRobbaInterval}\ p \xrightarrow{j} B_{\mathrm{dR}}^+ \xrightarrow{f} B_{\mathrm{dR}} = \mathrm{Frac}(B_{\mathrm{dR}}^+)$ and $B_{\mathrm{dR}}^+ \xrightarrow{\theta} \mathbb{C}_p$: `exists_hom_to_deRhamPeriodRingPlus` certifies $\theta \circ j = \theta_I$, $j \circ \mathrm{ainfToRobbaInterval} = \iota$, $\ker \theta = \mathrm{filOne}\ p = (j(t_I))$, and equivariance with the unique lift $\varphi_g$ on $B_{\mathrm{dR}}^+$; `exists_isLift` certifies that arbitrary filtration-preserving lifts on $B_{\mathrm{dR}}$ restrict to `IsLift` on $B_{\mathrm{dR}}^+$.
   - $\mathrm{ExtendedRobbaInterval}\ p \xrightarrow{\mathrm{trunc}} A_{\mathrm{inf}} \to A_{\mathrm{inf}} / \mathrm{modulus}(p, K)$: `IsApproximationInRobba.mem` bridges $\|\mathrm{ainfToRobbaField}(a)\| \le p^{-K}$ to $a \in \mathrm{modulus}(p, K) = \langle p^K, [\tilde{p}] \rangle$ via `mem_modulus`.
2. **Invertibility and cancellation (all checked — no unguarded zero-divisor cancellation):**
   - $Q Y = I_d \implies Y Q = I_d$ holds because $\mathrm{ExtendedRobbaInterval}\ p$ is a commutative ring (`mul_eq_one_comm`).
   - In `PadeBinomial.prod_eq_zero`, only $q_e \in \mathbb{Q}_p^\times$ (a field unit mapped into $A$) and $B(X) \in A\llbracket X \rrbracket^\times$ (constant term $1$) are canceled; all $A$-elements $x - (n - e)$ and $r_n$ are preserved in the accumulator $u$, so zero divisors in $A = \mathbb{Q}_p[X]/I$ cause no problem.
   - In `Descent.lean` and `PeriodMatrix.lean`, units in $B_{\mathrm{dR}}^+$ are checked via $\theta(\cdot) \neq 0$: $\det(\sum_k z_k)$ (checked at $K = 1$), $\zeta - \varphi_g(\zeta)$ for $g \notin U$, and $\sum_{i<p^m} x^i y^{p^m - 1 - i}$ in `root_lift_unique` (using $\mathrm{CharZero}\ \mathbb{C}_p$ so $p^m \neq 0$).
   - Right cancellation of $N$ in `PeriodMatrix.lean:55` uses `cancel_right` via adjugate multiplication and $\det N \in \mathrm{nonZeroDivisors}(B_{\mathrm{dR}}^+)$, never assuming $N$ itself is invertible in $M_d(B_{\mathrm{dR}}^+)$ (it only becomes invertible after inverting $t$ in $B_{\mathrm{dR}}$).
3. **Signs and twist normalizations (all checked):**
   - `twist ρ a g = (chi p g)⁻¹ ^ a • ρ g` (`LocalIdentity/Statement.lean:16`) combined with the right-inverse convention `star ρ g Z = g(Z) * ρ(g⁻¹)` gives `star (twist ρ a) g Z = (chi p g) ^ a • star ρ g Z` (`SenPolynomial.lean:52-62`), matching $N(t_I^a z) = t_I^a(N + a)z$ (`map_mulPeriodPow`).
   - In `PeriodMatrix.lean:18, 56-67`: `z_k` satisfies $\varphi_u(z_k) R_{\mathrm{tw}}(u^{-1}) = c(u)^k z_k$; $N$ has $a$-invariant rows $c(g^{-1})^w \varphi_g(N) R_{\mathrm{tw}}(g^{-1}) = N$; and $M' N = t^w I_d$ forces $R_{\mathrm{tw}}(g) \varphi_g(M') = M'$ (left action by $R_{\mathrm{tw}}(g)$, matching `IsAdmissible`).
   - In `DeRhamEndomorphisms.lean:64, 80-96`: untwisting $R_{\mathrm{tw}}(g) \varphi(M') = M'$ by $M_{\mathrm{dR}} = (T')^a f(M')$ with $\varphi(T') = \chi_p(g)^{-1} T'$ cancels $\chi_p(g)^{-a}$ identically and yields $\rho(g) \varphi(M_{\mathrm{dR}}) = M_{\mathrm{dR}}$.
4. **No logical gaps found in the reconstructed layer; one subtle note on Lean's `exists_unit_part`:** in `LocalToGlobal/ThinElements.lean:153-163`, $p^{n + m_0} \nmid y = p^{n+r} u$ actually gives $r < m_0$, whereas Lean states the weaker `r ≤ m₀` (which is sufficient for `P * r ≤ P * m₀`, and is explicitly noted in [LOCAL-DE-RHAM-IDENTITY.md §3](./LOCAL-DE-RHAM-IDENTITY.md)).

### 4.2 Dependency Table and Deepest Remaining Imported Input on Each Branch

| Branch / Stage | Reconstructed Here / In Appendices | Deepest Remaining Imported Input (Not Unpacked) |
|---|---|---|
| **Common setup** (§1) | `nonempty_transport` ([`FrobeniusTransport.lean:149-187`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/FrobeniusTransport.lean#L149-L187)), `exists_nabla_span` ([`AnalyticVectors.lean:199-212`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocallyAnalytic/AnalyticVectors.lean#L199-L212)), `IsNabla.exists_sen` ([`SenPolynomial.lean:117-144`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L117-L144)). | **`exists_overconvergent_integral`** ([`TateSen/IntegralOverconvergence.lean:51-53`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/TateSen/IntegralOverconvergence.lean#L51-L53)): Tate–Sen decompletion of a continuous $\mathbb{Z}_p$-representation to an integral overconvergent Robba basis $(Y, Q)$ fixed by $\ker \chi_p$. *(Also consumes `Actions.exists_nabla`, `BasisExpansion.exists_series`, `Expands.leibniz`, and `exists_aeval_mem`.)* |
| **Bad branch** (§2) | `exists_pade_binomialSeries` ([`PadeBinomial.lean:109-154`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/PadeBinomial.lean#L109-L154)), `pade_filtered_dichotomy` ([`Pade.lean:106-187`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/Pade.lean#L106-L187)), `Transport.exists_series` ([`HighOrderPole.lean:20-99`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/HighOrderPole.lean#L20-L99)), `exists_identity` ([`Identity.lean:188-295`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalIdentity/Identity.lean#L188-L295)), `localIdentity` ([`LocalIdentity/Main.lean:14-207`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalIdentity/Main.lean#L14-L207)), `loc` ([`LocalToGlobal/Main.lean:25-97`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Main.lean#L25-L97)). | **`exists_modification`** ([`LocalIdentity/ElementaryModifications.lean:341-347`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalIdentity/ElementaryModifications.lean#L341-L347)) and **`exists_fr_near` / `IsChain.exists_small`** ([`LocalIdentity/Gluing.lean:93-120`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalIdentity/Gluing.lean#L93-L120)) + **`mem_modulus`** ([`Approximation.lean:84-87`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalIdentity/Approximation.lean#L84-L87)): elementary modification of $A_{\mathrm{inf}}$-legs with bounded $p$-exponent $v$, plus Witt-coefficient truncation of Frobenius chains into small $A_{\mathrm{inf}}$ elements. |
| **Good branch** (§3) | `IsNabla.hasWeightsIn` ([`SenPolynomial.lean:161-180`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/SenTheory/SenPolynomial.lean#L161-L180)), `hasWeightsIn_of_eigen` ([`PeriodRings/Descent.lean:33-112`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/Descent.lean#L33-L112)), `exists_period_matrix` ([`PeriodRings/PeriodMatrix.lean:11-94`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/PeriodMatrix.lean#L11-L94)), `mem_span_fixed` & `exists_rows_span` ([`GaloisDescentLattices.lean:9-124`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/GaloisDescentLattices.lean#L9-L124)), `LocMainAux.isAdmissible` ([`DeRhamEndomorphisms.lean:53-96`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/DeRhamEndomorphisms.lean#L53-L96)). | **`exists_hom_to_deRhamPeriodRingPlus`** ([`PeriodRings/DeRhamPeriodRing.lean:158-161`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/PeriodRings/DeRhamPeriodRing.lean#L158-L161)) + `existsUnique_lift`: existence and DVR / completeness properties of the comparison homomorphism $j : \mathrm{ExtendedRobbaInterval}\ p \to B_{\mathrm{dR}}^+$ and $\theta : B_{\mathrm{dR}}^+ \to \mathbb{C}_p$. |
