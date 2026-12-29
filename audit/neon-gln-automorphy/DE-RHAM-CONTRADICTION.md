# Appendix to Chapter 4B: The Local-to-Global De Rham Contradiction (`small_source`, `small_target`, `small_test`, `final_le`)

> **Appendix to:** [Chapter 4B (GEOMETRIC-UPGRADE.md)](./GEOMETRIC-UPGRADE.md). See [LOCAL-DE-RHAM-IDENTITY.md](./LOCAL-DE-RHAM-IDENTITY.md) for how `DeRhamLocal.loc ℓ` produces the local source/target cyclotomic dichotomy from non-admissibility.
> **Pinned upstream commit:** `constantterm/gln` at [`9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451) (all source links below point to this commit in `jawest/gln-verification`).
> **Scope:** Exact statement and algebraic mechanism of the local-to-global contradiction in [`PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean:359-447`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L359-L447) (`isAdmissible_leftRep`), showing how the one-sided `s.scale.Small` bounds from `small_source`, `small_target`, and `small_test` combine via `exists_move` and `final_le` to force $\varepsilon m (\log \ell) \cdot k$ to be `s.scale.Small`. Deep external ingredients are labeled explicitly as inputs rather than reconstructed by analogy.

---

## 1. Setup: Parameters, the `Loc` Cyclotomic Hierarchy, and `s.scale.Small`

Fix a prime $\ell$, an embedding $e : \Omega \hookrightarrow \overline{\mathbb{Q}}_\ell$, a simple integral form $R : \mathrm{Gal}(\Omega/\mathbb{Q}) \to M_r(B.\mathrm{Adic})$ (`IsIntegralForm B bad w R`, $r \ge 1$) with step exponent $m > 0$ (`HasStep B m`, meaning $B.\mathrm{gen} \sim \ell^m$), and a $\mathbb{Z}_\ell$-basis $b : \mathrm{Basis}\ n\ \mathbb{Z}_\ell\ M_r(B.\mathrm{Adic})$ of finite cardinality $|n| \ge 1$. Write:
- $C_{\mathrm{wt}} := |\mathrm{InfinitePlace}\ B.E| \cdot w$,
- $C := r^2 \cdot C_{\mathrm{wt}}$ (the global purity-growth slope),
- $u_{\mathrm{unit}} := B.\mathrm{unit}$, linked to $|n|$ and $m$ by [`sq_mul_unit`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L168-L172):
  $$r^2 \cdot B.\mathrm{unit} = |n| \cdot (m \log \ell).$$

Suppose for contradiction that the restricted $\mathbb{Z}_\ell$-representation $\sigma := (\mathrm{leftRep}\ R\ b) \circ (\mathrm{Periods.restrict}\ e) : G_{\mathbb{Q}_\ell} \to M_n(\mathbb{Z}_\ell)$ is **not** `DeRhamLocal.IsAdmissible`.

### 1.1 The one-sided negligible error predicate `s.scale.Small`

In [`Reciprocity/FontaineMazur/Local/Transport/Hypotheses.lean:73`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Hypotheses.lean#L73), for a situation $s : \mathrm{Situation}\ T.\mathrm{toSites}\ \ell$ (whose filter $s.\mathrm{filter} \le \mathrm{atTop}$ is proper) and a real sequence $f : \mathbb{N} \to \mathbb{R}$:
$$\mathrm{s.scale.Small}\ f \iff \forall \eta > 0,\quad \forall^{\infty} k \in s.\mathrm{filter},\quad f(k) \le \eta \cdot k.$$
Two points about this definition are essential:
1. **One-sidedness:** `s.scale.Small f` bounds $f(k)$ only from **above** (arbitrarily negative values are always allowed), and it does **not** assert $f(k) \le 0$ at any finite level $k$.
2. **Closure properties:** `s.scale.Small` is closed under addition (`small.add`) and downward pointwise comparison (`s.small_of_eventually`: if $f(k) \le g(k)$ eventually along $s.\mathrm{filter}$ and `s.scale.Small g`, then `s.scale.Small f`).

### 1.2 The `Loc` statement: common cyclotomic bound and the distinction between $K$, $i$, and $m_0$

In [`PadicHodgeTheory/DeRham/LocalToGlobal/Statement.lean:26-44`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Statement.lean#L26-L44), the local theorem `DeRhamLocal.loc ℓ` takes the non-admissible local representation $\sigma$, the global slope $C = r^2 C_{\mathrm{wt}}$, and the **fixed constant** $m_0 \in \mathbb{N}$ supplied earlier by [`exists_move`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/LevelShift.lean#L88-L100). It returns $P, Q \in \mathbb{N}$ with $C < Q$, a real rate $\varepsilon \in (0, 1/Q)$, and a threshold $K_0$ such that at every precision
$$K = m k \ge K_0, \qquad i_k = \lfloor \varepsilon K \rfloor = \lfloor \varepsilon (m k) \rfloor, \qquad \kappa_k = \lceil K^{1/3} \rceil,$$
there exist a **cyclotomic base level** $\nu_k \in \mathbb{N}$ (called `n` in `Loc`, with $1 \le \nu_k$ and $\nu_k + i_k \le K$) and small $A_{\mathrm{inf}}$-matrices $(\Psi, s, h, R)$ whose twisted sums $A(g), A'(g) \in M_{(\mathrm{Option}\ n) \times n}(A_{\mathrm{inf}})$ behave as follows **inside the common cyclotomic bound** $\|\chi_{\mathrm{cyc}}(g) - 1\|_\ell \le \ell^{-\nu_k}$ (equivalently $g \in \mathrm{cycLevel}(\nu_k)$):

- **Shared structure on all of $\mathrm{cycLevel}(\nu_k)$:**
  - on the top $n \times n$ block (`some e`), $A_{\mathrm{some}}(g) \equiv A'_{\mathrm{some}}(g) \equiv \ell^{K - Q i_k} u \cdot I_n \pmod{\mathrm{modulus}(\ell, K)}$ for a thin element $u$ of index $i_k + \kappa_k$;
  - on the bottom row (`none`), $\ell^{Q i_k}(A_{\mathrm{none}}(g) - A'_{\mathrm{none}}(g)) \equiv 0 \pmod{\mathrm{modulus}(\ell, K)}$.
- **Source alternative (deep inside $\mathrm{cycLevel}(\nu_k)$, shifted by the growing step $i_k$):**
  $$g \in \mathrm{cycLevel}(\nu_k + i_k) \quad \bigl(\|\chi_{\mathrm{cyc}}(g) - 1\|_\ell \le \ell^{-(\nu_k + i_k)}\bigr) \implies A_{\mathrm{none}}(g) \equiv A'_{\mathrm{none}}(g) \pmod{\mathrm{modulus}(\ell, K)}.$$
- **Target alternative (still inside $\mathrm{cycLevel}(\nu_k)$, but outside the fixed-depth subgroup $\mathrm{cycLevel}(\nu_k + m_0)$):**
  $$g \in \mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0) \quad \bigl(\ell^{-(\nu_k + m_0)} < \|\chi_{\mathrm{cyc}}(g) - 1\|_\ell \le \ell^{-\nu_k}\bigr) \implies$$
  $$\exists \omega \in \mathbb{Z}^n,\; u \text{ thin},\; f \approx \ell^{j_k},\; j_k + (C + 1) i_k \le K, \qquad \sum_e (A_{\mathrm{none}, e}(g) - A'_{\mathrm{none}, e}(g))\,\omega_e \equiv u \cdot f \pmod{\mathrm{modulus}(\ell, K)}.$$

Keeping the three integers $m_0$, $i_k$, and $K$ separate is the whole mechanism:
- **$m_0$ is fixed** (independent of $k$), chosen by `exists_move` so the cyclotomic annulus $\mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0)$ carries mass $> \ell^{-m_0}$ (`exists_mass`).
- **$i_k = \lfloor \varepsilon m k \rfloor$ grows linearly in $k$** (so eventually $m_0 \le i_k$); it controls both the box shift $l_k = s.u(k) + i_k \log \ell$ and the linear dimension drop $(C + 1) i_k \log \ell$ on the target side.
- **$K = m k$ is the overall $\ell$-adic precision** (`modulus ℓ (m * k)`), large enough that $\nu_k + i_k \le K$ and $Q i_k \le K$ (since $\varepsilon Q < 1$).

---

## 2. The Two Explicit Pairing Quantities and the Four Core Lemmas

Choose the radii vector $D : \mathrm{Radii}\ B.\mathrm{toBase}$ ([`AbsolutelyIrreducible.lean:385-391`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L385-L391)) by
$$D := (\varepsilon Q) \cdot \mathrm{logs}(B.\varpi) - (\varepsilon m) \cdot \mathrm{growth}(\ell, B.\mathrm{toBase}, w),$$
so that $\deg(D) = \varepsilon Q \cdot B.\mathrm{unit} - \varepsilon m (C_{\mathrm{wt}} \log \ell)$ and $\deg(D + (\varepsilon m) \cdot \mathrm{growth}(\ell, B, w)) = \varepsilon Q \cdot B.\mathrm{unit}$. By [`Main.sizes`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/BlockMatrices.lean#L243-L260) (using `sq_mul_unit`), both radii fit inside the unit ball (`Fits D`, `Fits (D + (ε m) • growth)`) and the source linear coefficient is
$$a := r^2 \cdot \deg(D) = \varepsilon m (\log \ell) \cdot \bigl(Q |n| - C\bigr).$$

Let $l_k := s.u(k) + i_k \log \ell$, let $u_k := \mathrm{Main.test}\ G\ \mathrm{step}\ b\ (\mathrm{Fin}(P+1))\ k$ be the linking test point, and for each $k$ let $j_k, x_k^{\mathrm{pt}} \in K$ be the pair of group elements supplied by `exists_move` (lines 405–406) satisfying
$$T.\mathrm{gal}(j_k) \in \mathrm{cycLevel}(\nu_k + i_k), \qquad T.\mathrm{gal}(x_k^{\mathrm{pt}}) \in \mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0),$$
together with the fixed shift $\tau_k \in K$ satisfying $\chi_\ell(T.\mathrm{gal}(\tau_k)) = 1$ (so $\chi_\ell(T.\mathrm{gal}(\tau_k \gamma)) = \chi_\ell(T.\mathrm{gal}(\gamma))$).

Define the **two pairing quantities** $x'_k$ (source pairing) and $x_k$ (target pairing) by:
$$x'_k := \Bigl(G.\mathrm{pairingAt}\bigl(e^{l_k - 1} \cdot T.\mathrm{depth}(s.\mathrm{band}\ k)\bigr)\Bigr).\mathrm{pair}\Bigl(u_k,\; \bigl(Z_D(k, \langle l_k, j_k \rangle) + y_k(\langle l_k, j_k \rangle)\bigr) + \bigl(Z_D(k, \langle l_k, \tau_k^{-1} \rangle) + y'_k(\langle l_k, \tau_k^{-1} \rangle)\bigr)\Bigr),$$
$$x_k := \bigl(s.\mathrm{pairing}\ G\ k\bigr).\mathrm{pair}\Bigl(u_k,\; \bigl(Z_D(k, \langle l_k, x_k^{\mathrm{pt}} \rangle) + y_k(\langle l_k, x_k^{\mathrm{pt}} \rangle)\bigr) + \bigl(Z_D(k, \langle l_k, \tau_k^{-1} \rangle) + y'_k(\langle l_k, \tau_k^{-1} \rangle)\bigr)\Bigr).$$
Notice that $x'_k$ and $x_k$ differ in **two** places: the moving point ($j_k$ in the source regime vs. $x_k^{\mathrm{pt}}$ in the target regime) and the pairing depth ($e^{l_k - 1} \cdot T.\mathrm{depth}$ vs. the base pairing $s.\mathrm{pairing}\ G\ k$).

The contradiction is assembled from four exact lemmas:

### Lemma 1 — `small_source` ([`AbsolutelyIrreducible.lean:271-287`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L271-L287), instantiated at [lines 410-419](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L410-L419))
$$\mathrm{s.scale.Small}\Bigl(k \longmapsto a \cdot k - x'_k\Bigr), \qquad a = r^2 \deg(D) = \varepsilon m (\log \ell)(Q |n| - C).$$
- **Exact mechanism:** Inside the nonstandard model $E$ of the raised situation `raise s l_k`, `exists_sol` identifies $E.\mathrm{dim}(\mathrm{Sol}) = E.\mathrm{value}(k \mapsto x'_k)$. Because $T.\mathrm{gal}(\tau_k j_k) \in \mathrm{cycLevel}(\nu_k + i_k)$ triggers the source congruence $A \equiv A' \pmod{\mathrm{modulus}(\ell, m k)}$, the diagonal $\mu \mapsto (\mu, \mu)$ surjects `Sol` onto the global box `box Z E D l_k (τ⁻¹)`, giving $E.\mathrm{value}(a \cdot k) \le E.\mathrm{dim}(\mathrm{box}) \le E.\mathrm{dim}(\mathrm{Sol}) = E.\mathrm{value}(x'_k)$. By `hE`, $E.\mathrm{value}(a \cdot k - x'_k) \le 0$ transfers to the **one-sided** asymptotic statement `s.scale.Small (k ↦ a * k - x'_k)`. It does **not** assert $a \cdot k \le x'_k$ literally at each finite $k$.

### Lemma 2 — `small_target` ([`AbsolutelyIrreducible.lean:289-354`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L289-L354), instantiated at [lines 427-439](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L427-L439))
$$\mathrm{s.scale.Small}\Bigl(k \longmapsto x_k - \bigl(|n| \cdot (Q i_k \log \ell) - (C + 1) i_k \log \ell\bigr)\Bigr).$$
- **Exact mechanism:** Inside the nonstandard model $E$ of the base situation `s`, `exists_sol` identifies $E.\mathrm{dim}(\mathrm{Sol}) = E.\mathrm{value}(k \mapsto x_k)$. Because $T.\mathrm{gal}(\tau_k x_k^{\mathrm{pt}}) \in \mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0)$ triggers `IsTarget`, [`exists_target`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/BlockMatrices.lean#L156-L195) gives:
  1. from the top $n \times n$ block, $\ell^{mk - Q i_k}(\mu' - \mu) = 0$; combined with global box injectivity [`eq_zero_of_mem_box`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L147-L162) (using `Fits (D + (ε m) • growth)` and `exponent_le`), this forces $\mu' = \mu$, so `E.dim (Sol.map E.snd) = E.dim Sol`;
  2. from `dim_le_of_row` and the bottom-row operator `hom 𝔬.op F` (coming from the non-vanishing $\mathbb{Z}$-linear combination $\omega$ in `IsTarget`):
     $$E.\mathrm{dim}(\mathrm{Sol}) + E.\mathrm{value}(m k \log \ell) \le E.\mathrm{value}(|n| Q i_k \log \ell) + E.\mathrm{dim}(\ker F);$$
  3. from thinness of $u$, $\ker F \le \ker f$, and from `𝔬.dim_ker` plus $j_k + (C + 1) i_k \le m k$:
     $$E.\mathrm{dim}(\ker f) + E.\mathrm{value}((C + 1) i_k \log \ell) \le E.\mathrm{value}(m k \log \ell).$$
  Canceling $E.\mathrm{value}(m k \log \ell)$ in the nonstandard value group yields $E.\mathrm{value}\bigl(x_k - (|n| Q i_k - (C+1) i_k)\log \ell\bigr) \le 0$, which transfers via `hE` to the one-sided `s.scale.Small` error term — again, a statement about the nonstandard model / asymptotic `Small` error, not a literal finite-$k$ inequality on $\dim(\mathrm{Sol})$.

### Lemma 3 — `exists_move` comparison ([`LevelShift.lean:88-100`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/LevelShift.lean#L88-L100)) and `small_test` ([`AbsolutelyIrreducible.lean:214-216`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L214-L216))
- `exists_move` produces a constant $C_{\mathrm{mv}} \in \mathbb{N}$ such that eventually along `atTop` (hence along `s.filter`), the source and target pairings obey the pointwise comparison:
  $$x'_k \le x_k + \mathrm{err}_k, \qquad \mathrm{err}_k := C_{\mathrm{mv}} \cdot \|u_k\|.$$
- `small_test` (via [`noise_small_const_mul_norm_of_moderate`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L68-L72)) proves:
  $$\mathrm{s.scale.Small}\Bigl(k \longmapsto \mathrm{err}_k\Bigr).$$

### Lemma 4 — `final_le` ([`BlockMatrices.lean:262-271`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/BlockMatrices.lean#L262-L271), instantiated at [`AbsolutelyIrreducible.lean:440-447`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L440-L447))
Given $\varepsilon > 0$, $\lg = \log \ell > 0$, $1 \le |n|$, $C < Q$, $a = \varepsilon m \lg (Q |n| - C)$, $i_k = \lfloor \varepsilon (m k) \rfloor$, and $x'_k \le x_k + \mathrm{err}_k$:
$$\varepsilon m (\log \ell) \cdot k \;\le\; \underbrace{\bigl(a \cdot k - x'_k\bigr)}_{E_1(k)} \;+\; \underbrace{\Bigl(x_k - \bigl(|n| Q i_k \log \ell - (C + 1) i_k \log \ell\bigr)\Bigr)}_{E_2(k)} \;+\; \underbrace{\mathrm{err}_k}_{E_3(k)}.$$

---

## 3. How `final_le` Forces the Contradiction

The proof of `final_le` is four lines of elementary real algebra:
1. Since $C < Q$ and $1 \le |n|$, we have $C + 1 \le Q \le Q |n|$, so $(Q |n| - C - 1) \log \ell \ge 0$.
2. Since $i_k = \lfloor \varepsilon m k \rfloor \le \varepsilon m k$, multiplying by $(Q |n| - C - 1) \log \ell \ge 0$ gives
   $$\bigl(|n| Q - (C + 1)\bigr) i_k \log \ell \;\le\; \varepsilon m (\log \ell)(Q |n| - C - 1) \cdot k \;=\; a \cdot k - \varepsilon m (\log \ell) \cdot k.$$
3. Rearranging gives
   $$\varepsilon m (\log \ell) \cdot k \;\le\; a \cdot k - \bigl(|n| Q - (C + 1)\bigr) i_k \log \ell.$$
4. Adding $0 \le x_k - x'_k + \mathrm{err}_k$ (from `exists_move`) inserts $-x'_k + x_k + \mathrm{err}_k$ on the right-hand side, producing exactly
   $$\varepsilon m (\log \ell) \cdot k \;\le\; E_1(k) + E_2(k) + E_3(k).$$

Now close the contradiction ([`AbsolutelyIrreducible.lean:440-447`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L440-L447)):
- By `small_source`, `small_target`, and `small_test`, each of $E_1, E_2, E_3$ is `s.scale.Small`, so their sum $E_1 + E_2 + E_3$ is `s.scale.Small`.
- By downward closure (`s.small_of_eventually`) applied to `final_le`, the strictly positive linear function $k \mapsto \varepsilon m (\log \ell) \cdot k$ is `s.scale.Small`.
- Set $\alpha := \varepsilon m \log \ell > 0$ and apply `s.small_iff` with tolerance $\eta = \alpha / 2 > 0$: there exists $k > 0$ (in `s.filter`) with
  $$\alpha \cdot k \le \frac{\alpha}{2} \cdot k,$$
  contradicting $\alpha k > 0$!

---

## 4. A Toy Numerical Example

To see why `final_le` does not need $E_1(k), E_2(k), E_3(k) \le 0$ at small $k$ — and why a fixed positive linear rate can never be absorbed by a negligible (`s.scale.Small`) error — plug in toy parameters:
$$\ell = 2 \;\;(\log 2 \approx 0.6931), \qquad m = 1, \qquad |n| = 2, \qquad C = 1, \qquad Q = 2, \qquad \varepsilon = \tfrac{1}{4}.$$
Check the hypotheses: $C = 1 < 2 = Q$, $0 < \varepsilon = \frac{1}{4} < \frac{1}{2} = 1/Q$, and $1 \le |n| = 2$. Then:
- $i_k = \lfloor k/4 \rfloor \le k/4$,
- **Source linear term:** $a \cdot k = \varepsilon m (\log 2)(Q |n| - C) k = \frac{1}{4}(\log 2)(4 - 1) k = \frac{3}{4}(\log 2) k$,
- **Target linear term:** $(|n| Q - (C + 1)) i_k \log 2 = (4 - 2) \lfloor k/4 \rfloor \log 2 = 2 \lfloor k/4 \rfloor \log 2 \le \frac{1}{2}(\log 2) k$,
- **Guaranteed positive linear gap:**
  $$\varepsilon m (\log 2) k = \frac{1}{4}(\log 2) k \approx 0.1733\, k.$$

Suppose each of the three `Small` error terms $E_1(k), E_2(k), E_3(k)$ is positive and grows like $10\sqrt{k}$ (clearly `Small`, since $10\sqrt{k} / k = 10 / \sqrt{k} \to 0$). Compare the two sides of `final_le`:

| Scale $k$ | Required lower bound $\frac{1}{4}(\log 2) k$ | Combined negligible error $E_1 + E_2 + E_3 = 30\sqrt{k}$ | Contradiction? |
|---:|---:|---:|---|
| $k = 100$ | $17.33$ | $300.0$ | No — errors easily hide the linear gap at small $k$ |
| $k = 10{,}000$ | $1{,}732.9$ | $3{,}000.0$ | Still no — crossover is near $k \approx 30{,}000$ |
| $k = 100{,}000$ | $17{,}328.7$ | $9{,}486.8$ | **Yes** ($17{,}328.7 \not\le 9{,}486.8$) |
| $k = 1{,}000{,}000$ | $173{,}286.8$ | $30{,}000.0$ | **Yes** (gap exceeds error by nearly $6\times$) |

Even if $x'_k$ fails to exceed $a \cdot k$ at every finite $k$ (so $E_1(k) > 0$ for all $k$), as long as $E_1(k) + E_2(k) + E_3(k) \le \eta k$ eventually for every $\eta > 0$, choosing $\eta = \frac{1}{8}\log 2 \approx 0.0866$ forces $0.1733 k \le 0.0866 k$ for arbitrarily large $k$, which is impossible.

---

## 5. Deep Inputs Used by `isAdmissible_leftRep`

Rather than reconstructing the internal machinery of the tower, boxes, and local $p$-adic Hodge identity by analogy, the table below labels each deep lemma consumed by `isAdmissible_leftRep` and states precisely what it contributes to the contradiction above:

| Deep Input | Pinned Location | What It Contributes to the Contradiction |
|---|---|---|
| `DeRhamLocal.loc ℓ` (via `Main.exists_packs`) | [`LocalToGlobal/Main.lean:24-97`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/LocalToGlobal/Main.lean#L24-L97), [`LocalData.lean:273`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/LocalData.lean#L273) | Turns `¬ DeRhamLocal.IsAdmissible σ` into parameters $(P, Q, \varepsilon)$ with $C < Q$, $\varepsilon Q < 1$, and the $A_{\mathrm{inf}}$-packs $\mathfrak{z}_k$ carrying the source congruence on $\mathrm{cycLevel}(\nu_k + i_k)$ and the `IsTarget` linear relation on $\mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0)$. |
| `exists_galoisTower_hasWindows` | Consumed at [`AbsolutelyIrreducible.lean:365`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L365) | Supplies the ambient Galois tower $T$ and windowed ground $G$ on which pairings and nonstandard models `s.Model G` live. |
| `exists_move` | [`LevelShift.lean:88-100`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/LevelShift.lean#L88-L100) | Fixes $m_0 \in \mathbb{N}$ once and for all, selects the situation $s$, and produces $C_{\mathrm{mv}}$ and the elements $j_k \in \mathrm{cycLevel}(\nu_k + i_k)$, $x_k^{\mathrm{pt}} \in \mathrm{cycLevel}(\nu_k) \setminus \mathrm{cycLevel}(\nu_k + m_0)$ satisfying the comparison inequality $x'_k \le x_k + C_{\mathrm{mv}} \|u_k\|$. |
| `IsIntegralForm.nonempty_farBoxes` (`FarBoxes`) | Consumed at [`AbsolutelyIrreducible.lean:367`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L367) | Uses the global Frobenius-trace integrality and weight-$w$ purity bound of `IsIntegralForm` to build the box family $Z_D$ with lower dimension bound $E.\mathrm{value}(r^2 \deg(D) k) \le E.\mathrm{dim}(\mathrm{box})$ (`le_dim_box`, used in `small_source`) and torsion-free injectivity at shifted radii $D + (\varepsilon m) \cdot \mathrm{growth}$ (`eq_zero_of_mem_box`, used in `small_target`). |
| `exists_graphs` | Consumed at [`AbsolutelyIrreducible.lean:376-383`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L376-L383) | Encodes the $A_{\mathrm{inf}}$-matrices $(\Phi, H)$ of `Pack` as crude subgroups $(y_k, y'_k)$ in the tower ground $G$, enabling `exists_sol` to equate `E.dim Sol` with `E.value` of the pairings $x'_k$ and $x_k$. |
| `noise_small_const_mul_norm_of_moderate` (`small_test`) | [`AbsolutelyIrreducible.lean:68-72`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L68-L72), [`214-216`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PadicHodgeTheory/DeRham/Global/AbsolutelyIrreducible.lean#L214-L216) | Certifies `s.scale.Small (k ↦ C_mv * ‖u_k‖)` from moderate register cardinality, ensuring the comparison error $\mathrm{err}_k$ in `exists_move` is negligible relative to linear growth in $k$. |
