# Weight–Monodromy Eigenspace Bounds and Global Frobenius Semisimplicity for $\mathrm{GL}_n$

> **Role in the $\mathrm{GL}_n$ Reciprocity Proof Guide:** Deep mathematical reconstruction of the **two engines left as imported inputs** in [GLN-LOCAL-GLOBAL-COMPATIBILITY.md](./GLN-LOCAL-GLOBAL-COMPATIBILITY.md):
> - **Part I:** How the pinned codebase proves the local weight–monodromy eigenspace upper bound $|\sigma(\alpha)|^2 \le (q^{-\deg g})^{w + k}$ on $\ker(V.N^{k+1})$ — separately **away from $\ell$** and **above $\ell$** — and how that bound combines with negative-degree traces and temperedness in `isParameterOf_of_bound` to recover the nilpotent monodromy operator $N$.
> - **Part II:** How `FrobeniusSemisimplicity/Main.lean` and `Criterion.lean` eliminate the local Frobenius unipotent factor $u$ (without eliminating $N$) from global irreducibility via `Embeds F M`, `once`, Chevalley tensor semisimplicity, and a central-eigenvalue strict-inequality contradiction, and how direct sums extend this to globally semisimple input.
>
> **Scope boundaries:** Kept strictly separate from the global existence / moving-family / digit-spread manuscript and from the local de Rham construction ([LOCAL-DE-RHAM-PROOF-GUIDE.md](./LOCAL-DE-RHAM-PROOF-GUIDE.md)). The deeper common arithmetic tower engine behind the base eigenvalue bounds (`Local.eigenvalueBound`, `Periods.exists_isFrobeniusEigenperiod`) and strict-inequality contradiction (`isStrict_away`, `isStrict_above`, `T.le_count`) is reconstructed in [GLN-TOWER-LOCAL-BOUNDS.md](./GLN-TOWER-LOCAL-BOUNDS.md).
>
> **Pinned upstream commit:** `constantterm/gln` at [`9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451) (all source links below point to this commit in `jawest/gln-verification`).

---

## Part I. The Weight Bound on Eigenspaces in $\ker N^{j+1}$ (Away from $\ell$ and Above $\ell$)

Both the away-from-$\ell$ proof (`AwayFromEll.lean`) and the above-$\ell$ proof (`PlacesOverEll/Main.lean`) feed into the **same** monodromy-recovery theorem `isParameterOf_of_bound` ([`Pure.lean:135-146`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L135-L146)). Remarkably, both sides also share the **exact same algebraic reduction** — Deligne's alternating tensor-square lemma — to reduce $\ker(N^{j+1})$ to $\ker(N)$, and diverge only at the base $k = 0$ (inertia-invariant / flat) eigenvalue bound.

### 1.1 The common algebraic engine: Deligne's alternating tensor-square reduction (`Shifts.exists_square`)

**Source:** [`Local/Monodromy/Deligne.lean:77-94`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Deligne.lean#L77-L94).

Let $k$ be any field, $Q \in k^\times$, and $\Phi, N \in M_n(k)$ satisfy the geometric-Frobenius Weil–Deligne shift relation `Shifts Φ N Q⁻¹`:
$$\Phi N \;=\; Q^{-1} N \Phi.$$
(Away from $\ell$, $\Phi = \rho(\sigma^{-1})$ and $Q = q^f$; above $\ell$, $\Phi = B.\mathrm{mat}\ j\ g$ and $Q = \ell^j$.)

**Lemma (`Shifts.exists_square`, proved in 18 lines of elementary linear algebra):** Suppose $v \in k^n$, $\alpha \in k$, and $i \in \mathbb{N}$ satisfy
$$\Phi v = \alpha v, \qquad N^{i+1} v = 0, \qquad N^i v \neq 0.$$
Define the matrix $B \in M_n(k)$ (representing an element $\mathrm{vec}(B) \in k^n \otimes_k k^n$) as the alternating antidiagonal sum
$$B \;:=\; \sum_{\substack{a, b \in \mathbb{N} \\ a + b = i}} (-1)^a \, (N^a v)(N^b v)^T.$$
Then:
1. **$B \neq 0$:** Left-multiplying by $N^i$ kills every term with $a \ge 1$ (since $i + a \ge i + 1$ and $N^{i+1} v = 0$), leaving $N^i B = (N^i v)(N^i v)^T \neq 0$ because $N^i v \neq 0$.
2. **Annihilation by the tensor-square monodromy operator:**
   $$B N^T \;=\; - N B \quad \Longleftrightarrow \quad (N \otimes I + I \otimes N)\,\mathrm{vec}(B) \;=\; 0.$$
   *Proof:* Re-indexing the two finite sums over $a + b = i$ gives $\sum (-1)^a (N^a v)(N^{b+1} v)^T = -\sum (-1)^a (N^{a+1} v)(N^b v)^T$ because the two boundary terms $(a, b+1) = (0, i+1)$ and $(a+1, b) = (i+1, 0)$ both vanish by $N^{i+1} v = 0$.
3. **Exact Frobenius eigenvector in the tensor square:** Because $\Phi(N^a v) = Q^{-a} \alpha (N^a v)$ and $a + b = i$ on every summand,
   $$\Phi B \Phi^T \;=\; (Q^{-i} \alpha^2) \, B \quad \Longleftrightarrow \quad (\Phi \otimes \Phi)\,\mathrm{vec}(B) \;=\; (Q^{-i} \alpha^2)\,\mathrm{vec}(B).$$

**Why this reduces $\ker(N^{j})$ to $\ker(N)$:** By induction on $j$ (if $N^{j-1} v = 0$, the induction hypothesis already gives the tighter bound $w + j - 2 \le w + j - 1$), we may assume $N^{i+1} v = 0$ and $N^i v \neq 0$ with $i = j - 1$. Passing from $\rho$ (weight $w$) to $\rho \otimes \rho$ (weight $2w$) turns $v \in \ker(N^{i+1})$ into a nonzero vector $\mathrm{vec}(B)$ killed on the nose by $N_{\otimes 2}$ (fixed by an open subgroup of inertia away from $\ell$, horizontal for $\partial$ above $\ell$ — full inertia invariance away from $\ell$ is obtained only after the separate normal-subgroup induction reduction in §1.2). Any $k = 0$ bound on weight-$2w$ representations therefore gives
$$\bigl|\sigma(Q^{-i} \alpha^2)\bigr|^2 \;\le\; Q^{2w} \quad \Longleftrightarrow \quad Q^{-2i} |\sigma(\alpha)|^4 \;\le\; Q^{2w} \quad \Longleftrightarrow \quad |\sigma(\alpha)|^2 \;\le\; Q^{w + i} \;=\; Q^{w + j - 1}!$$

---

### 1.2 Away from $\ell$: tracing `exists_weight_le` $\leftarrow$ `Setting.upper` $\leftarrow$ `Local.eigenvalueBound`

In `AwayFromEll.lean:60-91`, the weight–monodromy upper bound is **not** a black-box axiom; it calls `Local.Monodromy.Setting.upper` ([`Monodromy/Purity.lean:58-76`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Purity.lean#L58-L76)), instantiated with `Local.eigenvalueBound` ([`Local/Transport/Eigenvalue.lean:9-23`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Eigenvalue.lean#L9-L23)).

#### Exact quantifiers

- **Caller (`AwayFromEll.lean:60-64`):** Fix a number field $F$, prime $\ell$, weight $w \in \mathbb{N}$, continuous $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$, finite place $v$ with $v.\mathrm{residueChar} \neq \ell$, $\sigma : \overline{\mathbb{Q}}_\ell \simeq+* \mathbb{C}$, and attached Grothendieck WD representation $V$. Assuming **`ar : IsArithmetic bad (galois F) w (extendedTrace ρ)`** (purity and integrality of Frobenius traces at cofinitely many unramified primes — **no CM assumption here!**):
  $$\exists g \in W_v,\quad \deg g < 0 \;\land\; \forall k \in \mathbb{N},\; \forall \alpha \in \overline{\mathbb{Q}}_\ell,\; \forall y \in \overline{\mathbb{Q}}_\ell^r,\quad y \neq 0 \;\to\; V.\rho(g) y = \alpha y \;\to\; V.N^{k+1} y = 0 \;\to\; |\sigma(\alpha)|^2 \le (q_v^{-\deg g})^{w + k}.$$
  *(Concretely, `AwayFromEll.lean:67-70` picks $g = \Phi^{-1}$ with $\deg g = -1$ and $q_v = p_v^{f_v}$, so $q_v^{-\deg g} = q_v$.)*
- **Core theorem (`Setting.upper`, [`Monodromy/Purity.lean:58-76`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Purity.lean#L58-L76)):** For any open embedding $i : A \hookrightarrow G_{\mathbb{Q}}$, $f \neq 0$, arithmetic representation $\rho : A \to^* M_n(\overline{\mathbb{Q}}_\ell)$ of weight $w$, element $\sigma \in A$ with $i(\sigma)$ raising $\mathfrak{Q}$ to $q^f$ (arithmetic Frobenius), and `IsMonodromy` operator $N$, for every $j \in \mathbb{N}$, $v \neq 0$ with $\rho(\sigma^{-1}) v = \alpha v$ and $N^j v = 0$, and every field embedding $e : \overline{\mathbb{Q}}_\ell \to \mathbb{C}$:
  $$|e(\alpha)|^2 \;\le\; (q^f)^{w + j - 1}.$$
  *(Dualizing via `ar.dual` + `IsTate` gives the matching lower bound $|e(\alpha)|^2 \ge (q^f)^{w - j + 1}$ in `Setting.hasBounds`, [`Monodromy/Purity.lean:78-105`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Purity.lean#L78-L105).)*

#### Proof chain (separating proved steps from the imported core)

1. **Deligne reduction to a vector fixed by an open subgroup of inertia in $\rho \otimes \rho$ (`Setting.upper`, [`Purity.lean:61-76`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Purity.lean#L61-L76)):** Apply `Shifts.exists_square` to get $B \neq 0$ with $B N^T = -N B$ and $\rho(\sigma^{-1}) B \rho(\sigma^{-1})^T = (q^f)^{-j} \alpha^2 B$. On small inertia elements $a \in I_{\mathfrak{Q}}$ where $\rho(a) = \exp(c N)$ (`hN.eventually`), `semiconjBy_exp` translates $B N^T = -N B$ into
   $$\rho(a)\, B\, \rho(a)^T \;=\; \exp(c N)\, B\, \exp(c N)^T \;=\; \exp(c N)\, \exp(-c N)\, B \;=\; B.$$
   Hence $\mathrm{vec}(B)$ is **fixed by an open subgroup of inertia $I_{\mathfrak{Q}}$** inside the arithmetic weight-$2w$ representation `square ρ` (`ar.square`) — not yet by all of $I_{\mathfrak{Q}}$ until the next step.
2. **Reduction to an irreducible $G_{\mathbb{Q}}$-representation at degree $1$ (`Setting.isSmall` $\leftarrow$ `of_normal` $\leftarrow$ `of_degree` $\leftarrow$ `of_representation`, [`Monodromy/Induction.lean:47-140`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Induction.lean#L47-L140)):**
   - Pass to an open normal subgroup $U \trianglelefteq G_{\mathbb{Q}}$ on which inertia fixes $\mathrm{vec}(B)$ identically, and induce (`of_normal`, lines 94–140) from $U$ to $G_{\mathbb{Q}}$ using an explicitly supported function $F(u \iota) = \rho(u) v$ on $U \cdot I_{\mathfrak{Q}}$ (zero outside $U \cdot I_{\mathfrak{Q}}$), preserving `IsArithmetic bad ⊤ (2w)`.
   - Extract a degree-$1$ eigenvector $\beta$ with $\beta^f = \alpha'$ (`of_degree`, lines 73–92) and apply `isSmall_pow` (`IsSmall (a^m) (α^m) ↔ IsSmall a α`, lines 16–18).
   - Devissage (`of_representation`, lines 47–71) by strong induction on $\dim V$: if $V$ is reducible with invariant subspace $W$, pass to $W$ if $v \in W$ or to $V/W$ if $v \notin W$, preserving `IsArithmetic` via `IsArithmetic.of_isSummand`.
3. **Imported base bound (`Local.eigenvalueBound`, [`Local/Transport/Eigenvalue.lean:9-23`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Eigenvalue.lean#L9-L23)):** For an irreducible continuous arithmetic representation $R : G_{\mathbb{Q}} \to \mathrm{GL}_d(\overline{\mathbb{Q}}_\ell)$ of weight $W$, any $I_{\mathfrak{Q}}$-fixed eigenvector of a degree-$1$ Frobenius lift $\varphi$ has eigenvalue $\alpha$ satisfying `IsSmall (q^W) α` (integral over $\mathbb{Z}$ and $|e(\alpha)|^2 \le q^W$ for all $e : \overline{\mathbb{Q}}_\ell \to \mathbb{C}$). In `Eigenvalue.lean:10-23`, this invokes the global Galois-tower / far-box integral-form theorem (`exists_galoisTower`, `form.nonempty_farBoxes`, `Z.exists_integer`), which is the **first hard imported theorem** on the away-from-$\ell$ side.

**Where CM twists enter (and where they do NOT):** The weight bound `exists_weight_le` itself uses **only** `IsArithmetic` (purity + integrality of Frobenius traces at good places) and Grothendieck monodromy — **no CM field or Hecke twist enters the bound**. CM fields and algebraic Hecke twists enter strictly in the **other two** inputs to `isParameterOf_of_bound`:
- `parameterTrace_eq_away_from_ell_of_cm` ([`AwayFromEll.lean:95-108`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/AwayFromEll.lean#L95-L108)) uses `h.parameterTrace_eq_of_twists_cm hF` + `trace_eq_of_belongs` to match traces on $\deg g < 0$;
- `(h.tempered hF).1 v` supplies Ramanujan temperedness of $\pi_v$ over CM / totally real fields.

---

### 1.3 Above $\ell$: tracing `hM.exists_block` $\leftarrow$ `PeriodBasis.norm_sq_le` $\leftarrow$ `IsAdmissible.isBounded`

At a place $v \mid \ell$ (`v.residueChar = ℓ`), `PlacesOverEll/Main.lean:56` calls `IsExtended.exists_block` ([`PlacesOverEll/Block.lean:14-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L14-L57)), which reduces to `PeriodBasis.norm_sq_le` ([`AtEll/Purity.lean:116-129`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/Purity.lean#L116-L129)) and `IsAdmissible.isBounded` ([`AtEll/EigenvalueBound.lean:115-129`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L115-L129)).

#### Exact quantifiers

- **`IsExtended.exists_block` ([`PlacesOverEll/Block.lean:14-20`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L14-L20)):** Given `hM : IsExtended H M` (extending $\rho$ from $H = G_F$ to $G_{\mathbb{Q}}$ by $0$), `isOpen`, `Gal v.k ≤ H`, **geometric/de Rham input** `a : AtEll.IsAdmissible hM.induced` (obtained from `DeRham.Kummer.CoefficientsIn ⊤ ρ` in [`PlacesOverEll/Main.lean:47-49`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Main.lean#L47-L49)), **arithmetic input** `ar : IsArithmetic bad ⊤ w (tr hM.induced)`, Fontaine WD rep `h : IsFontaine v M V`, and `carries : 𝔓.ideal = x • v.P` with `p = ℓ`:
  $$\exists (E : \mathrm{AtEll.Embedding}\ \ell\ \mathfrak{P})\; (F : \mathrm{Frame}(\mathrm{hM.induced} \circ \mathrm{restrict}\ E.e)),$$
  such that **for all** $g \in W_v$, $j > 0$, $\varphi \in \mathfrak{P}.\mathrm{group}$ with `HasDegree j φ` and $x^{-1} \varphi x = g$:
  1. `partialTrace F (projector x) j (E.lift φ) = (V.ρ g).trace`, **and**
  2. $\forall \sigma : \overline{\mathbb{Q}}_\ell \to \mathbb{C},\; \forall k \in \mathbb{N},\; \forall \alpha,\; \forall y \neq 0,\quad V.\rho(g) y = \alpha y \;\to\; V.N^{k+1} y = 0 \;\to\; |\sigma(\alpha)|^2 \le (\ell^j)^{w + k}$.

#### Proof chain (separating proved steps from the imported core)

1. **Pullback to a $G_{\mathbb{Q}}$-period basis (`Block.lean:21-57`):** From `exists_isPeriodsOf h`, pick an embedding $e$ and period matrix $A$ for $V$; twist $e$ by $x^{-1}$ to get $E$, pick a `Frame F` and `PeriodBasis B` of the induced $G_{\mathbb{Q}}$-representation `hM.induced` (`a.nonempty_frame`, `F.nonempty_basis`), and form the coordinate matrix $K := B.\mathrm{coords}(\mathrm{up}(\mathrm{into}\ H\ M\ x) \cdot A)$.
   - `zero` ([lines 31–35](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L31-L35)) proves $K$ is **injective** (`h.free` + `onto * into = 1`);
   - `power` ([lines 36–41](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L36-L41)) proves $B.N^k \cdot K = K \cdot V.N^k$;
   - `action` ([lines 46–49](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L46-L49)) proves $B.\mathrm{mat}\ j\ (E.\mathrm{lift}\ \varphi) \cdot K = K \cdot V.\rho(g)$.
   - Therefore any nonzero eigenvector $y \in \ker(V.N^{k+1})$ pushes forward to a nonzero eigenvector $K y \in \ker(B.N^{k+1})$ for $B.\mathrm{mat}\ j\ (E.\mathrm{lift}\ \varphi)$ with the **same** eigenvalue $\alpha$, reducing directly to `B.norm_sq_le` ([line 53](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L53))!
2. **Deligne tensor square + Leibniz flatness (`PeriodBasis.norm_sq_le` & `isBounded_square`, [`AtEll/Purity.lean:94-129`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/Purity.lean#L94-L129)):**
   - Apply the **exact same** `Shifts.exists_square` to `(B.mat j g, B.N)` (using `B.shifts_inv`, $Q = \ell^j$) to obtain $X \neq 0$ with $X B.N^T = -B.N X$ and $B.\mathrm{mat}\ j\ g \cdot X \cdot (B.\mathrm{mat}\ j\ g)^T = (\ell^j)^{-i} \alpha^2 X$.
   - Form the stacked period matrix $Z := \mathrm{stack}(B.A \cdot \mathrm{up}(X) \cdot B.A^T)$ for $\rho \otimes \rho$ (`h.kron h`, `ar.mul ar` of weight $2w$). By the Leibniz rule on the monodromy derivation `der ℓ` (`leibniz`, line 17; `isBounded_square`, lines 108–111),
     $$\partial(B.A \cdot X \cdot B.A^T) \;=\; B.A \cdot (B.N \cdot X + X \cdot B.N^T) \cdot B.A^T \;=\; 0!$$
     Thus $Z$ is **horizontal / flat** (`flat : Z.map (der ℓ) = 0`, removing the $\log$ / $B_{\mathrm{st}}$ dependence completely!), fixed near $1$ by $G_{\mathbb{Q}_\ell}$ (`fixes`), and a Frobenius eigenvector with eigenvalue $(\ell^j)^{-i} \alpha^2$.
3. **Passage to $B_{\max}$ and the imported eigenperiod bound (`AtEll/EigenvalueBound.lean:36-129`):**
   - `IsAdmissible.isBounded` ([lines 115–129](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L115-L129)) takes a power $g^i$ landing in the open stabilizer subgroup so `Fixes` turns the twisted action into a pure `weil (j*i) 1` eigenvector, then untwists via `Bound.of_pow` (lines 98–111).
   - `Bound.of_frobenius` ([lines 60–96](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L60-L96)) multiplies $Z$ by $t^N$ (`tt ℓ ^ N`) to land in `entire ℓ` (using `flat`), applies `readMax l` to project into $B_{\max}$, and dualizes by weight $w$ (`h.dual.twist w`, `ar.dual`).
   - `Bound.of_form` ([lines 36–58](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L36-L58)) replaces the open normal stabilizer $H \trianglelefteq G_{\mathbb{Q}}$ by `kron (perm ℓ H) ρ` (still arithmetic of weight $W$, `isArithmetic_kron`) and invokes **`Periods.exists_isFrobeniusEigenperiod`** + **`period.isBounded`** (`Local/Periods/FrobeniusBound.lean`), the **first hard imported theorem** on the above-$\ell$ side.

**Where geometric, arithmetic, and CM inputs enter above $\ell$:**
- **Geometric (de Rham) input (`DeRham.Kummer.CoefficientsIn ⊤ ρ` $\to$ `AtEll.IsAdmissible hM.induced`):** constructs Fontaine's $V$, the `PeriodBasis B`, and feeds `mem_deRhamAlgClosure` into `period.isBounded`.
- **Arithmetic input (`IsArithmetic bad ⊤ w (tr hM.induced)`):** powers `ar.mul ar`, `ar.dual`, and `isArithmetic_kron` inside `period.isBounded`.
- **CM twists (`PlacesOverEll/Main.lean:59-62`):** again do **not** enter the weight bound itself; they enter only in the companion trace identity (`h.parameterTrace_eq_of_twists_cm hF` + `hM.trace_twist`) and temperedness `(h.tempered hF).1 v`!

---

### 1.4 One complete rank-two segment proof: from negative-degree traces to `isParameterOf_of_bound`

**Source:** [`CMFields/FinitePlaces/Pure.lean:14-146`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L14-L146).

Follow a rank-$2$, weight-$w$ Weil–Deligne representation $V$ (`r = 2`, say $w = 1$) whose attached unitary cuspidal component at $v$ is **unitary Steinberg** $\varphi = \mathrm{Sp}_2(1)$ (one Zelevinsky segment of length $2$, center $0$, Frobenius eigenvalues $\{q^{1/2}, q^{-1/2}\}$, tempered!). Suppose we are given the two hypotheses of `isParameterOf_of_bound` ([`Pure.lean:135-146`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L135-L146)):
- **(H1) Negative-degree traces:** $\forall g \in W_v,\; \deg g < 0 \implies \mathrm{chP}(\varphi)(g) = \sigma(\mathrm{tr}\,V.\rho(g)) \cdot \mathrm{nrm}(w/2)(g)$, i.e., for geometric Frobenius $\Phi^m$ ($m \ge 1$, $\deg(\Phi^m) = -m$):
  $$q^{m/2} + q^{-m/2} \;=\; \sigma(\mathrm{tr}\,V.\rho(\Phi^m)) \cdot q^{-m w / 2} \quad \Longleftrightarrow \quad \sigma(\mathrm{tr}\,V.\rho(\Phi^m)) \;=\; q^{m(w+1)/2} + q^{m(w-1)/2}.$$
- **(H2) Local weight bound (from §1.2 or §1.3):** $\exists g \in W_v$ with $\deg g < 0$ such that $\forall k \in \mathbb{N},\; \forall y \in \ker(V.N^{k+1}) \setminus \{0\}$, $V.\rho(g) y = \alpha y \implies |\sigma(\alpha)|^2 \le (q^{-\deg g})^{w + k}$.

Here is the exact five-step deduction in `Pure.lean`:

1. **Extend traces from $\deg g < 0$ to all $g \in W_v$ (`parameterTrace_eq_of_deg_neg`, [lines 24–35](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L24-L35)):** Let $S_{<0} := \{h \in W_v : \deg h < 0\}$. For any $g \in W_v$, pick $f = \Phi^{|\deg g| + 1}$, so $f \cdot S_{<0} \subseteq S_{<0}$ and $f \cdot g \in S_{<0}$. On the finite-dimensional $\mathbb{C}$-span $L := \mathrm{span}((\rho_{\varphi} \times \rho_V)(S_{<0}))$, left-multiplication by the invertible element $(\rho_\varphi \times \rho_V)(f)$ maps $L$ injectively into $L$, hence surjectively onto $L$ (`mem_span_image`, lines 14–22). Thus $(\rho_\varphi \times \rho_V)(g) \in L$, so trace equality extends to **all** $g \in W_v$ (including inertia!).
2. **Determine supercuspidal support (`shift_par_eq`, [lines 119–121](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L119-L121)):** By `LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq`, equality of $W_v$-traces forces equality of **supercuspidal supports**:
   $$\mathrm{sup}\bigl(\mathrm{shift}(w/2)(V.\mathrm{par})\bigr) \;=\; \mathrm{sup}(\varphi) \;=\; \bigl\{(\mathbf{1},\; +1/2),\; (\mathbf{1},\; -1/2)\bigr\}.$$
   For a $2$-dimensional parameter with this support, there are **exactly two** combinatorial candidates for $\psi := \mathrm{shift}(w/2)(V.\mathrm{par})$:
   - *Candidate A (Steinberg, $N \neq 0$):* one segment of length $2$ ($j = 1$), center $a_2 = 0$;
   - *Candidate B (zero monodromy, $N = 0$):* two segments of length $1$ ($j = 0$), centers $a_2 = +1/2$ and $a_2 = -1/2$.
3. **Locate an actual eigenvector in $\ker(N^{j+1})$ for every segment (`exists_eigenvector`, [lines 77–99](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L77-L99)):** For each primitive piece $c = (\tau, c_2) \in \mathrm{dec}(V.\mathrm{prim}\ j)$ (a segment of length $j + 1$, whose center in $\mathrm{shift}(w/2)(V.\mathrm{par})$ is $c_2 - j/2 + w/2$), `trace_ker_succ` ([lines 57–61](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L57-L61)) expresses $\mathrm{tr}(V.\rho(g^k) \mid \ker N^{j+1})$ via $\ker N^j$, $\ker N^{j+1} \cap \mathrm{im}\,N$, and $\nu^{-j} \cdot V.\mathrm{prim}\ j$. Power-sum equality (`Linear.eq_of_powerSums`) + `exists_large` (lines 65–75) produces an actual nonzero $y \in \ker(V.N^{j+1})$ with $V.\rho(g) y = \alpha y$ and $|\sigma(\alpha)| \ge |\mathrm{nrm}(-j + c_2)(g)| = (q^{-\deg g})^{j - c_2}$.
4. **Apply (H2) to kill Candidate B (`shift_par_eq`, [lines 128–133](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L128-L133)):** Combining $|\sigma(\alpha)|^2 \ge (q^{-\deg g})^{2(j - c_2)}$ with (H2) $|\sigma(\alpha)|^2 \le (q^{-\deg g})^{w + j}$ gives
   $$2(j - c_2) \;\le\; w + j \quad \Longleftrightarrow \quad c_2 - \frac{j}{2} + \frac{w}{2} \;\ge\; 0.$$
   Thus **every** segment center $a_2$ in $\psi = \mathrm{shift}(w/2)(V.\mathrm{par})$ is **non-negative**! In our rank-$2$ example, Candidate B has a segment with center $a_2 = -1/2 < 0$ (coming from the length-$1$ vector in $\ker(N^1)$ with eigenvalue $q^{(w+1)/2}$, violating $|\alpha|^2 \le q^w$), so **Candidate B is ruled out**.
5. **Temperedness + Zelevinsky rigidity (`tempered_of_sup_eq` & `sup_inj`, [lines 102–125](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L102-L125)):** Because $\varphi$ is tempered, the sum of all exponents in $\mathrm{sup}(\varphi)$ is $0$, forcing $\sum_{a \in \psi} \mathrm{len}(a) \cdot a_2 = 0$ with $\mathrm{len}(a) > 0$ and $a_2 \ge 0$; hence **every** $a_2 = 0$ ($\psi$ is tempered). By `TotallyRealFunctoriality.sup_inj`, a tempered parameter is uniquely determined by its supercuspidal support, concluding $\mathrm{shift}(w/2)(V.\mathrm{par}) = \varphi$ (Candidate A, locking in $N \neq 0$)!

---

### 1.5 Proved bounds vs. imported classical/global theorems in Part I

- **Fully proved inside the traced modules (zero black boxes):** Deligne's alternating tensor-square lemma (`Shifts.exists_square`), induction on $j$ (`Setting.upper`, `PeriodBasis.norm_sq_le`), inertia-invariance via `semiconjBy_exp`, Leibniz flatness `Z.map (der ℓ) = 0`, normal-subgroup induction & devissage (`Induction.lean`), negative-degree span extension (`parameterTrace_eq_of_deg_neg`), eigenvector extraction (`exists_eigenvector`), and nonnegativity-to-temperedness (`tempered_of_sup_eq`).
- **Imported theorems in Part I:**
  1. **Away from $\ell$ (first hard imported theorem):** `Local.eigenvalueBound` ([`Local/Transport/Eigenvalue.lean:9-23`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Eigenvalue.lean#L9-L23) $\leftarrow$ `exists_galoisTower`, `form.nonempty_farBoxes`, `Z.exists_integer`), proving the $k = 0$ bound `IsSmall (q^W) α` for irreducible arithmetic $G_{\mathbb{Q}}$-representations.
  2. **Above $\ell$ (first hard imported theorem):** `Periods.exists_isFrobeniusEigenperiod` + `period.isBounded` ([`AtEll/EigenvalueBound.lean:52-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L52-L57), sourced from `Local/Periods/FrobeniusBound.lean`), proving the $k = 0$ bound for $B_{\max}$-eigenperiods of arithmetic de Rham $G_{\mathbb{Q}}$-representations.
  3. **Classical/local inputs to `Pure.lean`:** `LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq`, `TotallyRealFunctoriality.sup_inj`, Grothendieck monodromy (`exists_isMonodromy`), Fontaine's $D_{\mathrm{pst}}$ (`exists_isPeriodsOf`, `nonempty_frame`), and CM trace/temperedness (`parameterTrace_eq_of_twists_cm`, `h.tempered`).

---

## Part II. Global Frobenius Semisimplicity (`FrobeniusSemisimplicity/`)

Part I matches the **Frobenius-semisimplified** WD parameter `V.par`. To upgrade `V.Semisimplifies ι (ψ.fin v)` (`IsoAfter ι u`, where $u$ is a unipotent matrix commuting with $V.\rho(\Phi)$) to an **exact** WD isomorphism `V.IsoAfter ι 1 (ψ.fin v)` with $u = 1$, the codebase proves `FrobeniusSemisimplicity` in [`Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity).

### 2.1 `Embeds F M` and Frobenius reciprocity (`FrobeniusReciprocity.lean`, `Main.lean`)

**Exact definition (`Embeds F M`, [`FrobeniusReciprocity.lean:21-25`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/FrobeniusReciprocity.lean#L21-L25)):** For a number field $F$ and a function $M : G_{\mathbb{Q}} \to M_r(\overline{\mathbb{Q}}_\ell)$ (extending $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ by $0$), `Embeds F M` asserts:
$$\exists (m, w, n : \mathbb{N})\; (R : G_{\mathbb{Q}} \to^* M_n(\overline{\mathbb{Q}}_\ell)),\quad \mathrm{IsSimple}\ w\ R \;\land\; \mathrm{AtEll.IsAdmissible}\ R \;\land$$
$$\forall y \in G_{\mathbb{Q}},\; \exists (J \in M_{n \times r})\; (J' \in M_{r \times n}),\quad J' J = I_r \;\land\; \forall g \in G_{\mathbb{Q}},\; y^{-1} g y \in G_F \;\to\; R(g)\, J = \chi_\ell(g)^{-m}\, J\, M(y^{-1} g y).$$
Here `IsSimple w R` ([`Defs.lean:16-19`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Defs.lean#L16-L19)) means: (i) $R$ is **absolutely irreducible** over $G_{\mathbb{Q}}$ (`Submodule.span (PadicAlgCl ℓ) (Set.range R) = ⊤`), and (ii) `∃ bad, IsArithmetic bad ⊤ w (tr R)`.

**How `embeds` constructs `Embeds F (matrixOf ρ)` from global irreducibility ([`FrobeniusReciprocity.lean:120-149`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/FrobeniusReciprocity.lean#L120-L149)):**
1. Twist $\rho$ by $\chi_\ell^{-m}$ (`CMFields.exists_isArithmetic_twist`, [`CMFields/Geometric.lean:15`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean#L15)) to an irreducible arithmetic representation $\rho'$ of weight $w \in \mathbb{N}$ over $F$, and induce $\rho'$ to `hM.induced` on $G_{\mathbb{Q}}$ (preserving `IsAdmissible` and `IsArithmetic`).
2. `exists_simple_quotient` ([lines 31–58](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/FrobeniusReciprocity.lean#L31-L58)) takes a maximal proper $G_{\mathbb{Q}}$-invariant subspace $U \subsetneq \mathrm{Ind}_{G_F}^{G_{\mathbb{Q}}}(\rho')$, yielding a nonzero surjection $\kappa$ onto an irreducible quotient $R$ (`κ * hM.induced g = R g * κ`, with `IsSummand` preserving `IsArithmetic` and right-inverse `s` preserving `IsAdmissible`).
3. **Frobenius reciprocity (`exists_leftInverse`, [lines 61–85](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/FrobeniusReciprocity.lean#L61-L85)):** Because $\rho'$ is **globally irreducible** over $G_F$, the kernel of the $G_F$-equivariant restriction map $\kappa \cdot \mathrm{into}(1)$ is either $0$ or the whole space; if it were the whole space, translating by $R(y)$ would force $\kappa = 0$, contradicting $\kappa \neq 0$. Thus $J := \kappa \cdot \mathrm{into}(y)$ is injective (admitting a left inverse $J'$ with $J' J = I_r$) for every $y \in G_{\mathbb{Q}}$!

**How `Main.lean` transfers semisimplicity from $R$ (over $\mathbb{Q}$) back to $V.\rho(g)$ (over $F$):**
- `frobeniusSemisimple_of_deg_neg` ([`Main.lean:80-87`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Main.lean#L80-L87)) reduces to $\deg g < 0$ (since $V.\rho(g^{-1}) = V.\rho(g)^{-1}$ is semisimple iff $V.\rho(g)$ is).
- **Away from $\ell$ (`Main.lean:91-116`):** `belongs.isSemisimple` proves $R(\chi)$ is semisimple; injectivity of $J$ (`IsSemisimple.of_injective`) + scalar cancellation (`of_smul`) transfers semisimplicity to $M(g) = V.\rho(g)\cdot\exp(c \cdot V.N)$. Because $\deg g < 0$ implies $q_v^{\deg g} \neq 1$, **`isSemisimple_mul_exp_iff`** (via `mul_exp_eq_conj`, [`SemisimpleMatrices.lean:45-50`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/SemisimpleMatrices.lean#L45-L50): $T \exp(c N) = \exp(\frac{c}{Q - 1} N)\, T\, \exp(-\frac{c}{Q - 1} N)$) strips $\exp(c \cdot V.N)$ to conclude `IsSemisimple (V.ρ g)` — **leaving $V.N$ completely untouched**!
- **Above $\ell$ (`Main.lean:24-66, 118-128`):** `exists_injective_coords` lifts $J$ through the period matrix $A$ of $V$ to an injective matrix $K := B.\mathrm{coords}(t^m \cdot \mathrm{up}(J) \cdot A)$ intertwining $B.\mathrm{mat}\ j\ (E.\mathrm{lift}\ \varphi) \cdot K = K \cdot ((\ell^j)^m V.\rho(g))$, and `IsSemisimple.of_injective` transfers semisimplicity directly from `B.mat` to $V.\rho(g)$.

---

### 2.2 The linear-algebraic criterion (`Criterion.lean`, `PrimitiveVectors.lean`, `JordanChevalley.lean`)

It remains to prove `BelongsTo.isSemisimple` for an irreducible arithmetic $G_{\mathbb{Q}}$-representation $R$ and its local WD representation `W` at $p$ (away from $\ell$ or above $\ell$). Write $\Phi := W.\mathrm{act}\ 1\ \varphi$ (degree-$1$ geometric Frobenius, satisfying $N \Phi = p \Phi N$) and define the **centralizer subspace** of matrices commuting with both monodromy and inertia:
$$Z \;:=\; \bigl\{x \in M_n(\overline{\mathbb{Q}}_\ell) \;:\; [x, N] = 0 \;\land\; \forall \tau \in I_p,\; [x, W.\mathrm{act}\ 0\ \tau] = 0\bigr\}.$$
Let $T : Z \to Z$ be the Frobenius-conjugation difference operator $T(x) := \Phi x \Phi^{-1} - x$ (`keeps`, [`Criterion.lean:169-171`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L169-L171)).

- **Exact meaning of `once` ([`Criterion.lean:82-84`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L82-L84)):**
  $$\forall x \in Z,\qquad T(T(x)) = 0 \;\implies\; T(x) = 0,$$
  i.e., **$\mathrm{Ad}(\Phi)$ has no nontrivial $2 \times 2$ Jordan block for eigenvalue $1$ on $Z$** ($\mathrm{im}(T|_Z) \cap \ker(T|_Z) = 0$).

Here is the exact contradiction proved in `criterion` ([`Criterion.lean:77-195`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L77-L195)):

1. **Jordan–Chevalley nilpotent part $\nu$ (`exists_nilpotent_part`, [`JordanChevalley.lean:78-128`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/JordanChevalley.lean#L78-L128)):** Write $\Phi = S \cdot u$ (semisimple $\times$ unipotent, $S u = u S$) and set $\nu := u - 1$ (nilpotent, $\nu = 0 \iff \Phi$ is semisimple). Whenever $X \Phi^j = c \cdot \Phi^j X$ ($j > 0, c \neq 0$), `intertwine_semisimple_part` + `commute_of_commute_unipotent_pow` force $[X, \nu] = 0$. This yields:
   - $[\nu, \Phi] = 0$ ($j = 1, c = 1$);
   - $[\nu, N] = 0$ ($j = 1, c = p$, from $N \Phi = p \Phi N$);
   - $[\nu, W.\mathrm{act}\ 0\ \tau] = 0$ for **all** $\tau \in I_p$ (`νI`, [`Criterion.lean:126-143`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L126-L143), using an open normal subgroup $O$ where inertia acts by $\exp(c N)$ and conjugating by $\Phi^{[G:O]}$).
2. **Constructing the endomorphism $z$ with $\mathrm{tr}(\nu z) \neq 0$ (`exists_commute_trace_ne_zero`, [`PrimitiveVectors.lean:51-141`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L51-L141)):** Suppose for contradiction that $\nu \neq 0$.
   - `BelongsTo.isPure` ([`LocalCriterion.lean:45-54`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/LocalCriterion.lean#L45-L54)) supplies weight–monodromy purity `WeightMonodromy₂.IsPure Φ N p w`: $V = \bigoplus_l W_{w+l}$ and $N^j : W_{w+j} \xrightarrow{\sim} W_{w-j}$ is an isomorphism for every $j \ge 0$.
   - `exists_top_weight` ([lines 51–78](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L51-L78)) chooses the **maximal** $j \in \mathbb{N}$ such that $\nu(W_{w+j}) \neq 0$ (so $\nu(W_{w+j+2}) = 0$).
   - `exists_primitive` ([lines 80–103](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L80-L103)) picks $v_0 \in W_{w+j}$ with $\nu v_0 \neq 0$, solves $N^{j+2} y = N^{j+1} v_0$ with $y \in W_{w+j+2}$, and sets $v := v_0 - N y$. Then **$N^{j+1} v = 0$**, $\nu v = \nu v_0 \neq 0$, and **$N^j \nu v \notin \mathrm{im}(N^{j+1})$**!
   - Choose a linear functional $g \in (\overline{\mathbb{Q}}_\ell^n)^*$ vanishing on $\mathrm{im}(N^{j+1})$ ($g^T N^{j+1} = 0$) with $g \cdot (N^j \nu v) \neq 0$, set the rank-$1$ matrix $P := v g^T$ (so $N^{j+1} P = P N^{j+1} = 0$), and define the **constructed endomorphism**:
     $$z \;:=\; \sum_{i = 0}^{j} N^i P N^{j - i}.$$
   - By `commute_sum` ([lines 106–115](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L106-L115)) and `trace_mul_sum` ([lines 116–122](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L116-L122)): **$[z, N] = 0$** (telescoping sum) and
     $$\mathrm{tr}(\nu z) \;=\; (j + 1)\,\mathrm{tr}(N^j \nu P) \;=\; (j + 1)\bigl(g \cdot N^j \nu v\bigr) \;\neq\; 0.$$
3. **Inertia averaging into $Z$ (`exists_average`, [`Criterion.lean:28-60, 152-182`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L28-L60)):** Because $[z, N] = 0$, $z$ already commutes with the finite-index open subgroup $O \cap I_p$ (where inertia acts by $\exp(c N)$). Summing its finite inertia-conjugacy orbit $S$ gives $x_{\mathrm{avg}} := \sum_{x \in S} x \in Z$. Since $[\nu, \rho(\tau)] = 0$, cyclicity of trace preserves every term:
   $$\mathrm{tr}(\nu x_{\mathrm{avg}}) \;=\; |S| \cdot \mathrm{tr}(\nu z) \;\neq\; 0.$$
4. **Why `once` forces $\mathrm{tr}(\nu x_{\mathrm{avg}}) = 0$ (`trace_mul_eq_zero`, [`JordanChevalley.lean:130-156`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/JordanChevalley.lean#L130-L156)):** On the finite-dimensional space $Z$, `once` says $\mathrm{im}(T|_Z) \cap \ker(T|_Z) = 0$, so rank–nullity gives **$Z = \mathrm{im}(T|_Z) \oplus \ker(T|_Z)$**. Write $x_{\mathrm{avg}} = (\Phi y \Phi^{-1} - y) + z_0$ with $[z_0, \Phi] = 0$. Then:
   - $\mathrm{tr}(\nu(\Phi y \Phi^{-1} - y)) = 0$ (because $[\nu, \Phi] = 0$ and trace is cyclic);
   - $\mathrm{tr}(\nu z_0) = 0$ (because $[z_0, \Phi] = 0 \implies [z_0, \nu] = 0$, so $\nu z_0$ is nilpotent!).
   Hence $\mathrm{tr}(\nu x_{\mathrm{avg}}) = 0$, contradiction! Thus $\nu = 0$, so $\Phi$ is semisimple — and `Criterion.lean:183-194` extends semisimplicity to every positive-degree $\chi$ using `mul_exp_eq_conj` and `IsSemisimple.of_pow`!

---

### 2.3 Why global irreducibility proves `once` — without eliminating $N$

**Source:** [`OverRationals.lean:17-68`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/OverRationals.lean#L17-L68), [`Chevalley.lean:51-156`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Chevalley.lean#L51-L156), and [`CentralEigenvalue.lean:16-93`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/CentralEigenvalue.lean#L16-L93).

1. **Chevalley decomposition of $\mathrm{End}(R)(w)$ (`Chevalley.lean:100-156`, `Defs.lean:46-57`):** Because $R : G_{\mathbb{Q}} \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ is **globally irreducible** (`IsSimple w R`), Chevalley's theorem (`Science.ChevalleyTensorSemisimple.Semisimple.tprod`, via `semisimple_kron`) certifies that the twisted adjoint representation
   $$\mathrm{End}(R)(w) \;\cong\; R \otimes \bigl(R^\vee \otimes \chi_\ell^{-w}\bigr) \qquad (\text{weight } 2w)$$
   is **globally semisimple**, decomposing (`Decomposition w R`) into finitely many **globally irreducible** weight-$2w$ arithmetic representations $D.\mathrm{rep}(i)$ (`IsSimple (2 * w) (D.rep i)`) with projections $D.\mathrm{proj}(i)$ and inclusions $D.\mathrm{incl}(i)$ summing to $1$.
2. **Translating `once` into a central-eigenvalue Jordan block (`OverRationals.lean:55-68`):** Under `IsEndMaps` ($y_i(x) := D.\mathrm{proj}(i)\,\mathrm{vec}(x^T)$), any $x \in Z$ maps to an inertia-and-$N$-invariant vector $y_i(x)$ in each summand $V_i$ (`maps.invariant`), and Frobenius acts by
   $$\bigl(V_i.\mathrm{act}\ 1\ \varphi - p^w I\bigr)\, y_i(x) \;=\; p^w \cdot y_i\bigl(\Phi x \Phi^{-1} - x\bigr).$$
   Thus $T^2(x) = 0$ translates directly into $(V_i.\mathrm{act}\ 1\ \varphi - p^w I)^2\, y_i(x) = 0$!
3. **Eliminating nontrivial Jordan blocks at the central eigenvalue (`BelongsTo.mulVec_eq_zero`, [`CentralEigenvalue.lean:59-93`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/CentralEigenvalue.lean#L59-L93)):** Suppose $(V_i.\mathrm{act}\ 1\ \varphi - p^w I)\, y_i(x) \neq 0$.
   - `exists_isBlock_of_sq` ([lines 16–55](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/CentralEigenvalue.lean#L16-L55)) produces a $d$-dimensional $\Phi$-invariant subspace $X \subseteq \ker(V_i.N) \cap V_i^{I_p}$ of dimension $d \ge \mu$ (where $\mu$ is the multiplicity of the central eigenvalue $1$ in the global parameter $P$ attached to $D.\mathrm{rep}(i)$) on which $\Phi - p^w I$ is nilpotent and **nonzero** (`IsBlock`).
   - **`isStrict_away` / `isStrict_above`** ([`StrictInequalityAwayFromEll.lean:15-55`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/StrictInequalityAwayFromEll.lean#L15-L55), [`StrictInequalityAtEll.lean:18-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/StrictInequalityAtEll.lean#L18-L57)) show that a nontrivial Jordan block on a $d$-dimensional invariant subspace forces the complex local eigenspace in the Galois tower $T$ to have dimension **strictly greater than $d$** (`∀ᵐ v, T.prime v = p → d < finrank ℂ (localEigenspace ...)`), contradicting the global tower multiplicity upper bound `T.le_count` ($d + 1 \le \mu \le d$)!
   - Hence $(V_i.\mathrm{act}\ 1\ \varphi - p^w I)\, y_i(x) = 0$ for every $i$, and `maps.injective` concludes $T(x) = 0$, proving `once`!

**Why this kills the Frobenius unipotent factor $u$ WITHOUT killing WD monodromy $N$:**
- $N$ and $\nu = u - 1$ act with **different Frobenius weights**: $N \Phi = p \Phi N$ shifts Frobenius weights by $-2$ (mapping $W_{w+j} \to W_{w+j-2}$), whereas $\nu$ commutes with $\Phi$ (weight shift $0$, acting *inside* each $W_{w+j}$).
- The entire contradiction lives on the weight-$0$ adjoint space $\ker(\mathrm{ad}\,N) \cap \mathrm{End}^{I_p}$: `IsPure` actively **relies on $N$** to build the primitive vector $v$ and the $N$-commuting endomorphism $z = \sum_{i=0}^j N^i P N^{j-i}$, and `mul_exp_eq_conj` shows that multiplying a semisimple $\Phi$ by $\exp(c N)$ conjugates $\Phi$ without creating a Frobenius unipotent part (because $p^j \neq 1$).

### 2.4 Extension by direct sum to globally semisimple input

**Source:** [`IsobaricReciprocity/Assembly.lean:28-35, 114-116`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean#L28-L35) and [`IsobaricReciprocity/BrauerNesbitt.lean:164`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/BrauerNesbitt.lean#L164).

Given globally semisimple geometric $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$:
1. `St_decompose` (`dec`) splits $\rho \cong \bigoplus_{j=1}^k \rho_j$ into irreducible summands, each geometric (`geo`).
2. At any finite place $v$, `exists_split` ([`Assembly.lean:28-35`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean#L28-L35)) splits the attached WD representation $V$ as a direct sum $V \cong \bigoplus_{j=1}^k V_j$ (reusing the same splitting `D` away from $\ell$ via `St_away`, and using exactness of Fontaine's $D_{\mathrm{pst}}$ above $\ell$ via `St_above`).
3. `FrobeniusSemisimplicity` (`one`) proves `V_j.IsFrobeniusSemisimple` on every irreducible summand $\rho_j$.
4. `frobeniusSemisimpleDirectSum_holds` ([`BrauerNesbitt.lean:164`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/BrauerNesbitt.lean#L164): a block-diagonal direct sum of semisimple operators is semisimple) concludes `V.IsFrobeniusSemisimple` for $\rho$!

---

## Part III. Two Contrasting Local Examples, Proof Diagram, Source Map, and First Unexplained Hard Theorems

### 3.1 Contrasting Example 1 — Same Weil trace, different monodromy $N$

Fix $v \nmid \ell$, residue cardinality $q$, geometric Frobenius $\Phi$ ($\deg \Phi = -1$), and weight $w = 1$. Compare two Frobenius-semisimple $2$-dimensional WD representations with identical Weil action $V.\rho(\Phi) = \mathrm{diag}(q, 1)$, $V.\rho|_{I_v} = I_2$:
$$V_{\mathrm{St}}.\,N = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} \neq 0 \qquad \text{vs.} \qquad V_{\mathrm{ss}}.\,N = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix}.$$
(With proper normalization: unshifted $V_{\mathrm{St}}$ matches the **$L$-algebraic** Steinberg family $P_{\mathrm{St}} = \mathrm{St}_2 \otimes |\det|^{-1/2}$ with eigenvalues $\{q, 1\}$ via `V_St.IsoAfter ι 1 ψ_St,v`, while the twisted WD rep $V_{\mathrm{St}} \otimes |\cdot|^{1/2}$ has eigenvalues $\{q^{1/2}, q^{-1/2}\}$ matching **unitary** Steinberg $\varphi_{\mathrm{St}} = \mathrm{Sp}_2(1)$ via `shift (1/2) V_St.par = φ_St`.)

- **Hypotheses that DO NOT rule out $V_{\mathrm{ss}}$:** cofinite good-prime matching (`Matching`), exact trace equality on all of $W_v$ (`parameterTrace_eq_of_deg_neg`, since $\mathrm{tr}\,V_{\mathrm{St}}.\rho = \mathrm{tr}\,V_{\mathrm{ss}}.\rho$), supercuspidal-support equality, and Frobenius semisimplicity (both $V_{\mathrm{St}}$ and $V_{\mathrm{ss}}$ are Frobenius-semisimple!).
- **Hypotheses that DO rule out $V_{\mathrm{ss}}$:** the **local weight–monodromy upper bound** (`Setting.upper` / `PeriodBasis.norm_sq_le`) together with **temperedness** of $\varphi_{\mathrm{St}}$ in `isParameterOf_of_bound`: on $V_{\mathrm{ss}}$, $e_1 \in \ker(N^1)$ already has eigenvalue $q$, violating the $k = 0$ bound $|q|^2 \le q^{1+0}$ (giving shifted center $-1/2 < 0$).

### 3.2 Contrasting Example 2 (Local Control) — Same Frobenius-semisimplified WD object, nontrivial Frobenius unipotent factor $u \neq 1$

> **Scope note:** This is a **strictly local control** on Weil–Deligne representations of $W_{F_v}$; it does not construct a global geometric Galois representation with this local behavior.

Fix weight $w = 0$ (or any even $w$, scaling $\Phi$ by $q^{w/2}$), $v \nmid \ell$, and compare two $2$-dimensional unramified-inertia ($V.\rho|_{I_v} = I_2$, $N = 0$) local WD representations with **identical Frobenius-semisimplification** $V^{\mathrm{ss}}$ ($\Phi^{\mathrm{ss}} = I_2$, $N = 0$):
$$V_{\mathrm{unip}}.\,\rho(\Phi) \;=\; \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \;=\; I_2 \cdot u \quad \bigl(u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \neq I_2,\; \nu = u - I_2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}\bigr) \qquad \text{vs.} \qquad V_{\mathrm{ss}}.\,\rho(\Phi) \;=\; I_2 \quad (u = I_2).$$
*(Equivalently, tensoring both with Steinberg $V_{\mathrm{St}}$ gives a $4$-dimensional local control with **$N = I_2 \otimes N_{\mathrm{St}} \neq 0$** where $u \otimes I_2$ commutes with $N$ and both share the exact same `par` and same $N$!)*

Check the exact objects from Part II on $V_{\mathrm{unip}}$:
- **Both local representations have identical `par`, identical $N$, identical $W_v$-traces, AND both satisfy `WeightMonodromy₂.IsPure`!** (Crucial check: `weightPart` uses **generalized** eigenspaces `maxGenEigenspace`, so $W_0(V_{\mathrm{unip}}) = \overline{\mathbb{Q}}_\ell^2$ and $N^0 = \mathrm{id}$ is an isomorphism!)
- **What `PrimitiveVectors` + `once` detect on $V_{\mathrm{unip}}$:** Take $j = 0$, $v = e_2$ ($\nu e_2 = e_1 \neq 0$), $g = e_1^T$, giving $z = v g^T = e_{21} = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} \in Z$ with $\mathrm{tr}(\nu z) = 1 \neq 0$. Meanwhile, on $x = e_{11} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \in Z$:
  $$T(e_{11}) \;=\; \Phi e_{11} \Phi^{-1} - e_{11} \;=\; \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix} = -e_{12} \;\neq\; 0, \qquad T^2(e_{11}) \;=\; T(-e_{12}) \;=\; 0,$$
  exhibiting an explicit local violation of `once`!
- **Local hypotheses that DO NOT rule out $V_{\mathrm{unip}}$:** cofinite `Matching`, `IsParameterOf` / `V.par` equality, `V.Semisimplifies` (`IsoAfter ι u`), and local `WeightMonodromy₂.IsPure` — none of these local conditions alone forbids $u \neq I_2$.
- **Global hypothesis that DOES rule out $V_{\mathrm{unip}}$ in the Lean proof:** **global semisimplicity** of the geometric representation $\rho$ (reducing to irreducible summands via `Assembly.lean`), which supplies `Embeds F M` + Chevalley decomposition of $\mathrm{End}(R)(w)$ + `CentralEigenvalue.mulVec_eq_zero` (`once`), forcing $u = I_2$ (`V.IsoAfter ι 1 U`). (Whether a non-semisimple global geometric representation can realize $V_{\mathrm{unip}}$ at some place is not settled by this local control — in Lean, `Place.IsCompatible.pure` proves only `V.Semisimplifies`, not `u = 1`, without semisimplicity.)

---

### 3.3 Compact proof diagram

```text
  PART I: WEIGHT-MONODROMY BOUND ON ker(N^(j+1)) & MONODROMY RECOVERY
  ────────────────────────────────────────────────────────────────────
  Away from ℓ (AwayFromEll.lean)             Above ℓ (PlacesOverEll/Block.lean)
   IsArithmetic + Grothendieck                IsArithmetic + IsAdmissible + Fontaine D_pst
        │                                          │  K = B.coords(up(into) * A)
        ▼                                          ▼
   Setting.upper (Monodromy/Purity.lean)      PeriodBasis.norm_sq_le (AtEll/Purity.lean)
        │  Shifts.exists_square (Deligne.lean: B = ∑ (-1)^a (N^a v)(N^b v)^T)
        ├─► B N^T = -N B ⇒ open subgrp of I_q      ├─► B N^T = -N B ⇒ Leibniz flat (der ℓ = 0)
        ▼                                          ▼
   Induction.lean (normal → deg 1 → irred)    AtEll/EigenvalueBound.lean (t^N → readMax → B_max)
        ▼                                          ▼
   [HARD IMPORT I-A] Local.eigenvalueBound    [HARD IMPORT I-B] Periods.exists_isFrobeniusEigenperiod
        └───────────────────────┬──────────────────┘
                                ▼  |σ(α)|² ≤ (q^(-deg g))^(w + k) on ker(V.N^(k+1))
             Pure.lean: isParameterOf_of_bound (+ CM deg<0 traces + tempered φ)
               └─► deg<0 traces ⇒ sup eq; upper bound ⇒ centers ≥ 0; tempered ⇒ centers = 0
                   ⇒ sup_inj locks in exact Zelevinsky segments = Jordan blocks of N!

  PART II: GLOBAL FROBENIUS SEMISIMPLICITY (u = 1 WITHOUT KILLING N)
  ──────────────────────────────────────────────────────────────────
  Globally semisimple geometric ρ  ──(Assembly.lean: St_decompose + exists_split)──►  Irreducible ρ_j
        │
        ▼  FrobeniusReciprocity.lean: embeds (twist → Ind to G_ℚ → simple quotient R, J' J = 1)
   Embeds F M  ──►  OverRationals.lean: BelongsTo.isSemisimple on R (over ℚ)
        │              ├─► LocalCriterion.lean: WeightMonodromy₂.IsPure (from Part I bounds + dual)
        │              ├─► Chevalley.lean: End(R)(w) = ⊕ D.rep(i) (global irreducibility!)
        │              └─► [HARD IMPORT II] CentralEigenvalue.lean: isStrict_away/above + T.le_count
        │                    ⇒ proves `once`: T²(x) = 0 ⇒ T(x) = 0 on Z = C(N) ∩ C(I_p)
        ▼
   Criterion.lean + PrimitiveVectors.lean + JordanChevalley.lean:
     ν = u - 1 ≠ 0 ⇒ build z = ∑ N^i P N^(j-i), average to x_avg ∈ Z with tr(ν x_avg) ≠ 0;
     `once` ⇒ Z = im(T) ⊕ ker(T) ⇒ tr(ν x_avg) = 0  ⚡  ⇒  ν = 0  ⇒  IsSemisimple(Φ)
        │
        ▼  Main.lean (of_injective + mul_exp_eq_conj away from ℓ; coords K above ℓ) + DirectSum
   V.IsFrobeniusSemisimple  ⇒  V.IsoAfter ι 1 (ψ.fin v)  (u = 1, N preserved!)
```

---

### 3.4 Pinned source map

| Step | Key declarations | Pinned file & lines (`9924a353...`) |
| :--- | :--- | :--- |
| Deligne tensor-square trick | `Shifts`, `Shifts.exists_square` | [`Local/Monodromy/Deligne.lean:9-94`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Deligne.lean#L9-L94) |
| Away-from-$\ell$ weight bound | `Setting.upper`, `Setting.hasBounds`, `exists_weight_le` | [`Local/Monodromy/Purity.lean:58-105`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Purity.lean#L58-L105), [`CMFields/FinitePlaces/AwayFromEll.lean:60-91`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/AwayFromEll.lean#L60-L91) |
| Normal induction & devissage | `of_representation`, `of_degree`, `of_normal` | [`Local/Monodromy/Induction.lean:47-140`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Monodromy/Induction.lean#L47-L140) |
| Away-from-$\ell$ base import | `Local.eigenvalueBound` | [`Local/Transport/Eigenvalue.lean:9-23`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Eigenvalue.lean#L9-L23) |
| Above-$\ell$ block & weight bound | `IsExtended.exists_block`, `isBounded_square`, `PeriodBasis.norm_sq_le`, `exists_hasBounds` | [`PlacesOverEll/Block.lean:14-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/PlacesOverEll/Block.lean#L14-L57), [`AtEll/Purity.lean:94-160`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/Purity.lean#L94-L160) |
| Above-$\ell$ $B_{\max}$ reduction | `Bound.of_form`, `Bound.of_frobenius`, `IsAdmissible.isBounded` | [`AtEll/EigenvalueBound.lean:36-129`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L36-L129) |
| Segment / monodromy recovery | `parameterTrace_eq_of_deg_neg`, `exists_eigenvector`, `tempered_of_sup_eq`, `shift_par_eq`, `isParameterOf_of_bound` | [`CMFields/FinitePlaces/Pure.lean:14-146`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/CMFields/FinitePlaces/Pure.lean#L14-L146) |
| Global embedding & reciprocity | `Embeds`, `exists_simple_quotient`, `exists_leftInverse`, `embeds` | [`FrobeniusSemisimplicity/FrobeniusReciprocity.lean:21-149`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/FrobeniusReciprocity.lean#L21-L149) |
| Jordan–Chevalley & `trace_mul_eq_zero` | `exists_unipotent_part`, `exists_nilpotent_part`, `trace_mul_eq_zero` | [`FrobeniusSemisimplicity/JordanChevalley.lean:78-156`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/JordanChevalley.lean#L78-L156) |
| Primitive vector & $z = \sum N^i P N^{j-i}$ | `exists_top_weight`, `exists_primitive`, `commute_sum`, `trace_mul_sum`, `exists_commute_trace_ne_zero` | [`FrobeniusSemisimplicity/PrimitiveVectors.lean:51-141`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/PrimitiveVectors.lean#L51-L141) |
| Semisimplicity criterion & averaging | `exists_average`, `criterion`, `BelongsTo.isPure`, `BelongsTo.isSemisimple_of` | [`FrobeniusSemisimplicity/Criterion.lean:28-195`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Criterion.lean#L28-L195), [`LocalCriterion.lean:45-65`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/LocalCriterion.lean#L45-L65) |
| Chevalley + central eigenvalue (`once`) | `semisimple_kron`, `exists_isEndMaps_away`, `BelongsTo.isSemisimple`, `exists_isBlock_of_sq`, `BelongsTo.mulVec_eq_zero` | [`Chevalley.lean:103-156`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Chevalley.lean#L103-L156), [`OverRationals.lean:17-68`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/OverRationals.lean#L17-L68), [`CentralEigenvalue.lean:16-93`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/CentralEigenvalue.lean#L16-L93) |
| Transfer to $F$ & direct-sum extension | `exists_injective_coords`, `frobeniusSemisimplicity_of`, `mul_exp_eq_conj`, `exists_split`, `frobeniusSemisimpleDirectSum_holds` | [`FrobeniusSemisimplicity/Main.lean:24-137`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/Main.lean#L24-L137), [`SemisimpleMatrices.lean:45-50`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/SemisimpleMatrices.lean#L45-L50), [`IsobaricReciprocity/Assembly.lean:28-35, 114-116`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean#L28-L35), [`BrauerNesbitt.lean:164`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AutomorphicForms/IsobaricReciprocity/BrauerNesbitt.lean#L164) |

---

### 3.5 Next-layer tower theorems (now unpacked in [GLN-TOWER-LOCAL-BOUNDS.md](./GLN-TOWER-LOCAL-BOUNDS.md))

The three hard inputs flagged below are reconstructed one full proof layer deeper in [GLN-TOWER-LOCAL-BOUNDS.md](./GLN-TOWER-LOCAL-BOUNDS.md):

- **Part I (away from $\ell$):** `Local.eigenvalueBound` ([`Local/Transport/Eigenvalue.lean:9-23`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Transport/Eigenvalue.lean#L9-L23)) — why the global Galois tower `T` and far-box integral forms (`form.nonempty_farBoxes`, `Z.exists_integer`) force every $I_{\mathfrak{Q}}$-fixed Frobenius eigenvalue $\alpha$ of an irreducible arithmetic $G_{\mathbb{Q}}$-representation of weight $W$ to be an algebraic integer with $|e(\alpha)|^2 \le q^W$.
- **Part I (above $\ell$):** `Periods.exists_isFrobeniusEigenperiod` + `period.isBounded` ([`AtEll/EigenvalueBound.lean:52-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Parameters/AtEll/EigenvalueBound.lean#L52-L57), sourced from `Local/Periods/FrobeniusBound.lean`) — the $B_{\max}$-period analogue reducing to the **same** `Z.exists_integer` lemma via `IsSystem.hasPeriod`.
- **Part II (Frobenius semisimplicity):** The strict-inequality tower comparison `isStrict_away` / `isStrict_above` + `T.le_count` inside `BelongsTo.mulVec_eq_zero` ([`CentralEigenvalue.lean:82-93`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/CentralEigenvalue.lean#L82-L93), [`StrictInequalityAwayFromEll.lean:15-55`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/StrictInequalityAwayFromEll.lean#L15-L55), [`StrictInequalityAtEll.lean:18-57`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/FrobeniusSemisimplicity/StrictInequalityAtEll.lean#L18-L57)) — why a nontrivial $2 \times 2$ Jordan block of $\Phi$ on a $d$-dimensional inertia-and-$N$-invariant subspace forces the realized complex local eigenspace in the Galois tower $T$ to have dimension strictly greater than $d$, contradicting the global multiplicity count `T.le_count` (together with Chevalley's theorem `Science.ChevalleyTensorSemisimple.Semisimple.tprod` splitting $R \otimes R^\vee(w)$).
