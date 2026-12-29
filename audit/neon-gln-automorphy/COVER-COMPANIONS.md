# Chapter 4A: How a Weighted Cover Representation Produces a Continuous $\ell$-adic Companion

> **Companion chapter to:** [GLN-PROOF-GUIDE.md](../dot/GLN-PROOF-GUIDE.md) (see Section 8, *Next chapter to develop: Chapter 4A*).
> **Pinned upstream commit:** `constantterm/gln` at [`9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/jawest/gln-verification/tree/9924a353b78b2920c20fdf585ae0e302d6206451) (all source links below point to this commit in `jawest/gln-verification`).
> **Scope:** Mathematical reconstruction of the cover-representation-to-$\ell$-adic-companion bridge starting at [`GaussianModel/FiniteCovers/Companions/Representations/Main.lean:10-45`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L45) and ending at [`GaussianModel/FiniteCovers/Companions/Main.lean:25-48`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48). This is a mathematical exposition, not a new kernel audit. The later de Rham/geometric upgrade and the separate moving-family and purity arguments (`PureIntegers`, `exists_moved`, and the proof of `PureMotives`) are outside the scope of this chapter.

---

## 0. A Short Reader's Proof

### What goes in
- A cover flow $Z$ with a stage $S : \mathrm{Stage}\ L\ Z$ (carrying a continuous surjection $S.T.\mathrm{galois} : Z \to \mathrm{Gal}_\mathbb{Q}$, Frobenius classes $S.T.\mathrm{InClass}\ p$, and `S.Existence`, which places $\ker(S.T.\mathrm{galois})$ inside every open subgroup of $Z$), together with a quotient flow $q : Z \to Z'$ carrying local Frobenius data $\Lambda$ compatible with $S$ (`S.HasClasses q Λ`).
- A weighted cover representation $R : \mathrm{Rep}\ Z'$ of rank $R.d$ and weight $R.a$: a continuous unitary representation $R.\rho : R.H \to U(R.d)$ of an open (finite-index) subgroup $R.H \le Z'$ corresponding via $q$ and $S.T.\mathrm{galois}$ to $\operatorname{Gal}(\overline{\mathbb{Q}}/k)$ for a number field $k \subset \overline{\mathbb{Q}}$, trivial on the real flow, and weighted by $R.\Theta(z) = e^{R.a \cdot Z'.\mathrm{pos}(z)/2} R.\rho(z)$.
- **Weil bounds (`R.IsWeil Λ`):** on Frobenius powers $\Lambda.\mathrm{IsPower}\ p\ z$ over the chosen good set $\Lambda.\mathrm{good}$ (itself cofinite), $R.\mathrm{tr}(z)$ lies in a fixed number field $E \subset \mathbb{C}$ and every eigenvalue $\alpha$ of $R.\Theta(z)$ is an algebraic integer; on a (possibly smaller) **cofinite** set of primes $p$, every $\mathbb{Q}$-conjugate $\alpha'$ of $\alpha$ satisfies $|\alpha'| = |\alpha| = p^{R.a \cdot r/2}$. Shrinking to the common cofinite range $\Lambda.\mathrm{good} \cap \{p \text{ pure}\}$ supplies all three properties simultaneously.
- A prime $\ell$ and a ring isomorphism $j : \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$ (with restriction $\iota = j|_{\mathbb{Q}_\ell}$).

### The three hardest transitions
1. **Complex unitary cover representation $\longrightarrow$ continuous $\mathbb{Q}_\ell$-valued functions on $\mathrm{Gal}_\mathbb{Q}$ (`exists_weilFunction` $\to$ `exists_residue`).**
   Inducing $\mathrm{character}(R)$ from $R.H$ to $Z$ and adding its complex conjugate produces a real class function $f = \mathrm{realTrace}(R) : Z \to \mathbb{R}$ taking integral values in a real number field $F \subset \mathbb{R}$ on Frobenius powers and obeying squarefree integer Weil polynomials $Q_p \in \mathbb{Z}[X]$ at cofinitely many $p$. Applying superrigidity (`S.superrigid`) to $\mathcal{O}_F$-basis coordinate projections $\varphi_i \circ f$ yields subsequence limits in a finite-dimensional subspace of $C(Z, \mathbb{Q}_\ell)$; total disconnectedness of $\mathbb{Q}_\ell$ plus `S.Existence` factors every continuous $\mathbb{Q}_\ell$-function on $Z$ through $\mathrm{Gal}_\mathbb{Q}$; and overlapping logarithmic windows patch the subsequence limits into a single continuous function $\chi_i : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ with finite-dimensional translates that approximates $\varphi_i \circ f$ at most places in the specified logarithmic windows (`HoldsForMostPlaces`).
2. **Window approximation $\longrightarrow$ exact cofinite Frobenius matching and genuine weight-$R.a$ motives (`Box` $\to$ `IsVirtual.mem_motives` $\to$ `exists_motive`).**
   Each $\chi_i$ takes values in $\mathbb{Z}_\ell$, and a finite set of its own translates forms a free $\mathbb{Z}_\ell$-lattice basis of $\mathrm{translates}_{\mathbb{Z}_\ell}(\chi_i)$ (`exists_module`), giving a `Box` with a continuous matrix action $B.\mathrm{act} : \mathrm{Gal}_\mathbb{Q} \to M_s(\mathbb{Z}_\ell)$ where $B.\mathrm{act}(g_j) B.y = e_j$. After proving $B.\mathrm{act}$ is unramified at cofinitely many $p$ (`Box.unramified`) and transferring the Weil recurrence $Q_p$ to $B.\mathrm{act}$ (`Box.obeys`), at each fixed good prime $p \neq \ell$ a countable intersection of full-measure sets across all precisions and powers yields almost every place $v$ above $p$ where the $\ell$-adic error $\Delta_v(m)$ tends to $0$ as $m \to \infty$ (`Box.exact`). Since $\ell \nmid Q_p(0)$, backward ultrametric induction on the recurrence forces $\Delta_v(m) = 0$ for **all** $m \in \mathbb{N}$, and openness + `T.law` upgrades this to exact equality for every eligible Frobenius lift at $p$ (`Box.val_eq`). Shifting to an `Integral` system and clearing complex multiplicities via `Relations.Rationality ℓ` (`IsVirtual.mem_motives`) turns the recombined trace into a complex linear combination of genuine motives; pairing each motive with a unitary periodic cover partner and separating weights as $Z.\mathrm{pos} \to +\infty$ (`eq_sum_of_weights`) extracts a weight-$R.a$ irreducible motive matching each irreducible piece of $\mathrm{character}(R)$.
3. **Motivic character sum $\longrightarrow$ genuinely continuous semisimple $\ell$-adic matrix representation (`exists_continuous` $\to$ `exists_galois`).**
   Each motivic piece lies in `adic (j ∘ algebraMap ℚ_[ℓ] _)`, so $j^{-1} \circ s.\mathrm{sum} : \mathrm{Gal}_\mathbb{Q} \to \overline{\mathbb{Q}}_\ell$ is $\ell$-adically continuous without ever relying on continuity of $j^{-1}$ (`continuous_of_adic`). Realizing $s.\mathrm{sum}$ by a `Tight` (= semisimple) complex matrix representation $\rho$ and applying $j^{-1}$ entrywise preserves `Tight` (`tight_map`); nondegeneracy of the trace pairing then puts **every matrix entry** $r(\sigma)_{ab} = \operatorname{tr}(r(\sigma) E_{ba})$ in the finite linear span of right translates of the continuous trace $j^{-1} \circ s.\mathrm{sum}$, proving continuity of $r$ into $\mathrm{GL}_{R.d}(\overline{\mathbb{Q}}_\ell)$. Finally, trace matching on all powers $z^{ni}$ recovers exact characteristic polynomials via Newton's identities.

### What comes out
- A **continuous**, **semisimple** representation $r : \operatorname{Gal}(\overline{\mathbb{Q}}/k) \to_{\mathrm{cont}} \mathrm{GL}_{R.d}(\overline{\mathbb{Q}}_\ell)$,
- unramified at cofinitely many primes $\mathfrak{p}$ of $k$ (and cofinitely many rational primes $p$),
- **irreducible** if the input cover representation $R.\rho$ is irreducible (whereas in the global automorphic-to-Galois application, irreducibility of $R.\rho$ is not assumed and irreducibility of $r$ is supplied by a separate theorem),
- satisfying the **exact characteristic-polynomial identity** $j(\chi_{r(\sigma)}) = \chi_{R.\Theta(q(z^n))}$ on a **cofinite** set of rational primes $p$, for **every** eligible lift $z \in S.T.\mathrm{InClass}(p)$ and **all** $n \in \mathbb{N}$ ($\sigma = S.T.\mathrm{galois}(z^n)$).

---

## 1. Pipeline Map and the Three Obstructions

There are three structural obstructions to passing from a complex unitary cover representation to a continuous $\ell$-adic Galois representation:

1. **Topological discontinuity of field isomorphisms.** An abstract ring isomorphism $j : \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$ is wildly discontinuous from the Archimedean topology on $\mathbb{C}$ to the $\ell$-adic topology on $\overline{\mathbb{Q}}_\ell$. Transporting a complex matrix representation through $j^{-1}$ does not by itself yield a continuous $\ell$-adic representation.
2. **Factoring through $\mathrm{Gal}_\mathbb{Q}$ rather than $Z$.** The weighted trace lives on a cover group $Z$ (carrying a real flow $\mathbb{R} \to Z$ and a large connected kernel $\ker(S.T.\mathrm{galois})$), and $R.\rho$ is only defined on a finite-index open subgroup $R.H \le Z'$.
3. **Separating pieces and weights.** Turning the complex trace on $R.H$ into a real-valued class function on all of $Z$ (needed for the $\ell$-adic superrigidity input) requires inducing $\mathrm{character}(R)$ to $Z$ and adding its complex conjugate, which mixes distinct irreducible pieces and must be separated cleanly from motives of other weights.

The detailed source map follows the six stages below:

```text
  Weighted cover rep R : Rep Z' with Weil bounds (R.IsWeil Λ)
      │
      │  [1] Pull back via q : Z → Z', induce to Z, double with conj  (exists_weilFunction)
      ▼
  Real Weil function  realTrace R : Z → ℝ  with real number field F ⊂ ℝ
      │
      │  [2] Pick ℤ-basis of 𝒪_F; for each coordinate φ_i : ℝ → ℚ:
      │      Superrigidity + Factoring through Gal_ℚ + Overlapping intervals  (exists_residue)
      ▼
  Continuous function  χ_i ∈ C(Gal_ℚ, ℚ_ℓ)  with finite-dimensional translates,
  approximating φ_i ∘ realTrace R on most places in logarithmic windows (HoldsForMostPlaces)
      │
      │  [3] Lattice-basis Box (act(g_j)y = e_j) + Unramifiedness + Adic recurrence +
      │      Countable intersection over precisions & powers + backward induction (ℓ ∤ Q(0))
      │      (exists_box → unramified → obeys → exact → val_eq → isVirtual)
      ▼
  Exact equality for every eligible lift at cofinitely many p → IsVirtual ℚ_ℓ-function
      │
      │  [4] Shift to Integral + Complex multiplicities (Relations.Rationality ℓ) +
      │      Recombine 𝒪_F-basis  (IsVirtual.mem_motives → IsWeilFunction.exists_motives)
      ▼
  Complex linear combination χ ∈ motives ι  matching  realTrace R  at cofinitely many p
      │
      │  [5] Restrict to Gal_k + Pair each motive with unitary cover partner +
      │      Separate weights as pos(z) → ∞ + Linear independence  (exists_motive → exists_matches → exists_sum)
      ▼
  Multiset s of irreducible motives of weight R.a with  s.sum(galois(z^n)) = R.tr(q(z^n))
      │
      │  [6] Semisimple/Tight matrix rep ρ, transport by j⁻¹, matrix entries ∈ translates(char r)
      │      + Power-trace Newton identities  (exists_continuous → HasClasses.exists_galois)
      ▼
  Continuous semisimple r : Gal_k →ₜ* GL_d(PadicAlgCl ℓ) matching charpoly cofinitely
```

---

## 2. Exact Inputs and Output

### 2.1 The cover group, quotient flow, and Frobenius classes

- **Cover flow and stage.** A flow $Z$ (a topological group with a continuous central real flow $Z.\mathrm{real} : \mathbb{R} \to Z$, a continuous position homomorphism $Z.\mathrm{pos} : Z \to \mathbb{R}$ satisfying $Z.\mathrm{pos}(Z.\mathrm{real}(t)) = t$, and compact kernel $Z.\ker = \ker(Z.\mathrm{pos})$) together with a stage $S : \mathrm{Stage}\ L\ Z$ ([`AmbientClosure.lean:9-19`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/AmbientClosure.lean#L9-L19)). The stage provides a tower $S.T : \mathrm{Tower}\ S.\Theta.\mathrm{primes}\ Z$ equipped with:
  - a surjective continuous homomorphism $S.T.\mathrm{galois} : Z \to \mathrm{Gal}_\mathbb{Q}$,
  - for each prime $p$, a chosen Frobenius element $S.T.\mathrm{cls}\ p \in Z$ with $Z.\mathrm{pos}(S.T.\mathrm{cls}\ p) = \log p$,
  - an inertia subgroup $S.T.\mathrm{inertia}\ p \le Z$ mapping into $\mathrm{Motives.inertia}\ p \le \mathrm{Gal}_\mathbb{Q}$ and satisfying $Z.\mathrm{pos}(u) = 0$ for $u \in S.T.\mathrm{inertia}\ p$,
  - the **Frobenius class** of $p$ in $Z$ ([`Packets/Defs.lean:7`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Packets/Defs.lean#L7)):
    $$S.T.\mathrm{InClass}\ p\ z \iff \exists g \in Z,\quad \bigl(g \cdot S.T.\mathrm{cls}(p) \cdot g^{-1}\bigr)^{-1} z \in S.T.\mathrm{inertia}(p),$$
    i.e., $z$ is congruent modulo $S.T.\mathrm{inertia}(p)$ to a conjugate of $S.T.\mathrm{cls}(p)$,
  - the **cofinite Frobenius filter** $\mathrm{cofiniteFrobeniusFilter}\ S.T$ on $Z$, for which a predicate $P(z)$ holds eventually iff there is a cofinite set of rational primes $p$ such that $P(z)$ holds for every $z$ with $S.T.\mathrm{InClass}\ p\ z$.
- **Stage existence (`S.Existence`).** Defined at [`Algebraicity/Defs.lean:6-7`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Algebraicity/Defs.lean#L6-L7) (and proved as a theorem in [`Algebraicity/Main.lean:11-18`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Algebraicity/Main.lean#L11-L18)):
  $$\forall (H : \mathrm{OpenSubgroup}\ Z),\ \forall z \in Z,\quad S.T.\mathrm{galois}(z) = 1 \implies z \in H.$$
  Topologically ([`ArtinRepresentations.lean:78-79`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/ArtinRepresentations.lean#L78-L79)), $\ker(S.T.\mathrm{galois}) = \mathrm{connectedComponent}(1_Z)$: every open subgroup of $Z$ is pulled back from an open subgroup of $\mathrm{Gal}_\mathbb{Q}$.
- **Quotient flow and local Frobenius data.** A surjective flow morphism $q : \mathrm{Motives.Onto}\ Z\ Z'$ and local data $\Lambda : \mathrm{Local}\ Z'$ ([`FiniteCovers/Defs.lean:19-29`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Defs.lean#L19-L29)) consisting of a cofinite set $\Lambda.\mathrm{good}$ of rational primes, elements $\Lambda.\mathrm{cls}(p) \in Z'$ with $Z'.\mathrm{pos}(\Lambda.\mathrm{cls}(p)) = \log p$, and the Frobenius-power predicate
  $$\Lambda.\mathrm{IsPower}\ p\ z \iff \exists r > 0,\quad \mathrm{IsConj}\bigl(\Lambda.\mathrm{cls}(p)^r,\ z\bigr).$$
  The hypothesis $h : S.\mathrm{HasClasses}\ q\ \Lambda$ ([`AmbientClosure.lean:23-26`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/AmbientClosure.lean#L23-L26)) asserts that:
  1. $q(Z.\mathrm{real}(t)) = Z'.\mathrm{real}(t)$ for all $t \in \mathbb{R}$,
  2. for $p \in \Lambda.\mathrm{good}$, $q(S.T.\mathrm{inertia}(p)) = \{1\}$,
  3. for $p \in \Lambda.\mathrm{good}$, $q(S.T.\mathrm{cls}(p))$ is conjugate to $\Lambda.\mathrm{cls}(p)$ in $Z'$.

### 2.2 The weighted cover representation and Weil hypotheses

A weighted cover representation $R : \mathrm{Rep}\ Z'$ ([`FiniteCovers/Defs.lean:31-42`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Defs.lean#L31-L42)) consists of:

- an open subgroup $R.H : \mathrm{OpenSubgroup}\ Z'$ (automatically of finite index in $Z'$, since $Z'.\ker$ is compact and $R.H$ contains $Z'.\mathrm{real}(\mathbb{R})$),
- a rank $R.d \in \mathbb{N}$ and a weight $R.a \in \mathbb{N}$,
- a continuous unitary representation $R.\rho : R.H \to U(R.d)$ which is trivial on $Z'.\mathrm{real}(t) \in R.H$.

Its **weighted matrix** $R.\Theta : Z' \to M_{R.d}(\mathbb{C})$ and **weighted trace** $R.\mathrm{tr} : Z' \to \mathbb{C}$ are
$$R.\Theta(z) = \begin{cases} e^{R.a \cdot Z'.\mathrm{pos}(z)/2} \, R.\rho(z) & \text{if } z \in R.H, \\ 0 & \text{if } z \notin R.H, \end{cases} \qquad R.\mathrm{tr}(z) = \operatorname{tr}(R.\Theta(z)).$$
When $z \in R.H$ is conjugate to $\Lambda.\mathrm{cls}(p)^n$, $Z'.\mathrm{pos}(z) = n \log p$, so the scalar factor is $e^{R.a \cdot n \log p / 2} = p^{R.a \cdot n / 2} = (\sqrt{p})^{R.a \cdot n}$, and every eigenvalue $\alpha$ of $R.\Theta(z)$ satisfies $|\alpha| = (\sqrt{p})^{R.a \cdot n}$ by unitarity of $R.\rho$.

Two compatibility hypotheses tie $R$ to a number field $k \subset \overline{\mathbb{Q}}$ and the Weil bounds:

1. **Field identification (`mem`):** $\forall z \in Z,\; q(z) \in R.H \iff S.T.\mathrm{galois}(z) \in k.\mathrm{fixingSubgroup} = \operatorname{Gal}(\overline{\mathbb{Q}}/k)$.
2. **Weil bounds (`weil : R.IsWeil Λ`, [`FiniteCovers/Defs.lean:53-65`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Defs.lean#L53-L65)):**
   - **Rationality (`R.IsRational Λ`):** there exists a number field $E \subset \mathbb{C}$ (the *coefficient field*) such that for every $p \in \Lambda.\mathrm{good}$ and every $z$ with $\Lambda.\mathrm{IsPower}\ p\ z$, $R.\mathrm{tr}(z) \in E$.
   - **Integrality (`R.IsIntegral Λ`):** for every $p \in \Lambda.\mathrm{good}$, every $z$ with $\Lambda.\mathrm{IsPower}\ p\ z$, and every root $\alpha \in \mathbb{C}$ of $\chi_{R.\Theta(z)}$, $\alpha$ is an algebraic integer ($\mathrm{IsIntegral}\ \mathbb{Z}\ \alpha$).
   - **Purity (`R.IsPure Λ`):** for **cofinitely many** primes $p$, every $z$ with $\Lambda.\mathrm{IsPower}\ p\ z$, every root $\alpha$ of $\chi_{R.\Theta(z)}$, and every $\mathbb{Q}$-conjugate $\alpha'$ of $\alpha$ (i.e., root of $\mathrm{minpoly}_\mathbb{Q}(\alpha)$ in $\mathbb{C}$), $|\alpha'| = |\alpha|$.

In [`exists_sum`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L31-L36), pulling $R$ back along $f : Z \to Z'$ (`Join.comap R f`) turns `R.IsWeil Λ` into the pointwise pullback condition `Join.WeilAt (Join.comap R f) E (z^n)` for all $n > 0$ on `cofiniteFrobeniusFilter S.T`.

### 2.3 The outputs (exact for every eligible lift vs. cofinite in $p$)

Fix a prime $\ell$ and a ring isomorphism $j : \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$ (with restriction $\iota = j|_{\mathbb{Q}_\ell} : \mathbb{Q}_\ell \hookrightarrow \mathbb{C}$).

- **`exists_matches` ([`Representations/Main.lean:10-25`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L25))** (for $R : \mathrm{Rep}\ Z$ directly on $Z$): produces a multiset $s : \mathrm{Multiset}(\mathrm{Gal}_\mathbb{Q} \to \mathbb{C})$ such that:
  1. every $u \in s$ satisfies $\mathrm{IsMotive}\ \iota\ k.\mathrm{fixingSubgroup}\ u$ and $\mathrm{OfWeight}\ u\ R.a$,
  2. $|s| = |\mathrm{pieces}(R.H, \mathrm{character}\ R)|$ (same number of irreducible constituents, counted with multiplicity),
  3. $\mathrm{Matches}\ S.T\ R.a\ s.\mathrm{sum}\ (\mathrm{character}\ R)$: on a **cofinite** set of rational primes $p$, for **every** $z$ with $S.T.\mathrm{InClass}\ p\ z$ and **all** $n \in \mathbb{N}$ (including $n = 0$),
     $$s.\mathrm{sum}(S.T.\mathrm{galois}(z^n)) = e^{R.a \cdot Z.\mathrm{pos}(z^n)/2} \cdot \mathrm{character}(R)(z^n).$$
- **`exists_sum` ([`Representations/Main.lean:27-43`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L27-L43))** (for $R : \mathrm{Rep}\ Z'$ via $q : Z \to Z'$): produces a multiset $s$ of irreducible motives of weight $R.a$ on $k.\mathrm{fixingSubgroup}$ with:
  1. $\dim(s.\mathrm{sum}) = R.d$,
  2. if $R.\rho$ is irreducible, then $|s| = 1$,
  3. on a **cofinite** set of rational primes $p$, for **every** $z \in \mathrm{InClass}(p)$ and **all** $n \in \mathbb{N}$,
     $$R.\mathrm{tr}(q(z^n)) = s.\mathrm{sum}(S.T.\mathrm{galois}(z^n)).$$
- **`Stage.HasClasses.exists_galois` ([`Companions/Main.lean:25-48`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48))**: produces a **continuous** homomorphism
  $$r : k.\mathrm{fixingSubgroup} \longrightarrow_{\mathrm{cont}} \mathrm{GL}_{R.d}(\overline{\mathbb{Q}}_\ell)$$
  such that:
  1. $r$ is **semisimple**,
  2. if $R.\rho$ is irreducible, then $r$ is **irreducible**,
  3. $r$ is **unramified** at cofinitely many primes $\mathfrak{p}$ of $k$ (and at cofinitely many rational primes $p$, i.e., trivial on $\mathrm{Motives.inertia}(p) \cap k.\mathrm{fixingSubgroup}$),
  4. **characteristic-polynomial matching (asserted on a cofinite set of primes $p$, exact for every eligible lift at each such $p$):** for cofinitely many rational primes $p$, every $z$ with $S.T.\mathrm{InClass}\ p\ z$, every $n \in \mathbb{N}$, and $\sigma = S.T.\mathrm{galois}(z^n) \in k.\mathrm{fixingSubgroup}$,
     $$j\bigl(\chi_{r(\sigma)}\bigr) = \chi_{R.\Theta(q(z^n))} \in \mathbb{C}[X].$$

The quantifier progression across the chapter is therefore:

| Stage | Quantifier on Primes / Places | What Matches |
|---|---|---|
| Input `R.IsWeil Λ` | `Λ.good` (cofinite) for rational & integral; `cofinite` for pure | $R.\mathrm{tr}(z) \in E$, roots integral & pure for $\Lambda.\mathrm{IsPower}\ p\ z$ |
| `IsResidue` (`exists_residue`) | `HoldsForMostPlaces` ([`Codes.lean:81`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Codes.lean#L81)): most places in the specified logarithmic windows (`window D len P` of failures $\to 0$) | $\|\chi_i(\mathrm{galois}(\theta(\omega))) - \varphi_i(\mathrm{realTrace}(R)(\theta(\omega)))\|_\ell \le \varepsilon$ |
| `Box.exact` (`ExactIdentity.lean:78-89`) | Fixed good prime $p \neq \ell$: countable intersection of full-measure sets of places $v$ above $p$ | Exact equality $(B.\mathrm{val}\ B.y)(\mathrm{galois}(\theta(p,v)^m)) = \varphi_i(f(\theta(p,v)^m))$ for all $m \in \mathbb{N}$ |
| `Box.val_eq` (`Traces.lean:49-71`) | **Cofinite** set of primes $p$; at each such $p$, **exact** for every eligible lift $z \in \mathrm{InClass}(p)$, every $F \in \mathrm{IsFrobMod}(p)$, all $m \in \mathbb{N}$ | $(B.\mathrm{val}\ B.y)(F^m) = \varphi_i(\mathrm{realTrace}(R)(z^m))$ in $\mathbb{Q}_\ell$ |
| `eq_sum_of_weights` (`exists_motive`) | **Exact** pointwise equality on **all of $Z$** | $\mathbf{1}_{R.H} \cdot \mathrm{doubled}(R) = \sum_{w_i = R.a} b_i \pi_i$ on $Z$ |
| `exists_sum` & `exists_galois` | **Cofinite** set of primes $p$; at each such $p$, **exact** for every eligible lift $z \in \mathrm{InClass}(p)$ and all $n \in \mathbb{N}$ | $R.\mathrm{tr}(q(z^n)) = s.\mathrm{sum}(\sigma)$ and $j(\chi_{r(\sigma)}) = \chi_{R.\Theta(q(z^n))}$ |

---

## 3. Step-by-Step Source Map

### Step 1: Real induced trace and Weil polynomials (`exists_weilFunction`)

**Source:** [`InducedTrace.lean:16-180`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L16-L180) and [`WeilNumbers.lean:10-81`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/WeilNumbers.lean#L10-L81).

The $\ell$-adic rigidity machinery expects a **real-valued** class function defined on all of $Z$ (not a complex function supported on the subgroup $R.H$). Given $R : \mathrm{Rep}\ Z$, [`InducedTrace.lean:18-22`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L18-L22) defines:
- $\mathrm{character}(R) : Z \to \mathbb{C}$, the character of $R.\rho$ extended by $0$ outside $R.H$,
- $\mathrm{doubled}(R) = \operatorname{Ind}_{R.H}^Z(\mathrm{character}\ R) + \overline{\operatorname{Ind}_{R.H}^Z(\mathrm{character}\ R)}$,
- $\mathrm{realTrace}(R)(z) = e^{R.a \cdot Z.\mathrm{pos}(z)/2} \, \operatorname{Re}(\mathrm{doubled}(R)(z)) = \sum_{g \in Z/R.H} 2 \operatorname{Re}\bigl(R.\mathrm{tr}(g^{-1} z g)\bigr)$ ([`realTrace_eq`, lines 66-68](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L66-L68)).

Now `exists_weilFunction` ([`InducedTrace.lean:158-180`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L158-L180)) verifies all seven fields of `IsWeilFunction S.T F r R.a (realTrace R)` ([`Companions/Defs.lean:40-47`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Defs.lean#L40-L47)):

1. **Real coefficient field $F \subset \mathbb{R}$.** [`exists_real_field`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/WeilNumbers.lean#L18-L28) takes a $\mathbb{Q}$-basis $\{b_i\}$ of the complex number field $E \subset \mathbb{C}$ and sets $F = \mathbb{Q}(\{\operatorname{Re}(b_i)\}) \subset \mathbb{R}$. Since each $\operatorname{Re}(b_i) = \frac{1}{2}(b_i + \overline{b_i})$ is algebraic over $\mathbb{Q}$, $F$ is a finite extension of $\mathbb{Q}$ containing $\operatorname{Re}(E)$.
2. **Continuity, conjugation-invariance, real-flow scaling, and finite-dimensional translate span.** Because $R.H$ has finite index in $Z$, $\mathrm{doubled}(R)$ is a finite-dimensional bounded class function invariant under $Z.\mathrm{real}(\mathbb{R})$; multiplying by $e^{R.a \cdot Z.\mathrm{pos}(z)/2}$ gives `weight`: $f(z \cdot Z.\mathrm{real}(t)) = e^{R.a \cdot t/2} f(z)$, and right translates of $\mathrm{realTrace}(R)$ sit in the finite-dimensional real span of translates of $\mathrm{doubled}(R)$ ([`finite_realTrace`, lines 79-85](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L79-L85)).
3. **Archimedean/integrality size bound (`small`).** At any $z \in \mathrm{InClass}(p)$ and $n > 0$, every conjugate $g^{-1} z^n g$ has eigenvalues that are Weil numbers of size $(\sqrt{p})^{R.a \cdot n}$ ([`isWeilNumber`, line 103](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L103)). Therefore $\mathrm{realTrace}(R)(z^n)$ belongs to $F$, is an algebraic integer, and all its embeddings into $\mathbb{C}$ have norm at most $[Z:R.H] \cdot 2 R.d \cdot (\sqrt{p})^{R.a \cdot n}$ ([`small_realTrace`, lines 149-156](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L149-L156)).
4. **Uniform-degree squarefree integer Weil polynomial (`poly`).**
   - Choose $m = [Z : \mathrm{normalCore}(R.H)] > 0$, so $z^m \in R.H$ for every $z \in Z$.
   - For any $y \in R.H$ whose positive powers satisfy `WeilAt R E (y^n)`, Newton's identities (`Traces.esymm_mem`, `Traces.coeff_mem`) put all coefficients of $\chi_{R.\Theta(y)}$ in $E$, so every eigenvalue $\alpha$ satisfies $\deg(\mathrm{minpoly}_\mathbb{Q}(\alpha)) \le [E:\mathbb{Q}] \cdot R.d$ ([`natDegree_minpoly_le`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/WeilNumbers.lean#L30-L39) and [`natDegree_root`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L117-L123)).
   - Collect the finite set $S_p \subset \mathbb{C}$ of all eigenvalues of $R.\Theta((g^{-1} \mathrm{cls}(p) g)^m)$ across coset representatives $g \in Z/R.H$, form the **squarefree** product $Q_0(X) = \prod_{\text{distinct } P \in \{\mathrm{minpoly}_\mathbb{Z}(\alpha)\}} P(X) \in \mathbb{Z}[X]$, and expand by $X \mapsto X^m$: $Q(X) = Q_0(X^m)$ ([`exists_weilPoly`, `WeilNumbers.lean:47-74`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/WeilNumbers.lean#L47-L74)).
   - Because $R.\Theta(y)$ is a scalar multiple of a unitary matrix, it is **normal** (`IsStarNormal`); functional calculus (`cfc_polynomial`) therefore gives $Q_0(R.\Theta(y)) = 0$ (no nilpotent Jordan blocks), hence
     $$\sum_{i=0}^{\deg Q} Q_i \, \mathrm{realTrace}(R)(x z^i) = 0 \qquad \forall x \in Z$$
     ([`obeys_tr`, lines 88-100](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L88-L100), [`exists_obeys`, lines 126-145](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L126-L145)). Crucially, $Q$ is monic, separable (distinct complex roots, proved via [`separable_expand`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/WeilNumbers.lean#L41-L45) since $Q_0(0) \neq 0$), has uniformly bounded degree $\le r$, and every root $\beta \in \mathbb{C}$ satisfies $|\beta| = (\sqrt{p})^{R.a}$. In particular, $|Q(0)| = \prod |\beta| = p^{R.a \cdot \deg Q / 2}$, so **$\ell \nmid Q(0)$ for every prime $p \neq \ell$**.

---

### Step 2: Constructing a continuous $\mathbb{Q}_\ell$-valued residue with finite-dimensional translates (`exists_motives` $\to$ `exists_residue`)

**Source:** [`RealTraces.lean:13-31`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RealTraces.lean#L13-L31), [`Residues/Main.lean:17-95`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/Main.lean#L17-L95), and [`Residues/OverlappingIntervals.lean:10-70`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/OverlappingIntervals.lean#L10-L70).

To handle values in the real number field $F \subset \mathbb{R}$, [`IsWeilFunction.exists_motives`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RealTraces.lean#L13-L31) picks a $\mathbb{Z}$-basis $\{\omega_1, \dots, \omega_t\}$ of $\mathcal{O}_F$ (`integralBasis F`) and $\mathbb{Q}$-linear coordinate projections $\varphi_i : \mathbb{R} \to \mathbb{Q}$ (extending the dual basis on $F$) that map $\mathcal{O}_F \to \mathbb{Z}$. For each $i$, the composite $\varphi_i \circ f : Z \to \mathbb{Q}$ is $\mathbb{Z}$-valued on Frobenius powers.

Now [`IsWeilFunction.exists_residue`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/Main.lean#L60-L95) constructs a **continuous function $\chi_i : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ with finite-dimensional translates** (not yet known to be the character of a representation!) in three steps:

1. **Superrigidity on the cover $Z$.** Embed $f = \mathrm{realTrace}(R)$ into a finite-dimensional real frame $M$ (`Rigid.exists_frame`) and apply the external superrigidity theorem [`S.superrigid`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Rigidity/Superrigidity/Main.lean#L11-L24) with $\mathbb{k} = \mathbb{Q}_\ell$ and the $\ell$-adic fractional-part homomorphism $\mathrm{frac} : \mathbb{Q}_\ell \to \mathbb{R}/\mathbb{Z}$ ([`Residues.isFractional`, lines 17-26](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/Main.lean#L17-L26)). This returns a **finite-dimensional**, right-translate-invariant subspace
   $$\mathcal{S} \subset C(Z, \mathbb{Q}_\ell)$$
   such that for every diverging scale sequence $\xi_n \to \infty$, there is a subsequence $\xi_{e(n)}$ and a **continuous** function $\Phi \in \mathcal{S}$ that approximates $\varphi_i(f(\theta(\omega)))$ in $\mathbb{Q}_\ell$ at most places in logarithmic windows around $\xi_{e(n)}$ (in the sense of `Rarely`).

2. **Descent from $C(Z, \mathbb{Q}_\ell)$ to $C(\mathrm{Gal}_\mathbb{Q}, \mathbb{Q}_\ell)$ ([`Residues.exists_factor`, lines 28-46](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/Main.lean#L28-L46)).** Every continuous function $\Phi \in C(Z, \mathbb{Q}_\ell)$ factors continuously through $S.T.\mathrm{galois} : Z \to \mathrm{Gal}_\mathbb{Q}$:
   - Because $\mathbb{R}$ is connected and $\mathbb{Q}_\ell$ is totally disconnected, $t \mapsto \Phi(Z.\mathrm{real}(t) \cdot z)$ is constant.
   - For any $\varepsilon > 0$, because the $\ell$-adic metric is ultrametric,
     $$H_\varepsilon = \{u \in Z : \forall z \in Z,\; d_\ell(\Phi(zu), \Phi(z)) \le \varepsilon\}$$
     is a **subgroup** of $Z$. By compactness of $Z.\ker$ and real-flow invariance, $H_\varepsilon$ is an **open subgroup** of $Z$.
   - By `S.Existence`, $\ker(S.T.\mathrm{galois}) \le H_\varepsilon$ for every $\varepsilon > 0$, so $\Phi(zu) = \Phi(z)$ whenever $S.T.\mathrm{galois}(u) = 1$.
   - Since $Z.\ker \to \mathrm{Gal}_\mathbb{Q}$ is continuous, closed (compact domain, Hausdorff target), and surjective, it is a quotient map; hence the descended function $\chi : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ is **continuous in the $\ell$-adic topology**.

   Pulling $\mathcal{S}$ back along $\mathrm{pull}(\chi) = \chi \circ S.T.\mathrm{galois}$ gives a finite-dimensional subspace $V = \mathcal{S}.\mathrm{comap}\ \mathrm{pull} \subset C(\mathrm{Gal}_\mathbb{Q}, \mathbb{Q}_\ell)$.

3. **Patching subsequences across overlapping logarithmic windows ([`Residues.exists_most`, `OverlappingIntervals.lean:32-70`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/OverlappingIntervals.lean#L32-L70)).** Superrigidity only gives a limit $\chi' \in V$ along a subsequence of scales. To obtain a **single** $\chi \in V$ working across all large scales:
   - [`exists_opens`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/OverlappingIntervals.lean#L10-L20) and [`exists_share`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/OverlappingIntervals.lean#L22-L30) use compactness of $\mathrm{Gal}_\mathbb{Q}$, finite-dimensionality of $V$, and window equidistribution (`le_window`) to find a uniform constant $c > 0$ such that for every nonzero $\eta \in V$, at least measure $c$ under `window D 1 P` consists of places $\omega$ where $\|\eta(\mathrm{galois}(\theta(\omega)))\|_\ell = \|\eta\|_\infty$.
   - Fix one subsequence limit $\chi \in V$. Whenever a unit logarithmic window centered at $x$ has bad-place weight $W(1, x) \le a < c$ for $\chi$, any subsequence limit $\chi'$ near $x$ must satisfy $\|\chi' - \chi\|_\infty \le \varepsilon$ (otherwise the two bad sets could not cover the $c$-share where $\|\chi' - \chi\|_\ell = \|\chi' - \chi\|_\infty$). Therefore the bad-place weight on the wider window $W(2, x)$ tends to $0$, which propagates $W(1, y) \le a$ inductively from $x$ to $x+1, x+2, \dots$ and thence to all sufficiently large scales $y$.

This produces a continuous function $\chi_i : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ with finite-dimensional translates satisfying `IsResidue S.T (φ_i ∘ f) χ_i` ([`Companions/Defs.lean:49-52`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Defs.lean#L49-L52)): for every $\varepsilon > 0$,
$$\|\chi_i(S.T.\mathrm{galois}(\theta(\omega))) - \varphi_i(f(\theta(\omega)))\|_\ell \le \varepsilon \qquad \text{for most places in the specified logarithmic windows } (\mathrm{HoldsForMostPlaces}).$$

---

### Step 3: From window approximation to exact equality for every eligible lift at cofinitely many primes (`Box` $\to$ `IsVirtual`)

**Source:** [`Residues/TranslateBasis.lean:9-59`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/TranslateBasis.lean#L9-L59), [`Boxes/Defs.lean:16-31`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Boxes/Defs.lean#L16-L31), [`Traces.lean:28-90`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Traces.lean#L28-L90), [`RamifiedPlaces/Main.lean:10-14`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RamifiedPlaces/Main.lean#L10-L14), [`AdicRelations.lean:122-158`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/AdicRelations.lean#L122-L158), and [`ExactIdentity.lean:31-89`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L31-L89).

Approximation on most places in logarithmic windows is not yet exact equality at individual primes. The `Box` machinery upgrades `IsResidue` to exact equality for every eligible Frobenius lift on a cofinite set of rational primes:

1. **Packaging $\chi_i$ into a lattice-basis $\mathbb{Z}_\ell$-module ([`TranslateBasis.lean:9-59`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/TranslateBasis.lean#L9-L59) and [`Box.exists_box`, `Traces.lean:28-45`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Traces.lean#L28-L45)).**
   - First, `Box.exists_box` shows $\|\chi_i(\sigma)\|_\ell \le 1$ for all $\sigma \in \mathrm{Gal}_\mathbb{Q}$: if $\|\chi_i(\sigma)\|_\ell > 1$ anywhere, continuity gives an open set of positive window weight (`exists_weight`) where $\|\chi_i\|_\ell > 1$, contradicting the fact that $\varphi_i(f(\theta(\omega))) \in \mathbb{Z} \subset \mathbb{Z}_\ell$ and $\|\chi_i - \varphi_i \circ f\|_\ell \le 1$ at most places in the logarithmic windows. Hence $\chi_i$ takes values in $\mathbb{Z}_\ell$.
   - Next, [`Residues.finite_translates`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/TranslateBasis.lean#L9-L17) and [`Residues.exists_basis`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/TranslateBasis.lean#L19-L29) use the fact that $\mathrm{translates}_{\mathbb{Z}_\ell}(\chi_i)$ is finitely generated and torsion-free (hence flat) over $\mathbb{Z}_\ell$ (`Module.exists_basis_of_span_of_flat`) to choose finitely many group elements $g_0, \dots, g_{s-1} \in \mathrm{Gal}_\mathbb{Q}$ whose translates $\sigma \mapsto \chi_i(\sigma g_j)$ **themselves form a free $\mathbb{Z}_\ell$-lattice basis** of $\mathrm{translates}_{\mathbb{Z}_\ell}(\chi_i)$.
   - Writing right translation in this lattice basis, [`exists_module`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Residues/TranslateBasis.lean#L31-L59) constructs a continuous homomorphism
     $$B.\mathrm{act} : \mathrm{Gal}_\mathbb{Q} \longrightarrow_{\mathrm{cont}} M_s(\mathbb{Z}_\ell)$$
     (acting invertibly since $\mathrm{Gal}_\mathbb{Q}$ is a group), a linear functional $B.\mathrm{form} \in (\mathbb{Z}_\ell^s)^*$ (namely $B.\mathrm{form}_j = \chi_i(g_j)$), and a vector $B.y \in \mathbb{Z}_\ell^s$ (the coordinates of $\chi_i$ in the basis $\{\chi_i(\cdot g_j)\}$) satisfying three exact properties stored in [`Box`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Boxes/Defs.lean#L25-L29):
     1. **Recovery of $\chi_i$:** $\chi_i(\sigma) = B.\mathrm{val}(B.y)(\sigma) = B.\mathrm{form} \cdot (B.\mathrm{act}(\sigma) B.y)$ for all $\sigma \in \mathrm{Gal}_\mathbb{Q}$.
     2. **Lattice-basis orbit (`B.basis'`):** $B.\mathrm{act}(g_j) B.y = e_j$ (`Pi.single j 1`) for every $j \in \mathrm{Fin}\ s$. Thus the chosen translates $g_j$ map $B.y$ directly onto the standard basis vectors of $\mathbb{Z}_\ell^s$ (no span-to-orbit inference is needed).
     3. **Vector detection (`B.faithful`):** for any $w \in \mathbb{Z}_\ell^s$, if $B.\mathrm{form} \cdot (B.\mathrm{act}(\sigma) w) = 0$ for all $\sigma \in \mathrm{Gal}_\mathbb{Q}$, then $w = 0$. This says that **all translated matrix coefficients $\sigma \mapsto B.\mathrm{form} \cdot (B.\mathrm{act}(\sigma) w)$ jointly detect a vector $w \in \mathbb{Z}_\ell^s$**; it does **not** mean the group homomorphism $B.\mathrm{act}$ is faithful (its kernel $\ker(B.\mathrm{act})$ can be large, e.g., an index-$2$ subgroup for a quadratic character).

2. **Unramifiedness on a cofinite set of primes ([`Box.unramified`, `RamifiedPlaces/Main.lean:10-14`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RamifiedPlaces/Main.lean#L10-L14)).** Invoking `B.unramified_of` and `S.exists_plane` (`P.noDiffusion`) shows that for cofinitely many rational primes $p$, $B.\mathrm{act}(\tau) = 1$ for all $\tau \in \mathrm{inertia}(p)$.

3. **Transferring the Weil polynomial recurrence to $\mathrm{Gal}_\mathbb{Q}$ ([`Box.obeys`, `AdicRelations.lean:122-158`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/AdicRelations.lean#L122-L158)).** For each $j \in \mathrm{Fin}\ s$, consider the open subset of the unit band
   $$V(j) = \bigl\{g \in Z : Z.\mathrm{pos}(g) \in (0, 1) \;\land\; \|B.\mathrm{act}(T.\mathrm{galois}(g))^{-1} B.y - e_j\|_\ell < 1\bigr\}.$$
   Because `B.basis' j` gives $\sigma_j \in \mathrm{Gal}_\mathbb{Q}$ with $B.\mathrm{act}(\sigma_j) B.y = e_j$, lifting $\sigma_j$ via $T.\mathrm{surjective}$ to $z \in Z$ and setting $g = z^{-1} \cdot Z.\mathrm{real}(Z.\mathrm{pos}(z) + \tfrac{1}{2})$ lands directly inside $V(j)$, proving every $V(j)$ is nonempty and hence has strictly positive Haar measure $\ge \varepsilon > 0$. Now let $Q \in \mathbb{Z}[X]$ be the Weil polynomial of $f$ at a good prime $p$, and set $A = Q(B.\mathrm{act}(S.T.\mathrm{galois}(S.T.\mathrm{cls}\ p))) \in M_s(\mathbb{Z}_\ell)$. If $A \neq 0$, pick a largest-norm entry $A_{i'j'}$ with valuation $v$. For every $g \in V(j')$, writing $B.\mathrm{act}(T.\mathrm{galois}(g))^{-1} B.y = e_{j'} + u$ with $\|u\|_\ell < 1$ makes $\|A u\|_\ell < \|A_{i'j'}\|_\ell = \|A e_{j'}\|_\ell$, so the ultrametric strict maximum gives $\|A \cdot B.\mathrm{act}(T.\mathrm{galois}(g))^{-1} B.y\|_\ell = \|A_{i'j'}\|_\ell = \ell^{-v}$. That contradicts `B.nearly_residual`, which bounds the measure of places with residual norm $\ge \ell^{-v}$ strictly below $\mu(V(j'))$. Hence $A = 0$, and therefore `Obeys (B.val B.y) F Q` holds for every Frobenius $F \in \mathrm{IsFrobMod}(p)$.

4. **Countable intersection over precisions and powers, then backward ultrametric induction ([`Box.exact`, `ExactIdentity.lean:66-89`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L66-L89)).** Fix a good prime $p \neq \ell$ where both $B.M.\rho$ and $B.\mathrm{act} \circ T.\mathrm{galois}$ vanish on $T.\mathrm{inertia}(p)$.
   - For each precision index $j \in \mathbb{N}$ ($\varepsilon = 1/(j+1)$), [`Box.eventually_near`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L31-L64) supplies a threshold $M_j \in \mathbb{N}$ such that for every integer power $m \ge M_j$, there is a full-measure set of places $v$ above $p$ (`∀ᵐ v ∂placesOver D p`) on which, whenever $f(\theta(p,v)^m)$ satisfies the Weil bound `Rigid.Small`, the $\ell$-adic discrepancy
     $$\Delta_v(m) = \varphi_i\bigl(f(\theta(p,v)^m)\bigr) - (B.\mathrm{val}\ B.y)\bigl(S.T.\mathrm{galois}(\theta(p,v)^m)\bigr) \in \mathbb{Q}_\ell$$
     satisfies $\|\Delta_v(m)\|_\ell \le \frac{1}{j+1}$.
   - **Countable intersection ([`ExactIdentity.lean:81-82`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L81-L82)):** before applying the recurrence, `Box.exact` intersects these full-measure sets over the countable index set of **all precisions $j \in \mathbb{N}$ and all powers $m \ge M_j$** (`ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 (h j m)`). This produces a **single** full-measure set of places $v$ above $p$ on which $\|\Delta_v(m)\|_\ell \le 1/(j+1)$ holds simultaneously for all $j \in \mathbb{N}$ and all $m \ge M_j$ — i.e., $\Delta_v(m) \to 0$ in $\mathbb{Q}_\ell$ as $m \to \infty$.
   - **Backward ultrametric recurrence ([`eq_zero_of_tendsto`, lines 66-76](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L66-L76)):** for any $v$ in that full-measure intersection (where both terms obey the same $Q \in \mathbb{Z}[X]$), we have $\sum_{k=0}^{\deg Q} Q_k\,\Delta_v(m+k) = 0$ for all $m \ge 0$. Because $p \neq \ell$ and $|Q(0)| = p^{R.a \cdot \deg Q / 2}$, we have $\ell \nmid Q(0)$, so $\|Q(0)\|_\ell = 1$ while $\|Q_k\|_\ell \le 1$ for $k \ge 1$. Solving for $\Delta_v(m)$ gives
     $$Q(0)\,\Delta_v(m) = -\sum_{k=1}^{\deg Q} Q_k\,\Delta_v(m+k) \implies \|\Delta_v(m)\|_\ell \le \max_{1 \le k \le \deg Q} \|\Delta_v(m+k)\|_\ell.$$
     Downward induction from $M_j$ to $0$ yields $\|\Delta_v(m)\|_\ell \le \frac{1}{j+1}$ for **all** $m \ge 0$ and all $j \in \mathbb{N}$, forcing **$\Delta_v(m) = 0$ identically for every $m \in \mathbb{N}$** at almost every $v$ above $p$.

5. **Cofinite primes vs. exact equality for every eligible lift ([`Box.val_eq` & `Box.isVirtual`, `Traces.lean:49-90`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Traces.lean#L49-L90)).**
   - The exceptional set of rational primes excluded by `Box.val_eq` is finite (primes where $p = \ell$, or $B.\mathrm{act}$ is ramified, or any of `B.eventually_good`, `B.obeys`, `B.weil.small`, `B.weil.poly` fails).
   - At **each** prime $p$ in the remaining **cofinite** set, the equality is **exact for every eligible lift** ($z \in S.T.\mathrm{InClass}(p)$, $F \in \mathrm{IsFrobMod}(p)$, $m \in \mathbb{N}$). Specifically, let $U = \{y \in Z : (B.\mathrm{val}\ B.y)(T.\mathrm{galois}(y)^m) \neq \varphi_i(f(T.\mathrm{cls}(p)^m))\}$; $U$ is open and right-invariant under $T.\mathrm{inertia}(p)$. Rather than measuring $U$ by ambient Haar measure on $Z$, [`T.law p`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Defs.lean#L117-L118) equates the Frobenius-class measure $\mathrm{placesOver}\ D\ p\ \{v \mid \theta(p,v) \in U\}$ with the Haar volume of the set of **conjugators in the unit band** whose conjugate lands in $U$:
     $$\mathrm{placesOver}\ D\ p\ \{v \mid \theta(p,v) \in U\} = \mathrm{volume}\bigl\{h \in \mathrm{unitBand}\ Z\ 0 \;\big|\; h \cdot T.\mathrm{cls}(p) \cdot h^{-1} \in U\bigr\}.$$
     By `Box.exact`, the left-hand side is $0$, so this set of conjugators in the unit band has measure $0$. If a counterexample $F \in \mathrm{IsFrobMod}(p)$ existed, conjugacy modulo inertia and surjectivity of $T.\mathrm{galois}$ would yield $g \in Z$ with $g \cdot T.\mathrm{cls}(p) \cdot g^{-1} \in U$; translating $g$ along the central real flow to $g_0 = g \cdot Z.\mathrm{real}(\tfrac{1}{2} - Z.\mathrm{pos}(g))$ preserves $g_0 \cdot T.\mathrm{cls}(p) \cdot g_0^{-1} \in U$ while placing $g_0$ in the open interior $Z.\mathrm{pos}(h) \in (0, 1)$ of the unit band. Pulling back the open set $U$ along the continuous conjugation map $h \mapsto h \cdot T.\mathrm{cls}(p) \cdot h^{-1}$ and intersecting with $\{h : Z.\mathrm{pos}(h) \in (0, 1)\}$ therefore gives a **nonempty open set of conjugators in the unit band**, contradicting measure zero.
   - Together with [`exists_form_le`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Traces.lean#L16-L26) (bounding $|\varphi_i(f(z^n))| \le C \cdot r \cdot (\sqrt{p})^{R.a \cdot n}$ via nondegeneracy of the trace pairing on $F/\mathbb{Q}$), this establishes `IsVirtual B.r B.a (B.val B.y)` ([`Companions/Defs.lean:28-33`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Defs.lean#L28-L33)).

---

### Step 4: Turning virtual $\mathbb{Q}_\ell$-valued functions into genuine motives (`IsVirtual.mem_motives`)

**Source:** [`VirtualSystems/Main.lean:15-154`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/Main.lean#L15-L154) and [`VirtualSystems/ComplexMultiplicities.lean:11-253`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/ComplexMultiplicities.lean#L11-L253).

An `IsVirtual` function $\chi_i : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ is still only a continuous function with finite-dimensional translates whose Frobenius values are integers obeying squarefree Weil polynomials — not yet known to be a linear combination of traces of genuine $\ell$-adic representations (`motives ι`). [`IsVirtual.mem_motives`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/Main.lean#L139-L154) bridges this gap in three steps:

1. **Shifting to an `Integral` system (`IsVirtual.exists_integral`, lines 86-137).** Choose an open normal subgroup $H \triangleleft \mathrm{Gal}_\mathbb{Q}$ ramified at all primes below the bad-prime threshold $B$ (`exists_ramified`, lines 32-42, built from cyclotomic extensions $\mathbb{Q}(\zeta_{p^2})$), and add a sufficiently large multiple $n \cdot \mathbf{1}_H$ so that the shifted function $\tilde{\chi} = \chi_i + n \cdot \mathbf{1}_H$ satisfies `Integral`. Rationality at $j = 0$ ($\chi_i(1) = \chi_i(F^0)$) is recovered from $\chi_i(F^1), \dots, \chi_i(F^{\deg Q}) \in \mathbb{Z}$ via $Q(0)\chi_i(1) = -\sum_{j \ge 1} Q_j \chi_i(F^j)$ and $Q(0) \neq 0$ (lines 114-121).
2. **Expanding $\iota \circ \chi_i$ into irreducible complex representation characters (`IsVirtual.mem_span`, lines 79-84).** Using Chebotarev density and the fact that each Weil polynomial $Q$ is squarefree (no nilpotent part on Frobenius elements), the finite-dimensional module $\mathrm{translates}(\chi_i)$ becomes semisimple over $\mathbb{C}$, so $\iota \circ \tilde{\chi} = \sum_{j=1}^k m_j u_j$ is a finite $\mathbb{C}$-linear combination of distinct irreducible complex representation characters $u_j$ of $\mathrm{Gal}_\mathbb{Q}$ ($m_j \in \mathbb{C}^\times$).
3. **Clearing complex multiplicities via `Relations.Rationality ℓ` (`Parts.isMotive`, `ComplexMultiplicities.lean:233-253`).** Why must each constituent $u_j$ actually be a **motive** (`IsMotive ι ⊤ u_j`, i.e., a piece of a genuine $\mathbb{Q}_\ell$-system `IsSystem ι ⊤`) rather than an arbitrary complex character whose coefficients $m_j$ merely happen to sum to a $\mathbb{Q}_\ell$-valued function?
   - `Virtual.instRationality` ([`VirtualSystems/Main.lean:15-21`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/Main.lean#L15-L21)) supplies the external `Relations.Rationality ℓ` instance, guaranteeing that $\mathbb{Q}$-linear combinations of Frobenius-power convolutions of $\tilde{\chi}$ remain rational at all Frobenius powers.
   - [`Parts`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/ComplexMultiplicities.lean#L11-L20) builds a finite $\mathbb{Q}$-basis of character combinations out of the Galois-orbit sums of the $u_j$ (showing closure under multiplication and inversion in the multiplicity field via `Parts.basis_mem`, `Parts.mul_mem`, `Parts.inv_mem`), and proves that each $u_j$ occurs as a piece of an actual `IsSystem ι ⊤`, i.e., `IsMotive ι ⊤ u_j`.
   - Subtracting off the Artin system $n \cdot \mathbf{1}_H$ puts $\iota \circ \chi_i \in \mathrm{motives}\ \iota$.

Finally, [`IsWeilFunction.exists_motives`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RealTraces.lean#L28-L31) recombines the $\mathcal{O}_F$-basis coordinates:
$$\chi = \sum_{i=1}^t \omega_i \cdot (\iota \circ \chi_i) \in \mathrm{motives}\ \iota,$$
and for cofinitely many $p$, all $z \in \mathrm{InClass}(p)$, and all $n > 0$, $\mathrm{realTrace}(R)(z^n) = \chi(S.T.\mathrm{galois}(z^n))$.

---

### Step 5: Weight separation and extracting each piece of `character R` (`exists_motive` $\to$ `exists_matches` $\to$ `exists_sum`)

**Source:** [`UnitaryCharacters.lean:29-111`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L29-L111) and [`Representations/Main.lean:10-43`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L43).

At this point we have $\chi \in \mathrm{motives}\ \iota$ on $\mathrm{Gal}_\mathbb{Q}$ matching the **real induced doubled trace** $\mathrm{realTrace}(R) = e^{R.a \cdot Z.\mathrm{pos}/2} \cdot \mathrm{doubled}(R)$. We must recover a matching motive specifically for each irreducible piece $\psi$ of $\mathrm{character}(R)$ on $R.H = \mathrm{pre}\ S.T\ k.\mathrm{fixingSubgroup}$.

1. **Restriction to $\operatorname{Gal}_k$ ([`restrict_mem_span`, `UnitaryCharacters.lean:67-73`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L67-L73)).** Multiplying $\chi$ by the indicator $\mathbf{1}_{\operatorname{Gal}_k}$ restricts every motivic summand from $\mathrm{Gal}_\mathbb{Q}$ to $k.\mathrm{fixingSubgroup}$ and splits it into irreducible motives on $k.\mathrm{fixingSubgroup}$:
   $$\mathbf{1}_{\operatorname{Gal}_k} \cdot \chi = \sum_{i=1}^N b_i u_i, \qquad b_i \in \mathbb{C},\quad \mathrm{IsMotive}\ \iota\ k.\mathrm{fixingSubgroup}\ u_i.$$
2. **Pairing each motive with a unitary periodic cover partner ([`exists_partner`, lines 88-92](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L88-L92)).** For each $u_i$, the external purity theorem `PureMotives.exists_weight` assigns an integer weight $w_i \ge 0$ (`OfWeight u_i w_i`), and the external packet theorem `exists_isPartner` ([`Packets/Positions.lean:85-100`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Packets/Positions.lean#L85-L100)) supplies an irreducible unitary periodic cover function $\pi_i : Z \to \mathbb{C}$ satisfying $\mathrm{Matches}\ S.T\ w_i\ u_i\ \pi_i$.
3. **Asymptotic weight separation ([`eq_zero_of_weights` & `eq_sum_of_weights`, lines 29-54](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L29-L54)).** On $\mathrm{cofiniteFrobeniusFilter}\ S.T$, the restricted doubled character $\varphi = \mathbf{1}_{R.H} \cdot \mathrm{doubled}(R)$ satisfies
   $$e^{R.a \cdot Z.\mathrm{pos}(z)/2}\,\varphi(z) = \sum_{i=1}^N b_i\, e^{w_i \cdot Z.\mathrm{pos}(z)/2}\,\pi_i(z).$$
   Grouping terms by weight $v$ produces $\sum_{v \in s} e^{v \cdot Z.\mathrm{pos}(z)/2}\,\Phi_v(z) = 0$ with each $\Phi_v \in \mathrm{periodic}\ Z$. Inducting downwards on the largest weight $v_{\max} \in s$: for any $z \in Z$, `exists_approach S.T z` gives a filter refining $\mathrm{cofiniteFrobeniusFilter}\ S.T$ along which $Z.\mathrm{pos} \to +\infty$ (`tendsto_pos`) while every periodic function converges to its value at $z$. Dividing by $e^{v_{\max} \cdot Z.\mathrm{pos}/2}$ kills every strictly smaller weight $v < v_{\max}$ (since $e^{(v - v_{\max})\cdot Z.\mathrm{pos}/2} \to 0$) and forces $\Phi_{v_{\max}}(z) = 0$ for **all** $z \in Z$. Repeating down through all weights yields **exact pointwise equality on all of $Z$**:
   $$\mathbf{1}_{R.H} \cdot \mathrm{doubled}(R) = \sum_{w_i = R.a} b_i \pi_i.$$
4. **Extracting the pieces of $\mathrm{character}(R)$ ([`exists_motive`, lines 96-111](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L96-L111)).** By Frobenius reciprocity ([`mem_pieces_restrict`, `InducedTrace.lean:56-62`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/InducedTrace.lean#L56-L62)), every irreducible constituent $\psi$ of $\mathrm{character}(R)$ on $R.H$ also appears as an irreducible constituent of $\mathbf{1}_{R.H} \cdot \mathrm{doubled}(R)$. Since each $\pi_i$ is irreducible (`(p i).unitary.isIrr`), linear independence of irreducible characters ([`mem_of_mem_span`, lines 56-64](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L56-L64)) forces $\psi = \pi_i$ for some index $i$ with $w_i = R.a$. Thus $u_i$ is an irreducible motive of weight $R.a$ on $k.\mathrm{fixingSubgroup}$ satisfying $\mathrm{Matches}\ S.T\ R.a\ u_i\ \psi$.
5. **Summing pieces and lifting from $Z$ to $Z'$ ([`exists_matches` & `exists_sum`, `Representations/Main.lean:10-43`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L10-L43)).** Mapping the multiset $\mathrm{pieces}(R.H, \mathrm{character}\ R)$ through $\psi \mapsto u_\psi$ produces $s : \mathrm{Multiset}(\mathrm{Gal}_\mathbb{Q} \to \mathbb{C})$ of the exact same cardinality, and induction with `Matches.add` yields $\mathrm{Matches}\ S.T\ R.a\ s.\mathrm{sum}\ (\mathrm{character}\ R)$. In `exists_sum`, pulling $R : \mathrm{Rep}\ Z'$ back along $q : Z \to Z'$ (`Join.comap R f`) applies `exists_matches`, deduces $\dim(s.\mathrm{sum}) = R.d$ from `Matches.dim_eq` (taking $j = 0$ in `Matches`), and deduces $R.\mathrm{tr}(q(z^n)) = s.\mathrm{sum}(S.T.\mathrm{galois}(z^n))$ for all $n \in \mathbb{N}$ at every eligible lift $z \in \mathrm{InClass}(p)$ on a cofinite set of primes $p$.

---

## 4. Why the $\ell$-adic Representation Is Genuine and Continuous (Not Merely Transported Through $j$)

**Source:** [`AdicMotives.lean:18-41`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/AdicMotives.lean#L18-L41), [`Systems/Semisimple.lean:57-91`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Semisimple.lean#L57-L91), and [`Systems/Spans.lean:33-35`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Spans.lean#L33-L35).

At the end of `exists_sum`, we have a sum of complex-valued motivic characters $u = s.\mathrm{sum} : \mathrm{Gal}_\mathbb{Q} \to \mathbb{C}$ (supported on $H = k.\mathrm{fixingSubgroup}$) and an abstract field isomorphism $j : \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$.

If you only knew that $u$ is the character of a complex representation $\rho : H \to \mathrm{GL}_d(\mathbb{C})$ and defined $r = j^{-1} \circ \rho : H \to \mathrm{GL}_d(\overline{\mathbb{Q}}_\ell)$, there would be **no reason** for $r$ to be continuous in the $\ell$-adic topology: $j^{-1} : \mathbb{C} \to \overline{\mathbb{Q}}_\ell$ is totally discontinuous.

The proof in [`exists_continuous`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/AdicMotives.lean#L25-L41) succeeds because **two independent algebraic/topological mechanisms work together**:

### Mechanism A: Continuity of the character $j^{-1} \circ u : \mathrm{Gal}_\mathbb{Q} \to \overline{\mathbb{Q}}_\ell$

By definition, each motivic summand $u_i \in s$ satisfies `IsMotive ι k.fixingSubgroup u_i`, where $\iota = j \circ \mathrm{algebraMap}_{\mathbb{Q}_\ell \to \overline{\mathbb{Q}}_\ell}$. That means $u_i$ is a constituent of a genuine $\ell$-adic system (`IsSystem`), and hence $u_i$ (and therefore $u = s.\mathrm{sum}$) belongs to the $\mathbb{C}$-subalgebra
$$\mathrm{adic}(\iota) = \mathbb{C}\text{-subalgebra of }(\mathrm{Gal}_\mathbb{Q} \to \mathbb{C})\text{ generated by }\bigl\{\sigma \mapsto \iota(x(\sigma)) \;\big|\; x \in C(\mathrm{Gal}_\mathbb{Q}, \mathbb{Q}_\ell)\bigr\}$$
([`Systems/Defs.lean:160`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Defs.lean#L160)). The generators $x$ are genuinely continuous into $\mathbb{Q}_\ell$ because they came directly from the continuous $\mathbb{Q}_\ell$-valued functions built in Steps 2–4 via `S.superrigid`, `Residues.exists_factor`, `Residues.exists_most`, and `Box.val` — never by applying $j^{-1}$ to a complex function.

[`continuous_of_adic`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/AdicMotives.lean#L18-L22) proves that for any $u \in \mathrm{adic}(j \circ \mathrm{algebraMap}_{\mathbb{Q}_\ell \to \overline{\mathbb{Q}}_\ell})$, the function $\sigma \mapsto j^{-1}(u(\sigma))$ is continuous into $\overline{\mathbb{Q}}_\ell$ by structural induction on `Algebra.adjoin`:
- On a generator $\sigma \mapsto j(\mathrm{algebraMap}(x(\sigma)))$ with $x \in C(\mathrm{Gal}_\mathbb{Q}, \mathbb{Q}_\ell)$, $j^{-1}$ cancels $j$ identically:
  $$j^{-1}\bigl(j(\mathrm{algebraMap}(x(\sigma)))\bigr) = \mathrm{algebraMap}(x(\sigma)),$$
  which is continuous because $x : \mathrm{Gal}_\mathbb{Q} \to \mathbb{Q}_\ell$ and $\mathrm{algebraMap} : \mathbb{Q}_\ell \hookrightarrow \overline{\mathbb{Q}}_\ell$ are both continuous.
- On a constant scalar $c \in \mathbb{C}$, $\sigma \mapsto j^{-1}(c)$ is constant, hence continuous.
- Sums and products of continuous $\overline{\mathbb{Q}}_\ell$-valued functions are continuous.

Thus $j^{-1}$ is **only ever evaluated on constants** (scalars of the linear combination, such as the $\mathcal{O}_F$-basis elements $\omega_i$ and complex multiplicities) and cancels $j$ on the variable $\mathbb{Q}_\ell$-valued generators.

### Mechanism B: From continuity of the trace to continuity of every matrix entry via `Tight` (semisimplicity)

Knowing that the *trace* $\sigma \mapsto \operatorname{tr}(r(\sigma)) = j^{-1}(u(\sigma))$ is continuous does not automatically make a matrix representation continuous (for instance, a non-split upper-triangular extension $\begin{pmatrix} 1 & c(\sigma) \\ 0 & 1 \end{pmatrix}$ has constant trace $2$ even if $c : H \to \overline{\mathbb{Q}}_\ell$ is wildly discontinuous).

`exists_continuous` ([`AdicMotives.lean:25-41`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/AdicMotives.lean#L25-L41)) eliminates this obstruction by choosing a **semisimple** realization:

1. Over $\mathbb{C}$, realize $u = s.\mathrm{sum}$ as $\mathrm{char}(\rho)$ for a representation $\rho : H \to M_d(\mathbb{C})$ that is **tight** (`Tight ρ`, equivalent in characteristic $0$ to `IsSemisimple ρ` by `isSemisimple_iff`), and irreducible if `IsIrr H u`.
2. Define the matrix homomorphism $r : H \to M_d(\overline{\mathbb{Q}}_\ell)$ by applying $j^{-1}$ entrywise: $r(\sigma) = \rho(\sigma).\mathrm{map}(j^{-1})$.
3. **Key algebraic lemma ([`tight_map`, `Semisimple.lean:87-91`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Semisimple.lean#L87-L91)):** `Tight` is invariant under field homomorphisms, so `Tight r` holds.
4. **What `Tight r` gives ([`tight_iff`, `Semisimple.lean:58-68`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Semisimple.lean#L58-L68)):** Let $V = \operatorname{span}_{\overline{\mathbb{Q}}_\ell}\{r(g) : g \in H\} \subseteq M_d(\overline{\mathbb{Q}}_\ell)$. `Tight r` says the trace pairing $(X, Y) \mapsto \operatorname{tr}(XY)$ is nondegenerate on $V$. Therefore, for **every** matrix $A \in M_d(\overline{\mathbb{Q}}_\ell)$, the linear functional $X \mapsto \operatorname{tr}(XA)$ on $V$ is represented by some $Y = \sum_m c_m r(g_m) \in V$, which gives
   $$\operatorname{tr}(r(\sigma) A) = \sum_m c_m \operatorname{tr}(r(\sigma g_m)) = \sum_m c_m \, \mathrm{char}(r)(\sigma g_m) \in \mathrm{translates}_H(\mathrm{char}\ r).$$
5. Taking $A = E_{ba}$ (the matrix unit with a single $1$ in position $(b, a)$) gives $\operatorname{tr}(r(\sigma) E_{ba}) = r(\sigma)_{ab}$. Thus **every matrix entry** $\sigma \mapsto r(\sigma)_{ab}$ is a finite $\overline{\mathbb{Q}}_\ell$-linear combination of right translates of the continuous function $\mathrm{char}(r) = j^{-1} \circ u$.
6. By [`continuous_of_mem_translates`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/Spans.lean#L33-L35), every matrix entry of $r$ is continuous, so $r : H \to M_d(\overline{\mathbb{Q}}_\ell)$ is continuous; since $r(\sigma)^{-1} = r(\sigma^{-1})$ is also continuous, `Units.continuous_iff` upgrades $r$ to a continuous homomorphism $H \to_{\mathrm{cont}} \mathrm{GL}_d(\overline{\mathbb{Q}}_\ell)$.

---

## 5. Recovering the Semisimple Matrix Representation, Unramifiedness, and Irreducibility

### 5.1 Semisimplicity and inertia kernel

In [`Stage.HasClasses.exists_galois`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48):

- **Semisimplicity** comes directly from `Tight r` via `isSemisimple_iff.2 t` in `exists_continuous`.
- **Unramifiedness** comes from the kernel property of tight (semisimple) representations: `mem_kernel_char` proves that for a semisimple representation, $r(\sigma) = 1 \iff \sigma \in \ker(\mathrm{char}\ r)$ (i.e., $\mathrm{char}(r)(\tau \sigma) = \mathrm{char}(r)(\tau)$ for all $\tau$). Since each motivic summand $u_i \in s$ is unramified at cofinitely many rational primes (`(mot u m).1.eventually_good`), their finite sum $s.\mathrm{sum}$ has $\mathrm{Motives.inertia}(p) \le \ker(s.\mathrm{sum})$ for cofinitely many $p$, whence $r(\sigma) = 1$ on $\mathrm{Motives.inertia}(p) \cap k.\mathrm{fixingSubgroup}$ for cofinitely many $p$, and hence on $\mathrm{InInertiaAt}\ \mathfrak{p}$ for cofinitely many primes $\mathfrak{p}$ of $k$.

### 5.2 Irreducibility: passed from an irreducible cover vs. separate input in the automorphic application

It is essential to keep **two distinct irreducibility facts** separated:

1. **Irreducibility passed through Chapter 4A (conditional on an irreducible cover representation $R.\rho$).** Both `exists_sum` ([`Representations/Main.lean:38-42`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/Main.lean#L38-L42)) and `Stage.HasClasses.exists_galois` ([`Companions/Main.lean:38-41`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L38-L41)) preserve irreducibility:
   - If the cover representation $R.\rho : R.H \to U(R.d)$ is irreducible, then its pullback along the surjection $q : Z \to Z'$ is irreducible, so $\mathrm{pieces}(R.H, \mathrm{character}(\mathrm{comap}\ R\ f))$ is a singleton (`IsIrr.pieces_eq`).
   - Since `exists_matches` preserves the number of irreducible constituents (`s.card = (pieces ...).card`), we get $s = \{u\}$ with `IsIrr k.fixingSubgroup u`.
   - `exists_continuous` then chooses an irreducible $\rho : k.\mathrm{fixingSubgroup} \to M_d(\mathbb{C})$, and [`irreducible_map`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/AdicMotives.lean#L9-L16) proves that applying the ring isomorphism $j^{-1}$ preserves irreducibility of a matrix representation.
2. **Separate irreducibility input in the automorphic-to-Galois application.** When Chapter 4A is plugged into the automorphic-to-Galois direction via the `HasCompanions` instance ([`Assembly/Purity/Companions.lean:8-13`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/Purity/Companions.lean#L8-L13)) and `Join.compatible` ([`Assembly/CoverTheorems.lean:79-98`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/CoverTheorems.lean#L79-L98)):
   - `HasCompanions.galois` explicitly **discards** the conditional irreducibility clause (`obtain ⟨r, -, -, -, e⟩ := h.exists_galois ...`) because the cover representation $R.\rho$ supplied by the automorphic cover theorem is not asserted to be irreducible.
   - Instead, irreducibility of the $\ell$-adic Galois representation attached to a unitary algebraic cuspidal automorphic representation on $\mathrm{GL}_r / F$ is established **separately** in [`Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/IrreducibleGeometric.lean:34-70`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/IrreducibleGeometric.lean#L34-L70): one applies `CuspFormDescent.automorphic` to the Galois representation $\rho$ to obtain a unitary tempered isobaric sum $\pi = \boxplus_{i=1}^s f_i$ whose Satake parameters match those of the original cusp form $g$ at cofinitely many places, and then [`one_term`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/IrreducibleGeometric.lean#L12-L30) computes the prime-mean inner product $\sum_{i,j} \langle f_i, f_j \rangle = \langle g, g \rangle = 1$ with $\langle f_i, f_i \rangle = 1$ and $\langle f_i, f_j \rangle \ge 0$, forcing $s = 1$ and hence irreducibility of $\rho$.

(By contrast, `HasCompanions.motive` in [`Purity/Companions.lean:14-19`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/Purity/Companions.lean#L14-L19) *does* take the irreducibility hypothesis `irr` on $R.\rho$ and uses `one` from `exists_motives` to extract a single motive `U`.)

---

## 6. Worked Example 1: A Rank-One Finite Character

Take $k = \mathbb{Q}$ ($k.\mathrm{fixingSubgroup} = \mathrm{Gal}_\mathbb{Q}$), rank $d = 1$, weight $a = 0$, and let $\varepsilon : \mathrm{Gal}_\mathbb{Q} \to \{\pm 1\} \subset U(1)$ be the quadratic Dirichlet character attached to $\mathbb{Q}(i)/\mathbb{Q}$ (so $\varepsilon(\mathrm{Frob}_p) = (-1)^{(p-1)/2}$ for odd primes $p$, and $\varepsilon$ is unramified outside $2$). Pull $\varepsilon$ back to $Z$ along $S.T.\mathrm{galois}$ to get a weighted cover representation $R : \mathrm{Rep}\ Z$ with $R.H = Z$, $R.d = 1$, $R.a = 0$, $R.\rho(z) = (\varepsilon(S.T.\mathrm{galois}(z))) \in U(1)$, and $R.\Theta(z) = R.\rho(z)$ (since $a = 0$).

### Path A: The direct Artin shortcut (`Assembly/ArtinRepresentations.lean`)

When the image of $\rho$ is **finite**, the codebase has a direct bypass that needs neither superrigidity nor boxes: [`Join.isArtin`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/ArtinRepresentations.lean#L48-L60).
- Because $\operatorname{im}(\rho) = \{\pm 1\}$ is finite and $U(1)$ is $T_1$, $\ker(\rho)$ is an open subgroup of $Z$ ([`isOpen_ker`, lines 39-42](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/ArtinRepresentations.lean#L39-L42)).
- By `S.Existence`, $\ker(S.T.\mathrm{galois}) \le \ker(\rho)$.
- Since `toGalois n` is an open continuous surjection (`isOpenMap_of_sigmaCompact`), $\rho$ factors immediately as $\rho = r \circ \mathrm{toGalois}\ n$ with $r : \mathrm{Gal}_\mathbb{Q} \to U(1)$ continuous of finite image, unramified at cofinitely many primes (since $\ker(r)$ is an open neighborhood of $1$ in $\mathrm{Gal}_\mathbb{Q}$, [`eventually_inertia`, lines 44-46](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/ArtinRepresentations.lean#L44-L46)).

### Path B: Tracing the same example through the general Chapter 4A pipeline

Running $R$ through `exists_weilFunction` $\to$ `exists_motives` $\to$ `exists_motive` $\to$ `exists_galois` shows every stage explicitly:

1. **Weil bounds (`R.IsWeil`).** Coefficient field $E = \mathbb{Q}$. For every odd $p$ and $z \in \mathrm{InClass}(p)$, $R.\mathrm{tr}(z^n) = \varepsilon(\mathrm{Frob}_p)^n \in \{\pm 1\} \subset \mathbb{Z}$, and the single eigenvalue $\alpha = \pm 1$ is an algebraic integer with $|\alpha'| = 1 = (\sqrt{p})^0$ for all conjugates.
2. **`exists_weilFunction`.** Here $R.H = Z$ (index $1$, so $m = 1$) and $\varepsilon$ is already real-valued, so
   $$\mathrm{doubled}(R)(z) = 2\varepsilon(S.T.\mathrm{galois}(z)), \qquad \mathrm{realTrace}(R)(z) = 2\varepsilon(S.T.\mathrm{galois}(z)), \qquad F = \mathbb{Q}.$$
   At an odd prime $p$, the eigenvalue of $R.\Theta(\mathrm{cls}(p))$ is $\alpha_p = (-1)^{(p-1)/2} \in \{\pm 1\}$, so the minimal polynomial $Q_p(X) = X - \alpha_p \in \mathbb{Z}[X]$ is monic of degree $1$ with $|Q_p(0)| = 1$ (never divisible by $\ell$). Indeed, $\mathrm{realTrace}(R)(x z) - \alpha_p \, \mathrm{realTrace}(R)(x) = 0$.
3. **`exists_residue` and `Box`.** Since $F = \mathbb{Q}$ has $\mathbb{Z}$-basis $\{1\}$, there is one coordinate projection $\varphi_1 = \mathrm{id}_\mathbb{Q}$. The continuous function $\chi(\sigma) = 2\varepsilon(\sigma) \in \mathbb{Q}_\ell$ has $1$-dimensional translate span $\mathbb{Q}_\ell \cdot \varepsilon$, and equals $\varphi_1(\mathrm{realTrace}(R))$ with zero error at all odd primes. Over $\mathbb{Z}_\ell$, the single translate $g_0 = 1$ gives a lattice basis of $\mathrm{translates}_{\mathbb{Z}_\ell}(\chi) = \mathbb{Z}_\ell \cdot (2\varepsilon)$; `exists_module` yields the rank-$1$ matrix action $B.\mathrm{act}(\sigma) = (\varepsilon(\sigma)) \in M_1(\mathbb{Z}_\ell)$ with $B.y = (1)$, $B.\mathrm{form} = (2)$, $B.\mathrm{act}(1) B.y = e_0$, and vector detection `B.faithful` (note that $\ker(B.\mathrm{act}) = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}(i))$ is nontrivial, illustrating that `B.faithful` detects vectors in $\mathbb{Z}_\ell^s$ rather than asserting faithfulness of the group action).
4. **Backward induction (`Box.exact`).** Even if $\chi$ were only known to approximate $\varphi_1 \circ \mathrm{realTrace}(R)$ on most places in logarithmic windows, at any odd prime $p \neq \ell$ the recurrence $Q_p(X) = X - \alpha_p$ gives $\Delta_v(m) = \alpha_p^{-1} \Delta_v(m+1)$ with $\|\alpha_p\|_\ell = 1$, so on the countable intersection of full-measure sets where $\Delta_v(m) \to 0$, $\|\Delta_v(m)\|_\ell = \|\Delta_v(m+1)\|_\ell = \dots \to 0$ immediately forces $\Delta_v(m) = 0$ for all $m \ge 0$.
5. **`IsVirtual.mem_motives` and `exists_motive`.** Here $\iota \circ \chi = 2\varepsilon$ is already a multiple of the irreducible Artin motive $\varepsilon$ of weight $0$. Restricting to $k = \mathbb{Q}$ gives $\mathrm{doubled}(R) = 2 \cdot \varepsilon$ on $Z$; since $\mathrm{character}(R) = \varepsilon$ is irreducible, `exists_motive` picks out $u = \varepsilon$ (weight $0$) with $s = \{\varepsilon\}$ ($|s| = 1$).
6. **`exists_continuous` and `exists_galois`.** `Tight` is automatic for $d = 1$ (since $r(\sigma)_{11} = \mathrm{char}(r)(\sigma) = \varepsilon(\sigma)$), yielding the continuous irreducible homomorphism $r : \mathrm{Gal}_\mathbb{Q} \to \mathrm{GL}_1(\overline{\mathbb{Q}}_\ell)$, $r(\sigma) = (\varepsilon(\sigma))$, unramified outside $2$, with $j(\chi_{r(\sigma)}) = X - \varepsilon(\sigma) = \chi_{R.\Theta(z^n)}$ for every odd $p$, every lift $z \in \mathrm{InClass}(p)$, and all $n \in \mathbb{N}$.

---

## 7. Worked Example 2: Recovering Characteristic Polynomials from Power Traces

At the end of [`Stage.HasClasses.exists_galois`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L43-L47), `exists_sum` gives only **trace** identities, yet `exists_galois` concludes equality of **characteristic polynomials**:
$$j\bigl(\chi_{r(\sigma)}\bigr) = \chi_{R.\Theta(q(z^n))}.$$

### How the code does it (exact Lean chain)

Fix a good prime $p$, an eligible lift $z \in \mathrm{InClass}(p)$, $n \in \mathbb{N}$, and $\sigma = S.T.\mathrm{galois}(z^n) \in k.\mathrm{fixingSubgroup}$. Write $A = R.\Theta(q(z^n)) \in M_d(\mathbb{C})$ and $B = r(\sigma) \in \mathrm{GL}_d(\overline{\mathbb{Q}}_\ell)$.

1. For every $i \in \mathbb{N}$, `exists_sum` applied to the exponent $n \cdot i$ gives
   $$s.\mathrm{sum}(\sigma^i) = s.\mathrm{sum}\bigl(S.T.\mathrm{galois}(z^{ni})\bigr) = R.\mathrm{tr}\bigl(q(z^{ni})\bigr) = R.\mathrm{tr}\bigl(q(z^n)^i\bigr).$$
2. Since $q(z^n) \in R.H$, `Join.tr_pow` expresses $R.\mathrm{tr}(q(z^n)^i) = \operatorname{tr}(A^i)$ as the $i$-th power sum of the eigenvalue multiset $\Lambda_A = \chi_A.\mathrm{roots}$:
   $$\operatorname{tr}(A^i) = \sum_{\lambda \in \Lambda_A} \lambda^i.$$
3. Meanwhile, by definition of `eigen` on characters ([`Systems/CharacterOperations.lean:235-256`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Systems/CharacterOperations.lean#L235-L256)), $s.\mathrm{sum}(\sigma^i) = \sum_{\mu \in \mathrm{eigen}(s.\mathrm{sum}, \sigma)} \mu^i$ for all $i \in \mathbb{N}$.
4. In characteristic $0$, a finite multiset of complex numbers is uniquely determined by all its power sums $\sum \mu^i$ for $i \ge 0$ (`eigen_eq`, powered by Newton's identities `Motives.Arithmetic.eq_of_power_sums`), so
   $$\mathrm{eigen}(s.\mathrm{sum}, \sigma) = \chi_A.\mathrm{roots}.$$
5. From `exists_continuous`, $\bigl(\chi_B.\mathrm{map}(j)\bigr).\mathrm{roots} = \mathrm{eigen}(s.\mathrm{sum}, \sigma) = \chi_A.\mathrm{roots}$.
6. Because $\mathbb{C}$ is algebraically closed (`IsAlgClosed.splits`) and both $\chi_B.\mathrm{map}(j)$ and $\chi_A$ are monic polynomials with the same multiset of roots, they are identical:
   $$\chi_B.\mathrm{map}(j) = \prod_{\lambda \in \Lambda_A} (X - \lambda) = \chi_A.$$

### Concrete $d = 2$ calculation

Suppose $R.d = 2$, $R.a = 1$, $k = \mathbb{Q}$, and at a good prime $p$ with $n = 1$, the matrix $A = R.\Theta(q(z)) \in M_2(\mathbb{C})$ has eigenvalues $\lambda_1, \lambda_2 \in \mathbb{C}$ (for example, the Satake–Frobenius eigenvalues of a weight-$2$ holomorphic modular form at $p$, satisfying $\lambda_1 + \lambda_2 = a_p \in \mathbb{Z}$ and $\lambda_1 \lambda_2 = p$, so $|\lambda_1| = |\lambda_2| = \sqrt{p}$).

Let $\mu_1, \mu_2 \in \mathbb{C}$ be the two roots of $j(\chi_{r(\sigma)})$. The `exists_sum` trace identity for $i = 0, 1, 2$ supplies:

- **$i = 0$ (dimension):**
  $$p_0 = \mu_1^0 + \mu_2^0 = s.\mathrm{sum}(1) = R.\mathrm{tr}(1) = 2 = \lambda_1^0 + \lambda_2^0.$$
- **$i = 1$ (trace):**
  $$p_1 = \mu_1 + \mu_2 = s.\mathrm{sum}(\sigma) = R.\mathrm{tr}(q(z)) = \lambda_1 + \lambda_2 = a_p.$$
- **$i = 2$ (trace of square):**
  $$p_2 = \mu_1^2 + \mu_2^2 = s.\mathrm{sum}(\sigma^2) = R.\mathrm{tr}(q(z^2)) = \lambda_1^2 + \lambda_2^2 = a_p^2 - 2p.$$

Newton's identities in characteristic $0$ recover the elementary symmetric polynomials $e_1, e_2$ directly from $p_1, p_2$:
$$e_1(\mu_1, \mu_2) = p_1 = a_p, \qquad e_2(\mu_1, \mu_2) = \frac{1}{2}\bigl(p_1^2 - p_2\bigr) = \frac{1}{2}\bigl(a_p^2 - (a_p^2 - 2p)\bigr) = p.$$
Hence
$$j\bigl(\chi_{r(\sigma)}\bigr) = X^2 - e_1 X + e_2 = X^2 - a_p X + p = (X - \lambda_1)(X - \lambda_2) = \chi_{R.\Theta(q(z))}.$$
For general rank $d$, the recurrence
$$k \, e_k = \sum_{m=1}^k (-1)^{m-1} e_{k-m} \, p_m \qquad (1 \le k \le d)$$
uses division by $k \in \mathbb{N}^+$ (valid in characteristic $0$) to determine every coefficient $e_1, \dots, e_d$ — and hence the entire eigenvalue multiset including multiplicities — from $p_0, p_1, \dots, p_d$. Matching only $i = 1$ (the trace of $\mathrm{Frob}_p$ alone) would not determine $e_2 = p$ pointwise; because `exists_sum` delivers the match for **all $n \in \mathbb{N}$** at every good prime $p$, the pointwise recovery of $\chi_{r(\sigma)}$ is completely elementary.

---

## 8. Deep Inputs Not Reconstructed Here

Several deep theorems proven elsewhere in `GaussianModel` are consumed as black boxes by the files in Chapter 4A. Rather than reconstructing those proofs by analogy, the table below records each exact lemma, its pinned location, what Chapter 4A feeds into it, and what it returns.

| External Lemma / Instance | Pinned Location | What Chapter 4A Supplies | What It Returns |
|---|---|---|---|
| `Stage.existence` / `Stage.Existence` | [`Algebraicity/Defs.lean:6-7`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Algebraicity/Defs.lean#L6-L7), [`Algebraicity/Main.lean:11-18`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Algebraicity/Main.lean#L11-L18) | A stage $S : \mathrm{Stage}\ L\ Z$, an open subgroup $H \le Z$, and $z \in Z$ with $S.T.\mathrm{galois}(z) = 1$. | $z \in H$ (i.e., $\ker(S.T.\mathrm{galois})$ lies in every open subgroup of $Z$). Used in `Residues.exists_factor` and `Join.isArtin`. |
| `Stage.superrigid` | [`Rigidity/Superrigidity/Main.lean:11-24`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Rigidity/Superrigidity/Main.lean#L11-L24) | An integral real frame $M : \mathrm{Frame}\ Z$ (`M.Integral S.T`) and a fractional character $\chi : \mathbb{Q}_\ell \to \mathbb{R}/\mathbb{Z}$ (`Residues.isFractional`). | A finite-dimensional, right-translate-stable subspace $\mathcal{S} \subset C(Z, \mathbb{Q}_\ell)$ containing subsequence limits (in `Rarely`) of any suitably bounded measurable $\psi \circ M.\mathrm{val}$ that reaches $\chi$. |
| `Box.unramified_of` & `S.exists_plane` (`P.noDiffusion`) | Consumed at [`Companions/RamifiedPlaces/Main.lean:10-14`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/RamifiedPlaces/Main.lean#L10-L14) | A `Box S.T ℓ` built from an `IsWeilFunction` and its $\mathbb{Q}_\ell$-residue $\chi$. | Cofinitely many primes $p$ satisfy $B.\mathrm{act}(\tau) = 1$ for all $\tau \in \mathrm{inertia}(p)$. |
| `Box.nearly_residual` | Consumed at [`Companions/AdicRelations.lean:131-148`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/AdicRelations.lean#L131-L148) | A `Box T ℓ`, $\varepsilon > 0$, unramifiedness at $p$, a polynomial $Q \in \mathbb{Z}[X]$ of degree $\le B.r$ obeyed by $f$ on $\mathrm{InClass}(p)$, and a valuation threshold $v$. | For cofinitely many $p$, the measure of places above $p$ where $\|B.\mathrm{residual}\ Q\ (\mathrm{galois}\ \theta)\|_\ell > \ell^{-v}$ is at most $\varepsilon$. Used to force $Q(B.\mathrm{act}(\mathrm{Frob}_p)) = 0$. |
| `Box.exists_minimal_weight`, `Box.thick`, `Box.le_moved`, `Box.fixes`, `Box.effect_vector` | Consumed in [`Box.eventually_near`, `ExactIdentity.lean:31-64`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/ExactIdentity.lean#L31-L64) (from `Boxes/RandomisingGate.lean` and `Boxes/MinimalWeightPrice.lean`) | A `Box T ℓ`, a good prime $p$ where $B.M.\rho$ and $B.\mathrm{act} \circ T.\mathrm{galois}$ vanish on $T.\mathrm{inertia}(p)$, and $\varepsilon > 0$. | For sufficiently large $m$ and a.e. $v$ above $p$, $\|\varphi(f(\theta(p,v)^m)) - (B.\mathrm{val}\ B.y)(\mathrm{galois}(\theta(p,v)^m))\|_\ell \le \varepsilon$ whenever $f(\theta(p,v)^m)$ satisfies the Weil size bound. |
| `Virtual.instRationality` (`Relations.Rationality ℓ`) | [`VirtualSystems/Main.lean:15-21`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/Main.lean#L15-L21); consumed in [`ComplexMultiplicities.lean:177-215`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/VirtualSystems/ComplexMultiplicities.lean#L177-L215) | An `Integral` $\mathbb{Q}_\ell$-valued function $\chi$ whose complexification splits as a $\mathbb{C}$-linear combination of irreducible characters. | Rationality of coordinate projections and Frobenius-power shifts (`Integral.coordinate`, `Integral.rational_shift`), enabling `Parts.isMotive` to clear complex multiplicities and show every constituent is an `IsMotive ι ⊤`. |
| `PureMotives.exists_weight` | Declared at [`SlidingFunctions/Purity/Defs.lean:26-27`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Purity/Defs.lean#L26-L27); consumed in [`exists_partner`, `UnitaryCharacters.lean:88-92`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L88-L92) | An irreducible motive `IsMotive ι k.fixingSubgroup u`. | An integer $w \ge 0$ such that `OfWeight u w` (Frobenius eigenvalues have uniform size $p^{w/2}$). |
| `Packets.exists_unitary` / `exists_isPartner` | [`SlidingFunctions/Packets/Positions.lean:85-100`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Packets/Positions.lean#L85-L100); consumed in [`exists_partner`, `UnitaryCharacters.lean:88-92`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L88-L92) | An irreducible motive `IsMotive ι H u` of weight $w$ (`OfWeight u w`) on a tower $T$. | An irreducible unitary periodic function $\psi : Z \to \mathbb{C}$, invariant under $Z.\mathrm{real}$, satisfying `Matches T w u ψ`. |
| `Packets.exists_approach` | Consumed in [`UnitaryCharacters.lean:36`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Representations/UnitaryCharacters.lean#L36) and [`Packets/Matching.lean:69-81`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/Packets/Matching.lean#L69-L81) | A tower $T$ and any point $z \in Z$. | A proper filter $f \le \mathrm{cofiniteFrobeniusFilter}\ T$ along which $T.\mathrm{galois} \to T.\mathrm{galois}(z)$ and every periodic function $\varphi \in \mathrm{periodic}\ Z$ converges to $\varphi(z)$ (while $Z.\mathrm{pos} \to +\infty$). Used for weight separation (`eq_zero_of_weights`) and `Matches.dim_eq`. |

---

## 9. Scope Boundary

Chapter 4A ends at [`Stage.HasClasses.exists_galois`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Companions/Main.lean#L25-L48) (and its registration as `HasCompanions` in [`Assembly/Purity/Companions.lean:8-19`](https://github.com/jawest/gln-verification/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/Purity/Companions.lean#L8-L19)). Three neighboring parts of the global reciprocity proof are deliberately left to other chapters:

1. **Moving families and Weil purity (`PureIntegers`, `exists_moved`):** how an algebraic cover representation (whose Hodge–Tate weights at $\infty$ are integral) is shown to satisfy the Weil hypotheses `R.IsWeil Λ` needed to enter Chapter 4A.
2. **Purity of $\ell$-adic motives (`PureMotives.exists_weight`):** how arbitrary motives built from `IsVirtual` are proved pure of an integer weight.
3. **The de Rham / geometric upgrade (`ArithmeticRepresentationsAreDeRham`):** how the continuous unramified-almost-everywhere $\ell$-adic Galois representation $r$ produced here is later upgraded to a de Rham representation at places dividing $\ell$.
