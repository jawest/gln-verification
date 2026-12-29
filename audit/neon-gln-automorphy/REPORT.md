# [DRAFT] Independent Audit: $\mathrm{GL}_n$ Reciprocity (`Results.galois_to_automorphic`)

- **Status**: **DRAFT** (static source-level audit; Lean 4.34.1 kernel re-verification pending in a Lean-equipped environment)
- **Repository**: `jawest/gln-verification` (pinned to upstream `constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451`)
- **Toolchain / Mathlib pin**: `leanprover/lean4:v4.34.1` (`lean-toolchain:1`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake-manifest.json:10`)
- **Scope**: $\mathrm{GL}_n$ reciprocity in the `Results.galois_to_automorphic` direction, tracing `SectionsAndComplements.Close.Gs.automorphy` and auditing the definitions of "geometric," "automorphic," and "matches." Motives, $p$-curvature, and general reductive groups are excluded.

---

## Executive Verdict

At the **source level**, no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `ofReduceBool`/`ofReduceNat`, `implemented_by`, `extern`, or `csimp` exists anywhere in the 73,032-module transitive import cone of `Results.galois_to_automorphic`, nor does a vacuous hypothesis, trivialized topology, or circular bridge collapse the statement:

- `Challenge.lean:37661-37662` declares `Results.galois_to_automorphic` with `sorry` as the comparator target (`comparator.json:2-14`), while `Results/Main.lean:174-176` supplies a full proof term for the **identical** statement.
- The top-level definitions of **geometric** (`Model.Geometric`), **automorphic** (`Model.Isobaric`, `AutomorphicRepresentation.Rep`, `Rep.Cuspidal`, `SectionsAndComplements.Close.Gs.IsAutomorphic`), **matches** (`Model.Matching`, `HasFrobeniusEigenvalues`, `Model.Eigenvalues`, `WeilDeligneDictionary.Spherical`), and the local Langlands premise (`LocalCorrespondence.IsLocalLanglandsData`) are mathematically faithful and non-vacuous; concrete nontrivial Galois representations (Artin representations, Tate twists $\chi_\ell^k$, étale cohomology subquotients, and elliptic-curve dual Tate modules) are explicitly proved to meet the hypotheses, and a non-de Rham fractional cyclotomic power is explicitly proved to fail them.
- **Weakest remaining link**: `elan`/`lean`/`lake` are not installed in this audit environment, so this draft does **not** independently run the Lean 4.34.1 kernel (`lake build Results.Main`, `comparator`, `#print axioms Results.galois_to_automorphic`) or audit all 73,032 transitive proof files line-by-line (in particular the extraordinary leaf engines `DeRham.latticesAreIntegral` and `isCuspidal_of_smallSeries`). Running [`verify_lean.sh`](verify_lean.sh) is the decisive next step.

---

## 1. Statement Structure & Interface Split in `Results.galois_to_automorphic`

`Results/Main.lean:174-176` (matching `Challenge.lean:37661-37662` verbatim) proves:
```lean
∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F],
    (MainClauses.ArithmeticGeometry.Field.GeometricRepresentations rec F ∧
     MainClauses.ArithmeticGeometry.Place.Compatibility rec F ∧
     SectionsAndComplements.Close.Gs.Automorphy rec F) ∧
    MainClauses.ArithmeticGeometry.Field.PureRepresentations ε rec F ∧
    MainClauses.ArithmeticGeometry.Field.TateTwistSubquotients F
```

Two important interface points before tracing the proof:

1. **Universal quantification over LLC data**: `Results.galois_to_automorphic` assumes `LocalCorrespondence.IsLocalLanglandsData a ε rec` (`Reciprocity/RegularWeight/PadicGroups/LocalLanglands/Statement.lean:200`). This premise is **not** vacuous: `Results.words` (`Results/Main.lean:111-118`) proves `LocalCorrespondence.LLC` (`LocalLanglands/Statement.lean:214-217`), whose third conjunct is `∃ a ε r, IsLocalLanglandsData a ε r` (plus uniqueness up to isomorphism).
2. **Role split between `Field.GeometricRepresentations` and `Gs.Automorphy`**:
   - `SectionsAndComplements.Close.Gs.Automorphy rec F` (`Results/AllFields/NonSemisimple/Statement.lean:75-76`) **already takes** a matching isobaric parameter family $\psi : \mathrm{Fam}\ F\ r$ (`Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsAutomorphic rec ι ρ ψ`).
   - Bare existence of $\psi$ from `Geometric ρ` alone is supplied by the sibling conjunct `MainClauses.ArithmeticGeometry.Field.GeometricRepresentations rec F` (`Results/Clauses/NumberFields/HasseWeilTransport/Statement.lean:66-67`, proved at `HasseWeilTransport/Assembly.lean:143-152` via `pureMotives` → `PureGeometricRepresentations.geometric_of` at `PureRepresentations/FromSemisimplification.lean:62-71`).
   - Nevertheless, `Gs.automorphy` does **not** merely repackage the input $\psi$: internally it still invokes two substantive existence engines—one for cuspidal automorphy of each irreducible Jordan–Hölder constituent of $\rho$ (shared with `Field.GeometricRepresentations`), and one constructing an irreducible automorphic constituent $P : \mathrm{Rep}\ F\ r$ realizing the (possibly non-semisimple) local Weil–Deligne monodromy of $\rho$ at every finite place.

---

## 2. Tracing `SectionsAndComplements.Close.Gs.automorphy` to Its First Substantive Existence Step

### 2.1 Exact Alias-Free Call Chain (Engine A: Galois $\to$ Cuspidal Automorphic Form)

1. `Results/AllFields/NonSemisimple/Main.lean:16-17` — `SectionsAndComplements.Close.Gs.automorphy` calls `isAutomorphic L st_order st_cut (st_realise ...) st_support st_exact`.
2. `Results/AllFields/NonSemisimple/AutomorphicClauses.lean:89-102` — `isAutomorphic` applies `st_exact` to obtain a Jordan–Hölder block-triangular filtration of $\rho$ with irreducible geometric subquotients $\tau_i$, then invokes `choose χ hχ using fun i => (adic _).automorphic (τ i) (geo' i) (irr i).2` (line 102; and extracts cuspidal representations $\pi_i : \mathrm{Rep}\ F\ (d_i)$ via `(adic _).cuspidal` at line 139), where `adic` comes from `Field.inputs.adic` (line 96).
3. `Results/Clauses/NumberFields/HasseWeilTransport/Main.lean:13` → `Results/Clauses/NumberFields/ReciprocityModels/Main.lean:16` (`modelsAdic`) → `Results/Clauses/NumberFields/ReciprocityModels/AdicReciprocity.lean:78-80` (`Model.adic` calls `S.automorphic` from `H.semi`).
4. `Results/Clauses/NumberFields/ReciprocityModels/Hypotheses.lean:15` (`isobaricReciprocity`) → `Results/Clauses/AutomorphicForms/IsobaricReciprocity/Main.lean:14-17` → `Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean:87-96` (`glue` decomposes a semisimple geometric $\rho$ into irreducibles $\rho_j$ and calls `(rec.2 ...).automorphic (ρs j)` at line 93).
5. `GaussianModel/RankTwo/CombinedTheorems.lean:24-27` (`Collection.Top.reciprocity`) → `Reciprocity/AllWeights/Assembly/MainTheorems/Reciprocity.lean:5-7` → `ConditionalReciprocity.lean:12-17` → `ReciprocityFromHypothesisClasses.lean:15-16` → `ReciprocityOfExistence.lean:8-9` → `Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean:75` (`fromInputs_of` calls **`exists_form`**, lines 27–41).
6. **`Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean:27-32`** (`exists_form`) splits into two genuine mathematical steps:
   - **Step A1 (de Rham $\to$ pure arithmetic twist)**:
     `exists_isArithmetic_twist` (`Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean:15-36`) → `geometricRepresentationsAreArithmetic` (`Reciprocity/FontaineMazur/DeRham/Main.lean:20-21`) → **`DeRham.latticesAreIntegral`** (`Reciprocity/FontaineMazur/DeRham/Main.lean:11-18`) + `Integral.HasLocalTheorem.areSmallIntegers` (`Reciprocity/FontaineMazur/DeRham/Integrality/Main.lean:40-73`).
   - **Step A2 (pure irreducible arithmetic trace $\to$ cuspidal automorphic form)**:
     `CuspFormDescent.exists_isAttached` (`Reciprocity/AllWeights/AutomorphicForms/Descent/Main.lean:13-18`) → `CuspFormDescent.exists_form_of_trace` (`Reciprocity/AllWeights/AutomorphicForms/Descent/GaloisCuspFormOfTrace.lean:31-53`) → `induced` (lines 16–28) → `exists_exact_sum` (`Reciprocity/FontaineMazur/Automorphy/GoodPrimes/Main.lean:35-49`) → `IsRational.exists_exact` (`Reciprocity/FontaineMazur/Automorphy/GoodPrimes/Unramified.lean:59-71`) → `IsRational.isCuspidal` (`Reciprocity/FontaineMazur/Automorphy/Main.lean:18-29`) → `isCuspidal_rat` (`Reciprocity/FontaineMazur/Automorphy/Descent/Main.lean:101-125`) + **`isCuspidal_of_smallSeries`** (`Reciprocity/FontaineMazur/Automorphy/ConverseTheorem.lean:8-17`).

*(Note: `Field.GeometricRepresentations` at `HasseWeilTransport/Assembly.lean:143-152` → `PureRepresentations/FromSemisimplification.lean:62-71` hits step 4 directly via `(recip.2 F c ℓ σ).automorphic` and therefore reduces to the exact same `exists_form` / `DeRham.latticesAreIntegral` / `isCuspidal_of_smallSeries` chain.)*

### 2.2 Secondary Existence Step Specific to `Gs.automorphy` (Engine B: Non-Semisimple Constituent Realization)

At `Results/AllFields/NonSemisimple/AutomorphicClauses.lean:137`, `isAutomorphic` calls `real` (`st_realise` in `Results/AllFields/Constituents/AutomorphicRealisation.lean:20-45`). Given the isobaric sum $\psi = \boxplus \sigma_i$ and the Frobenius-semisimplified local Weil–Deligne parameters $T_v$ of $\rho$—which lie below $\psi_v$ in the Zelevinsky partial order (`Below (M.par (ψ.fin v)) (par ι M V)` at `AutomorphicClauses.lean:103`)—`st_realise` picks matching local subquotients at the finitely many places where $T_v \not\simeq \psi_v$ (`st_subquotient` at `Constituents/ZelevinskySubquotient.lean:10`, `st_constituent` + `st_factor` at `Constituents/LocalTensorFactor.lean:60`) and uses `IsobaricSumTheory.a2I` + `Up.rep_of` (`AutomorphicRealisation.lean:33-36`) to produce an irreducible global automorphic subquotient $P : \mathrm{Rep}\ F\ r$ of `InInd σ` realizing $\langle T, \psi_\infty \rangle$ at every place.

### 2.3 First Substantive Existence Step in Ordinary Mathematical Language

Given an irreducible, continuous, finitely ramified, de Rham representation $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$:

1. **De Rham implies arithmetic purity (`DeRham.latticesAreIntegral`, `DeRham/Main.lean:11-18`)**:
   By Baire category (`ForMathlib/Lattices/LatticeLemmas.lean:59-61`), $\rho$ descends to a finite extension of $\mathbb{Q}_\ell$, and after inducing to $G_\mathbb{Q}$ and choosing an invariant $\mathbb{Z}_\ell$-lattice $M : G_\mathbb{Q} \to \mathrm{GL}_n(\mathbb{Z}_\ell)$, the de Rham period condition yields bounded Hodge–Tate weights and moving-family / finite-generation height bounds (`Moving.eventually_moves`, `Generation.hasCurves`, `Integral.HasLocalTheorem.areSmallIntegers`). This proves that some Tate twist $\rho(-m)$ is **pure and arithmetic of an integer weight $w$**: at almost all finite places $v$, the characteristic polynomial of geometric Frobenius $\rho(-m)(\mathrm{Frob}_v^{-1})$ lies in $\mathcal{O}_E[X]$ for a number field $E$, and every complex root has absolute value $q_v^{w/2}$.

2. **Converse-theorem existence of a cuspidal automorphic form (`isCuspidal_of_smallSeries`, `ConverseTheorem.lean:8-17`, and descent)**:
   Normalize the induced Frobenius eigenvalues over $\mathbb{Q}$ to a unitary system $a_p \in (S^1)^n$ with irreducible trace (`exists_exact_sum`, `IsRational.isCuspidal`). For any prescribed modulus $N$, construct an abelian CM extension $E/\mathbb{Q}$ splitting all primes dividing $N$ while keeping $\rho|_{G_E}$ irreducible (`exists_field`, `AuxiliaryFields/Main.lean:28-62`). Using auxiliary unitary cuspidal forms over $E$ (`hasAuxiliaryForms E`, `IsRational.twistBound` at `Completion/Bound.lean:59-133`, `smallSeries_of_twistBound` at `Twists/Main.lean:36-40`), one proves **by contradiction** that the base-changed system $a_E$ is realized by an actual cuspidal automorphic form $\varphi : \mathrm{GL}_n(\mathbb{A}_E) \to \mathbb{C}$ (`ConverseTheorem.lean:8-17`):
   - Assume no cuspidal automorphic form over $E$ has Satake parameters $a_E$ almost everywhere (`by_contra no`).
   - Then the twisted Rankin–Selberg series against auxiliary cusp forms cannot have a pole, forcing super-polynomial cancellation (`exists_smallSums`, `Poles/Main.lean:72-91`) which by strong induction on parabolic rank (`Spectral.smallWeighted` / `smallOperators_of_smallSums`, `Spectral/Main.lean:216-226`) makes the lowered Hecke operators `SmallOperators` arbitrarily small.
   - This contradicts a positive mean-square / $L^2$-energy lower bound (`exists_not_smallOperators`, `MeanSquare/Main.lean:28-110`) derived from the irreducibility Dirichlet mean $\lim_{s\to 1^+} (\sum_v |\operatorname{tr} a_v|^2 q_v^{-s}) / \log(s-1)^{-1} = 1$ and Kirillov/Poincaré seed functions (`Kirillov/Main.lean:25-80`).
   - Abelian descent (`isCuspidal_rat`, `Automorphy/Descent/Main.lean:101-125`) descends the cusp form from the varying abelian CM fields $E$ back to $\mathbb{Q}$; exact-prime refinement (`IsRational.exists_exact`, `GoodPrimes/Unramified.lean:59-71`) removes the bad finite set away from ramified primes; and `CuspFormDescent.exists_form_of_trace` (`GaloisCuspFormOfTrace.lean:31-53`) plus `Bridges.exists_cusp` (`CuspForms/AdelicModels.lean:116-124`) descends from $\mathrm{Ind}_F^\mathbb{Q}(\rho)$ back to a unitary cuspidal representation $\pi \in \mathrm{UC}(F)$, which is twisted by $|\det|^{m - w/2}$ to match $\rho$.

---

## 3. Audit of "Geometric," "Automorphic," and "Matches"

### 3.1 What "Geometric" Requires (`Model.Geometric ρ`)

Defined at `Results/Clauses/NumberFields/ReciprocityModels/AdicDefs.lean:10-14` for $\rho : \mathrm{Gal}(\overline{F}/F) \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$:
1. **`continuous : Continuous ρ`**: Uses Mathlib's standard Krull topology on `Gal(AlgebraicClosure F/F)` and standard valued/metric topology on `PadicAlgCl ℓ` (verified: zero custom `TopologicalSpace` instances on `PadicAlgCl`, `AlgEquiv`, or `AlgebraicClosure` exist anywhere in `ForMathlib/`, `PadicHodgeTheory/`, `Reciprocity/`, `Functoriality/`, or `Results/`).
2. **`ramified`**: Only finitely many ideals $\mathfrak{p}$ of $\mathcal{O}_F$ have a maximal ideal $\mathfrak{P} \mid \mathfrak{p}$ of $\mathcal{O}_{\overline{F}}$ with $\rho(I_{\mathfrak{P}}) \neq 1$.
3. **`deRham : FontaineMazurTheory.IsDeRham ρ`** (`Reciprocity/FontaineMazur/DeRham/Statement.lean:24-31`): For every embedding $e : \overline{F} \hookrightarrow \overline{\mathbb{Q}}_\ell$, the $G_{F_v}$-fixed elements of $B_{\mathrm{dR}} \otimes_{\mathbb{Q}_\ell} \overline{\mathbb{Q}}_\ell^r$ span the whole module over $B_{\mathrm{dR}}$, where $B_{\mathrm{dR}} = \mathrm{Frac}(\widehat{A_{\inf}[1/\ell]}_{\ker\theta})$ (`PadicHodgeTheory/PeriodRings/Defs.lean:11-21`).
   - Crucially, `DeRhamExamples.geometric_iff` (`Comparison/DeRham/Reformulation.lean:73-89`) and `isDeRham_iff_fontaine` (`Comparison/DeRham/Fontaine.lean:152-155`) prove that `Continuous ρ ∧ (ramified ρ).Finite ∧ IsDeRham ρ` is **equivalent** to descending $\rho$ to $\mathrm{GL}_r(E)$ for a finite extension $E/\mathbb{Q}_\ell$ and having $\dim_{F_v} D_{\mathrm{dR}}(\rho_0|_{G_{F_v}}) = \dim_{\mathbb{Q}_\ell}(E^r)$ for every $e$ (textbook Fontaine de Rham).

**Can a standard nontrivial arithmetic Galois representation meet the hypotheses?** **Yes**—multiple nontrivial families are explicitly proved to satisfy `Geometric` (and a non-example is proved to fail it):
- Any Artin representation $\rho_0 : \mathrm{Gal}(K/F) \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$: `DeRhamExamples.geometric_artin` (`Comparison/DeRham/Examples.lean:50-60`).
- Any Tate twist $\rho \otimes \chi_\ell^k$ ($k \in \mathbb{Z}$), in particular every nontrivial cyclotomic power $\chi_\ell^k$ and twisted Artin representation: `DeRhamExamples.Geometric.twist` (`Comparison/DeRham/Examples.lean:45-48`).
- Any subquotient of a Tate twist of étale cohomology $H^i_{\mathrm{ét}}(X_{\overline{F}}, \overline{\mathbb{Q}}_\ell)(m)$ of a smooth proper variety $X/F$: proved directly as the 5th conjunct `Field.TateTwistSubquotients F` of `Results.galois_to_automorphic` (`HasseWeilTransport/Statement.lean:72-75`, via `cohomology_of` at `PureRepresentations/FromSemisimplification.lean:116-126`).
- Dual $\ell$-adic Tate modules of elliptic curves $W/k$: `Elliptic.modularity_of` (`Results/Clauses/EllipticCurves/Modularity/Assembly.lean:46-55`).
- **Non-triviality separation**: `DeRhamExamples.exists_not_deRham` (`Comparison/DeRham/Examples.lean:177-194`) constructs a continuous, irreducible, finitely ramified character $\psi$ with $\psi^{\ell+1} = \chi_\ell^{\ell-1}$ and proves `¬ IsDeRham ρ`.

### 3.2 What "Automorphic" Requires (`Model.Isobaric` and `Gs.IsAutomorphic`)

- **`Model.Isobaric rec ψ .univ`** (`Results/Clauses/AutomorphicForms/AbstractNumberField/Statement.lean:28`, unfolding `AutomorphicRepresentation.Automorphic` at `Functoriality/Statements/Statements/AutomorphicRepresentations/Functoriality.lean:38-39`) asserts the existence of:
  - a finite tuple of **cuspidal automorphic representations** $\sigma_i : \mathrm{Rep}\ F\ (m_i)$ (`AutomorphicRepresentations/Defs.lean:40-44, 47`), where each `Rep F m` is an irreducible $(\mathfrak{g}, K_\infty) \times \mathrm{GL}_m(\mathbb{A}_{F,f})$-subquotient $V / W$ of smooth, $K_\infty$-finite, level-open, $\mathrm{GL}_m(F)$-invariant, $\mathcal{Z}(\mathfrak{gl}_m)$-finite (via Capelli operators), moderate-growth functions on $\mathrm{GL}_m(\mathbb{A}_F)$ (`IsAut`, `Defs.lean:29-32`), and `Rep.Cuspidal` requires $m > 0$, $W = \bot$, and vanishing constant terms over every standard unipotent radical fundamental domain (`HasVanishingConstantTerms`, `Defs.lean:33-36`);
  - antitone real central exponents $x_i \in \mathbb{R}$ (`HasCentralExponent₃`);
  - an irreducible quotient $P : \mathrm{Rep}\ F\ (\sum m_i)$ of the globally parabolically induced module `InInd σ` (`Rep.Quotient`, `Functoriality.lean:34-35`);
  - full local-parameter compatibility `P.Rec rec ψ` matching `ψ.fin v` via `rec` at every finite place and `ψ.inf τ` at every archimedean place (`Functoriality.lean:24-26`).
  - **Non-degeneracy check**: `AutomorphicRepresentation.Examples` (`Functoriality.lean:124-127`, proved at `AutomorphicForms/Parameters/ConstantFunctions.lean:123`) verifies that constant functions on $\mathrm{GL}_n(\mathbb{A}_F)$ are **not** cuspidal for $n \ge 2$, and cuspidal `Rep F 1` are precisely continuous idele-class characters.
- **`SectionsAndComplements.Close.Gs.IsAutomorphic rec ι ρ ψ`** (`Results/AllFields/NonSemisimple/Statement.lean:42-63`) further determines:
  - `own`: a unique (up to isomorphism) irreducible automorphic constituent $P : \mathrm{Rep}\ F\ r$ whose local components realize the Frobenius-semisimplified Weil–Deligne parameters of $\rho$ at **every** finite place;
  - `isobaric`: the unique isobaric Langlands quotient $Q : \mathrm{Rep}\ F\ r$ for $\psi$;
  - `series`: a Jordan–Hölder decomposition of $\rho$ into pure irreducible constituents $\tau_i$, each matching a genuine **cuspidal** representation $\pi_i : \mathrm{Rep}\ F\ (d_i)$ (`π.Cuspidal ∧ π.Rec rec χ ∧ Matching ι (τ i) χ ∧ IsCompatible rec ι (τ i) χ`);
  - `vectors`: at every finite place $v$, exact Iwahori-fixed $\iff$ semistable, $K_v$-spherical $\iff$ unramified/crystalline (for `P` realizing `IsFamilyOfRep`), and exact spherical Satake–Frobenius matching.

### 3.3 What "Matches" Requires (`Model.Matching` and Frobenius–Satake Bridge)

- **`Model.Matching ι ρ ψ`** (`Results/Clauses/NumberFields/ReciprocityModels/AdicStatement.lean:18-19`):
  there exists $b : \mathrm{Pl}\ F \to \mathrm{Multiset}\ \mathbb{C}$ such that:
  1. `CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b` (`PolesConductorsRootNumbers.lean:14-15`): for cofinally many finite places $v$, `(ψ.fin v).Unr` ($N = 0$ and trivial inertia) and for every geometric Frobenius $\Phi \in W_{F_v}$ ($\deg \Phi = -1$), $\mathrm{charpoly}((\psi.\mathrm{fin}\ v).\rho\ \Phi)$ has roots $b(v)$;
  2. `∀ᶠ v in cofinite, Model.Eigenvalues ι ρ v.asIdeal (b v)` (`AdicDefs.lean:16-18`): for every maximal ideal $\mathfrak{P} \mid v$ of $\mathcal{O}_{\overline{F}}$ and every arithmetic Frobenius $g$ ($\forall x \in \mathcal{O}_{\overline{F}}, g\cdot x - x^{Nv} \in \mathfrak{P}$), $\iota(\mathrm{charpoly}(\rho(g^{-1})))$ has roots $b(v)$.
- **Sign & normalization check**: `LocalCorrespondence.LF.W` (`LocalLanglands/Statement.lean:20-23`) sets $\deg = +1$ for arithmetic Frobenius ($\zeta \mapsto \zeta^q$), so $\deg \Phi = -1$ is geometric Frobenius, matching $\rho(g^{-1})$ in `Model.Eigenvalues` and $\|a_x(\Phi)\| = q_v^{-1} = \|\varpi\|$ in `IsArt` (`LocalLanglands/Statement.lean:94-96`).
- **Connection to genuine Hecke–Satake eigenvalues**: `IsAutomorphic.vectors` (`NonSemisimple/Statement.lean:60-63`) and `WeilDeligneDictionary.Spherical` (`SatakeNormalisation.lean:6-9`) connect `((V.ρ Φ).charpoly.map ι).roots` directly to the explicit unramified $\mathrm{GL}_r(F_v) / \mathrm{GL}_r(\mathcal{O}_{F_v})$ Hecke operator eigenvalue identity
  $$\sum_{h \in K_v \operatorname{diag}(\varpi^{\mathbf{1}_{<i}}) K_v / K_v} \pi_v(h) y = q_v^{i(r-i)/2} e_i(a) \cdot y \qquad (0 \le i \le r),$$
  matching `RamanujanSelberg.Sat` (`AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean:62-63`) and `Rep.HasSatakeParameters` (`AutomorphicRepresentations/Defs.lean:58-60`).
- **All-places upgrade**: `MainClauses.ArithmeticGeometry.Place.Compatibility` (`Results/AllFields/WeilDeligne/Statement.lean:93-118`, the middle conjunct of `Results.galois_to_automorphic`) upgrades cofinite `Matching` to exact local-global compatibility at **every** finite place (Weil–Deligne trace agreement, full WD isomorphism for semisimple $\rho$, Frobenius-semisimplification and weight–monodromy for pure $\rho$) and **every** infinite place (Hodge–Tate weights and complex conjugation signs).

---

## 4. Static Cone Audit, Strongest Implication, and Weakest Remaining Links

### 4.1 Automated Cone Audit (`check_galois_to_automorphic.py`)

Scanning the 73,032 transitive local `.lean` modules imported by `Results.galois_to_automorphic` (seeded from `Results.Clauses.NumberFields.HasseWeilTransport.Main`, `Results.AllFields.WeilDeligne.Main`, `Results.AllFields.NonSemisimple.Main`):
- `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `implemented_by`, `extern`, `csimp`, `sorryAx`: **0 hits**
- `import Lean`, `elab`, `initialize` in `ForMathlib/`, `PadicHodgeTheory/`, `Reciprocity/`, `Functoriality/`, `Results/`, `AutomorphicForms/`: **0 hits** (only ordinary tactic/command macros such as `small`, `ideal_eq`, `later_mathlib`)
- `opaque`: **2 hits** (`GaussianModel/FiniteCovers/Algebraicity/Noise/LocalReductions.lean:257`, `GaussianModel/FiniteCovers/Algebraicity/TameNumbers/OrderedField.lean:141`), entering only via the barrel file `GaussianModel/RankTwo/CombinedTheorems.lean` $\to$ `Results/Clauses/MainTheorems.lean` $\to$ `GaussianModel/FiniteCovers/MainTheoremPart03.lean`, not on the `Collection.Top.reciprocity` path.

### 4.2 Strongest Checked Implication (Source-Level)

Combining `Results.words` (`LocalCorrespondence.LLC`, inhabiting `IsLocalLanglandsData`) with `Results.galois_to_automorphic` yields, for every number field $F$, prime $\ell$, isomorphism $\iota : \overline{\mathbb{Q}}_\ell \simeq \mathbb{C}$, and continuous, finitely ramified, Fontaine–de Rham $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$:
1. a unique (up to local isomorphism) algebraic isobaric automorphic parameter family $\psi$ matching $\rho$ (`Field.GeometricRepresentations`);
2. full local-global compatibility at every finite and archimedean place (`Place.Compatibility`);
3. an irreducible automorphic constituent $P : \mathrm{Rep}\ F\ r$ realizing the Frobenius-semisimplified Weil–Deligne parameters of $\rho$ at every finite place, a Jordan–Hölder decomposition into pure irreducibles matching genuine cuspidal $\pi_i : \mathrm{Rep}\ F\ (d_i)$, and exact spherical/Iwahori Hecke–Satake matching (`Gs.Automorphy`).

### 4.3 Weakest Remaining Links

1. **Unverified Lean 4.34.1 kernel / `comparator` execution**: Because `elan`/`lean`/`lake` are absent in this environment, we have **not** independently compiled `Results.Main`, run `comparator` against `comparator.json`, or verified `#print axioms Results.galois_to_automorphic` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$. Until kernel compilation passes on `9924a353b78b2920c20fdf585ae0e302d6206451`, soundness of the proof terms is unconfirmed.
2. **Deep mathematical audit of the core leaf engines**: Both `DeRham.latticesAreIntegral` (proving general Fontaine–Mazur arithmeticity via `Moving`/`FiniteGeneration`/`uPlus`) and `isCuspidal_of_smallSeries` (proving general $\mathrm{GL}_n$ automorphy via Kirillov/Poincaré series, `Twists.smallPoincare`, and `ReciprocityAllWeights.transfers`) assert major open theorems. While the top-level interface definitions audited here are faithful and non-vacuous, ruling out any subtle internal defect or kernel/Mathlib edge case requires **(a)** live Lean 4.34.1 kernel + axiom verification (`verify_lean.sh`), followed by **(b)** focused verification of any remaining leaf assumptions if the kernel accepts the build.
3. **Interface scope of `Gs.Automorphy` alone**: Taken in isolation, `Gs.Automorphy` presupposes a matching isobaric $\psi$ (supplied by `Field.GeometricRepresentations`) and `IsLocalLanglandsData` (inhabited by `Results.words`), and for non-semisimple $\rho$ matches local parameters up to Frobenius-semisimplification (`V.Semisimplifies ι (φ.fin v)`), fixing archimedean parameters relative to `ψ.inf`.

---

## 5. Reproducible Checks in This Directory

- [`check_galois_to_automorphic.py`](check_galois_to_automorphic.py): verifies commit ancestry from `9924a353b78b2920c20fdf585ae0e302d6206451`, statement parity between `Challenge.lean` and `Results/Main.lean`, every pinned file-and-line citation in this report, absence of forbidden tokens across the 73,032-module import cone, and absence of custom `TopologicalSpace` overrides on `PadicAlgCl`/`Gal`.
- [`check_results.json`](check_results.json): captured JSON output of `check_galois_to_automorphic.py` (66/66 citations verified, exit code 0).
- [`verify_lean.sh`](verify_lean.sh): runnable Lean 4.34.1 kernel and `#print axioms Results.galois_to_automorphic` check script (for a machine with `elan`/`lake`).
