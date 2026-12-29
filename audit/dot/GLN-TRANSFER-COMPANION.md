# From a counted family to automorphic transfer over every number field

**A technical companion to [Section 3 of the GLₙ reciprocity guide](https://github.com/jawest/gln-verification/blob/a3691b2f9924283314391b2b1f1f6dd4d24ebbbd/audit/dot/GLN-RECIPROCITY-MANUSCRIPT.md#L75-L150) · Review draft**

How can counting certain highly constrained forms yield a transfer for a cusp form of any rank? The counted objects are test forms. Over a CM base they detect a discrepancy in a proposed induction. Over the rationals a second argument removes an extra character sum created by the auxiliary field. Only after those two steps does the proof recover local information at exceptional places.

All Lean citations point to [constantterm/gln at `9924a35`](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Links to companion essays refer to separately pinned review drafts. An **input** here is a source theorem used at a stated interface. Its proof lies outside this reconstruction. This chapter records a reading of the source, with no new formal replay or independent certification.

## 1. Which transfer is being proved?

Let $K$ be the original field and $\sigma$ a cusp form on $\mathrm{GL}_n$ over $K$. Sections 2–4 introduce auxiliary fields $k\subseteq k'\subseteq E=Kk'\subseteq L$. Write [`Sph`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L18-L19) for the existence of Satake multisets at all but finitely many finite places. The two weak induction results have different inputs and outputs.

| Result | Form supplied | Global witness | What permits the step |
|---|---|---|---|
| [`A01'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L33-L35) in Section 3 | **Any** `Sph` cusp form $B$ of rank $n_B$ on $E$ | A unitary sum on $k$ of rank $n_B[E:k]$ | A fixed CM setting and the simultaneous count `H'`, with the source's analytic theorems |
| [`Vary.main`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L77-L88) in Section 4 | The original `Sph` form $\sigma$ on $K$ with `HasTowerBaseChanges` | A unitary sum on $\mathbf Q$ of rank $n[K:\mathbf Q]$ | Varying fields from `Proportion`, the first induction, soluble transfer, unramified comparison and cancellation |

Between these rows one obtains a sum over $\mathbf Q$ of rank $n[K:\mathbf Q][k':\mathbf Q]$. The factor $[k':\mathbf Q]$ measures the extra twists. The second row removes them. Section 5 explains why the extra tower hypothesis on $\sigma$ is ultimately available and how arbitrary field pairs are handled. Sections 6–7 construct the tensor product, and Section 8 indexes the dependencies.

### 1.1. Normalizations and final statements

For the final transfer allow any inclusion $F\subseteq K$ of number fields. A field model in the proof is a subfield of $\overline{\mathbf Q}$. Write $f_w=f(w/v)$ for residue degree, $e_w=e(w/v)$ for ramification index and $q_v$ for residue cardinality. Multisets retain multiplicities. For a real isobaric sum $B=((f_i,x_i))_i$, rank is $\sum_i n_i$. The shift $x_i$ multiplies finite Satake entries by $q_v^{-x_i}$ and adds $x_i$ to infinitesimal entries. *Unitary* for this sum means all $x_i=0$. The form predicate *tempered almost everywhere* means that at cofinitely many finite places there exists a Satake multiset all of whose entries have absolute value one.

[Forms, sums and normalizations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean#L115-L135)

**The every-field representation statement.** Fix any valid local Langlands data $(a,\varepsilon,r)$. For each cuspidal representation $\pi$ of rank $n$ and central exponent $x$ on the source field, there exist a family $\phi$ matching $\pi$ and an automorphic family $\theta$ on the target field. For induction the source is $K$, the rank becomes $n[K:F]$ and $\phi.\mathrm{Ind}(\theta)$ holds. For base change the source is $F$, the rank stays $n$ and $\phi.\mathrm{Res}(\theta)$ holds. The finite relations are Weil–Deligne induction over all places above each $v$, or restriction along every compatible local extension. The infinite relations are direct sums of coinductions over the infinite places above the given place, or restriction. The target notion requires an isobaric decomposition with all central exponents in $\{x\}$, an ordered list of exponents and a matching quotient of the induced representation. The relation `Rep.Rec` includes infinity. The target may be a sum.

[Every-field statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Statement.lean#L4-L6) · [Choice of match](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/MainTheorems/ArtinDedekind.lean#L14-L15) · [Quotient and family relations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/Statements/Statements/AutomorphicRepresentations/Functoriality.lean#L23-L54) · [Quantifiers and ranks](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/Statements/Statements/AutomorphicRepresentations/Functoriality.lean#L72-L75)

**The form statements used downstream.** Each row supplies a single sum for the given input forms. The finite and infinite formulas are conditional on the indicated input data being supplied.

| Clause | Rank and finite test | Infinity and unitarity |
|---|---|---|
| `C1 F K`, induction of $f$ over $K$ | $n[K:F]$. For every $v$ such that all $w$ over $v$ have $e_w=1$ and Satake multisets $b_w$, take the union of all $f_w$-th roots of each entry of each $b_w$. | Union of infinitesimal characters over all embeddings extending the chosen embedding of $F$. Unitary. |
| `BaseChangeExists F K`, change of $f$ over $F$ | $n$. At every $w$ with Satake data below it, replace $z$ by $z^{f_w}$. There is no $e_w=1$ condition here. | Pull back along the embedding of fields. Unitary. |
| `C2 F`, product of $f,f'$ | $nn'$. At **every** common Satake place, take all $zz'$. | If **either** input is tempered almost everywhere, the same sum is unitary and has all pairwise sums of infinitesimal entries. |
| `TensorProductWithTemperedFactor F` | Assume the **first** input is tempered almost everywhere before choosing the witness. The same rank and finite rule hold. | Unitary, with the pairwise sum rule. |

These clauses apply in every positive rank. The tensor rows leave arbitrary ramified Weil–Deligne products unspecified. A separate model-level `ExactInduction` for unitary cuspidal inputs uses `IsInd`. That predicate asks for every finite component and for the formula at **real base places**, including contributions induced from complex places above them. It contains no separate test at complex base places. The preceding every-field representation statement has a broader archimedean relation.

[Three form clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean#L139-L153) · [First-factor version](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/Statements/SolubleTransfers/NonNormalExtensions.lean#L7-L9) · [Descent package](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Statement.lean#L7-L14) · [Literal model predicate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/Statements/Functoriality/MainTheorems.lean#L13-L23)

## 2. What the count actually controls

Fix the original field model $K$ and any finite set $Z\subset\mathbf N$. This is the scope of `Proportion`. **For all sufficiently large primes $p$** there exist a CM field $k$, an abelian field $k'/\mathbf Q$ and fields

$$
k\subseteq k'\subseteq E=Kk'\subseteq L.
$$

Here $k$ satisfies `BaseField'`, $L$ is finite over $\mathbf Q$ and Galois over $k$ and $k'$, and $k'/k$ is abelian Galois. For every prime $\ell\in Z$ and every $u$ above $\ell$ in $k'$,

$$
e(u/\ell)=1,\qquad f(u/\ell)\mid \operatorname{ord}_p(\ell).
\tag{1}
$$

Only prime members of $Z$ enter (1). The construction excludes $p\in Z$. It uses the normal closure $M$ of $K$ and takes $L=Mk'$.

In particular, require $k/k^+$ unramified at every finite place, $k$ to contain $\sqrt m$ for some nonsquare $m\in\mathbf N$, and an imaginary quadratic $E_0\subseteq k$ to contain $\sqrt{-d}$ for some $d\in\mathbf N$, $d\equiv7\bmod 8$. These are [`Setting`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L88-L99) and [`BaseField'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/TensorProduct/Defs.lean#L69-L70), including its [unramified clause](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/TensorProduct/Basic.lean#L23-L24).

With these fields fixed, [`H'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L27-L31) has the following order of choices.

1. For every $N_0$ choose a prime rank $N\ge N_0$. The proof chooses $N>N_0+p$ and $N\equiv1\pmod{p-1}$.
2. For every required gap $g_0$ choose a tower of rank $N$ with gap at least $g_0$, then $\delta>0$ and $x_0\in\mathbf R$.
3. For every real $x\ge x_0$ choose an integer $e\in[x,2x]$. At that depth the number of distinct eligible Satake systems is at least

$$
\delta V_e,\qquad T_e=\prod_{v\in S_d}q_v^e,\qquad X_e=T_e^N,\qquad V_e=T_e^{N(N+1)/4}.
\tag{2}
$$

The exponent in (2) uses real division. The lower bound is a multiple of $V_e$, with no denominator involving the size of the floor. The rank stays fixed as the gap varies. The tower, $\delta$ and $x_0$ may depend on the gap. Write $G_H=\operatorname{Gal}(\overline{\mathbf Q}/H)$.

* The [tower and floor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L18-L71) have odd $N$, fixed sets $S_d\ne\varnothing,S_f$ of split places, disjoint and conjugation-stable, and $S_{\mathrm{tw}}=S_d\cup S_f$. Each embedding has $N$ distinct integral weights with gaps at least two and negatives at the conjugate embedding. A system $t$ off $S_{\mathrm{tw}}$ is witnessed by a [regular algebraic conjugate self-dual form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L91-L94) of these weights. On $S_d$, `Elliptic` requires $e\ge2$ and a nonzero vector in the translate span transforming on $1+\varpi^{e-1}A$ for integral matrices $A$ and a uniformizer $\varpi$ by a nontrivial residue additive character applied to $\operatorname{tr}(\beta\bar A)$, with $\beta$ of irreducible characteristic polynomial. On $S_f$, `Tower2` requires supercuspidality and the last-row congruence fixed vector of `CondLe` at fixed $e_0\ge N$.
* The **same** $t$ admits [weak base change](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L82-L89) to $E$ and to every $k'\subseteq J\subseteq L$ with $\gamma_j(G_J)\subseteq G_L$ for some lower-central-series index $j$. Each field may have its own real isobaric sum realizing the multisets $z\mapsto z^{f_w}$ cofinitely. This hypothesis imposes no zero-shift clause on those sums.

[Field quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/Statement.lean#L5-L11) · [Setting, layers and weak change](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L82-L99) · [Depth scale](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L61-L71) · [Prime-rank floor and bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L10-L35) · [Choice of rank and simultaneous count](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L14-L44)

### 2.1. How the prescribed primes enter the auxiliary field

Write $D$ for the product of the prime members of $Z$. The ground-field proof takes a ramification bound $R_M$ for the open subgroup $G_M$ and works with $p\ge R_M+[M:\mathbf Q]+33$, $p\notin Z$. This bounds $p$ in terms of the field apart from the exclusion. It gives no numerical bound for an arbitrary supplied model without a choice of $R_M$.

Let $\omega_p$ be the mod-$p$ cyclotomic character. The construction uses quadratic characters $\chi_d,\chi_q$ of $\sqrt{-d},\sqrt{-q}$ and a triple of signs $s$. The auxiliary choices include

$$
8Dp\mid d+1,\quad x^2+dy^2=p^{2j+1},\quad
q>d\ \text{prime},\quad 8D\mid q+1,\quad -q\ \text{nonsquare modulo }p.
$$

Put $\Psi=(\chi_d,\chi_q,s)$. The fourth ingredient is a continuous character $\nu:G_{\mathbf Q}\to\mathbf F_p^\times$, trivial on decomposition groups at primes dividing $Dp$. For **each** $a\in\mathbf F_p^\times$ some $g\in G_M\cap\ker\Psi$ has full $p$-adic cyclotomic character one and $\nu(g)=a$. The fields are defined by

$$
G_k=\ker(\Psi,\omega_p/\nu),\qquad
G_{k'}=G_k\cap\ker\omega_p .
\tag{3}
$$

In particular $k$ contains $\sqrt{-d}$ and is totally complex and abelian over $\mathbf Q$, hence CM in the construction. Since $\Psi$ has at most $2^5$ values, the kernel description gives $[k:\mathbf Q]\mid 32(p-1)$, in particular $p\nmid[k:\mathbf Q]$ for these primes.

**Why $\nu$ can have both properties.** Let $B$ bound ramification for $G_M\cap\ker\Psi$ and put $H=Dp+B+p$. A Chebotarev input applied to a primitive $(p-1)$-st root of unity and chosen $(p-1)$-st roots of the integers through $H$ supplies a new prime $r>H$ with $r-1=(p-1)b$ and $m^b=1\bmod r$ for $1\le m\le H$. The image of the $b$-th power map on $\mathbf F_r^\times$ has order $p-1$. Identify it with $\mathbf F_p^\times$ and compose the map with $\omega_r$. At primes dividing $Dp$, inertia acts trivially and the Frobenius value is killed by the power map. At $r$, inertia maps onto $\mathbf F_r^\times$, lies inside the chosen open subgroup and fixes the $p$-power roots of unity. This proves the two required properties of $\nu$.

For each prime $\ell\in Z$, the quadratic congruences and the splitting properties of $s,\nu$ make the extra characters trivial on the decomposition group there. Thus each decomposition-group element fixing $\mu_p$ fixes $k'$. Inertia fixes $\mu_p$ because $\ell\ne p$. In the convention of `degrees_of_split`, inverse Frobenius sends $\zeta$ to $\zeta^\ell$. Its $\operatorname{ord}_p(\ell)$-th power fixes $\mu_p$ as well. This gives (1). The argument only needs the divisibility in (1).

[Quadratic and sign characters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldCharacters.lean#L26-L70) · [Auxiliary prime and character](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldCharacters.lean#L106-L150) · [Norm and inert-prime choices](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldCharacters.lean#L152-L174) · [Abelian fixed fields](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldConstruction.lean#L26-L36) · [Kernels and bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldConstruction.lean#L102-L139) · [Local test](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundFieldConstruction.lean#L169-L175) · [Residue-degree proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Fields.lean#L18-L43)

### 2.2. Why one count works for all intermediate fields

Here are the exact interfaces to the earlier counting and patching arguments.

* [`EF.input`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Main.lean#L10-L19) produces, for each prime $p$, [one choice of supports](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Statement.lean#L14-L26) with both `AutomorphyCriterion` and `Supports`. The former supplies frequent critical occurrences after extension for guarded data, the latter eventual closedness and classicality for the specified weights. The proofs of these assertions are treated in [the patched automorphy chapter](https://github.com/jawest/gln-verification/blob/a3691b2f9924283314391b2b1f1f6dd4d24ebbbd/audit/dot/GLN-PATCHED-AUTOMORPHY.md#L309-L365).
* The [path lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/LocalPath.lean#L9-L13) supplies $w$ divisible by $2(p^2-1)$ and the local reachability conclusion for the specified lifts. The [count](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Count.lean#L6-L9) uses $p<N$, $p-1\mid N-1$ and that divisibility of $w$. For all sufficiently large integer depths the floor is finite. At least $\delta V_e$ systems $t$ have a witness $r$ satisfying [`Eligible` and `Pure`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L21-L39), with the implication
  $$
  \forall J\supseteq k,\qquad \operatorname{Matched}(\iota,J,r)\Longrightarrow
             \operatorname{WeakBCDat}_{J/k}(t).
  $$
  Here $\iota$ is the chosen coefficient-field isomorphism to $\mathbf C$. Purity in this count means unit modulus for all the indicated Frobenius roots away from $p$ under this $\iota$. The other eligibility conditions include the residual, conjugate-dual, matrix-span, ordinary and local lifting requirements in the linked definition.
* [`mid`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/TowerAutomorphy.lean#L15-L26) turns that common support input into automorphy after a further extension. For each $k'\subseteq J\subseteq L$, [`matched`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Descent.lean#L9-L15) gives the antecedent for the **already chosen** $r$. In fact the call in [`proportion`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L34-L44) works on this whole interval. The output only needs $E$ and the lower-central-series layers required by `H'`.

The order is $\forall t$ in the counted subset, $\exists r$, then $\forall J$ in the interval. Counting separately for different $J$ would leave the simultaneous lower bound open. For real $x$ sufficiently large, $e=\lceil x\rceil$ lies in $[x,2x]$, giving exactly the window in `H'`. For the size estimate and the local hypotheses see [the auxiliary count](https://github.com/jawest/gln-verification/blob/a3691b2f9924283314391b2b1f1f6dd4d24ebbbd/audit/dot/GLN-AUXILIARY-COUNT.md#L119-L224) and [its simultaneous matching argument](https://github.com/jawest/gln-verification/blob/a3691b2f9924283314391b2b1f1f6dd4d24ebbbd/audit/dot/GLN-AUXILIARY-COUNT.md#L315-L389).

## 3. First weak induction, from $E$ to the CM base $k$

### 3.1. The common language of both inductions

For a general extension $K/F$, the datum of a form at a finite place $v$ of its field is the sequence of power sums $a(v,m)=\sum_{z\in b_v} z^m$. Use the empty multiset where data are unavailable. Write $a\equiv b$ when **all positive powers agree outside one finite set of places**. Induction and restriction act by

$$
(I_{K/F}a)(v,m)=\sum_{\substack{w\mid v\\ f_w\mid m}}f_w\,a(w,m/f_w),
\qquad (R_{K/F}b)(w,m)=b(v,f_w m).
\tag{4}
$$

Indeed, summing the $m$-th powers of the $d$-th roots of a nonzero $\alpha$ gives zero unless $d\mid m$, and otherwise gives $d\alpha^{m/d}$. This explains the multiplicity in induction. A datum is `Auto` if it agrees almost everywhere with a unitary sum of forms having Satake parameters cofinitely. The predicates `WeakInd` and `WeakBC` also specify rank and require the corresponding Satake formulas cofinitely.

[Power sums and operations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/RankinSelbergPairing/PowerSums.lean#L9-L38) · [Weak transfers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L49-L56)

### 3.2. A criterion for one fixed extension

Fix the fields for this step. The literal [`A01'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L27-L35) needs `Setting`, `BaseField'` and `H'`. In isolation $E$ can be any intermediate field between $k'$ and $L$. Its application in Section 4 will use $E=Kk'$. There is no hypothesis here on prescribed rational primes, on $k'/\mathbf Q$ being abelian, or on tower base changes for the target. The [complete splitting condition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L37-L43) appears in a different inducibility criterion. Section 4 uses the weaker divisibility (1).

**Conclusion.** For every [cusp form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean#L38-L51) $B$ of any rank $n_B>0$ over $E$ with [`Sph`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L19-L20) (Satake data exist cofinitely), there is a [unitary real isobaric sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean#L113-L135) $\Pi$ over $k$ of rank $n_B[E:k]$. All its real shifts are zero. For cofinitely many $v$, whenever every $w\mid v$ is unramified over $v$ and has Satake multiset $b_w$ for $B$, the multiset for $\Pi$ is

$$
 \bigsqcup_{w\mid v}\ \bigsqcup_{z\in b_w}\{\alpha:\alpha^{f_w}=z\}.
$$

This is [`WeakInd`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L49-L53). It prescribes neither exceptional local factors nor infinity. The target can have arbitrary weight and rank. The weight and rank conditions of `H'` belong to the test family.

Set $D_B=I_{E/k}a_B$. For a zero-shift sum $\Pi$, $a_\Pi=\sum_i a_{\Pi_i}$. The [transfer dictionary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/RankinSelbergPairing/PowerSums.lean#L47-L50) identifies $D_B\equiv a_\Pi$ with weak induction when the constituents are `Sph`.

For data $a,b$ use the [logarithmic pairing](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/RankinSelbergPairing/PowerSums.lean#L9-L26)

$$
 Z(a,b;s)=\sum_v\sum_{m\ge1}\frac{a(v,m)\overline{b(v,m)}}{m q_v^{m(1+s)}},
 \qquad [a,b]=\lim_{x\downarrow0}\frac{Z(a,b;x)}{\log(1/x)}.
$$

Here $v$ runs through finite places and $m$ through positive integers. A pairing assertion includes absolute convergence of both self-series for every real $x>0$. The [direct proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/BaseChange/TowerOverCMFields.lean#L6-L13) supplies [`Core`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L97-L105) with [weak tensor products over $k$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/RankinSelbergPairing/PowerSums.lean#L57-L59) and exactly the following [three assertions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L12-L23) for **every** `Sph` form $B$ over $E$.

1. $[D_B,D_B]$ and $[D_B,a_\pi]$ exist in $\mathbf Z$ for every `Sph` cusp form $\pi$ over $k$.
2. For every zero-shift sum $\Pi$ of such forms, $[D_B-a_\Pi,D_B-a_\Pi]=0$ implies $D_B\equiv a_\Pi$.
3. Some such $\pi$ has $[D_B,a_\pi]\ge1$.

The second assertion is where the size of the tower matters. The third requires an additional implication about poles. The universal quantifier lets the proof use all three again after twisting $B$.

### 3.3. How zero mean square forces agreement

**Gain convergence.** Fix $B,\Pi$ as in assertion 2. The imported [`InducedPairContinuation`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L12-L16) gives meromorphic continuation of $\exp Z$ to an open neighborhood of $\Re s\ge0$ for the induced self-pair and every mixed pair. Together with cuspidal Rankin–Selberg continuation and conjugate symmetry this gives continuation for the difference self-pair by [expanding the square](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/LandauConvergence.lean#L133-L152). [`Orders` and `Landau`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/LandauLemma/OrdersOfPoles.lean#L68-L100) identify the pairing with minus the order at zero, then use nonnegative coefficients and order zero to gain absolute convergence to the left. [Choose a common $\Sigma$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/TwistExistence.lean#L232-L246) consisting of entire rational-prime fibres covering missing Satake data and ramification of $L/k$. Put $\Delta=D_B-a_\Pi$ off $\Sigma$, zero on it. With a common Luo–Rudnick–Sarnak exponent saving $\vartheta>0$, the [resulting bounds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Main.lean#L21-L60) are

$$
 |\Delta(v,m)|\ll q_v^{(1/2-\vartheta)m},\quad
 \sum_v\sum_{m\ge1}\frac{|\Delta(v,m)|^2}{m q_v^{(1-8\beta)m}}<\infty,\qquad
 0<\beta\le\min(\vartheta/8,1/4).
$$

**Choose the rank after the cutoff exponent.** Let $d_0=[E:k]n_B$ and $d_i=\operatorname{rank}\Pi_i$ for $1\le i\le r$. Fix $C'=[k:\mathbf Q]\sum_{i=0}^r d_i$. The [analytic approximation threshold](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/EntireFunctionBounds/Approximation.lean#L29-L46) depends only on $\beta,C'$. Choose an integer $A\ge1$ above it **before** choosing $N$. [Weighted moments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/FamilyMoments.lean#L8-L16) give $N_0$, then for each $N\ge N_0$ a required gap $g_0(N)$. [The source](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Main.lean#L61-L91) uses `InducedOftenGoodPrimeRank` to choose a prime $N\ge\max(N_0,1+\sum_{i=1}^r d_i)$, then a tower meeting the gap and giving $\delta V_e$ good systems for $D_B$ at arbitrarily large depths. Over the identity extension $k/k$, `TowerMembersOftenGood` gives goodness for each $a_{\Pi_i}$ on **every** sufficiently deep floor.

**Reader’s deduction.** A shorter selection suffices here. Increase the lower bound on $N$ also to $d_0+1$ and use `H'` itself. Now [`TowerMembersOftenGood`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/TwistedNonvanishing/OftenGood.lean#L17-L25) applies to $B$ on every counted system once $e$ is large. The eligible set has positive `ncard`, hence is finite, and one can keep that set throughout. This proves the simultaneous selection needed here without having to count a larger set of good systems. The pinned proof uses the packaged version. It also accepts `GoodEnlarge'`, but [`sig_step`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/TwistExistence.lean#L232-L238) already makes the sets equal, so the [comparison body](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Main.lean#L14-L28) introduces `hGE` without invoking it again.

**Separate one norm.** Suppose cofinite agreement fails. Only now [choose a discrepancy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Main.lean#L117-L164) $(v_0,m_0)$ outside *every rational-prime fibre* meeting $S_{\mathrm{tw}}\cup\Sigma$, and fix $n_0=q_{v_0}^{m_0}\ge2$. Each [good twist](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/TwistedNonvanishing/Defs.lean#L12-L37) has a gamma multiset in a fixed finite set. If there are $R$ possible tuples over $i=0,\ldots,r$, [pigeonholing](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Main.lean#L186-L239) keeps a subset $\mathcal G$ of size at least $\delta_*V_e$ with $\delta_*=\delta/(R+1)$ and one tuple. The tuple may change with $e$.

Here is the [weighted selection argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Moments/MeanSquare.lean#L55-L141). Set $Y=X_e^{A/2}$, $p_m(t_v)=\sum_{z\in t_v}z^m$, $b_{vm}=\Delta(v,m)/(m q_v^{m/2})$, and

$$
 H_t(u)=\sum_{\substack{v\notin S_{\mathrm{tw}},\ m\ge1\\ q_v^m\le Y}}
 b_{vm}\big(p_m(t_v)-\mu_{vm}\big)(q_v^m)^{-u},
 \qquad F_t=\sum_{\substack{v\notin S_{\mathrm{tw}},\ m\ge1\\ q_v^m=n_0}} b_{vm}p_m(t_v).
$$

The [centering term](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L34-L45) is one at conjugation-fixed places for odd $m$, zero otherwise. For every $\delta_*>0$, `WtE` supplies $C,c$ with $c>0$ before choosing the finite equal-norm test and tolerance. For each such test with a nonzero coefficient and each $\eta>0$, some radius $\rho>0$ and threshold work for **all** later depths and **every** qualifying finite subset. Here take $\eta=c/4$. There are weights $\lambda_t\ge0$ on $\mathcal G$ of mass at least $c$, with

$$
 \sum_t\lambda_t|H_t(-\beta+iy)|^2\le C\quad(y\in\mathbf R),
 \qquad \sum_{|F_t-z|\le\rho}\lambda_t\le c/4\quad(z\in\mathbf C).
$$

Enlarge $C$ to be positive. Integrating against $dy/(1+y^2)$ gives total weighted integral at most $\pi C$. Thus mass at least $c/2$ has individual integral at most $L_*=2\pi C/c$. Choose $t'$ there. The disk about $F_{t'}$ captures at most $c/4$, leaving a $t$ with $|F_t-F_{t'}|>\rho$. The [half-plane bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Moments/PoissonHalfPlane.lean#L111-L115) applied to both shifted polynomials gives

$$
 |h(u)|=|H_t(u)-H_{t'}(u)|
 \le 2(1+\beta)(L_*+2/\beta)(1+|u|),\qquad \Re u\ge-\beta/2.
$$

The centering cancels. For $Y\ge n_0$ the coefficient of $n_0^{-u}$ is $F_t-F_{t'}$. This controls all terms of that norm **together**, so cancellation between different places of the same norm has already been addressed.

**Force the same coefficient to vanish.** For $a_0=D_B,\ a_i=a_{\Pi_i}$ let $G_{i,t}$ be the entire function supplied by goodness. On $\Re u>1$ its logarithmic series has terms $a_i(v,m)p_m(t_v)/(m q_v^{m(1/2+u)})$ off $S_{\mathrm{tw}}\cup\Sigma$. On $\Re u\ge-M$ for integers $M\ge1$ the bound is $C_i(M)(X_e(1+|u|)^N)^{[k:\mathbf Q]d_i M}$. Consider

$$
 \frac{L_1}{L_2}=
 \frac{G_{0,t}\prod_{i>0}G_{i,t'}}{G_{0,t'}\prod_{i>0}G_{i,t}}.
$$

The [product estimates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Approximation.lean#L53-L96) use the unit-modulus Satake entries of the **tower members**. On $|u-2|\le3$ both products are $O(X_e^{C'})$ and $|L_2(2)|\gg1$. At $\Re u=3$, $|\Im u|\le2$, [the tail](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/Approximation.lean#L148-L187) gives $|L_1-e^hL_2|\ll X_e^{-A/2}$. The [two-constants and denominator estimates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/EntireFunctionBounds/Approximation.lean#L108-L126) give $|L_1/L_2-e^h|\le X_e^{-1}$ on $u=iy$ for a subset of $[-1,1]$ of Lebesgue measure at least one, with $L_2\ne0$.

Goodness makes each completed product real on this line after multiplication by a unit phase $e^{-i\theta}$. The matching gamma factors cancel away from finitely many points. The $Q^{iy}$ factors ($Q>0$) and phases contribute an affine function of $y$. Restore the omitted factors $(1-\alpha b^{-u})^{-1}$ by adding their logarithmic series to $h$ with numerator signs positive and denominator signs negative. Call the result $g$. There are uniformly boundedly many factors with $|\alpha|\le b^{-\vartheta_B}$ for fixed positive savings and $b$ a positive power of a rational prime under $S_{\mathrm{tw}}\cup\Sigma$. Thus [none changes the coefficient at $n_0$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/GammaProductEstimate.lean#L272-L290). The [phase estimate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/AngleEstimate.lean#L32-L39) now gives

$$
 \operatorname{dist}\big(\Im g(iy)+xy+x',\pi\mathbf Z\big)\ll X_e^{-1}
$$

on a set of measure at least one. Here $x,x'$ may depend on the pair. The modulus is $\pi$ because real values can have either sign.

Along depths with $X_e\ge2^j$, the [corrected functions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/GammaProductEstimate.lean#L95-L151) are holomorphic with uniform linear growth in a common half-plane $\Re u>-\beta'/2$, $\beta'>0$. For $\Re u\ge3$ their Dirichlet coefficients are uniformly $O(n)$ with terms at $0,1$ absent. [Phase rigidity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/PhaseRigidity/Main.lean#L159-L279) forces each fixed coefficient to tend to zero. In brief, a slope too large violates the measure bound. Pass to limits of slopes, intercepts modulo $\pi$, coefficients and holomorphic functions. The limsup of the good sets has measure at least one. The limiting phase is exact there, so [reflection and the identity theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/PhaseRigidity/Main.lean#L27-L151) extend the limit plus a linear term to an entire function of linear growth. It is affine. Decay on the positive real axis kills the original limit, and uniqueness of Dirichlet coefficients finishes. This contradicts the fixed lower bound $\rho$ and proves assertion 2.

### 3.4. From a pole to an actual isobaric sum

**Positivity.** `Orders` already gives assertion 1. Nonnegative coefficients imply $[D_B,D_B]\ge0$. Equality would imply $D_B\equiv0$ by assertion 2 with the empty sum. At a good place the [induced multiset](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/PositivePairing.lean#L16-L40) is nonempty with nonzero entries, so its positive power sums cannot all vanish. Thus the self-product has a pole at zero. Here the **third clause** of `InducedPairContinuation` is essential. If every mixed continuation for every `Sph` $\pi$ had nonnegative order at every $it$, $t\in\mathbf R$, every self-continuation would have nonnegative order at zero. By contraposition some mixed continuation has a pole at $it$. An [unramified unitary twist](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/UnramifiedTwists.lean#L33-L76) of $\pi$ multiplying its $m$th power sum by $q_v^{itm}$ replaces $G(s)$ by $G(s+it)$, yielding [assertion 3](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/InducedDatumComparison/PositivePairing.lean#L55-L96). Mere continuation would leave this inference open.

**Moving characters.** Write $d_\ast=[E:k]$. Use the [semidefinite inner product](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L11-L21) $\langle\ ,\ \rangle$ on data with convergent self-series for $x>0$ and $Z(a,a;x)=O(\log(1/x))$ for $0<x\le1/2$. It agrees with the ordinary pairing whenever the limit exists. The [character lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L85-L98) supplies a sequence $\eta_i$ of `Sph` rank-one finite-order forms on $E$ with $\eta_i^2\equiv1$. Identify characters with their data. Put $U_i b=I_{E/k}(\eta_i b)$. For each fixed pair of `Sph` rank-one finite-order characters $\chi,\chi'$ one threshold suffices for $[U_i\chi,U_i\chi]=1$ and, on the tail, pairwise orthogonality of

$$
 r_i=U_i\chi\,\overline{U_i\chi'}-I_{E/k}(\chi\overline{\chi'}),
 \qquad [r_i,r_i]\le d_\ast^4.
$$

First [treat finite characters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/CharacterInduction/Main.lean#L56-L98). For an induced twist of self-pairing one, assertion 3 and Cauchy–Schwarz force the positive mixed pairing to equal one. Assertion 2 identifies its induction with a single cusp datum, tempered cofinitely by the root formula. With $\chi'=1$, [tensoring and taking weak limits](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/CharacterInduction/Main.lean#L118-L144) recovers an actual sum for $I_{E/k}\chi$ by the integral multiplicity argument below.

On the span $V$ of $\chi\,R_{E/k}a_\pi$, where $(R_{E/k}a)(w,m)=a(v,f_w m)$, one obtains
$\langle U_i v,U_i v'\rangle\to\langle v,v'\rangle$.
The [projection formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/GeneratorLimits.lean#L108-L126) reduces the error to testing $r_i a_\pi$ against $a_{\pi'}$. [Rankin–Selberg finiteness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/AuxiliaryStatement.lean#L7-L10) reduces this to finitely many tests of $r_i$ itself, and [Bessel's inequality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/GeneratorLimits.lean#L38-L76) makes each tend to zero.

**Why this reaches the target.** Set $b=a_B$, so $\|b\|=1$. Apply assertion 3 to each $B\otimes\eta_i$ to obtain a unit cusp datum $p_i$ with $\langle U_i b,p_i\rangle\ge1$. Adjunction and $\eta_i^2\equiv1$ give the test vector $w_i=\eta_i\,R_{E/k}p_i$ in $V$ with $\|w_i\|^2\le d_\ast$. If $u\in V$ comes within $\epsilon$ of the infimum over $V$ of **squared** distance to $b$, varying $u$ along $w_i$ gives $|\langle b-u,w_i\rangle|\le\sqrt{d_\ast\epsilon}$. Hence

$$
 1\le \|U_i u\|+\sqrt{d_\ast\epsilon}
 \quad\Longrightarrow\quad 1\le\|u\|+\sqrt{d_\ast\epsilon}.
$$

The same variation along $u$ bounds $|\langle b-u,u\rangle|$ by $\sqrt\epsilon\|u\|$. Since $\|b\|=1$, expanding $\|u+(b-u)\|^2$ forces the distance to vanish as $\epsilon\downarrow0$. This is the [density argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/Density.lean#L16-L80). The [bound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/Adjunction.lean#L12-L23) $\|U_i u\|^2\le d_\ast\|u\|^2$ extends the limit to $b$. Now $\|U_i b\|^2$ is integral by assertion 1 and tends to one, hence eventually equals one. As above [assertion 2 gives $U_i b\equiv p_i$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/Existence.lean#L58-L102).

**Recover multiplicities.** Adjunction now gives $w_i\rightharpoonup b$. The [products](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/Existence.lean#L103-L143) $(I_{E/k}\eta_i)p_i$ are realized by zero-shift lists and converge against every finite-norm test with a positive exponent saving to $D_B$. By orthogonality, testing against $a_\pi$ counts a nonnegative multiplicity for each near-equivalence class. Its limit is integral. For any $s$ distinct classes with positive limits, choose representatives $a_j$. Then

$$
 0\le\left\|D_B-\sum_{j=1}^s a_j\right\|^2\le\|D_B\|^2-s .
$$

Thus [only finitely many classes occur](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/IntegralWeakLimit.lean#L41-L118). Repeat each by its limiting multiplicity to obtain $\Pi$. The residual is orthogonal to every list. Testing weak convergence against the residual itself gives [zero squared seminorm](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/IntegralWeakLimit.lean#L119-L131). Expanding via assertion 1 and cuspidal orthogonality gives an **ordinary** zero pairing, so [assertion 2 and the dictionary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/WeakInduction/Existence.lean#L142-L157) finish.

### 3.5. Which inputs belong to this induction?

The [assembled theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ArtinTheorems.lean#L19-L161) uses `chain%`. The [explicit intermediate theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Conclusions.lean#L11-L12) takes eight inputs and concludes `A01' ∧ SingleFormBaseChange`. Its [proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/InductionBaseChange/Main.lean#L674-L687) builds `A01'` first and [uses it to prove the second conjunct](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/InductionBaseChange/Main.lean#L710-L712).

* [`Lent`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/ParameterComparison.lean#L13-L21) and [`Lent2`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/LocalLanglandsHypotheses.lean#L8-L20) package the automorphic and local comparisons, analytic theorems and transfer inputs. The character construction, temperedness of tower members and Rankin–Selberg finiteness are used here as lemmas.
* [`TensorAll`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/Statements/SolubleTransfers/TensorProducts.lean#L4-L5) is specialized to [the quadratic extension $k/k^+$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/BaseChange/TensorProductsCMFields.lean#L10-L17). The [CM reduction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/BaseChange/TensorProductsCMFields.lean#L43-L59) supplies cofinite products of power sums, with zero shifts guaranteed when either factor is tempered cofinitely. The rational-base descent in [`Cls.tp`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ExactTransferClass.lean#L40-L46) and local dominance in [`tenOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Sphericity.lean#L217-L243) belong to the later every-field product argument. Neither is a direct premise of this reduction.
* The remaining five are `WtE`, `TowerMembersOftenGood`, `InducedOftenGoodPrimeRank`, [`GoodEnlarge'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/TwistedNonvanishing/OftenGood.lean#L27-L31) and `InducedContinuationUnderHyp`. The main unexpanded estimates are weighted nonconcentration with a uniform second moment, the entire twisted products with uniform growth and real completed phase, and especially the mixed-pole implication. The separate reduction from `High`, `Low` and `Dom` to `Moments` is unnecessary here. [The actual call](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/InductionBaseChange/Main.lean#L679-L685) uses `WtE → Moments`.

The shorter selection in Section 3.3 is a deduction for `A01'` alone. The other conjunct, [`SingleFormBaseChange`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L163-L164), concludes weak induction to $\mathbf Q$ under the stronger auxiliary-field hypothesis of [complete splitting at every prescribed prime](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L37-L40). Section 4 instead uses `Vary.main` with (1). The formal intermediate theorem retains both `InducedOftenGoodPrimeRank` and `GoodEnlarge'`. We use the pinned `a01` below. Its type has exactly the field and counting hypotheses stated above.

## 4. Second weak induction, from $K$ to $\mathbf Q$

### 4.1. How the two results fit together

In [`Top.main`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/Main.lean#L6-L8) the analytic theorem and the count arrive separately. The proof first chooses valid local Langlands data and then supplies `Vary.main` with the ambient `Base`, `Main` and `Ops` packages, [the unramified comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ArtinTheorems.lean#L11-L17), `a01` and `Proportion`. Call the original form $\sigma$ of rank $n$ over $K$. Here is the extra hypothesis on this second step.

> **[`HasTowerBaseChanges`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L119-L121).** For every `Sph` form $g$ agreeing cofinitely with a twist of $\sigma$ by a `Sph` rank-one form, and for every extension $M_1/K$ built by a finite [tower of prime-degree Galois steps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/Statements/SolubleTransfers/Statement.lean#L7-L9), there is a unitary sum over $M_1$ with `Sph` constituents realizing $R_{M_1/K}a_g$ cofinitely. Each constituent is unramified above every place where $g$ is unramified, in the sense of [`Unr`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L28-L30).

Here `Unr` requires `Sph` and a nonzero vector in the Satake span admitting Satake data at the specified place. The vector can depend on the place. This hypothesis applies to the original form and its twists. Section 3 needed none of it for an individual $B$ on $E$. Conversely `Vary.main` has no CM condition on $K$. Its conclusion is one zero-shift sum over $\mathbf Q$ realizing $I_{K/\mathbf Q}a_\sigma$ cofinitely, with rank $n[K:\mathbf Q]$.

Let $\phi$ be a matching family for $\sigma$, $\phi_0$ its induced parameter family over $\mathbf Q$, and $\tau$ the family of finite Weil traces of $\phi_0$. Set $S_0=\{v:\phi_{0,v}\text{ is ramified}\}$. These are fixed before the auxiliary fields vary. For a finite set $P$ of rational places, write $\ell(v)$ for the prime below $v$ and take

$$
Z=\{\ell(v):v\in P\}\cup\{\ell:\ell\mid |\operatorname{disc}(K)|\}.
$$

At the discriminant primes (1) implies that $k'$ is unramified. The discriminants of $K$ and $k'$ are coprime, so their intersection has absolute discriminant one. The discriminant bound forces the intersection to be $\mathbf Q$, and $k'/\mathbf Q$ is Galois. This is where linear disjointness enters.

**Reading the call.** In [`Vary.exists_field`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L38-L51) Lean unpacks the fields as `c, k, L`. In this chapter they are $k,k',L$, respectively. In [`auto_ind`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L82-L91) the implicit upper field `M` is our $E=Kk'$. The rank calculation tracks exactly what has been achieved.

| Operation | Witness and rank |
|---|---|
| Base change $K\to E$ | [The tower for $E/K$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L53-L80) and the trivial twist of $\sigma$ give a unitary sum of `Sph` constituents $B_i$ with $\sum_i n_{B_i}=n$. The rank follows by the weak-change dictionary. |
| Induction $E\to k$ | Apply `A01'` to **each** $B_i$ and add. The rank is $n[E:k]$. |
| Induction $k\to\mathbf Q$ | The [tower law](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L34-L36) applies because $\operatorname{Gal}(k'/\mathbf Q)$ is abelian, hence nilpotent. [Soluble induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L29-L31) over the admissible rational base realizes $I_{E/\mathbf Q}R_{E/K}a_\sigma$ by transitivity. Its rank is $n[E:\mathbf Q]$. |

At this stage the object downstairs still depends on $k'$. On cofinite data the one-component Mackey identity from disjointness gives
$$
 I_{E/k'}R_{E/K}a_\sigma\equiv R_{k'/\mathbf Q}I_{K/\mathbf Q}a_\sigma .
$$
Induce along $k'/\mathbf Q$ and use the [projection formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/RankinSelbergPairing/PowerSums.lean#L51-L56). The result is

$$
\operatorname{Auto}\!\left(I_{K/\mathbf Q}a_\sigma\cdot I_{k'/\mathbf Q}1\right).
\tag{5}
$$

Here $I_{k'/\mathbf Q}1$ is the permutation datum for $k'$. This computation of the **same** datum along $k'$ uses an identity of power sums. The construction of its automorphic witness went through $k$. By disjointness the rank in (5) is $n[K:\mathbf Q][k':\mathbf Q]$. The next two steps remove the entire permutation factor.

### 4.2. One multiset independent of the prescribed set

Let $\mathcal D$ take a trace family $c$ to the cofinite germ of $(c_v(\Phi_v^m))_{m\ge1}$ with $\deg\Phi_v=-1$. This is a ring map for pointwise products. For each finite $P$ and every sufficiently large prime $p$, the source obtains multisets $A$ of cuspidal form traces and $X$ of distinct finite character traces. The characters come from the decomposition of the induced trivial datum of $k'$. They include $1$ once, preserve the class of cuspidal traces under twist, are unramified throughout $P$, and a member unramified at every finite place is trivial. They satisfy

$$
\mathcal D(\textstyle\sum A)=\mathcal D(\tau\textstyle\sum X),\qquad
\sum_{a\in A}a_v(w)=\tau_v(w)\sum_{\chi\in X}\chi_v(w)\quad(v\notin S_0).
\tag{6}
$$

The second equality is required for every local Weil element $w$ at each $v\notin S_0$, even when the auxiliary character sum ramifies there. `UnramifiedParameterMatch` takes the matching families for the source, the induction of the unit, their tensor and the automorphic sum, together with nearness of the latter two, and gives that equality wherever $\phi_0$ is unramified. The germ identity alone would leave a variable exceptional set. In addition, for every $\chi\in X$, $v\in P$ and $w$,

$$
\operatorname{ord}_p(\ell(v))\mid\deg w\quad\Longrightarrow\quad\chi_v(w)=1.
\tag{7}
$$

Indeed, (1) makes the local extension unramified with degree dividing the indicated order. The degree condition puts $w$ in the image of the local Weil group upstairs, where the restricted character is trivial. Degree zero is included.

[Trace germ](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L24-L37) · [Local comparison hypothesis](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L159-L162) · [Splitting argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L56-L75) · [Family of solutions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L85-L114)

**Cancellation lemma.** Write $A*X$ for the multiset of all twists and $U_Q(A)$ for the submultiset unramified outside $Q$. Fix one solution for $P\supseteq S_0$. Take $Q$ finite containing $S_0$ and every exceptional place of its $A$ and $X$. For any new solution $(A',X')$ prescribed on $P'\supseteq Q$, cross multiplication in (6) and independence of cuspidal multisets give

$$
A*X'=A'*X .
$$

Filter both sides by unramifiedness outside $Q$. On the left a surviving twist has twisting character unramified outside $Q$, since the original constituent is already unramified there and has nonzero trace at the identity. The character is unramified on $Q$ too, so only the unique trivial twist survives. On the right $X$ is unramified outside $Q$. Moreover at $v\in Q\setminus S_0$ the right side of the primed local identity (6) is constant on inertia. For each constituent the real part on inertia is bounded above by its value at the identity, strictly if the trace changes. Thus there can be no cancellation of a strict drop in the sum. Every constituent of $A'$ is unramified in the trace sense there. Consequently

$$
A=U_{S_0}(A')*X,\qquad U_{S_0}(A)=U_{S_0}(A').
\tag{8}
$$

The second equality follows by filtering again, now outside $S_0$. Compare two solutions through a third prescribed on the union of their two finite enlargements. We obtain a single $U$, namely $U_{S_0}(A)$ for an initial solution at $P=S_0$. For every $v\notin S_0$ and every solution at $P=S_0\cup\{v\}$, the identity $A=U*X$ allows cancellation at **those** $w$ where every $\chi_v(w)=1$. The divisor there is $\#X>0$. Elsewhere the character sum may vanish.

[Independence via strong multiplicity one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L170-L184) · [Filtering and comparison through a third solution](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExponentialSums.lean#L46-L103)

### 4.3. Why changing the prime recovers every power

Fix $v\notin S_0$ and $w$ in its Weil group. Now $U$ is fixed, so the difference

$$
h(n)=\sum_{u\in U}u_v(w^n)-\tau_v(w^n)=\sum_{i=1}^m c_i\alpha_i^n
$$

is one finite exponential sum. Combine equal bases. For each sufficiently large prime $s$ choose a prime divisor $p$ of $1+\ell+\cdots+\ell^{s-1}$, where $\ell=\ell(v)$. Then $\operatorname{ord}_p(\ell)\mid s$. If the order is one, reducing the sum modulo $p$ gives $p=s$. Otherwise the order is $s$ and $p\ge s$. Thus $p$ meets the threshold for the **fixed** $S_0\cup\{v\}$ as soon as $s$ is large enough. Equation (7) applies to $w^{sn}$ for all $n\ge0$, giving $h(sn)=0$.

For all sufficiently large prime $s$ the bases $\alpha_i^s$ remain distinct. A collision between unequal nonzero bases would force the fixed order of their ratio to equal $s$. A zero base causes no collision with nonzero bases. Choose such an $s$. The first $m$ equations form an invertible Vandermonde system, so all $c_i=0$. The source uses linear independence of the corresponding multiplicative characters. Evaluating at $n=1$ proves equality of traces at $v$. Reassembling the constituents of $U$ with zero shifts and applying the power-sum dictionary yields the second weak induction. The proof has recovered all Weil traces off $S_0$. It still owes exceptional places, monodromy and infinity.

[Prime and exponential-sum lemmas](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExponentialSums.lean#L9-L42) · [Order of choices and reassembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L115-L133)

### 4.4. A rational-base check in ranks one and two

Take the trivial character over $K=\mathbf Q(i)$. The rational quadratic character $\chi_{-4}$ equals $1$ on odd primes congruent to $1\bmod4$ and $-1$ on those congruent to $3\bmod4$. The elementary split and inert calculations give exactly the unramified data of the candidate $\mathbf 1\boxplus\chi_{-4}$.

| Rational prime | Places of $K$ above it | Roots from (4) | Power sum at $m\ge1$ |
|---|---|---|---|
| $5$ | Two with residue degree one | $\{1,1\}$ | $2$ |
| $3$ or $7$ | One of residue degree two | $\{1,-1\}$ | $1+(-1)^m$ |
| $2$ | One with ramification index two | Outside the hypothesis of `C1` | No value inferred by (4) as a Satake comparison |

At $3$ the first power vanishes while the second gives $2$. A character sum can vanish in exactly this way in (6), so dividing by it at an arbitrary Weil element would be invalid. For a rational tensor check, multiply the two singleton summands by $\chi_{-4}$ over $\mathbf Q$. The entries are interchanged as characters since $\chi_{-4}^2=1$. The resulting multiset is unchanged at every odd prime. This checks the unshifted formulas in a known case, independently of how the proof produces the witness.

For a check of the prime selection, prescribe $3,7$ in (1). The discriminant $-4$ adds $2$, so $Z=\{2,3,7\}$. Choose $s=7$ in the geometric sum lemma. The final three columns bound residue degrees by divisibility.

| Target $\ell$ | Geometric sum | Chosen prime $p$ | Order of $2$ | Order of $3$ | Order of $7$ |
|---|---:|---:|---:|---:|---:|
| $3$ | $1093$ | $1093$ | $364$ | $7$ | $273$ |
| $7$ | $137257=29\cdot4733$ | $4733$ | $364$ | $676$ | $7$ |

For instance $3^7=1+2\cdot1093$ and $3\not\equiv1\bmod1093$, hence the order is seven. At $3$ the first row makes every character in any solution satisfying (7) trivial on a seventh power. After division by $\#X$ this gives trace $0$ at the seventh power of Frobenius and $2$ at the fourteenth. At $7$ the order $273$ in that row does not divide seven. The second row handles $7$ separately. **The proof never requires a single prime with the target order at both places.** The table checks the order lemma, the distinction of quantifiers and the elementary induction formula. It makes no claim that these particular primes meet the unspecified analytic or tower thresholds.

## 5. From the rational base to exact transfer

### 5.1. Removing the tower hypothesis

A potential circularity arises here. `Vary.main` needs tower base changes. The proof of those changes itself uses induction to the rationals. The first invocation is **over totally complex fields**, where the earlier soluble theorem `solC` already supplies the tower hypothesis. This permits weak induction there. The argument `bdd_ind` sends the local boundedness condition at all places over a fixed rational prime to the induced family at that prime. The totally real result over $\mathbf Q$, applied constituent by constituent, then gives temperedness at infinity, which is transported back.

More precisely, write $T(H,v)$ for the following implication for every valid choice of local data and every matching form and family over $H$. If the local predicate `Bdd` holds at every place above the rational place $v$, all real exponents at infinity vanish and all complex exponents there have real part zero. This is a conditional statement about infinity. The totally complex result gives $T(H,v)$ for every $v$. The proof `cyc` combines the available cyclic case and a quadratic step using this result. It supplies `HasTowerBaseChanges` for every `Sph` form and hence weak induction to $\mathbf Q$ for all models. To obtain $\exists v\,T(H,v)$ over arbitrary $H$, the proof passes to the totally complex $H(\zeta_3)$ and descends at a split prime.

[Precise implication](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/Main/Layers/Defs.lean#L16-L20) · [Initial soluble case](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L29-L31) · [Bounded induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/BoundedInduction.lean#L49-L53) · [Order of the deductions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L7-L44)

For each inclusion $F\subseteq K$, `weak` now obtains both weak transfers for all `Sph` forms. First `weakBC` converts induction to $\mathbf Q$ into weak base change from $\mathbf Q$. Next take $M$ Galois over $\mathbf Q$ containing **$F$**. The comparison `e52` uses inducibility and weak base change from the rationals for $F,M$, and the tower and twist information for forms over $F$ and $K$. Its statement does not require $K\subseteq M$. The result is weak induction from $K$ to $F$. A second use of `weakBC` gives change from $F$ to $K$.

There is further arithmetic inside these calls. The relative comparison uses a virtual sum of rank-one twists, automorphy after restriction and finiteness of base-change fibres. The reverse implication `weakBC` uses norm transfer in rank one and a separate rank-two result. In rank $n\ge3$ it includes the ramified and distinguished places in a nonempty finite set, chooses converse-theorem tests of rank $n-1$, bounds their induced conductors over this set by a common maximum, twists to exchange local factors, applies the converse theorem and untwists. These comparisons and the converse theorem are inputs here.

[Relative quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L132-L145) · [Assembly of the comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/TransferLemmas.lean#L114-L118) · [Both calls](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L46-L54) · [Converse-theorem argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/Main/Layers/WeakBaseChange.lean#L372-L428)

### 5.2. What upgrades the very same weak sum

For each $F\subseteq K$ and each `Sph` source form, `exI` or `exB` first chooses a weak sum $B$. For **every** choice of local Langlands data it must then find a source family $\phi$ and a target family $\theta$ realizing induction or restriction, with $\theta$ a family of that same $B$. In these statements the witness $B$ precedes the quantifier over local data. At a real base place induction combines the real summands with Weil inductions of the complex ones. At a complex base place it sums the complex summands after adjusting the chosen orientations. Restriction has real-to-real, real-to-complex and oriented complex-to-complex clauses.

[Weak input and choice of sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L10-L24) · [Actual family relations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L123-L135) · [Exact outputs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L144-L151) · [Orientation convention](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/AutomorphicForms/Defs.lean#L57-L58)

Let $X$ be a family of $B$, initially different from the desired $\theta$. `Near` gives equality of the full finite trace functions at cofinitely many places. Each family has an automorphic determinant. The proof has smallness for both, and a bound of the form $|\operatorname{tr}X_v(w)|\le n_X q_v^{C|\deg w|}$ for one $C$ and all $w$ at cofinitely many $v$.

* **The archimedean comparison.** `FunSum` and the induction formulas give functional equations after every rank-one Hecke twist. `FunGam` converts these, nearness and polynomial growth into `GamEq`, a cross-multiplied identity for all sufficiently large finite sets and every complex argument, with the prescribed additive and Frobenius data. `ParameterEqOfGammaFactorEq` uses the determinants and smallness at infinity to identify the archimedean parameters.
* **The finite comparison.** `MonomialFactorComparison` asks for gamma comparison after tensoring both sides with **every** Artin family of every dimension. `Weak.artin` obtains the necessary Artin realizations from the character-induction case of weak transfer and `StrongArtinOfHypothesis`. In induction use the projection formula $\operatorname{Ind}(\phi)\otimes A\simeq\operatorname{Ind}(\phi\otimes\operatorname{Res} A)$. The two sides of the gamma test now have functional equations from sums and their inductions. The comparison concludes equality of finite Weil traces at every place.
* **Restriction uses induction first.** For a test form $g$ over $K$ with family $\zeta$, `functionalEquation_restriction` invokes `exI` on $g$. The family $\operatorname{Ind}(\operatorname{Res}\phi\otimes\zeta)$ identifies with $\phi\otimes\operatorname{Ind}\zeta$. The latter has a functional equation from two automorphic sums downstairs. Compatibility of functional equations with induction supplies the required equation upstairs. In the Artin test `exB` applies this to twisted constituents and reassembles them. These are operations on parameter families and their functional equations. The automorphic tensor transfer of Section 6 has yet to be constructed.

[Matching, nearness and growth](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L63-L80) · [Functional and gamma predicates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L107-L114) · [Gamma comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L22-L30) · [Artin test](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L106-L109) · [Induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L43-L80) · [Restriction equation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L82-L139) · [Base change](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExactTransfer.lean#L141-L244)

### 5.3. Recovering the Weil–Deligne parameter

So far we have `SameSemisimplification`, namely all finite traces and equality of real and complex parameters. Different monodromy operators can give the same Weil trace. Here `ExactOf` invokes `SmallIsoOfTraceEq`. In `SmallF` the parameter is a sum of essentially discrete blocks of exponent zero shifted by real $t_i$ with $|t_i|<1/2$, and the same blocks with shifts $-t_i$ must also realize it.

The proof transports traces to the local model, where equal characters give equal support multisets. A block of length $L$ and center $t$ contributes on its cuspidal line the entries

$$
t+(L-1)/2-j,\qquad 0\le j<L.
$$

Take an entry $e$ of largest absolute value in the entire support. In any block supplying it we have $|e|=(L-1)/2+|t|$. Thus $L-1\le 2|e|<L$, determining $L$. Its sign at the extremal endpoint determines $t$ by subtraction, with $e=0$ forcing $L=1,t=0$. The cuspidal line and length determine the block type. Remove one matching block and repeat with multiplicities. This is the mechanism of `seg_real` and `sup_inj`.

For example, support $\{1/2,-1/2\}$ on a single line can be a length-two block at center zero. The alternative of two length-one blocks would require centers $\pm1/2$, excluded by the strict inequalities. This explains precisely where the smallness restriction prevents a monodromy ambiguity. The argument depends on the local dictionary and support identification. With the resulting isomorphism `ExactOf` transports `OfSum` from $X$ to $\theta$. Finally `head` transports across compatible field models and invokes the representation comparison `I.ib`, giving the every-field statement of Section 1.

[Smallness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L15-L18) · [Construction of exactness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Transfer/ExactOfEqualFamilies.lean#L10-L49) · [Actual input wiring](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/TransferLemmas.lean#L97-L102) · [Trace to support and isomorphism](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/GaloisRepresentations/SmallParameters/RestrictionToWeilGroup.lean#L31-L66) · [Extremal entry](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/TotallyRealFunctoriality/SegmentSupports.lean#L14-L41) · [Peeling off blocks](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/TotallyRealFunctoriality/SegmentSupports.lean#L58-L85) · [Transport](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L56-L73)

## 6. Tensor transfer by separating conjugate products

### 6.1. What every-field induction supplies

The proof of `cls_of_head` takes the class of **all** field models. The closure axioms then become trivial. The remaining field-pair axiom `mix` uses the **second** conjunct of `EF.Head` evaluated at the smaller field. It chooses local data via `llc_of_GA1` and applies `Bridge.tr`. On a unitary cusp the bridge uses central exponent zero. Additivity extends the result to unitary isobaric sums.

Write $W(A)$ for `wS A`, the system of local Weil characters indexed by primes of the ring of algebraic integers $\overline{\mathbf Z}$, extended by zero as in the source. For a general inclusion $F_0\subseteq K$ the resulting `Q.Tr` gives, for each unitary input sum in the appropriate direction, a unitary output whose system is the induction or restriction of the input system. This is the information used in the tensor proof. This call leaves the separate Strong Artin conjunct of `EF.Head` unused. The earlier argument for exact transfer did use Artin twists.

[Class and projections](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/InductionBaseChangeTensor.lean#L12-L39) · [Choice of local correspondence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/Main.lean#L42-L46) · [Bridge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/TransfersToModels.lean#L69-L95) · [Character-system predicates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SystemsOfForms/CosetProjectors.lean#L242-L255)

For the tensor argument fix a model $K$, specialize to $F_0=\mathbf Q$ and choose a new finite Galois overfield $M/\mathbf Q$ containing $K$. The auxiliary CM field from Section 2 no longer enters. In this section $N,N'$ will denote Galois levels, independent of the prime rank used for the count. The source `Cls.tp` uses three pairs of transfers, $F_0\subseteq M$, $F_0\subseteq K$ and $K\subseteq M$. It also imports tensor transfer over the rational base and the theorem there identifying a weak product's Weil characters. These are the independent rational-base inputs to this stage. Section 3 used weak tensor products over $k$ for a different purpose.

[Choice of overfield and base product](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ExactTransferClass.lean#L32-L46) · [Descent hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L18-L27)

### 6.2. First solve the product problem over the normal field

For unitary sums $X,Z$ on $M$, put $x=W(X)$ and $z=W(Z)$. For each finite-level character $\lambda$ of $G_M$, convert it to a unitary Hecke character, twist and induce to $F_0$. Restricting its character system to $M$ gives the Mackey sum $\sum_i\lambda^i x^i$ over the conjugates indexed by $G_{F_0}/G_M$. Do this independently for $Z$ with $\lambda'$. The base product followed by base change realizes

$$
\left(\sum_i\lambda^i x^i\right)\left(\sum_j(\lambda')^j z^j\right)
\tag{9}
$$

by an isobaric sum on $M$ for **every** pair $\lambda,\lambda'$. The first application of character separation isolates $x^1\sum_j(\lambda')^j z^j$ for a fixed $\lambda'$. The second isolates $x^1z^1=xz$. This is exactly the nested use of `sep` in `exists_product_of_exact_transfers`. The conclusion at this point is $\exists B,\ W(B)=xz$. There is no output-unitarity clause in that lemma.

[Mackey and the two separations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ProductsInGaloisExtensions.lean#L132-L180)

**Why separation yields an actual sum.** Suppose $\phi_i$ are finitely many smooth systems, unramified outside a finite set, and every $\sum_i f_i(d)\phi_i$ is represented by a multiset of cuspidal constituents. The character maps $f_i$ respect multiplication. At any chosen prime above a base place, and with a different base place protected, one can choose $d$ unramified in all its conjugates above the protected place so that every pair of distinct conjugates differs on a prescribed sufficiently small inertia subgroup. The element detecting the difference may depend on the pair.

The source first works with **integer** multiplicities. Denote the twisted sum by $H(d)$. The difference

$$
H(d)-f_j(e)^{-1}H(de)
=\sum_{i\ne j}f_i(d)(1-f_j(e)^{-1}f_i(e))\phi_i
$$

eliminates the $j$-th term. Induction on the number of terms and the lemma `div` recover virtual constituents for each $\phi_i$ with a common cofinite unramified set. The division step uses no pointwise inverse of $1-\chi$. Filter one virtual expression by unramifiedness at a chosen prime. Cross multiplication and injectivity of evaluation yield $(1-\chi)(U-\phi)=0$ away from the protected base place for appropriate variable twists. If the difference were nonzero at $g$, smoothness would keep it nonzero at $gu$ for all sufficiently small $u$. Choose the twist nontrivial at one such $u$. The identity would force $\chi(g)=\chi(gu)=1$, impossible. Moving the protected place and using multiplicity one patches the expressions.

Finally choose a prime in the common good set and a twist separating every pair on inertia. A constituent of the $i$-th virtual expression, twisted by $f_i(d)$, cannot also arise from the $j$-th for $j\ne i$. Their ratio would have to be unramified. Its coefficient therefore equals its multiplicity in the actual multiset for $H(d)$, hence is nonnegative. This recovers genuine multiplicities from the virtual construction.

[Separation hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/SeparationOfCharacters.lean#L9-L22) · [Division](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/SeparationOfCharacters.lean#L126-L167) · [Elimination and positivity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/SeparationOfCharacters.lean#L171-L227) · [Realization of deep twists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ProductsInGaloisExtensions.lean#L114-L130)

### 6.3. Return to a possibly nonnormal $K$

Now $X,Z$ are unitary sums over $K$ and $x,z$ their systems. For each ordered pair of cosets $a,b\in G_{F_0}/G_K$, restriction to $M$, conjugation and Section 6.2 supply a sum $Y_{a,b}$ on $M$ with system $x^a z^b$ there. Fix all these choices before choosing primes. Write $o$ for the identity coset.

**Finite prescription lemma (`cand`).** Let $R$ be any finite set of places of $F_0$ and $T$ any **nonempty finite** set of maximal ideals of the ring of algebraic integers $\overline{\mathbf Z}$ whose underlying $F_0$-places avoid $R$. There exists an isobaric sum $B$ over $K$ with all three properties below.

1. Its weak base change to $M$ is $Y_{o,o}$.
2. It satisfies `SpR`. At the rational base this asks for sphericity above $R$ at places good for $X+Z$. Goodness tests the entire fibre over the rational place. At every lifted prime there, inertia must fix $K$ and $X+Z$ must be spherical at the corresponding $K$-place.
3. At **every** $P\in T$ the entire local character function $W(B)_P$ equals $x_P z_P$.

[Conjugate products](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L32-L46) · [Finite prescription](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L81-L110) · [Protected places](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TopFieldTensorProducts.lean#L161-L164) · [Goodness and cofiniteness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TensorProductBaseCase.lean#L36-L48)

**The two characters.** Choose one finite Galois level $N/F_0$ containing $M$ so that $x,z$ and every constituent of every $Y_{a,b}$ are constant under right translation by the level inertia groups at the prescribed primes and their conjugates. For a maximal ideal $P$, write $U_N(P)=I_P\cap G_N$. A character $\chi$ of $G_K$ is deep at $P$ for this level if for every distinct pair of cosets $a,b$ some $u\in U_N(P)$ satisfies $\chi(a^{-1}ua)\ne\chi(b^{-1}ub)$. Choose one finite-level $\chi$ deep at all $P\in T$ and trivial on inertia above $R$. Enlarge to a finite Galois level $N'\supseteq N$ killing $\chi$, then choose $\psi$ deep at every $P\in T$ for $N'$ and again unramified above $R$. These choices depend on $T,R$. No bound on conductor independent of $T$ is needed.

[Level and depth](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SystemsOfForms/CosetProjectors.lean#L256-L259) · [Simultaneous prescription](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SystemsOfForms/MatrixAveraging.lean#L210-L212) · [Character existence from its inputs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SystemsOfForms/ExactTensorProducts.lean#L263-L271) · [Two successive choices](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L90-L110)

The auxiliary sum is obtained by twisting, inducing twice, multiplying downstairs, changing back and untwisting. Its system is

$$
W(A)=\operatorname{Res}_{K/F_0}\left(
  \operatorname{Ind}_{K/F_0}(x\chi\psi)\,
  \operatorname{Ind}_{K/F_0}(z\psi^{-1})
\right)\chi^{-1}.
\tag{10}
$$

Here induction goes from $K$ to $F_0$, restriction from $F_0$ to $K$. On $U_N(P)$ the term indexed by $(a,b)$ carries the character

$$
\mu_{a,b}(u)=
\frac{\chi(a^{-1}ua)}{\chi(u)}
\frac{\psi(a^{-1}ua)}{\psi(b^{-1}ub)}.
\tag{11}
$$

Suppose (11) is identically one. On $U_{N'}(P)$ the first fraction is one by the choice and normality of $N'$. The depth of $\psi$ forces $a=b$ as cosets. Back on $U_N(P)$ the second fraction then cancels, so the depth of $\chi$ forces $a=o$. Conversely the identity pair gives one. **Two levels distinguish equality of the two indices from equality with the identity.**

[Construction of the auxiliary sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L47-L80) · [System formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TwoCharacterSums.lean#L123-L128) · [Unique surviving pair](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TwoCharacterSums.lean#L156-L197)

**From the surviving pair to $B$.** After base change to $M$ the constituents of $A$ form the multiset sum of the twisted $Y_{a,b}$. Pick one $P_0\in T$. The identity pair alone is trivial on the indicated level inertia in the sense used for selection. Constituents in the base change of a single cusp form are conjugate, so the test on all conjugates selects entire fibres. Thus `sel` splits $A=B+B'$ with $B$ changing to $Y_{o,o}$. This explains the nonemptiness of $T$.

For every $P\in T$ the local calculation must still show that this *same* $B$ has the desired character on the full local Weil group. With $D(g)=x_P(g)z_P(g)$, the expansion of $W(A)_P(gu)$ in (11) has trivial-character coefficient $D(g)$. Average over a finite quotient of $U_N(P)$ fine enough for the two representing matrices. For their invariant projectors $E,E'$ this gives

$$
\operatorname{tr}(r_B(g)E)+\operatorname{tr}(r_{B'}(g)E')=D(g).
$$

The change of $B$ to $Y_{o,o}$ gives $W(B)_P(u)=D(1)$ for $u\in U_N(P)$. Hence $\operatorname{tr}E=D(1)=\dim r_B$. Setting $g=1$ yields $\operatorname{tr}E'=0$. An idempotent over $\mathbf C$ has trace equal to its rank, so $E=1$ and $E'=0$. The displayed identity becomes $W(B)_P(g)=D(g)$, as required. This calculation is the content of `loc`.

[Multiset selection](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TwoCharacterSums.lean#L16-L22) · [Selection and local application](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L111-L158) · [Projector proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SolubleTransfers/TwoCharacterSums.lean#L64-L105)

### 6.4. A finite set of possible global descents

For fixed $R$, all candidates lie in the finite set of weak descents of **one fixed** $Y_{o,o}$ and satisfy the same `SpR`. If each candidate failed somewhere outside $R$, choose one offending prime for each. Their finite union contradicts `cand`. A spare prime outside $R$ supplies a nonempty test even at the start. Thus a single $B_R$ works at every prime outside $R$.

Take $R=\varnothing$ for the character identities. To get sphericity at a good place, protect the place below it in a second application. The two resulting sums agree away from a finite set, so multiplicity one identifies them. This proves the product rule at all good places and therefore weak tensor transfer. The order of quantifiers is essential. The overfield product and its finite set of descents stay fixed while the characters and tested primes move.

[Finite fibres and conjugacy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/ConjugateDescents.lean#L61-L72) · [Passage to all places](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L159-L186) · [Use through the field class](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Defs.lean#L108-L110) · [Weak product and rank](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/TensorProducts.lean#L33-L38)

## 7. From good places to the clauses used in reciprocity

The proof still owes the tensor identity at **every common spherical place**, including those excluded by the field-dependent goodness test. At such a place let $P_B$ denote the parameter of the weak product, and let $T$ be the tensor of the two input parameters. The inputs are unramified, so $T$ is unramified. The theorem `T3A` identifies the Weil character of $P_B$ with that of $T$. The local dictionary now gives

$$
\operatorname{supp}(P_B)=\operatorname{supp}(T)=T .
$$

Here support expands the segments as in Section 5.3. There is no smallness hypothesis on the product that would let us repeat the previous uniqueness argument. Instead the tensor dominance theorem supplies the relation `ParameterMajorizedBy` with arguments $(T,P_B)$. Substituting the support identity puts this in the precise form needed for `jensen_supportEqOfDominance_holds`, giving $P_B=\operatorname{supp}(P_B)$. Thus $P_B=T$, so the output is spherical and its Satake entries are the pairwise products. This step uses dominance and its equality criterion as inputs.

[Exact character and weak-product clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Defs.lean#L32-L33) · [Dominance and assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Main.lean#L23-L26) · [Application to the field class](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Main.lean#L41-L46) · [Local proof in `tenOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Sphericity.lean#L217-L243)

The final conversion `r2_fld` applies this spherical theorem to two unitary singletons and realizes the output as a formal sum. The common-place formula comes first. If the first input is tempered almost everywhere, `H.uni` gives unitarity of the product and `ifa` identifies its infinitesimal character. The auxiliary temperedness lemma at spherical places uses `t4` on individual constituents. If the second input is the tempered one, the argument reverses the factors and uses commutativity. Transport along a field isomorphism and the comparison `e2.1` give the form versions.

The same source theorem has two uses. `Cls.forms` applies the conditional clause to the first factor and `tensor_of_head` takes this projection. Separately `products_of_cls` keeps the two-sided implication of `C2`. The induction and base-change form clauses pass through `forms_of_cls`, using the comparison of infinitesimal characters and Satake powers, including Hecke-character density, followed by field transport. The final adelic comparison only takes the finite parameter parts, restricting induction to the cofinite unramified locus.

[Temperedness input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/CuspidalityCriteria/Main.lean#L66-L75) · [Two cases in `r2_fld`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/SolubleCase/Part08.lean#L442-L470) · [First-factor projection](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/Main.lean#L15-L25) · [Form transfers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/InductionBaseChangeTensor.lean#L21-L39) · [Full `C2` projection](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/ExactConditional.lean#L7-L17) · [Adelic use](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/OfExact.lean#L18-L23)

## 8. Dependency index

The first two rows supply different ingredients to Section 4. `Top.main` [passes both to `Vary.main`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/Main.lean#L6-L8). The product over the CM field in Section 3 and the rational product in Section 6 enter through separate source interfaces.

| Section and source call | Result used next | Inputs taken at the indicated boundary |
|---|---|---|
| 2 · [`EF.input` and `heads`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Main.lean#L10-L19) → [assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly.lean#L5-L6) → [`proportion`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L14-L44) | One field choice for each $K,Z$ and sufficiently large prime $p$, with a simultaneous `H'` count | [`Input p`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Statement.lean#L14-L26), [`Count`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L37-L39), [local path](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/LocalPath.lean#L9-L13) and [`matched`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Descent.lean#L9-L13) |
| 3 · [`singleFormTheoremOfInputs_holds`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/InductionBaseChange/Main.lean#L674-L687) → [`a01`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ArtinTheorems.lean#L19-L161) | Weak induction for every `Sph` form over $E$ to $k$ | [Eight inputs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Conclusions.lean#L11-L12), especially [weighted moments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/FamilyMoments.lean#L8-L16), [good twists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/TwistedNonvanishing/OftenGood.lean#L17-L31), [continuation and the pole implication](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/InducedDatum/Approximation.lean#L12-L16) and [CM products](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Assembly/BaseChange/TensorProductsCMFields.lean#L43-L59) |
| 4.1 · [`exists_field`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L38-L51) → [`auto_ind`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L82-L91) | An automorphic realization of the product (5) | [Tower base changes for the original form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L119-L121), first weak induction, [soluble transfer and tower rules](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L29-L36) |
| 4.2–4.3 · [`Vary.main`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L77-L114) → [`core`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/ExponentialSums.lean#L68-L103) → [power recovery](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L115-L133) | One unitary sum inducing $\sigma$ to $\mathbf Q$ | [Unramified comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L159-L162), [independence of trace multisets](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/AutomorphicForms/AutomorphicFamilies/WeilTraceSum.lean#L170-L184) and [character decomposition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/VaryingPrime.lean#L89-L110) |
| 5.1 · [`cyc`, `inducible` and `weak`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L13-L54) | Both weak transfers for every field pair | [Initial soluble case](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/IntermediateStatements.lean#L29-L31), [bounded induction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/BoundedInduction.lean#L49-L53), [relative induction hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L132-L145) and [converse theorem step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/Main/Layers/WeakBaseChange.lean#L372-L428) |
| 5.2–5.3 · [`exI` and `exB` in `head`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Assembly/InductionToRationals.lean#L56-L73) | Exact parameter families and the every-field representation statement | [Functional equations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Families/LocalParameters/GammaFactors.lean#L107-L114), [Artin tests](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Statements/BaseChange/Steps.lean#L106-L109), [small parameter comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/GaloisRepresentations/SmallParameters/RestrictionToWeilGroup.lean#L31-L66) and [transport to the weak witness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Transfer/ExactOfEqualFamilies.lean#L10-L49) |
| 6 · [`cls_of_head`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/InductionBaseChangeTensor.lean#L12-L19) → [`Cls.tp`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ExactTransferClass.lean#L38-L46) | Isobaric witnesses with the correct character systems | [Base product and character laws](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/Descent.lean#L18-L27), [deep characters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/SystemsOfForms/ExactTensorProducts.lean#L263-L271), [conjugacy and finite fibres](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/TensorProducts/ConjugateDescents.lean#L61-L63) |
| 7 · [`Cls.fr`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/ExactTransferClass.lean#L57-L72) → [`tenOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Sphericity.lean#L217-L243) → [`Cls.forms`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/ClassesOfFields/Main.lean#L15-L25) | Pairwise Satake products at every common spherical place | [`T3A`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Defs.lean#L32-L33), [dominance and its equality criterion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/ExactLayer/Main.lean#L23-L26), [unitarity and infinitesimal comparisons](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/AdmissibleClasses/SolubleCase/Part08.lean#L442-L470) |

Two projections of these results are worth keeping separate.

* [The descent package](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/EveryFieldConditional.lean#L4-L6) → [`exactInductionAndTransfers_holds`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/EveryField.lean#L1-L4) → [`transfers_and_induction_overEveryField`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/DescentHypotheses.lean#L4-L9). This provides model induction to the rationals, form induction and base change, and a tensor product with the first factor tempered almost everywhere.
* [`exact`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Exact.lean#L1-L4) → [`transfers`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/Main.lean#L1-L4). This separate route keeps [`C2`, `C1` and `BaseChangeExists`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Transfers/ExactStatement.lean#L4-L6) for the adelic comparison.

For the concrete end use, [`CuspFormDescent.laws`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspForms.lean#L66-L89) feeds the first-factor theorem to multiplication, induction from $F$ to $\mathbf Q$ to the induction operation, and base change to restriction and change of field. [Inducing the rank-one unit](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/AllWeights/AutomorphicForms/Descent/CuspForms.lean#L36-L42) gives the permutation system. This is why the distinction between weak transfer, every common Satake place, and a full local parameter identity matters even after the global witness has been constructed.

### Related reading

The arithmetic towers that control periods are distinct from the automorphic families indexed by depth $e$ in Section 2. For the former see Neon's [tower construction](https://github.com/jawest/gln-verification/blob/d880c259686b43bf686ec3e7ac0b8d844eb49722/audit/neon-gln-automorphy/GLN-ARITHMETIC-TOWER-CONSTRUCTION.md#L15-L82), [local estimates](https://github.com/jawest/gln-verification/blob/d880c259686b43bf686ec3e7ac0b8d844eb49722/audit/neon-gln-automorphy/GLN-TOWER-LOCAL-BOUNDS.md#L14-L25) and [period-ring comparisons](https://github.com/jawest/gln-verification/blob/d880c259686b43bf686ec3e7ac0b8d844eb49722/audit/neon-gln-automorphy/PERIOD-RING-BRIDGES.md#L11-L67). These companion expositions are cited at their own review-branch revision.
