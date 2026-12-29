# Counting auxiliary forms and obtaining simultaneous transfer

The [patched-automorphy chapter](GLN-PATCHED-AUTOMORPHY.md) explained how a point on the appropriate patched support gives an automorphic match. This chapter addresses the complementary question. Where do sufficiently many suitable points come from, and why can the same points be used over all the fields required by the transfer argument?

The answer combines a quantitative count of congruent automorphic forms, a construction of their Galois representations, and an ordinary criticality theorem that makes automorphy lifting applicable.

All Lean references below are pinned to upstream commit `9924a353b78b2920c20fdf585ae0e302d6206451`.

## 1. The quantitative target

Fix a number field $K_0$ and a finite set $Z$ of rational primes. For every sufficiently large auxiliary prime $p$, the construction produces fields
$$
k\subseteq k'\subseteq K_0k'\subseteq L,
$$
where $k$ is CM and $k'/\mathbb Q$ is abelian. The extension $L$ is chosen using the normal closure of $K_0$.

The desired counting statement allows arbitrarily large prime ranks $N$. For every requested lower bound on the weight gap, it supplies a tower $\mathrm{Tw}$ of rank $N$, a constant $\delta>0$, and a threshold $x_0$.

For every $x\ge x_0$, there is an integer $e$ with
$$
x\le e\le 2x
$$
such that at least
$$
\boxed{\delta\,T(e)^{N(N+1)/4}}
$$
distinct data at level $e$ have the required simultaneous weak base changes.

Here
$$
T(e)=\prod_{v\in S_d}q_v^e,
$$
where $S_d$ is the set of places at which the depth varies.

An element $t$ of the level set `Tw.Floor e` records a collection of Satake multisets outside the exceptional set. Membership means that these parameters are realized by an automorphic form of the specified rank and weight, satisfying the prescribed polarization and local conditions.

The quantity being counted is therefore the number of **distinct systems of unramified parameters**. Several forms or vectors giving the same parameters contribute only one datum.

The precise quantifiers are given in [PrimeRankDefs.lean, lines 14–35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L14-L35). The tower scale and weak base-change condition are defined in [Towers/Defs.lean, lines 61–89](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L61-L89).

## 2. Choosing the fields, rank and weights

Let $M$ be the normal closure of $K_0$ over $\mathbb Q$.

For sufficiently large $p$, with $p\notin Z$, the ground-field construction supplies constants $C$ and fields $k,k'$ satisfying two packages of hypotheses, `IsGround` and `Suits`.

Among their consequences are the following.

* The field $k$ is abelian over $\mathbb Q$, with degree prime to $p$.
* Its local decomposition groups and cyclotomic character satisfy the specific conditions needed by the construction.
* The auxiliary field $M$ has degree less than $p$ and is unramified at the relevant places above $p$.
* The field $k'$ is obtained by imposing the additional mod-$p$ cyclotomic condition on the group belonging to $k$.

The construction also controls the primes in $Z$. For a rational prime $\ell\in Z$ and a place of $k'$ above $\ell$, the ramification index is one and the residue degree divides the order of $\ell$ in $(\mathbb Z/p\mathbb Z)^\times$. This is the precise assertion at this stage. Complete splitting at every prime in $Z$ would be stronger.

Having fixed the fields, choose a prime
$$
N>N_0+p,\qquad N\equiv1\pmod{p-1}.
$$
Writing $N=2b+1$, we obtain
$$
p<N,\qquad p-1\mid 2b.
$$

These are exactly the numerical hypotheses entering the count.

The proof next accommodates a requested weight gap $g_0$. It replaces the spacing parameter $\kappa$ by
$$
\kappa'=\kappa(g_0+1).
$$
Since $\kappa>0$, the tower inequality
$$
\kappa'\le \mathrm{Tw.Gap}+1
$$
implies $\mathrm{Tw.Gap}\ge g_0$.

A separate local-path construction supplies a weight parameter $w$ divisible by $2(p^2-1)$, together with the reachability assertion subsequently used by automorphy lifting.

The choices occur in a significant order. The auxiliary fields are fixed before the rank, and the rank is fixed before the requested weight gap. The resulting tower and counting constant may depend on all these earlier choices.

Sources: [GroundField.lean, lines 7–12](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/GroundField.lean#L7-L12), [CountDefs.lean, lines 8–17](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L8-L17), [Statement.lean, lines 29–34](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Statement.lean#L29-L34), and [Proportion.lean, lines 14–35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L14-L35).

## 3. Constructing a countable family of good forms

The counting argument begins with algebraic automorphic forms on a definite unitary group. This provides finite-dimensional spaces in which one can impose congruences and estimate the dimensions of spaces of vectors with specified local behavior.

The construction selects a distinguished place $v_1$ and its complex conjugate $\bar v_1$. In the resulting tower,
$$
S_d=\{v_1,\bar v_1\},
\qquad S_f=\varnothing.
$$
The two places have the same residue cardinality, say $Q$. Therefore
$$
T(e)=Q^eQ^e=Q^{2e}.
$$

The proof starts from a congruent eigenform and constructs a family of constituents with controlled local multiplicities. Transfer to the general linear group supplies automorphic forms with the required polarization, weight and Satake data. At the two distinguished places the forms satisfy the ellipticity condition at depth $e$, and the ellipticity theorem supplies supercuspidality.

There are further congruence requirements.

At suitable split places away from $p$, the elementary symmetric functions of the Satake parameters are congruent to those of the reference multiset
$$
\{q_v^b,q_v^{b-1},\ldots,q_v^{-b}\}.
$$

At the selected ordinary places above $p$, the congruences control the valuations of the elementary symmetric functions of the inverse Satake parameters. If $q_v=p^f$, the condition is
$$
\left\|
p^{f\kappa i(N-i)/2}
\iota^{-1}\!\left(e_i(a_v^{-1})\right)
\right\|_p=1,
\qquad 0<i<N.
$$

These local constraints are built into the family being counted. The proof does not first count an unrestricted collection and then assume that enough of its members happen to be ordinary.

Sources: [TowerConditions.lean, lines 26–55](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/Count/TowerConditions.lean#L26-L55) and [CountingFamily/Main.lean, lines 25–77](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/AdelicLevels/CountingFamily/Main.lean#L25-L77).

## 4. Where the exponent comes from

The numerical heart of the proof is particularly accessible once the representation-theoretic estimates have been isolated.

At sufficiently large level $e$, there is a finite indexing set $Y_e$. Each index $y$ has an associated Satake datum $t_y$ and a local multiplicity $m_y$.

Three estimates are available, with constants independent of $e$.

### The total multiplicity is large

For a fixed constant $C_0$,
$$
Q^{N^2(e-2)}
\le C_0\sum_{y\in Y_e}m_y.
\tag{1}
$$

This lower bound comes from the definite-unitary counting argument and the index of the relevant congruence subgroups. The comparison between the first two fixed levels is absorbed into $C_0$.

The exponent $N^2$ reflects the growth in congruence level. The shift by two contributes a fixed factor that will be retained in the final constant.

### One constituent cannot account for too much

The local elliptic multiplicity bound supplies a positive constant $C'$ such that
$$
m_y\le C'Q^{eN(N-1)/2}.
\tag{2}
$$

This is the principal loss when converting the dimension or multiplicity estimate into a count of constituents.

### The same Satake datum cannot occur too often

The grouping argument supplies a fixed bound $c$ on the fibers of the map
$$
Y_e\longrightarrow \mathrm{Tw.Dat},
\qquad y\longmapsto t_y.
$$

Let $D_e$ denote its image. Then
$$
|Y_e|\le(c+1)|D_e|.
\tag{3}
$$
The harmless addition of one ensures that the subsequent denominator is positive.

Together, (2) and (3) imply
$$
\sum_{y\in Y_e}m_y
\le
(c+1)|D_e|\,C'Q^{eN(N-1)/2}.
$$

Combining with (1), and enlarging $C_0$ to $C_0+1$, gives
$$
|D_e|\ge
\frac{Q^{N^2(e-2)-eN(N-1)/2}}
{(C_0+1)C'(c+1)}.
$$

The exponent simplifies:
$$
\begin{aligned}
N^2(e-2)-\frac{eN(N-1)}2
&=-2N^2+e\left(N^2-\frac{N(N-1)}2\right)\\
&=-2N^2+\frac{eN(N+1)}2.
\end{aligned}
$$

Since $T(e)=Q^{2e}$,
$$
Q^{eN(N+1)/2}=T(e)^{N(N+1)/4}.
$$

Consequently,
$$
\boxed{
|D_e|\ge
\underbrace{\frac{Q^{-2N^2}}{(C_0+1)C'(c+1)}}_{\displaystyle\delta>0}
\,T(e)^{N(N+1)/4}.
}
$$

This is the constant chosen in `countOfH_holds`.

There are two distinct reasons for the denominator four in the final exponent. The first factor of two comes from subtracting the local multiplicity exponent from the congruence-index exponent. The second comes from expressing the resulting growth in terms of a tower scale containing two conjugate places.

Sources: [Count/Defs.lean, lines 57–63](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/Count/Defs.lean#L57-L63), [CountingFamily/Main.lean, lines 78–96](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/AdelicLevels/CountingFamily/Main.lean#L78-L96), [CountArithmetic.lean, lines 7–45](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/Count/CountArithmetic.lean#L7-L45), and [RealInequality.lean, lines 6–31](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/CongruentFormsLowerBound/RealInequality.lean#L6-L31).

### What “positive proportion” means here

The displayed estimate gives a positive fraction of the natural growth scale $T(e)^{N(N+1)/4}$, uniform in sufficiently large $e$ for the chosen tower.

The statement `H'` uses this scale explicitly. A lower bound relative to the entire cardinality of `Tw.Floor e` additionally requires an upper bound of the form
$$
|\mathrm{Tw.Floor}(e)|
\le A\,T(e)^{N(N+1)/4}.
$$
Given such a bound, the fraction of the floor is at least $\delta/A$.

These two formulations should be distinguished. The earlier tower hypothesis `H` uses the cardinality of the floor directly, whereas the prime-rank hypothesis `H'` used here records the growth-scale bound.

The explicit expression for $\delta$ also shows why no universal numerical fraction is obtained. The constants can depend on the chosen rank, fields, local places, coefficients, weights and tower.

Compare [Towers/Defs.lean, lines 101–105](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L101-L105) with [PrimeRankDefs.lean, lines 27–31](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/PrimeRankDefs.lean#L27-L31).

## 5. Turning a counted form into an eligible Galois representation

A large set of good Satake systems is useful only if its members can be brought into the automorphy-lifting argument.

The construction proceeds in three stages.

First, a good automorphic form $f$ is assigned a Galois representation $r$ with the prescribed correspondence. The local conditions on $f$ give information about $r$ through local-global compatibility. The resulting package includes residual and determinant constraints, crystalline behavior at the designated ordinary places, and separate potentially crystalline and Weil–Deligne information at the distinguished place.

Second, the proof constructs a suitable character twist and chooses a basis. These operations establish the precise residual and conjugate-duality conditions required by `Eligible`. The proof also establishes the full matrix-span condition
$$
\operatorname{span}_{\overline{\mathbb Q}_p}
\{r(g):g\in G_k\}
=
M_N(\overline{\mathbb Q}_p).
$$

Third, a further local extension at the distinguished place supplies the `KPlain` and `Unbroken` conditions needed by the local-path argument.

The resulting representation, still denoted $r$, satisfies:

* conjugate duality and unramifiedness away from $p$,
* residual triviality on the prescribed subgroup,
* the full matrix-span condition,
* ordinary triangularity at the selected places,
* the required local extension and reachability conditions.

Purity is recorded separately. In the chosen normalization, every eigenvalue of an unramified Frobenius away from $p$ has complex absolute value one under $\iota$.

Crucially, the twist construction retains a connection to the original datum $t$. Whenever the resulting representation has an automorphic match over an extension $K$ of $k$, the proof can recover weak base change of the original $t$ to $K$.

Thus there is no further counting loss at this step. Each datum already counted is shown to belong to the larger set defined by existence of an eligible Galois witness.

Sources: [GaloisRepresentationProperties.lean, lines 18–34](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/Count/GaloisRepresentationProperties.lean#L18-L34), [Eligibility.lean, lines 14–23](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/Eligibility.lean#L14-L23), [FieldChoice.lean, lines 10–14](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/FieldChoice.lean#L10-L14), and [CountDefs.lean, lines 21–39](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L21-L39).

## 6. Two roles of ordinarity

There are two related uses of ordinarity in this construction, and it is helpful to keep them separate.

### Ordinarity of the counted representation

At a designated ordinary place, the Galois representation is crystalline with Hodge–Tate weights
$$
-\kappa b,\ -\kappa(b-1),\ \ldots,\ 0,\ \ldots,\ \kappa b.
$$

The valuation conditions imposed during the count give the required break conditions at every index
$$
1\le i<N.
$$

The slope comparison identifies the relevant slopes with the ordered weights. The triangularity theorem then supplies a basis in which the local representation takes upper triangular form.

For elements $s$ of degree zero, the diagonal entries are
$$
T(s)_{ii}=\varepsilon(s)^{\kappa(b-i)},
\qquad 0\le i\le 2b,
$$
with the source's cyclotomic and weight conventions.

The sign is worth noting. The increasing Hodge–Tate weight is $\kappa(i-b)$, while the exponent in the displayed diagonal character is its negative.

This establishes the `ord` field of eligibility. The inference uses crystalline and slope results as substantive inputs.

Source: [OrdinaryFlag.lean, lines 11–47](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/RankInduction/AutomorphicCount/OrdinaryFlag.lean#L11-L47).

### Ordinary critical points on patched supports

The second use concerns families of representations and support membership.

The automorphy criterion requires that, after a suitable further extension, sufficiently many levels admit critical points compatible with specified local identifications. Such a point $z$ carries several pieces of information.

1. It satisfies the prescribed parameter condition.
2. Its relevant local representations are triangular.
3. Under the chosen local identifications and reindexing of places, its local restrictions are described by an ordinary tuple.
4. Compatible marked families through that point satisfy the support-membership implication recorded in `CritAt.mem`.

The fourth property is essential. An ordinary point by itself would not provide the required statement about nearby families.

The construction of the critical point begins with a further extension supporting suitable auxiliary characters and local conditions, assembled into `Seeds`. A compatible choice of coefficient and operator data is then made for the patched block.

The argument uses the resulting families, determinant constraints, test sequences and density statements to establish the critical-point criterion. The ordinary input supplies the Kronecker class family and the corresponding patched operator theory used in this construction.

There is also a small but significant distinction in the level quantifiers. The criticality construction establishes an eventual statement in the more restrictive `high` filter. The assembly obtains the frequent occurrence required in the `far` filter. The closed-support and classicality conditions hold eventually there, so the proof can select levels satisfying both requirements.

The subsequent tower argument combines these critical points with independent auxiliary points, a Newton approximation and closedness of supports. This gives automorphy after a further extension for a representation satisfying `Fits` and the local reachability condition.

The count supplies suitable Galois representations. Ordinary criticality provides the deformation and support argument needed to establish their automorphic matches.

Sources: [EigenvarietyDefs.lean, lines 31–57](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/EigenvarietyDefs.lean#L31-L57), [AuxiliaryFields/Main.lean, lines 15–25](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/LocalAtP/AuxiliaryFields/Main.lean#L15-L25), [Ordinary.lean, lines 7–12](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/ParallelLoci/Ordinary.lean#L7-L12), [Critical.lean, lines 61–81](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/ParallelLoci/Critical.lean#L61-L81), and [EveryField/Main.lean, lines 10–19](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Main.lean#L10-L19).

## 7. What the matching theorem requires

Fix an eligible representation $r$ over $k$, and take any intermediate number field
$$
k'\subseteq K\subseteq Mk'.
$$

The theorem `matched` requires the following inputs.

| Input | Purpose |
|---|---|
| `AutomorphyBeforeDescent p` | Supplies automorphy after suitable further extension. |
| `IsGround C k` and `Suits p M k k'` | Control the auxiliary fields, cyclotomic character and ramification. |
| $p<N$ and $2(p^2-1)\mid w$ | Supply the numerical conditions for lifting. |
| The local-path theorem | Turns the `Unbroken` local representation into a reachable one after extension. |
| Compatible $\iota$, eligibility and purity | Identify the coefficient normalization and the Galois representation to be matched. |
| $k'\le K\le Mk'$ | Specify the permissible target field. |

The proof first uses the distinguished local witness in `Eligible.deep`. The path theorem passes to a further local field over which the desired reachability persists. A sufficiently large local extension is then chosen compatibly with the auxiliary global field.

The global argument constructs settings satisfying the required disjointness, image and local conditions. The full matrix-span condition is used in establishing the representation hypotheses after extension. The theorem `mid` supplies automorphy before descent, and the fixed-field descent argument returns the match over $K$.

The result is an isobaric automorphic representation over $K$ matching the prescribed unramified Frobenius data away from $p$.

The auxiliary extensions employed inside this proof can depend on $K$. The original witness $r$ remains fixed.

Sources: [Descent.lean, lines 9–37](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Descent.lean#L9-L37) and [TowerAutomorphy.lean, lines 15–67](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/TowerAutomorphy.lean#L15-L67).

## 8. The same point works throughout the tower

We can now read the last part of `proportion` directly.

For every counted datum $t$, the count theorem has produced a witness satisfying
$$
\exists r,\quad
\operatorname{Eligible}(r)
\land\operatorname{Pure}(r)
\land
\forall K\supseteq k,\quad
\operatorname{Matched}_K(r)
\Longrightarrow
\operatorname{WeakBC}_K(t).
$$

The matching theorem of the preceding section supplies the antecedent for every $K$ in the required interval. Consequently,
$$
\exists r,\quad
\forall K,\quad
k'\le K\le Mk'
\Longrightarrow
\operatorname{Matched}_K(r)
\land\operatorname{WeakBC}_K(t).
$$

Here weak base change means that there is an isobaric sum over $K$ whose Satake parameters, at almost all relevant places $w$ above $v$, are obtained from the original multiset by
$$
\{\alpha_1,\ldots,\alpha_N\}
\longmapsto
\{\alpha_1^{f(w/v)},\ldots,\alpha_N^{f(w/v)}\},
$$
where $f(w/v)$ is the residue degree.

The formal proof introduces a single local statement named `key`, parameterized by $K$. Its definition closes over the already chosen eligibility witness, purity proof and base-change implication.

It applies `key` first to $K_0k'$ and then to each of the intermediate fields required by `ALayer`. The latter condition additionally involves the lower central series of the relevant Galois group. The matching argument itself works on the entire indicated interval.

The count passes through unchanged because every element of the original counted set belongs to the simultaneous-transfer set.

Finally, the original estimate holds for every sufficiently large integer $e$, which is stronger than the requested interval formulation. For $x$ sufficiently large, choose $e=\lceil x\rceil$. Then
$$
x\le e<x+1\le2x.
$$

Sources: [CountDefs.lean, lines 31–39](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/CountDefs.lean#L31-L39), [Proportion.lean, lines 35–44](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Automorphy/Proportion.lean#L35-L44), and [Towers/Defs.lean, lines 82–89](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/AutomorphicForms/Towers/Defs.lean#L82-L89).

## 9. A tempting argument that would fail

Suppose one proved a positive lower bound separately for every intermediate field $K$. Let $A_K(e)$ be the set of data at level $e$ admitting the required transfer to $K$.

Even a statement as strong as
$$
|A_K(e)|\ge 0.4\,|\mathrm{Tw.Floor}(e)|
$$
for every $K$ would give no positive lower bound on the intersection
$$
\bigcap_K A_K(e).
$$

For instance, two different fields might select disjoint subsets of the floor, each containing forty percent of the data. This is a realistic difficulty when local restrictions, auxiliary extensions or representation-theoretic conditions vary with the target field.

The argument in `Proportion.lean` avoids this problem by constructing a single large subset $G_e$ with a uniform property:
$$
t\in G_e
\Longrightarrow
\exists r\quad\forall K\text{ in the required range},
\quad\operatorname{WeakBC}_K(t).
$$

It follows immediately that
$$
G_e\subseteq\bigcap_K A_K(e).
$$

No independence assumption is needed, and the constant $\delta$ suffers no additional loss from the number of target fields.

This is the main reason the intermediate counting theorem records an eligible Galois witness together with a universally quantified implication about matching.

## 10. The resulting transfer input

The complete construction can be summarized by the following sequence:
$$
\begin{gathered}
\text{definite-unitary congruence count}\\
\Downarrow\\
\text{bounded local multiplicities and bounded repetition}\\
\Downarrow\\
\delta T(e)^{N(N+1)/4}
\text{ distinct good Satake systems}\\
\Downarrow\\
\text{eligible, pure Galois witnesses}\\
\Downarrow\\
\text{ordinary criticality, local reachability and descent}\\
\Downarrow\\
\text{simultaneous weak base change of the same systems}.
\end{gathered}
$$

The quantitative deductions from the multiplicity estimates, the order of the quantifiers, and the final inclusion of counted sets are elementary. The substantial inputs are the definite-unitary form count, local multiplicity bounds, transfer and reciprocity results, crystalline slope theory, ordinary criticality, patched support comparison and descent.

The resulting theorem supplies the prime-rank transfer hypothesis used later in the induction argument, with a common family of unramified parameters across the selected tower.

---

**Verification scope.** This chapter reconstructs the argument from the pinned Lean source, including the explicit counting constant and the distinction between the growth-scale bound and an actual fraction of the floor. It does not independently establish the deep local, representation-theoretic or patching inputs. This chapter does not independently repeat the upstream formal checks.
