# Eight paper statements and 22 proof entries

[The crosswalk](crosswalk.tsv) gives the released TeX spans and pages, each wrapper in [AllChallenge](../../formal/AllChallenge.lean) and [AllSolution](../../formal/AllSolution.lean), and the original proof location and digest. The two support rows use [MCSSStatementBase](../../formal/MCSSStatementBase.lean) for the solution line. Their original proofs live in the indicated AuxSeed files. They do not add paper results.

The reference is the [19-page PDF](../../input-mcss-19p/manuscript.pdf) and
[TeX source](../../input-mcss-19p/manuscript-source.zip) from the pinned
[reviewed source snapshot](https://github.com/h-lu/stlc3-switching-complexity/tree/97da0662031191e475cf7cc3417cc58b1e8b31a6).
The [public crosswalk](https://github.com/h-lu/stlc3-switching-complexity/blob/97da0662031191e475cf7cc3417cc58b1e8b31a6/verification/palomar/crosswalk.tsv)
records statement-level hashes and Lean declarations. Labels such as
“Baseline” and “Statements” in the table below identify internal audit
references, not replay scripts distributed in this repository. Their files
and the original audit log are not part of this checkout. The [official
mechanical preflight of the pinned snapshot](https://github.com/h-lu/stlc3-switching-complexity/actions/runs/50866657408)
is separate evidence of verification. The following is a reading of the
quantifiers, not a certification of the prose translation by Lean.

A physical word is nonempty, uses positive durations with total strictly below the time budget, and counts changes of label. Equal adjacent labels can be merged. The endpoint and interval alphabets correspond to weights in $\{0,1\}$ and $[0,1]$, respectively, encoded by $u=2p-1$. In that order $(m,j)=(2,3),(1,5)$ and $\alpha=2/j$. The effective count $q$ counts active pieces after merging, omitting pieces with $p=0$.

| Result | Page | Entries | Principal formulas and checks |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 2 | Theorem11, OrderLaw, Baseline lines 100 and 169–177 |
| Theorem 1.2 | 2 | 2 | CompleteLaw, Statements lines 97–130 |
| Lemma 2.1 | 5 | 2 | EffectiveCoarse, Statements lines 465–475 |
| Lemma 2.2 | 6 | 2 | Lemma22, Statements lines 156–165 |
| Lemma 4.1 | 7 | 4 | Moments41 and FromPhysical, Statements lines 176–202 and 370–398 |
| Lemma 4.2 | 8 | 3 | Local42, AnyCuts, Statements lines 186–199 and 386–400 |
| Corollary 6.1 | 12 | 3 | Family.fields and CompleteLaw, Baseline lines 116–121 and Statements lines 131–135 |
| Proposition C.1 | 16 | 4 | Low.reachable and Low.all, Statements lines 14–61, 281 and 486–499 |

## Theorems 1.1 and 1.2

**1.1.** Both proofs give the conjunction for the affine and quadratic pairs. For each, the original two fields suffice for small-time local controllability, meaning origin interior for every $T>0$. For each alphabet, positive constants independent of $T$ bound the minimum count times $T^\gamma$ above and below for all sufficiently small positive $T$, with $\gamma=2,1/2$ respectively. The unrestricted inradius is comparable to $T^9$. For each such $T$ some finite budget of that order covers the entire ball of radius $cT^9$ for a fixed $c>0$. No fixed budget suffices for every $T$.

**1.2.** Each pair has one entry conjoining both alphabets. The minimum is finite for every $T>0$ and the asymptotic ratio to $CT^{-\gamma}$ tends to one. The four switch constants and the two radius constants are as follows.

| Pair | Endpoint $C$ | Interval $C$ | $R$ |
|---|---|---|---|
| Affine | $(105815808/3079914925)^{1/2}$ | $(1170450000/295795029397)^{1/4}$ | $123196597/11287019520$ |
| Quadratic | $9216\sqrt{35}/175$ | $20\sqrt7/49$ | $7/(9\cdot 2^{29})$ |

For **every** budget function with values in the naturals extended by infinity, if its scaled limit is $\lambda\in[0,\infty]$, the inradius divided by $T^9$ tends to $R[1-(C/\lambda)^{j-1}]_+$ for finite positive $\lambda$. The values at zero, $C$ and infinity are respectively zero, zero and $R$. For $\lambda<C$, eventually **every** point of the open negative vertical axis is excluded. Equality at $C$ gives no such exclusion.

## Lemmas 2.1 and 2.2

**2.1.** For each pair and either alphabet there exist $c_0,\delta>0$ uniform over all auxiliary words from zero of transformed duration at most $\delta$. Only the horizontal coordinate must return to zero. For any positive peak $r=\max |x|$, $q>0$, $mq\le N+m$ for the actual change count $N$, and $E\ge c_0r^{j+2}/q^{j-1}$. The auxiliary energy is $\beta$ times the active integral of the squared centered error, with $\beta=3/2,1$ for the two systems. No negative-height hypothesis is imposed.

**2.2.** For each system and **every** $0<\varepsilon<1$, first choose $C>0$. For any function $\eta(B)=o(B^{2/5})$ as $B\downarrow0$, eventually for every target of norm at most $(1-\varepsilon)B$ there exist three strictly positive durations in order $+,-,+$, totaling at most $CB^{1/5}$. The starting point is the inverse coordinate image of $(0,\eta(B),-B)$ and the target is in original coordinates. The threshold may depend on the function and the durations may depend on the target. The closed-ball estimate includes the stated open ball.

## Lemmas 4.1 and 4.2

**4.1.** For either alphabet, every sequence ending at $(0,0,z_n)$ with $z_n<0$ and transformed times $2L_n$ with $L_n\to0^+$ has a strictly increasing subsequence and a single nonnegative $\nu$-Lipschitz $Q$ on $[0,1]$ with both endpoints zero. This choice precedes **all** real $p_0>0$ in the convergence of the moments of $|x(L_nt)/L_n|$ to those of $Q$. With $A=\int Q^\alpha$, $B=\int Q^8$, $A_*=(\nu/2)^\alpha/(1+\alpha)$ and $B_*=(\nu/2)^8/9$, both $B\le B_*$ and $B\le B_*(A/A_*)^j$ hold. An eventual bound on $NT^\gamma$ is only required to conclude $B>0$. The two FromPhysical entries transfer arbitrary physical sequences after a finite initial shift, preserving the change count and merged active count. The control of duration is $|2L-\tau|\le K\tau^2$.

**4.2.** The concrete Local42 conclusions are the second conjuncts of both moments entries. The three further entries give the budget implication for $k\ge4$, the normal-coordinate derivation from Normal, Data and Shape, and the passage to arbitrary cuts from Shape and the moments and local estimates. For every eligible sequence or subsequence with the $\alpha$-moment tending to $A$, and every synchronized scalar energy sequence $E$, bounded scaled budget implies
$$
\liminf_n q_n^{j-1} E_n / L_n^{j+2} \ge K A^j .
$$
A budget limit is unnecessary. FiniteScale uses at most $N+1$ pieces, $L\le T$ and an eventual uniform scaled bound. AnyCuts uses actual changes at most $N$ and the merged count in the cost. Synchronization preserves horizontal position and durations leg by leg. The price is $\beta[2c(1-\nu)]^2/12$ for endpoints and $\beta[2c\nu\nu_1]^2/720$ for interval controls. The tuples $(c,\nu,\nu_1,\beta)$ are $(3/2,2/3,-17/3,3/2)$ and $(1,1/2,1/8,1)$.

## Corollary 6.1 and Proposition C.1

**6.1.** Fix **any integer** $k\ge4$ before taking the small-time limit. The fields are $(-1,0,0)$ and $(1,x+x^2,(y-x^2)^2-x^{2k})$. The full budget law holds with denominator $T^{2k+1}$ and exponents $k-2,(k-3)/2$. Here $K=1/12,1/2880$ respectively, $A_*=4^{-2/j}/(1+2/j)$, $B_*=4^{-2k}/(2k+1)$, $R=B_*/2^{2k+1}$ and $C=m2^\gamma(KA_*^j/B_*)^{1/(j-1)}$. The physical reduction is included. For every real bound there exists one $k$ making both exponents exceed it.

**C.1.** For any finite index set and real normed space of dimension one or two, assume each field is analytic at zero and the origin lies in the interior of the unrestricted reachable set for every $T>0$. Then for every $T>0$ a neighborhood of zero is reached by nonempty words of at most $M=\max(5,|\mathcal F|)$ positive-time pieces with total time strictly less than $T$. The ball may depend on $T$. The list version bounds changes by $M-1$ and the return version includes the center itself. The separate germ version assumes punctured coverage (adjoining zero gives a neighborhood), finite labels with decidable equality and a nontrivial finite-dimensional space, and uses the cardinality of the set of distinct germs. These additional formulations leave the principal proposition intact.
