#import "../../math/notation.typ": kan, Path, refl

== Composition under dependent frames <cubical-dependent-composition-frames>

The dependent product and sum clauses pass a whole domain filler to the codomain composition. For paths the endpoint equations supply extra side faces for a composition in the member family. The following calculation specifies which data are needed to compare these clauses before and after a change of witness. @cubical-dependent-witnesses @cchm

*Lemma (comparison at all lifted inputs).* For two sets of witnessed product or sum data, suppose the domain cast preserves composition on matching boxes and the codomain casts do so over every pair of domain arguments related by that cast, at every reindexed context. For two path families suppose the member casts preserve composition and carry the two named endpoints to their counterparts. All casts are assumed to commute with restriction and with the dependent family instances. Then the induced product, sum and path casts preserve the exact composition clauses after every base substitution, including substitutions which identify dimensions or replace a dimension by a connection.

*Proof.* A forward filler at $r$ is a composition in fresh dimension $j$ with the original line pulled back along $i:=r and j$ and the side enlarged by $(r=0) mapsto a_0$. Under a base substitution $rho$, keep $r,j$ fresh. Both orders of forming the connection pullback and lifting $rho$ send the old base variables by $rho$ and the old composition dimension by $r and j$. They carry the original extent to $phi[rho]$ and leave the added extent $(r=0)$ fixed. The lifted domain cast carries the enlarged start and side to their counterparts by naturality. Its composition equation on that box identifies the entire filler. For a backward filler apply the same calculation after replacing $i$ by $not i$ in the line, and then substitute $r:=not i$ in the filler. Both substitutions commute with the lifted base map.

For a sum use the identified forward fillers as the related arguments of the two codomain lines. The second projections of the original box have related lower and side witnesses on these lines. The codomain cast equation identifies their composites, and the domain equation identifies the first projections. For a product pass an arbitrary upper argument back through the inverse domain cast and take the two corresponding backward fillers with empty side. Applying the two function boxes along them gives matching lower and side witnesses. The codomain cast equation identifies the outputs at that argument, at each restriction. For a path keep its path dimension $r$ fresh, evaluate the box there, and add the two endpoint sides on $(r=0)$ and $(r=1)$. They agree with the old side on their overlaps by the path equations. The member cast preserves each of these side witnesses and the cap, so it preserves the output in the fresh dimension. Abstraction then gives the asserted path comparison. These calculations also apply when a restricted extent becomes full, since composition there takes precisely the upper side. $square$

*Proposition (dependence on the interior).* In the CCHM cubical presheaf model there are two choices of composition on the same small carrier agreeing on every empty-side box. Their connection fillers for a particular empty-side box have identical values at both endpoints. In a fixed dependent family these fillers give distinct second components for sum composition and distinct values for product composition. The two choices also give distinct compositions of the same reflexivity cap in a constant path type with the same named endpoints.

*Proof.* Write $C_0$ for the cube with no dimensions and $C_1$ for the free one-dimensional cube. Use the cubical presheaf $E$ whose value on a cube $K$ consists of functions $a:{e:C_1 arrow K} arrow {0,1}$ that vanish on probes factoring through $C_0$. Restrictions precompose on probes. Thus $E(C_0)$ is a singleton. Write $z$ for the zero section. Take $ell in {0,1}$. Give $E$ the following composition on a box over $K$ of exterior extent $phi$, side $u$ and start $a_0$. The upper result at $e:C_1 arrow K$ is
$
  cases(
    u_1(e) & "if" phi[e]=1,
    a_0(e) & "if" phi[e]=0,
    ell & "otherwise",
  ).
$
Here $u_1(e)$ is the identity-probe label of the upper side restricted along $e$, which exists when $phi[e]=1$. On a constant probe the extent is either zero or full. In the full case the side restriction factors through the corresponding vertex, so its label is zero, and the zero case also gives zero. The output is therefore in $E(K)$. Reindexing along $rho:L arrow K$ computes the same test and value at $rho e$ for each probe $e:C_1 arrow L$. If $phi$ is full the formula gives the whole upper side since all its labels agree. This verifies CCHM Definition 13 and gives two small fibrant types $E_ell$ with the same carrier, admissible in the semantic universe by Definition 18. At zero extent both return the start on every probe. @cchm

For the empty-side box with cap $z$ in the constant type $E_ell$, the connection filler at $r$ is
$
  F_ell(r)=kan^(j) E_ell[(r=0) mapsto z]z.
$
At $r=0$ the extent is full and at $r=1$ it is zero, so both endpoints are $z$. At the identity probe of $C_1$ the extent is proper and nonzero and the label is $ell$. At the reversal probe it is also proper and nonzero, since its pullback is $(r=1)$.

Define a fixed family $B$ over the carrier $E$. Its fibre at $x:E(K)$ consists of functions from vertices $v:C_0 arrow K$ to ${0,1}$, with restriction by precomposition on vertices. On a composition box over a line $x$ and extent $phi$, choose the upper side at a vertex $v$ where $phi[v]=1$. Otherwise add to the cap's label at $v$, modulo two, the identity-probe label of the line obtained from $x$ by keeping the composition dimension and fixing the other dimensions to $v$. After any restriction this rule uses the same face and line at the composite vertex. When $phi$ is full it gives exactly the upper side. Thus $B$ has the required dependent composition for either choice on $E$. Its zero-valued section is a valid cap for a dependent function, since the section commutes with restriction.

Compose in $Sigma_(x:E_ell) B(x)$ with empty side and cap $(z,0)$ at $C_0$. The domain composite is $z$. By the exact sum formula the second box is over $F_ell$ and has cap $0$, giving second component $ell$. For $Pi_(x:E_ell) B(x)$ take the cap to be the zero section. Evaluate its empty-side composite at the unique upper argument $z$. The domain line is constant, so the backward filler of CCHM §4.5 is $F_ell(not i)$, whose identity-probe label is its former reversal-probe label $ell$. The codomain box uses that line and the lower value $0$, so it returns $ell$.

For $Path_(E_ell)(z,z)$ take the cap $refl_z$. The path composition clause in fresh dimension $r$ gives the body
$
  kan^(i) E_ell[((r=0) or (r=1)) mapsto z]z .
$
The endpoint branches are disjoint, their lower values equal the cap body, and evaluation at either endpoint makes the extent full and returns $z$. At the identity probe the extent is proper and nonzero. In the CCHM face lattice the two distinct endpoint generators are disjoint and their join is still proper, since neither clause is the empty assignment. Thus the resulting path has label $ell$ at that probe. The two path values differ despite identical endpoints and reflexivity cap. $square$ @cchm

The example concerns replacing composition data by endpoint-only witnesses in exact conversion or in the compilation of a dependent frame. The native clauses continue to use the chosen operations on the indicated lifted boxes, as in the lemma.
