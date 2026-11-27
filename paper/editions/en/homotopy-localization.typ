#import "../../math/notation.typ": *
#import "../../math/formulas.typ": sectionEquivalence, sectionPullback

= Relative localization and the spaces of higher paths <homotopy-localization>

The strict syntactic comparison preserves identity types and their inference rules. To see what that says about mapping spaces, we first construct a path between substitutions in the syntax. We then give a model of the localization and show how an iterated identity type computes a space of paths with prescribed endpoints.

== Identity types for a whole context

Let $cal(C)$ be the context category on either side. Its arrows are substitutions modulo judgmental equality. For a context $Gamma$ we will construct a context $P_(Gamma)$ of paths, with endpoint maps $s,t:P_(Gamma) arrow Gamma$ and a reflexivity map $r_(Gamma):Gamma arrow P_(Gamma)$ satisfying $s r_(Gamma)=t r_(Gamma)=Idmap$. We simultaneously construct a path eliminator $J_(Gamma)$. For a type $C$ over $P_(Gamma)$ and a term $d:C[r_(Gamma)]$ over $Gamma$, it gives a term of $C$ restricting judgmentally to $d$ along $r_(Gamma)$.

For the empty context, $P_(1)=1$ and elimination returns the given term. Suppose we have constructed $P_(Gamma)$ and $J_(Gamma)$. If a motive has a dependent suffix of parameters, abstract the suffix with iterated $Pi$, use $J_(Gamma)$, and apply the resulting function to the generic variables of the suffix. The reflexivity computation follows from that of $J_(Gamma)$ and $Pi beta$. We can also produce a whole tuple of terms by applying the eliminator component by component. The computation for earlier components types the branch for each later one.

For a type $A$ over $Gamma$, apply $J_(Gamma)$ to $Pi_(a:A[s]) A[t]$ with the identity function as its reflexivity branch. The result transports $a$ along $p:P_(Gamma)$ and computes to $a$ at reflexivity. Set
$
  P_(Gamma . A) = (p:P_(Gamma), a:A[s], b:A[t],
                              e:Id_(A[t])(tr_(A)(p,a),b)).
$
The new endpoints are $(s(p),a)$ and $(t(p),b)$, with reflexivity $(r_(Gamma)(x),a,a,refl_(a))$ at $(x,a)$. To eliminate on this context, restrict the motive to $p=r_(Gamma)(x)$. Its last three declarations are then $a,b:A(x)$ and $e:Id_(A(x))(a,b)$, so ordinary $J$ on $e$ extends the original branch over these declarations. Use $J_(Gamma)$ with $a,b,e$ as parameters to extend that term to general $p$. The two reflexivity computations recover the given branch. @gambino-garner @kapulkin-lumsdaine

Each endpoint declaration depends only on earlier declarations at that endpoint. Moving the endpoint declarations before the path declarations therefore gives an isomorphism $P_(Gamma)≅(x:Gamma,y:Gamma,I_(Gamma)(x,y))$. We call the suffix $I_(Gamma)(x,y)$ the _path telescope_. For example, when $Gamma=(U_0:cal(U),x:El(U_0))$, a path from $(U_0,x)$ to $(V_0,y)$ consists of $p:Id_(cal(U))(U_0,V_0)$ followed by $e:Id_(El(V_0))(tr_(El)(p,x),y)$. The transport makes the second identity well typed even when the endpoints specify different types.

== Which substitutions are inverted?

A homotopy $f∼_(h)g$ of substitutions $f,g:X arrow Gamma$ is witnessed by a map $H:X arrow P_(Gamma)$ satisfying $s H=f$ and $t H=g$. Equivalently, the path coordinates of $H$ are a term tuple in $I_(Gamma)(f,g)$. Reflexivity gives constant paths. For reversal, eliminate into $I_(Gamma)(t,s)$ with the reflexivity tuple on the diagonal. To compose, keep the third endpoint $z$ and a path $q:I_(Gamma)(t,z)$ as parameters, eliminate into $I_(Gamma)(s,z)$, and return $q$ on the diagonal. Precomposition substitutes into a path. Postcomposition by $v:Gamma arrow Lambda$ eliminates into $I_(Lambda)(v s,v t)$ with the reflexivity tuple of $v(x)$. Thus the relation of being connected by a homotopy is a congruence for composition.

Let $W$ consist of the substitutions admitting a single inverse up to homotopy on both sides. This is the inverse image of the isomorphisms in the quotient $cal(C)/(∼_(h))$. The ordinary localization is exactly this quotient. Indeed, $r_(Gamma)$ lies in $W$. Its candidate inverse $s$ satisfies $s r_(Gamma)=Idmap$, and elimination into $I_(P_(Gamma))(r_(Gamma)s,Idmap)$ with the diagonal reflexivity tuple proves the other law up to homotopy. A functor that inverts $W$ identifies $s$ and $t$, since both become inverses to its image of $r_(Gamma)$. It then identifies any $f=s H$ and $g=t H$. This gives a unique factorization through the quotient, which itself inverts $W$.

== The localized mapping spaces

Write $cal(Q)=cal(C)[W^(-1)]$ for the $(infinity,1)$-localization, and use bars for objects and arrows in $cal(Q)$. A concrete model starts with the Rezk classification diagram. Its $(m,n)$-simplices are functors $[m] times [n] arrow cal(C)$ whose vertical arrows belong to $W$, with $[m]$ the ordinal category on $0,dots,m$. Replace the diagram functorially by a complete Segal space $R$. The first row $R_(dot,0)$ is a quasicategory by Joyal–Tierney's Theorem 4.11, and the map from $N cal(C)$ inserts vertical identity arrows before replacement. By Mazel–Gee's Theorem 3.8, precomposition with this map identifies functors out of $cal(Q)$ with the full subcategory of functors out of $N cal(C)$ carrying $W$ to equivalences. Taking ordinary categories as targets recovers the ordinary localization above as the homotopy category of $cal(Q)$. @rezk @mazel-gee @joyal-tierney

The strict comparison @eq-cwf preserves the path telescope construction, since it preserves extension, reindexing, and the rules used in the construction. Its inverse also preserves them. The two functors therefore preserve and reflect $W$. On Rezk diagrams they act as inverse maps on the rectangular diagrams in every degree. A common functorial replacement preserves these inverse equations. In particular the maps give isomorphisms on the fibers of $(d_1,d_0):R_1 arrow R_0 times R_0$ over corresponding endpoints. Reedy fibrancy makes those fibers models for the full mapping spaces, including higher homotopies.

== Pullbacks of dependent projections <localized-display-pullbacks>

*Proposition.* The localization preserves the terminal context and takes a strict pullback along a dependent telescope projection $E arrow B$ to a pullback in $cal(Q)$.

*Proof.* Take as fibrations the arrows isomorphic over their codomain to telescope projections, and as anodyne maps those with the left lifting property against all fibrations. A fibration composes with another by concatenating telescopes, transporting along the chosen isomorphisms if needed. Every object is fibrant because a context projects to the empty context. For $u:X arrow B$, the pullback of $B . Theta arrow B$ is $X . Theta[u] arrow X$. This follows by applying the context extension property to each declaration. The left lifting property against single-declaration projections suffices, by lifting one declaration at a time and using invariance under isomorphism.

Here is why these classes form a tribe in the sense of Kapulkin–Szumiło. Gambino–Garner's Lemma 11 factors any $f:X arrow Y$ through $(x:X,y:Y,p:I_(Y)(f(x),y))$. The first arrow inserts $(f(x),refl_(f(x)))$ and has the left lifting property by their parameterized path induction argument. The second forgets $x,p$, hence is a projection after reordering the independent declarations $x,y$. The identity-context rules used in that lemma are supplied by the construction of $J_(Gamma)$ above. @gambino-garner

Anodyne maps are also stable under pullback along fibrations. To see this for one declaration $A$ over $B$, let $i:Y arrow B$ be anodyne and pull it back to $i^+:Y . A[i] arrow B . A$. A lifting problem against a single-declaration projection amounts, after pulling the target family back to $B . A$, to extending a term of a type $C$ along $i^+$. Abstract the given term over $A[i]$. The result has type $(Pi_(a:A) C)[i]$, so anodyne lifting against the projection for $Pi_(a:A) C$ extends it over $B$. Apply that extension to the generic $a$. By $Pi beta$ it restricts to the originally specified term. Iterate this argument over the telescope. This gives the required stability, also proved by Gambino–Garner's Proposition 14 for their identity-type system. @gambino-garner

We check the weak equivalences of this tribe. For $E=B . Theta$, run the path construction on $Theta$ with $B$ fixed. This gives
$
  E arrow^(r^(B)_(E)) P^(B)_(E)
    arrow^((s,t)) E times_(B) E .
$
Reordering the endpoint declarations places the path telescope last, so $(s,t)$ is a fibration. In a lifting problem against a fibration, pull its target telescope back to $P^(B)_(E)$. Lifting against $r^(B)_(E)$ now asks to extend a specified section on the diagonal. Relative $J$, applied componentwise, gives that extension with the required judgmental restriction. Thus $r^(B)_(E)$ is anodyne. At $B=1$, this is the path object used to define $W$. Kapulkin–Szumiło's Theorem 2.17 now makes $(cal(C),W)$ a Brown fibration category. In particular the weak equivalences satisfy two-out-of-three, trivial fibrations pull back to trivial fibrations, and every map factors as a weak equivalence followed by a fibration. @kapulkin-szumilo

The ordinary nerve $N cal(C)$ has discrete mapping spaces, so its terminal context and strict pullbacks along fibrations also have their infinity-categorical universal properties there. The fibration category axioms just verified put this nerve in the all-objects-fibrant case of Cisinski's Definition 7.4.12. His Proposition 7.5.6 preserves the terminal object and pullbacks along fibrations when passing to $cal(Q)$, as required. $square$ @cisinski

== The space carried by a fixed identity telescope <derived-section-theorem>

Let $p:E arrow B$ be a telescope projection and $u:X arrow B$ a substitution. An arrow from $overline(u)$ to $overline(p)$ in the slice $cal(Q)_(slash overline(B))$ consists of a map from $overline(X)$ to $overline(E)$ together with its commuting triangle over $overline(B)$. Set $M=Map_(cal(Q)_(slash overline(B)))(overline(u),overline(p))$. Strict substitutions $a,b:X arrow E$ with $p a=p b=u$ give two points of $M$. For $q:D arrow X$, write $Sect^(infinity)_(X)(D)$ for $Map_(cal(Q)_(slash overline(X)))(Idmap_(overline(X)),overline(q))$, its _derived section space_.

Write $I_(E\/B)(a,b)$ for the path suffix of $P^(B)_(E)$ at $(a,b)$. Each step constructing it uses context extension and judgmental reindexing, so pulling it back along $v:X' arrow X$ gives $I_(E\/B)(a v,b v)$.

*Theorem (derived sections).* For $D_(a,b)=X . I_(E\/B)(a,b)$ there is an equivalence of spaces, natural under substitution into $X$,
#sectionEquivalence

*Proof.* The defining square in syntax is a strict pullback.
#sectionPullback

By @localized-display-pullbacks, this square and the pullback defining $E times_(B) E$ remain pullbacks after localization. Thus $overline(E times_(B) E)$ is the product of $overline(p)$ with itself in the slice over $overline(B)$. The relative reflexivity map is anodyne and therefore belongs to $W$ by Kapulkin–Szumiło's Lemma 2.12. Its composite with $(s,t)$ is the diagonal, so the localized endpoint map presents that diagonal up to an equivalence in the slice. @kapulkin-szumilo

Apply $Map(overline(u),-)$ in the slice to this pullback square. Its bottom row has source $Map(overline(u),overline(u))$ and target $M times M$. The identity point of the source maps to $(overline(a),overline(b))$. Taking the homotopy fiber over that identity gives two descriptions of the same space. From the right column it gives the fiber of $M arrow M times M$ at $(overline(a),overline(b))$, namely the space of paths between them. From the left column it gives the space of sections in the slice over $overline(u)$ of the slice over $overline(B)$. That double slice is the slice over $overline(X)$, so the space of sections is $Sect^(infinity)_(X)(D_(a,b))$. For $v:X' arrow X$, the telescope reindexes to $I_(E\/B)(a v,b v)$ and the same square implements precomposition by $overline(v)$ on the path spaces. $square$

== Iterating while fixing the boundary

*Corollary.* Start with $D_0=X times_(B) E$ and $M_0=M$. At each step choose two strict sections $a_n,b_n$ of $D_n arrow X$ and let $tilde(a)_n,tilde(b)_n$ be their images under the current identification of its derived sections with $M_n$. Define
$
  D_(n+1) &= X . I_(D_n\/X)(a_n,b_n),   M_(n+1) &= Path_(M_n)(tilde(a)_n,tilde(b)_n).
$
Then $Sect^(infinity)_(X)(D_n)≃M_n$ for every finite sequence of such choices.

*Proof.* At $n=0$, @localized-display-pullbacks and the universal property of the pullback identify sections of $overline(D_0)$ with maps from $overline(u)$ to $overline(p)$ in the slice over $overline(B)$. At the next step apply @derived-section-theorem to $D_n arrow X$ with base map $Idmap_(X)$. The new context is again a telescope extension of $X$, so the same argument applies at every step. Because each new path is relative to $X$ inside the telescope already containing the previous boundary conditions, every earlier boundary stays fixed. $square$

For example, take $B=1$ and $E=(z:A)$ for a closed type $A$. At level $0$ the section is a term of $A$ in $X$. At level $1$, fixing terms $f,g:A$ gives sections $p:Id_(A)(f,g)$. At level $2$, fixing parallel $p,q:Id_(A)(f,g)$ gives sections $alpha:Id_(Id_(A)(f,g))(p,q)$. If $X$ contains variables, these are judgments in $X$ throughout. The theorem identifies the _spaces_ of such derived sections at each level.

To compute connected components, work in the full subcategory of $cal(C) slash X$ on fibrations over $X$. This subcategory inherits the fibration category structure. Pullbacks are computed in $cal(C)$, and a factorization remains over $X$ with fibrant middle object because the last factor is a fibration. Each object is cofibrant there: an ambient trivial fibration splits by Kapulkin–Szumiło's Lemma 2.18, and a section of an arrow over $X$ is automatically over $X$. Consequently Lemma 2.3 identifies its weak equivalences with homotopy equivalences for the relative path objects. Those are path objects for this fibration category by the construction in @localized-display-pullbacks. Cisinski's Theorem 7.5.18 and Corollary 7.6.13 identify the localized fibrant slice with $cal(Q)_(slash overline(X))$. The ordinary quotient argument for this fibrant slice identifies $pi_0 M_n$ with strict sections of $D_n arrow X$ modulo relative telescope homotopy. @kapulkin-szumilo @cisinski

In particular, choosing the same strict section at both ends and choosing reflexivity at all subsequent levels gives representatives for the elements of the based homotopy groups. Every component of a derived section space therefore has a strict representative. If an endpoint is given in the derived space itself, the displayed syntactic construction requires a choice of representative and a path from the endpoint to it. The construction with strict endpoints commutes with the syntax isomorphism because it uses only the preserved path rules and substitutions into telescope projections.
