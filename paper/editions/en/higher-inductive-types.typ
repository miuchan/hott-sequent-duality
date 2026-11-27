#import "../../math/notation.typ": *
#import "../../math/formulas.typ": sphereTower

= Higher inductive extensions <higher-inductive-types>

== A local extension criterion

A higher inductive eliminator has the same shape as the eliminators already translated. Its input is a term of the new type. Its output lies in the fiber of the motive over that term. The distinction is in the computation rules. A judgmental point computation becomes a principal cut, while a propositional path computation becomes a witness term of an identity type.

*Criterion.* Add formation and constructor rules stable under reindexing and an eliminator with one principal term $u:P_(D)$ and result $R_(D)[s_(u)]$. Here $D$ collects the parameters, motive and branches. In the sequent presentation add $H_(D):R_(D)$ over $Gamma . P_(D)$, with exchange under lifts of base substitutions, and put $E_(D)(u)=H_(D)[s_(u)]$. Add a principal cut for each specified point computation. Each higher witness must have a type formed from the earlier rules, including those point computations, and it must reindex in its declared telescope. Under these hypotheses the strict CwF isomorphism extends to the new rules.

*Proof.* If $rho:Delta arrow Gamma$, the section equation is $s_(u) compose rho ∼ rho^(+P_(D)) compose s_(u[rho])$. Associativity and the head exchange therefore give
$ E_(D)(u)[rho] ∼ H_(D)[rho^(+P_(D))][s_(u[rho])] ∼ E_(D[rho])(u[rho]). $
This calculation supplies the new case of the substitution lemma. Translate constructors with their parameters and use @eq-head for the eliminator. When the principal term is a point constructor, this reads the point cut as the corresponding judgmental computation. The two translations send a higher witness to its counterpart after translating the motive and the boundaries. In particular, $E_(D[pi])(q)∼H_(D)$ by @eq-roundtrip, so substituting the generic section into the witness type uses a structural equality available before the witness. The return on a witness now follows by congruence on its data. The return on an eliminator is the head calculation and the continuation expansion already used for the dependent rules. $square$

== The circle and finite graphs

For $p:Id_(A)(x,y)$ and $a:C(x)$, $b:C(y)$, the dependent path type is
$ DPath_(C)(p;a,b)=Id_(C(y))(tr_(C)(p,a),b). $
The action $apd_(h)(p)$ of a section $h$ has this type with endpoints $h(x)$ and $h(y)$. Define it by $J$, taking reflexivity at $h(x)$ when $p$ is reflexivity.

For the circle, the specified constructors are $base:S^(1)$ and $loop:Id_(S^(1))(base,base)$. The data for a section $h$ are an ambient family $C$, a point $b:C(base)$ and $l:DPath_(C)(loop;b,b)$. The cut at $base$ gives $h(base) equiv b$. Applying $apd_(h)$ to $loop$ initially gives a dependent path from $h(base)$ to $h(base)$. The point cut converts both endpoints to $b$, which types the computation witness
$ Id_(DPath_(C)(loop;b,b))(apd_(h)(loop),l). $
The $J$ and head exchanges reindex this type and its witness. If a circle code is included, its decoding rule is added on both sides. @hott-book

*Example.* Let the motive be the constant family $A$, choose $a:A$, and let $p:Id_(A)(a,a)$. The loop branch is $c ⋅ p$, where $c:Id_(A)(tr_(A)(loop,a),a)$ is constant-family transport's path to the identity and concatenation reads left to right. Path induction gives $apd_(h)(loop)=c ⋅ ap_(h)(loop)$. Cancellation in the loop witness gives $ap_(h)(loop)=p$. Now take $A=cal(U)$ and $a=u$ and choose $(p,epsilon)$ in the univalence fiber over $e:Equiv(El(u),El(u))$. If $loop$ were equal to $refl_(base)$, applying $h$ would yield $p=refl_(u)$. Applying $idtoequiv_(u,u)$ and then using $epsilon$ identifies $e$ with the identity equivalence. Thus an autoequivalence distinguished from the identity detects a loop distinguished from reflexivity. @hott-book

The same typing check works one edge at a time for a finite directed graph. Add a closed ambient type $X$, a point $v_(i)$ per vertex, and a path $e_(j):v_(s(j))=v_(t(j))$ per edge. The eliminator uses a branch $b_(i):C(v_(i))$ and a dependent path $l_(j):DPath_(C)(e_(j);b_(s(j)),b_(t(j)))$. The point cuts replace $h(v_(i))$ by $b_(i)$ so that $apd_(h)(e_(j))$ can be compared with $l_(j)$. The graph with two vertices and one edge gives the interval, and graphs with one vertex give finite wedges of circles.

== Parameterized pushouts

Choose $S,A,B$ over $Gamma$ and terms $f:A[pi]$, $g:B[pi]$ over $Gamma . S$. Let $overline(f):Gamma . S arrow Gamma . A$ and $overline(g):Gamma . S arrow Gamma . B$ be their tuples over $Gamma$. Add $P=Push(S,A,B,f,g)$ with constructors $inl(a)$, $inr(b)$ and $gluePath(c):Id_(P)(inl(f[s_(c)]),inr(g[s_(c)]))$. Thus the endpoints of the glue at $c$ first evaluate the span at $c$ and then apply the corresponding inclusion.

Let $i_(A),i_(B)$ be the maps into $Gamma . P$ over $Gamma$ induced by the inclusions. For motive $C$ take branches $d_(A):C[i_(A)]$, $d_(B):C[i_(B)]$, and on $Gamma . S$ a branch
$ d_(S): DPath_(C)(gamma;d_(A)[overline(f)],d_(B)[overline(g)]), $
where $gamma$ is glue at the generic $c:S$ and its endpoint maps are $i_(A) overline(f)$ and $i_(B) overline(g)$. The point cuts at $inl(a)$ and $inr(b)$ give $d_(A)[s_(a)]$ and $d_(B)[s_(b)]$. To use these at the generic endpoints, factor $i_(A)$ as the lift of $pi_(A)$ after the section of $inl(q_(A))$. Moving the head through that lift and taking the point cut gives $h[i_(A)] equiv d_(A)$. The other endpoint follows by the same factorization for $B$. Hence $apd_(h)(gamma)$ and $d_(S)$ lie in the same dependent path type.

Under a map $rho$, the span maps lift through $S$, the motive through $P$, the point branches through $A,B$, and the glue branch and witness through $S$. Pairing gives $rho^(+P)i'_(A)=i_(A) rho^(+A)$ and $rho^(+A) overline(f)'=overline(f)rho^(+S)$, with the same equations for $B,g$. These equations identify the endpoint maps before and after substitution, which types the exchange for the glue witness. @hott-book

== Spheres in finite positive dimensions

For a based type $(A,a)$ and family $C$ with $b:C(a)$, set $(Omega_(0),r_(0),K_(0),b_(0))=(A,a,C,b)$. For the next level define
#sphereTower
At $k=0$, $K_(1)(p)$ is just the type of dependent paths over a loop $p$ from $b$ to $b$. At $k=1$, the basepoint is $r_(1)=refl_(a)$ and the branch at reflexivity is $b_(1)=refl_(b)$. A dependent path over $p:Id_(Omega_(1))(r_(1),r_(1))$ therefore compares the transport of this *path* with itself. The same definition puts each subsequent boundary in the appropriate iterated identity type.

If $h_(0)(a) equiv b$, set $h_(k+1)(p)=apd_(h_(k))(p)$. Induction on $k$ gives $h_(k)(r_(k)) equiv b_(k)$ by the $J$ computation at reflexivity. This equality is what types the next dependent action. For each fixed $n>0$, give $S^(n)$ a point and a constructor $omega_(n):Omega_(n)(S^(n),base)$, one point branch, and a branch $l:K_(n)(omega_(n))$. The point cut establishes the base case for $h$, so the higher computation is a witness of $Id_(K_(n)(omega_(n)))(h_(n)(omega_(n)),l)$. The tower reindexes by induction, using the exchanges for $J$ and transport. @hott-book

The specified types live in the ambient syntax. The chosen universe rules persist, and @homotopy-localization applies to the enlarged syntax with the same identity rules. The generators and computation witnesses therefore enter the fixed-boundary comparison as terms of the extended theory.
