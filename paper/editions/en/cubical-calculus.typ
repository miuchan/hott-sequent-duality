#import "../../math/notation.typ": *
#import "../../math/formulas.typ": cubicalResult, univalenceFormula

= Cubical syntax, local computation, and univalence <cubical-calculus>

The previous sections compare presentations of a theory with judgmental path induction. We now compare two presentations of a cubical theory. The new structural operations act on dimensions and faces. The logical translation still reads a left rule as elimination on the last variable and makes elimination at a general term by cutting against its section. We first check this for paths and then use the Kan rules to compute transport along one specified univalence path.

== Mixed structure and systems

Fix a Church-annotated CCHM presentation with $Pi,Sigma,bb(N)$, dependent $Path$, Kan composition, Glue, one Russell universe, and the cubical circle. Small types are closed under $Pi$, $Sigma$, $bb(N)$, dependent paths, Glue, the cubical circle, and compatible small systems. The universe itself is an ambient type. Dependent paths use §9.2 and the dependent form of the path composition rule. This signature uses dimension abstraction and Glue for univalence. The Brown construction above uses the judgmental $J$ of the axiomatic signature. @cchm

Besides $Gamma . A$, there are extensions $Gamma . i$, which introduces a fresh dimension, and $Gamma . phi$, which restricts existing dimensions to a face. Let $bb(I)$ be the free De Morgan algebra on the dimension names. The face lattice $bb(F)$ is distributive with generators $(i=0),(i=1)$ and relations $(i=0) and (i=1)=0$. The lattice map $e_(1):bb(I) arrow bb(F)$ sends $i,not i$ to $(i=1),(i=0)$. Put $(r=1)=e_(1)(r)$ and $(r=0)=e_(1)(not r)$.

The current face $mu_(Gamma)$ is the meet of the declared restrictions. Compare two faces by meeting each with $mu_(Gamma)$. To compare dimensions, expand $mu_(Gamma)$ as a disjunction of consistent conjunctions of endpoint equations. Substitute the endpoints in each conjunction and compare the two results in the free De Morgan algebra. For example, $i and not j$ is zero on $(i=0) or (j=1)$, because each of the two endpoint substitutions makes one factor zero. This test gives the CCHM congruence. For one consistent conjunction it is the kernel of its endpoint substitution. Disjunction intersects kernels, and conjunction takes their join by distributivity of the congruence lattice. The empty disjunction imposes no test. @cchm

A dimensional assignment $d$ for $Delta arrow Gamma$ must satisfy $mu_(Delta) <= mu_(Gamma)[d]$. It acts on faces by substituting $(d(i)=epsilon)$ into the atoms. This preserves both relative equalities. On each source face component the substituted target mask is top, so one target DNF component becomes top. Every atom $(r=epsilon)$ of that component evaluates to top only if $r=epsilon$ in the free dimension algebra. In a signed DNF the lattice map kills conflicting clauses, and the empty clause is necessary for top. Thus the assignment specializes through that target component. Equal relative assignments specialize equally on every source face. A finite cover of a mask detects both local equalities componentwise, including the empty cover of the zero mask.

Dimension extensions have projections, sections and lifts with the equations of @structural using the last dimension. A map $rho:Delta arrow Gamma$ factors through the face projection $pi_(phi):Gamma . phi arrow Gamma$ when $phi[rho]$ is top in $Delta$. Call the factor $fac_(phi)(rho)$. The structural equations are $pi_(phi) fac_(phi)(rho) ∼ rho$ and $fac_(phi)(pi_(phi) tau) ∼ tau$. The side condition only uses the dimension components, which are computed from the structural constructors without reading their term arguments.

Take the lift $rho^(+phi)$ to be $fac_(phi)(rho pi_(phi[rho]))$. To check the pullback property, start with $sigma:Theta arrow Delta$ and a map into $Gamma . phi$ over $rho sigma$. The latter map implies that $phi[rho sigma]$ is top, so $sigma$ has the unique factor $fac_(phi[rho])(sigma)$ through $Delta . phi[rho]$. Composing with the lift gives the prescribed map by uniqueness of its factorization into $Gamma . phi$. This also explains componentwise reconstruction of a mixed substitution. Extend it by a term or dimension component at the corresponding declaration and by the unique face factorization at a face declaration. Each lift preserves composition by this uniqueness, and decomposition into projections, sections and lifts follows one declaration at a time.

The endpoint section identifies $(Gamma . i) . (i=epsilon)$ with $Gamma$. Successive face restrictions combine by conjunction, and restriction to top gives the original context. Quantification $forall i . phi$ retains the disjunctive clauses of $phi$ that omit $i$. For example, $forall i . ((i=0) or (j=1))=(j=1)$. This construction commutes with reindexing lifted along a fresh $i$ by the atom substitution rule.

== Systems and local judgments

A system $Sys[phi_(j) mapsto X_(j)]$ uses compatible branches on a finite cover and computes to a branch where its face is full. A partial system is formed over the union of its faces. Substitution $rho$ changes a face to $phi_(j)[rho]$ and its branch to $X_(j)[rho^(+phi_(j))]$. The two ways of reindexing to an overlap agree by uniqueness of the face factorizations.

Locality can type a scoped expression with subexpressions whose typings are only local. To formulate this rule, first define restriction of *raw* syntax along a weakening $j$. Replay a constructor, lifting $j$ through its binders. A named variable keeps its name. For an adjacent cut $H_(D)[s_(u)]$, replay both $D$ and $u$ before rebuilding the cut. This case takes priority over the explicit reindexing case $X[rho]$, which becomes $X[rho j]$. A bare head becomes $H[j]$. Once an expression is typed, its raw restriction agrees with its explicit reindexing by a structural equation. Erasure of raw restriction is simultaneous raw weakening. Thus the sequent locality rule can assemble a judgment from its restricted branches, with no branch premises on the empty cover. @cchm

== Principal cuts for terms, paths, and Glue

Products have the previous cuts, and sum projections compute on pairs. The second projection's type uses the first projection as its index. Pair expansion gives $eta$. For natural numbers the motive is $C$ over $Gamma . bb(N)$ and the branches are $d_(0):C(0)$ and $d_(s):Pi_(n:bb(N))(C(n) arrow C(suc(n)))$. The recursion cuts return $d_(0)$ and $d_(s)(n,E_(D)(n))$.

For a path head, the principal type is $Path^(i) A a_(0) a_(1)$ and its elimination at a dimension expression $r$ lives in $A[i:=r]$. For instance, if $u=⟨i⟩t$, cutting this head against $s_(u)$ yields $t[i:=r]$. At $r=e$ for $e=0,1$, the endpoint rule also applies and returns $a_(e)$. These two results agree because the premise for forming $⟨i⟩t$ requires $t[i:=e] equiv a_(e)$. Path expansion is $p=⟨j⟩p(j)$ with fresh $j$.

For $D=Glue[phi mapsto (T,f)]A$, $T,f$ live on the face, and $f:Equiv(T,A)$. Write $f(t)$ for application of the underlying function. On the face $D=T$ and $unglue(b)=f(b)$. Form $glue[phi mapsto t]a$ if $a=f(t)$ on the face. The unglue head cut returns $a$. Expansion is $b=glue[phi mapsto b]unglue(b)$, and on a full face glue introduction returns $t$. The face typing and the overlap of its calculation with the cut use the displayed compatibility $a=f(t)$. All exchanges lift across their term, dimension, or face parameters. @cchm

== Kan composition, filling, and transport

Write $A(e)=A[i:=e]$. A composition has a family $A$ over $Gamma . i$, a partial side $u$ over $Gamma . phi . i$, and a start $a_(0):A(0)$ matching $u(0)$ on $phi$. Its output $kan^(i) A[phi mapsto u]a_(0):A(1)$ matches $u(1)$ on $phi$. Reindex $A$ along the dimension lift, and $u$ along both the face lift and the dimension lift. Filling gives a term along the whole line. Use a fresh $j$ to compose along $i and j$, with the extra face $(i=0)$ fixing the start. Transport is composition with an empty side.
$ fill^(i) A[phi mapsto u]a_(0)
    &=kan^(j) A[i:=i and j][phi mapsto u[i:=i and j],(i=0) mapsto a_(0)]a_(0), \
  transp^(i) A a_(0)&=kan^(i) A[]a_(0). $
At $i=0$ the added face is top and returns $a_(0)$. At $i=1$ it is empty, so the formula reduces to the original composition. On $phi$ it returns $u(i)$ by full-face computation. The type-specific rules below use these three boundary equations. Eliminating their results is expressed by head cuts on the sequent side.

- For products set $v=(fill^(i) A^(-)[]a_(1))[i:=1-i]$, with $A^(-)=A[i:=1-i]$. Then $v(1)=a_(1)$, and evaluation returns $kan^(i) B[x:=v][phi mapsto u(v)](a_(0)(v(0)))$.
- For sums take the first projection filler $v=fill^(i) A[phi mapsto fst(u)]fst(a_(0))$. Return the pair of $v(1)$ and $kan^(i) B[x:=v][phi mapsto snd(u)]snd(a_(0))$.
- For numbers, matching zero data give zero, and matching successors give the successor of composition on their predecessors.
- For a dependent path in direction $j$, return the abstraction at $j$ of composition in its family with sides $phi mapsto u(j),(j=0) mapsto a,(j=1) mapsto b$ and start $a_(0)(j)$. The two added sides type the endpoint rules.

=== Glue and universe codes

For Glue, write $D=Glue[phi mapsto (T,f)]A$ varying in $i$. Here $phi$ specifies where the type is glued, while $psi$ is the exterior composition face with side $b$ and start $b_(0)$. A composition in $D$ proceeds in three steps. @cchm

1. *Compose in the base.* Unglue the side and start to obtain $a=unglue(b)$ and $a_(0)=unglue(b_(0))$. Set $y=kan^(i) A[psi mapsto a]a_(0)$. On $delta=forall i . phi$, where $T$ is defined along the whole line, also form $t'=kan^(i) T[psi mapsto b]b_(0)$.
2. *Fill a fiber at the end.* On $delta$, compare $y$ and $f(1)(t')$ by the path $omega=⟨j⟩kan^(i) A[psi or (j=1) mapsto f(v)]a_(0)$, using $v=fill^(i) T[psi mapsto b]b_(0)$. On $psi$ this path is constant at $a(1)=y$ because the filler returns $b$ there. On $phi(1)$ extend the two pieces $(t',omega)$ on $delta$ and $(b(1),refl_(y))$ on $psi$ to a pair $(t,alpha)$ in the fiber of $f(1)$ over $y$. That fiber is contractible. In any contractible type $X$ with center $c$ and contraction $h$, partial data $u$ on $theta$ extend by $kan^(j) X[theta mapsto h(u)(j)]c$.
3. *Correct the base, then glue.* The path $alpha:y=f(1)(t)$ starts at $y$, ends at the required image, and remains constant on $psi$. Compose it into the base to make a term that satisfies the Glue introduction premise:
$ a_(1)=kan^(j) A(1)[phi(1) mapsto alpha(j),psi mapsto a(1)]y,
  quad kan^(i) D[psi mapsto b]b_(0)=glue[phi(1) mapsto t]a_(1). $
On $psi$ this returns $b(1)$ by Glue expansion. When $phi$ is top along the entire dimension, $delta$ is top and full-face glue returns the composition in $T$.

For the Russell universe use $kan^(i) cal(U)[phi mapsto E]A_(0)=Glue[phi mapsto (E(1),lineEquiv^(i) E^(-))]A_(0)$. The reversal $E^(-)(i)=E(1-i)$ makes the equivalence at the terminal side point from $E(1)$ to $A_(0)$ on $phi$, as Glue requires. For a line $E$, the forward map $f:E(0) arrow E(1)$ is empty-side transport in $E$, and the reverse map $g:E(1) arrow E(0)$ is empty-side transport in $E^(-)$. For $y:E(1)$ the fiber of $f$ uses paths $y=f(x)$. The center has first component $g(y)$. Its second component is $⟨j⟩theta_(0)(1,j)$, where $theta_(0)$ fills forward from $g(y)$ with the reversed transport filler from $y$ at $j=0$ and the forward filler from $g(y)$ at $j=1$.

To contract this fiber to $(x,beta)$, fill backwards from $beta(j)$ using the endpoint fillers at $y,x$, call the result $theta_(1)$, and set $w(j)=theta_(1)(0,j)$. Compose in $i$ with $k=0,1$ faces $theta_(0),theta_(1)$ and $j=0,1$ faces the reversed filler from $y$ and the forward filler from $w(k)$. The start is $w(j and k)$. Its four boundaries are $w(0),w(j),w(0),w(k)$ on those four faces, so the composition starts with the required data. Its result $d(j,k)$ gives the contraction $⟨k⟩(w(k),⟨j⟩d(j,k))$. The later transport calculation uses this choice of center, especially its first component $g(y)$. @cchm

=== Computing in the cubical circle

The cubical circle has $base$, $loop(r)$ with $loop(0)≡loop(1)≡base$, and homogeneous composition $hcomp^(i)[phi mapsto u]u_(0)$. Composition in $S^(1)$ is $hcomp$, and $hcomp$ on the full face computes to $u(1)$. Its dependent eliminator data are $b:C(base)$ and a path $l$ over $i mapsto C(loop(i))$ with endpoints $b$. The three cuts return $b$, $l(r)$, and
$ kan^(i) C[x:=v][phi mapsto E_(D^(↑))(u)]E_(D)(u_(0)), $
respectively, where $v$ is the circle filler defined from $hcomp$ by the same connection formula as $fill$. The weakened data $D^(↑)$ are restricted on the side. The three boundaries of $v$ give the initial type, final type, and side compatibility. At a loop endpoint the two cuts agree by $l(e)=b$. On a full composition face they agree by endpoint reindexing of $E$ and the boundary $v(1)=u(1)$. @cchm

== Comparison and computation

*Cubical comparison theorem.* The term and sequent presentations of the specified signature are strictly isomorphic. The maps preserve term, dimension and face extensions, and preserve the declared logical rules, Kan operations, Glue, universe and circle. For parallel terms or proofs, the comparison reflects judgmental equality.

#cubicalResult

*Proof.* Use @eq-head with mixed lifts. Read and reconstruct substitutions by their components. Logical exchanges for elementary steps extend to composites, so $E_(D)(u)[rho] ∼ E_(D[rho])(u[rho])$. The two translations commute with raw weakening by a recursion on syntax. In particular, variables keep their names and the adjacent-cut clause weakens both the head data and the argument of the cut. This gives the same weakening of the term eliminator when the cut is read by $F$.

For a locality conclusion, translate the derivations on the branches first. Its substitution case also lifts the substitution to each substituted face. To see why the lift commutes with translation, consider $G(sigma^(+b))$ and $G(sigma)^(+b)$ for an added declaration $b$. Their old components agree by raw weakening. The new term or dimension is the last variable or dimension name, and a new face is determined by its factorization condition. Component uniqueness therefore identifies the two arrows. The face pullback now identifies the substitution-then-restriction composite with the restriction-then-lift composite. Locality first types the substituted raw expression from those branches, and the replay equation then identifies them with the branches of the explicit reindexing. This order also works for the empty cover.

The other formation and equality cases use the displayed binder lifts, eliminator exchanges and corresponding local rules. In particular, the right sides of the Kan rules use the translated constructors, including the expanded auxiliary terms. Their parameters and boundary equations thus translate with them. The round trip for a head is @eq-roundtrip, and a structural substitution returns by componentwise reconstruction in all three extension cases. For the remaining terms, induct on the arguments, using the branches in a locality rule. $square$

*Simulation of computation.* Prepare each expression in an environment of already prepared components. A variable reads its entry. Explicit reindexing first computes the environment of the structural map and then prepares the expression in that environment. A head looks up its principal component, prepares its other data and returns an adjacent cut. A continuation uses this cut as a new environment entry. Composition, projection and section compute their component tuples, and a binder weakens the old entries and adds the fresh term or dimension. A face factor just checks a condition. Every recursive call visits an original subtree, and reading or weakening a stored entry creates no recursive call on that entry. Hence this strategy terminates.

Writing $hat(eta)$ for the structural map represented by an environment, induction on the same tree shows that preparation of $X$ in $eta$ returns $G(F(X)[F(hat(eta))])$. The reconstruction, exchange and locality rules give its equality to $X[hat(eta)]$. A selected typed term computation then corresponds to one local step, with preparation allowed before and after. For instance, cutting against a function abstraction yields $G(b)[s_(G(a))]$, whose preparation places the argument in the environment for $b$. For a path abstraction, the same step uses a dimension section. On the reverse translation a local step in prepared syntax reads as the matching term computation. This establishes step simulation for the listed principal cuts and constructor, face and Kan computations.

== Transport along the chosen univalence path

For $A,B:cal(U)$, $f:Equiv(A,B)$ and $a:A$, CCHM Appendix B chooses $eqToPath(f)=⟨i⟩Glue[(i=0) mapsto (A,f),(i=1) mapsto (B,lineEquiv^(k) B)]B$. The constant line at $B$ uses the specified line-equivalence data above. Let $T_(B)(z)=transp^(k) B z$. Then
#univalenceFormula

*Proof.* The path cut exposes the Glue line. Its inner face is the union of the two endpoint faces, so $forall i . phi$ is empty. The external side is empty because the operation is transport. In the base step for Glue, ungluing at $i=0$ gives $f(a)$, and then base composition gives $y=T_(B)(f(a))$. In the fiber step, the empty side means composition starts from the center $(T_(B)(y),xi)$ for $lineEquiv^(k) B$. Its first component is the reverse transport of $y$ along the constant line, which has the same expression $T_(B)(y)$. By the sum composition rule the first projection of the extended pair is $T_(B)(T_(B)(y))$. At $i=1$ the Glue face is full, so the result is exactly this projection. Substituting $y$ yields @eq-ua. $square$

Each constant transport has a filler from $z$ to $T_(B)(z)$. Reversing and composing three such fillers gives a path $h_(a)$ from the computed result to $f(a)$, and $⟨j⟩lambda a.h_(a)(j)$ gives the function path. For example, if $B=bb(N)$ and $f(a)$ is the numeral $suc(0)$, each constant transport returns $suc(0)$ by the successor rule and then the zero rule, so in that case all three disappear judgmentally. The reverse map takes the line equivalence of the family $i mapsto p(i)$ for a path $p$ in the Russell universe. The inverse witnesses are those of CCHM Appendix B, Lemma 25 and Corollary 26. @cchm
