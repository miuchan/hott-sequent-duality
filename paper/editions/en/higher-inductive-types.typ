#import "../../math/notation.typ": *
#import "../../math/formulas.typ": nestedPolynomialFormula, sphereTower

= Higher inductive extensions <higher-inductive-types>

== From signatures to induction rules <hit-signature-rules>

For an ordinary inductive family, the constructor declarations determine the motives, methods, and computation rules of induction. A general comparison must accept those declarations as its input. We use the theory of higher inductive-inductive signatures of Kaposi and Kovács, including its external and infinitary parameters. A signature $Xi$ is a finite context in that theory over an external parameter context $Gamma$. A declaration may depend on earlier declarations. The syntax admits codes for sorts, products with a decoded small domain, small identity types, and identities between codes. Its two identity eliminators have propositional reflexivity computations. Products indexed by a type of the external context include the small externally indexed products used to specify infinitary arguments. The restrictions on product domains enforce strict positivity. Thus one grammar covers mutually indexed sorts and constructors whose boundaries are paths of any finite dimension. The outside indexing type of an infinitary constructor is a single external type parameter, with no finiteness condition on its inhabitants. @kaposi-kovacs-hiits

We take the comparison relative to a term calculus and an explicit-cut calculus with a strict comparison as in @eq-cwf. Their common ambient rules must express the output of the signature translations. For the full language just described, use the host of Kaposi and Kovács, with suitable universes, unit, products and sums with judgmental $beta$ and $eta$, and identity with judgmental $J$ computation. The signature's propositional $J$ computation remains propositional in the displayed and section translations even in this host. This is a condition on the host of the translation. The specific one-universe instances below use their stated rule presentations.

Let $cal(A)(Xi)$, $cal(D)(Xi,a)$, and $cal(S)(Xi,a,d)$ be the algebra, displayed algebra, and section expressions of Kaposi and Kovács, with $a:cal(A)(Xi)$ and $d:cal(D)(Xi,a)$. Their translation is by recursion on the signature language. At the empty context each expression is a unit record. At a context extension, the translation appends one dependent field using the translated prefix. Use this prefix recursion to present each record as a telescope, keeping its initial unit component as an ordinary field when the host has only the unit $beta$ rule. Projecting and rebuilding iterated pairs identifies the packaged and telescopic rules by the host equations. Reading the output in this order gives the following declarations. @kaposi-kovacs-hiits

1. Introduce a distinguished algebra $a^*$ by one constructor declaration for each field of $cal(A)(Xi)$. The type of a field uses the constructors already declared for its prefix. In particular, a sort is a code or a family of codes, with its type family obtained by decoding.
2. The fields of $cal(D)(Xi,a^*)$ supply the telescope of motives and methods $d$. Every occurrence of an earlier field in a later one uses the same substitution of the prefix. For a small identity $p:x=y$, the displayed type compares the transported displayed value over $x$ with the value over $y$. Applying the same identity clause again gives higher coherence methods.
3. For each field of $cal(S)(Xi,a^*,d)$ add one operation giving its component of the distinguished section. Instantiate the type of the field with the already declared components of the section. A declaration ending in the universe gives an eliminator component. In its section type, the product clauses first process the indices, then the universe clause gives $(x:P) arrow C(x)$, with $P$ the type of elements of that sort at the chosen indices. Each point or path declaration gives a computation-witness component. Its type uses the earlier computations to compare the endpoints in the same displayed fiber. In this rule presentation the fields for point computations are witnesses as well.

Recursion can be presented by the same procedure applied to the homomorphism expression $cal(M)(Xi,a^*,a)$. Its sort field gives the map into the target algebra, at the indices translated by the previous fields. The remaining constructor fields are its preservation witnesses. If recursion is supplied by an expression in the induction rules, compile that expression using the host definitions. @kaposi-kovacs-hiits

The recursion retains all the transports in the section types. For example, for parallel path constructors $p,q:x=y$, let $L(r)=DPath_(C)(r;d_x,d_y)$, with endpoints supplied by the methods. A constructor $theta:Id_(Id_(A)(x,y))(p,q)$ has a displayed method of type $Id_(L(q))(tr_(L)(theta,d_p),d_q)$, where $d_p:L(p)$ and $d_q:L(q)$. The corresponding section field further compares the section's action with that method, using the computations for $x,y,p,q$. The point equations may themselves require endpoint transports. The signature compiler keeps those dependencies in the field type, at every dimension.

== Compiling the local sequent rules <hit-compiled-rules>

Use telescopes of arguments for the fields just described. A parameter is evaluated in the base or under its own explicitly declared binders. Write $D$ for all sorted parameters of an eliminator component other than its principal element. This includes the indices, motives and methods. Its final product has domain $P_D$ and codomain $R_D$ over $Gamma . P_D$. The term rule for the opened component returns a term $e_D(u):R_D[s_(u)]$ for $u:P_D$ over $Gamma$. Its function form is recovered by abstraction and judgmental $Pi$-$eta$. In the sequent rule, put the only principal hypothesis last and introduce $H_D:R_D$ on $Gamma . P_D$. Define $E_D(u) = H_D[s_(u)]$. The full left rule with an additional continuation is obtained by cutting that continuation against $H_D$ as in @dependent-calculus.

The rule expressions for argument types and result types are obtained by a recursion on the expressions output by the signature compiler. A variable is the corresponding projected variable, a binding form opens its binder and compiles its body, and an ordinary host operation uses its existing sequent expression. Interpreted constructors and witnesses use their right rules. An opened sort elimination in an expression becomes the indicated head with a section. An unopened function component expands as a lambda on its remaining arguments. A later field can refer to the earlier operations already produced. A premise in a binder of this rule is evaluated by extending the argument substitution through that binder, in the order of its declarations.

Generate the following structural equations on the new rules. On a type former, constructor or witness, move the reindexing to its arguments, lifting through every binder of that argument. On $H_D$, exchange reindexing by $rho^(+P_D)$ for $H_(D[rho])$. The first equation is a right-rule exchange and the second a left-rule exchange. They are determined by the binding telescopes. A computation-witness declaration is a right rule for its compiled identity type. Its existence adds no judgmental equation between the endpoints. For a presentation with a specified judgmental constructor computation, $e_D(c(v)) equiv b_D(v)$, the additional rule is a principal cut
$
  H_D[s_(c(v))] ∼ b_D(v)^(upright("sc")) .
$
Here $b_D(v)^(upright("sc"))$ is the same binding-expression compilation of the declared branch. This option takes a given computation whose two sides type-check at the result of that cut. For ordinary strengthened point computations the branch can contain recursive elimination expressions in the constructor arguments. Their types are read by the same recursion. This recipe generates local equations from rule templates and introduces the typed congruence generated by them.

== Uniform comparison for higher inductive signatures <hit-signature-metatheorem>

*Theorem.* For every well-formed Kaposi–Kovács signature over the common host, the two syntax extensions are strictly isomorphic as CwFs with all the declared operations. The isomorphism preserves all constructors, displayed induction data, eliminator components, and typed computation witnesses. This applies to the section and homomorphism presentations, and to specified well-typed judgmental constructor computations added by the principal-cut clause. The construction is uniform in the external parameters and can be repeated over already extended signatures.

*Proof.* First consider reindexing. If a rule argument is formed in a telescope $Theta$, the composite of its transported components under $rho$ is computed by the lift $rho^(+Theta)$. This follows by induction on $Theta$: the new component is the last variable, and the prefix is the preceding lift. For an argument occurrence under an additional substitution, both orders of substitution have the same tuple components. Consequently the reindexing equation for a variable is the tuple projection law. For an ordinary operation, type or constructor the result follows from the exchanges for its arguments, with the preceding telescope argument handling binders. For an eliminator, the section law and the head exchange give
$
  E_D(u)[rho] &∼ H_D[s_(u) rho] \
              &∼ H_D[rho^(+P_D)][s_(u[rho])] \
              &∼ E_(D[rho])(u[rho]).
$
At a tuple, reindex the prefix and use its extended lift for the last type and term. These are all cases of the binding-expression compilation. In particular, right-rule exchange for a typed computation witness lands in the reindexed identity type, since its endpoint expressions are compiled by the same recursion. Iterated identity and transport in those endpoint expressions use the host's $Id$ and $J$ cases.

Define $F$ to read structural substitutions as tuples, each new right rule as its corresponding term operation, and $H_D$ as $e_(F(D)[pi])(q)$. Define $G$ using projected variables and explicit structural terms, translating each new right symbol directly and sending $e_D(u)$ to the derived elimination for the translated data. The defining clauses are on symbols and raw expressions. The substitution calculation shows compatibility with the binding substitutions in every compiled rule type. Therefore a simultaneous induction on the typing, equality, and substitution derivations checks that $G$ sends each premise and conclusion to the compiled instance. For a new head the principal variable is of the weakened domain type, and its annotated result type is exactly the weakened eliminator's result at that variable. In the reverse direction the same equality of result types is obtained by comparing the lifted tuple components, so $F$ types the head. Conversion in the induction uses the translated equality of types, and dependency of a later rule on a section prefix uses the typing of the earlier fields.

For the equality judgments, $F$ sends right-rule and head exchanges to substitution in the term rule. Reading a principal cut inserts the constructor after the generic variable, and the component identities reduce the result to the corresponding declared judgmental computation. Conversely $G$ sends each such equation to one instance of the principal cut. A propositional computation is translated using its two endpoint terms and its witness, as a term constructor. The ordinary CwF and host equations are checked as in @dependent-calculus, with the substitution induction just established for their new arguments. Reflexivity, symmetry, transitivity, congruence and conversion then prove preservation of generated equality.

For the round trips, projections and tuples return by their components. At a right symbol, the argument expressions return by the induction hypotheses, including under any binder. At a term elimination, reading the resulting cut uses $pi s_(u)=Idmap$ and $q[s_(u)]=u$. At a head the inverse image is $E_(D[pi])(q)$ after translating the arguments there and back. This equals the original head since
$ H_(D[pi])[s_(q)] ∼ H_D[pi^(+P_D)][s_(q)] ∼ H_D. $
The composite $pi^(+P_D)s_(q)$ is the identity on the principal context by its projection and last component. The return of a continuation follows from its explicit section, and that of a function presentation of a field follows from abstraction and $Pi$-$eta$. These cases prove the inverse identities on types, substitutions, and terms as well as on contexts. The preservation of the ambient structure is strict, so the result is a strict CwF isomorphism. Because all rule instances reindex by the same substitution calculation, the construction commutes with changing the external parameter terms and can be iterated. $square$

For example, given an external small type $A$, the signature with a sort $T$, a leaf, and a constructor $upright("node") : ((a:A) arrow T) arrow T$ has an induction method using $f:(a:A) arrow T$ and $(a:A) arrow C(f(a))$. Under a judgmental presentation of the node computation, the term supplied to the method at the recursive argument is $lambda a. E_D(f(a))$. One principal cut uses precisely that branch. The compiler works with the bound variable $a$ and the single term $f$; it never enumerates the inhabitants of $A$.

The proof also applies directly to a well-typed list of formation, right, and one-principal-term elimination rules in this format. The following examples use this option to keep the new families ambient and to make the chosen point computations judgmental. The theorem concerns the freely generated syntaxes of these specified rule presentations. Existence of algebras with elimination in a particular model is a separate semantic question. The relative result for the homotopy comparison follows from preservation of the ambient path operations and hence of the weak equivalences in @homotopy-localization.

== An ambient hierarchy for the full grammar

One can supply the common host by extending the ordinary rules of @dependent-calculus. Use a Tarski hierarchy with types $cal(U)_i$, decoders $El_i$, a code for each $cal(U)_i$ at the next level, and code lifts $L_(i,j):cal(U)_i arrow cal(U)_j$ for $i<=j$. Impose $El_(j)(L_(i,j)(a)) equiv El_(i)(a)$, with identity and composition equations for the code lifts. At each level add codes for unit, products, sums, and identities with their decoding equations. Lifting a code constructor commutes with lifting the codes in its parameters, using decoding to identify the bound types. These codes express the types of the algebra, displayed algebra, section and homomorphism translations by inserting lifts before forming mixed-level products and sums. Use the universes as types wherever the translated expressions quantify over codes.

On sequents, the new universe symbols, code lifts and code constructors have right rules with exchanges on their declared arguments. Their decoding and lift equations use exactly those symbols in the generic parameter contexts. Unit elimination uses a head on the last unit hypothesis and a principal cut against its constructor. For sum $eta$, define both projections from sum induction and add $pair(fst(q),snd(q)) ∼ q$ in the generic sum context. Substitution by $s_(u)$ gives its instance at any $u$. Every new constructor round trip follows by its arguments. The head round trip is the section calculation above, and preservation of the new equality generators follows by reading the corresponding generic rule. These cases extend the strict ambient comparison while leaving the original one-universe presentation available for the specialized examples.

== Comparison for dependent binding rules <hit-binding-rules>

The head construction can also start from a presentation of induction rules supplied independently of a signature grammar. We use ordered dependent rule arguments with finite binding telescopes, in the sense that an argument may be formed under its own bound variables and have a type that depends on earlier arguments. This is the binding-rule distinction between ordinary variable substitutions and instantiations of argument metavariables. The following result uses a representable form of such rules. @bauer-haselwarter-lumsdaine

Keep a prefix $D$ of the arguments as parameters in the base context $Gamma$. Put the entire dependent suffix, starting at the first chosen principal argument, into a telescope $T_(D)$ over $Gamma$. An ordinary term argument gives a term field. A premise giving a term of $B$ under local binders $Theta$ gives a field of type $Pi_(Theta) B$. Abstraction fills the field, and at a generic instance application to the bound variables recovers the premise. These operations are inverse by $beta$ and $eta$ and commute with reindexing. A type-valued premise in the suffix can be handled this way when the supplied presentation already gives that premise by a code. Unrepresented type arguments may remain in $D$ when their scopes allow it. The result family $R_(D)$ is formed over $Gamma . T_(D)$ on the generic fields. In particular, the typing of an operation must allow a generic tuple of its declared fields. A judgmental side condition on a restricted class of tuples requires its own representation before this format applies.

For example, suppose an operation takes $a:A$, $b:B(a)$, and a method $d(z):L(a,b,z)$ under $z:C(a,b)$. The telescope has successive fields $x:A$, $y:B(x)$, and $f:Pi_(z:C(x,y)) L(x,y,z)$. A concrete instance supplies the section with components $(a,b,lambda z. d(z))$. The type of its last component uses the actual first two components, so a method over the chosen pair suffices.

Write $pi_(D):Gamma . T_(D) arrow Gamma$ for the telescope projection, $q_(D)$ for its generic tuple over the projection, and $s_(u)=⟨Idmap,u⟩$ for the section determined by a tuple $u$ of fields. The term symbol has instances $e_(D)(u):R_(D)[s_(u)]$ in $Gamma$. The sequent presentation replaces it by a head $H_(D):R_(D)$ in $Gamma . T_(D)$. The telescope section is assembled from one section per field using their lifts, so this presentation uses the existing explicit substitution operations. The head has the exchange equation
$ H_(D)[rho^+] ∼ H_(D[rho]), $
where $rho^+:Delta . T_(D[rho]) arrow Gamma . T_(D)$ is the lift of $rho:Delta arrow Gamma$ through the entire telescope. Other symbols may retain their ordinary rules with exchanges for their own binders.

For any supplied typed equation of the term presentation, compile each selected occurrence $e_(D)(u)$ to $H_(D)[s_(u)]$, recursively compiling its data, and replay the other expression formers with the declared binders. Impose the resulting equation in its generic rule context. If the original equation has equality premises, compile those premises by the same recursion. A propositional computation witness is translated as a term symbol at its compiled identity type. These rules specify the extension before interpreting either syntax. In particular, a constructor computation gives an explicit cut equation with the compiled right-hand side. The presentation may have a set of such rules and equations. Given well-typed declarations with the stated binders and a representation for each chosen suffix, the construction works uniformly over path dimensions, recursive arities and constructor dependencies.

*Proposition.* For a fixed host theory, strict models of the two rule extensions form isomorphic categories over its category of split CwF models with the required products and codes. The isomorphism preserves the underlying CwF, all unaltered rule interpretations, and the interpretation of every translated type, term and equation. The induced comparison of free syntaxes is a strict CwF isomorphism whenever the freely generated models are used. This applies to higher inductive rule presentations in the stated format independently of whether they are expressed in the Kaposi–Kovács language.

*Proof.* A telescope lift is determined by its composite with the projection and by the generic components. Thus $pi_(D) rho^+ = rho pi_(D[rho])$ and $q_(D)[rho^+]=q_(D[rho])$, with all component types aligned by the preceding components. A term operation with its substitution law defines a head by $H_(D)=e_(D[pi_(D)])(q_(D))$. Its type is $R_(D)$ because the lift of $pi_(D)$ composed with $s_(q_(D))$ is the identity on $Gamma . T_(D)$. Reindexing this head by $rho^+$ gives the head for $D[rho]$ by the two component identities and the substitution law for $e$.

Conversely, an exchanged head defines $e_(D)(u)=H_(D)[s_(u)]$. Since $rho^+s_(u[rho])=s_(u)rho$ by their projection and generic components, this operation commutes with substitution. These constructions are inverse. Reading the head at a section gives the original operation by $pi_(D)s_(u)=Idmap$ and $q_(D)[s_(u)]=u$. Starting from the head gives
$ H_(D[pi_(D)])[s_(q_(D))] = H_(D)[pi_(D)^+ s_(q_(D))] = H_(D). $

Induction on the rule expressions now compares the interpretations in corresponding models. For variables and binding arguments use the component identities and the lifts through the local binders. For compiled eliminations use the section calculation. For an unchanged symbol use the induction on its instantiated fields. The same clauses compare types, including those needed for conversion and for the next field of a dependent argument. Therefore both interpretations satisfy precisely the corresponding equation instances, including conditional instances and type expressions in computation witnesses. The calculations on heads and sections are preserved by strict morphisms because their operations preserve context extension, projections, generic variables and substitution. The two model maps are inverse on objects and act by the same underlying strict morphism on arrows. In particular they transport the initial-model universal property in both directions. $square$

This comparison takes the formation and induction rules as input. The preceding signature compiler supplies that input for the Kaposi–Kovács grammar. For a new kind of constructor, generating suitable rules and establishing their semantic existence are separate obligations.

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

== Nested polynomial arguments <hit-polynomial-arguments>

The signature language restricts application of an arbitrary external type operator to an internal sort. For an external polynomial with a specified representation, however, nested applications can be compiled to ordinary argument telescopes. Take external shapes $S,T$ and position families $E$ over $S$ and $B$ over $T$, and define the operators and composite positions as follows.
#nestedPolynomialFormula
There are explicit inverse maps between $P(Q(X))$ and $Sigma_(w:S')(E'(w) arrow X)$. For $(s,h)$ with $h:E(s) arrow Q(X)$, set $g(e)=fst(h(e))$ and $f(e,b)=snd(h(e))(b)$. Send $(s,h)$ to $((s,g),f)$. In the reverse direction send $((s,g),f)$ to $(s,lambda e. pair(g(e),lambda b. f(e,b)))$. Both round trips are judgmental by $Pi$ and $Sigma$ $beta eta$. Their definitions commute with reindexing. Induction extends this construction to any finite composition of such polynomials.

For a constructor with argument $z:P(Q(X))$, use the flattened shape $w:S'$ and argument $f:E'(w) arrow X$ instead. The induction method at these arguments receives the recursive data $Pi_(b:E'(w)) C(f(b))$ for motive $C$. These are exactly the pointwise hypotheses for all the original nested occurrences. The two inverse maps repackage the constructor data and induction method without changing their types. A point computation applies the method to the new shape, function, and pointwise recursive results. Any higher boundary that is expressible after this expansion is compiled using the same repackaging of its endpoints and the corresponding witness rule. This gives the strict comparison for these nested presentations by @hit-signature-metatheorem. An opaque external operator requires its own strictly positive analysis and a dependent lifting of the motive before the same construction can be used. @kaposi-kovacs-hiits

=== Indexed composition and its displayed motive <hit-indexed-polynomials>

For families with indices in external types $I,J,K$, take shapes $S(i)$, positions $E(i,s)$ and indices $n(i,s,e):J$ for the first polynomial. For the second take shapes $T(j)$, positions $B(j,t)$ and indices $m(j,t,b):K$. Thus $P(Y)(i)=Sigma_(s:S(i)) Pi_(e:E(i,s)) Y(n(i,s,e))$ and $Q(X)(j)=Sigma_(t:T(j)) Pi_(b:B(j,t)) X(m(j,t,b))$. Define the composite shapes, positions and demanded indices by
$ W(i) &= Sigma_(s:S(i)) Pi_(e:E(i,s)) T(n(i,s,e)), \
  D(i,(s,g)) &= Sigma_(e:E(i,s)) B(n(i,s,e),g(e)), \
  r(i,(s,g),(e,b)) &= m(n(i,s,e),g(e),b). $
Then $P(Q(X))(i)$ is strictly isomorphic to $Sigma_(w:W(i)) Pi_(d:D(i,w)) X(r(i,w,d))$. For $(s,h)$ put $g(e)=fst(h(e))$ and $f(e,b)=snd(h(e))(b)$ and return $((s,g),f)$. The inverse sends $((s,g),f)$ to $(s,lambda e. pair(g(e),lambda b. f(e,b)))$. This is typed at the composite index $r(i,(s,g),(e,b))$ by the definition of $m$. One composite expands $h(e)$ into its two projections and uses function and pair $eta$. The other recovers the shape by successive $beta$ calculations and recovers $f$ by function $eta$ and pair $eta$ at the dependent position $d$. The maps commute with substitution since projection, application, pairing and abstraction do so.

For a dependent motive $C(k,x)$ at $x:X(k)$, the nested recursive hypotheses at $(s,h)$ have one component of type $C(m(n(i,s,e),g(e),b), f(e,b))$ for each $e:E(i,s)$ and $b:B(n(i,s,e),g(e))$. The flattened hypotheses have type $Pi_(d:D(i,w)) C(r(i,w,d), f(d))$. Currying a section on $d$ to the two binders $e,b$ and uncurrying by the two projections are judgmentally inverse by $beta$ and $eta$. Hence the displayed method transports along the same comparison at its actual result indices. For a recursive constructor into $X(i)$ take $I=K$. It can use $w:W(i)$ as an external shape argument and its family of recursive occurrences as the dependent function argument $f$. The calculation iterates over any finite nesting. A presentation whose boundary expressions and computation rules are well typed after this repackaging is covered by @hit-binding-rules, with path witnesses kept at their specified types.

#include "higher-inductive-semantics.typ"
#include "higher-inductive-infinity-models.typ"
#include "higher-inductive-extraction.typ"
#include "higher-inductive-boundary-normalization.typ"
#include "higher-inductive-presheaf.typ"
#include "higher-inductive-towers.typ"
#include "higher-inductive-conditional-initiality.typ"
#include "higher-inductive-conditional-conservativity.typ"
#include "higher-inductive-filler-refinements.typ"
#include "higher-inductive-base-change.typ"
#include "higher-inductive-unique-lifts.typ"
#include "higher-inductive-homotopy-change.typ"
#include "higher-inductive-cell-sections.typ"
#include "higher-inductive-recursive-lifts.typ"
#include "higher-inductive-recursive-obstruction.typ"
#include "higher-inductive-comparison-path.typ"
#include "higher-inductive-structure-fibration.typ"
#include "higher-inductive-carrier-transport.typ"
#include "higher-inductive-product-transport.typ"
#include "higher-inductive-parametric-section.typ"
#include "higher-inductive-reindexing-obstruction.typ"
#include "higher-inductive-boundary-deformation.typ"
#include "higher-inductive-cap-transport.typ"
#include "higher-inductive-transport-components.typ"
#include "higher-inductive-transport-groupoid.typ"
#include "higher-inductive-transport-winding.typ"
#include "higher-inductive-lift-profiles.typ"
#include "higher-inductive-tower-reindexing.typ"
#include "higher-inductive-effective-descent.typ"
#include "higher-inductive-iterated-descent.typ"
#include "higher-inductive-descent-base-change.typ"
#include "higher-inductive-local-descent.typ"
#include "higher-inductive-derived-sections.typ"
#include "higher-inductive-algebra-pullbacks.typ"
#include "higher-inductive-section-roofs.typ"
#include "higher-inductive-section-roof-example.typ"
#include "higher-inductive-forget-composition.typ"
#include "higher-inductive-coherent-cell-models.typ"
#include "higher-inductive-unary-models.typ"
#include "higher-inductive-finitary-operations.typ"
#include "higher-inductive-coherent-operations.typ"
#include "higher-inductive-tree-monad.typ"
#include "higher-inductive-recursive-test-models.typ"
#include "higher-inductive-coherent-boundaries.typ"
#include "higher-inductive-test-towers.typ"
#include "higher-inductive-composition-models.typ"
#include "higher-inductive-indexed-coherence.typ"
#include "higher-inductive-dependent-coherence.typ"
#include "higher-inductive-dependent-limits.typ"
#include "higher-inductive-infinitary-inputs.typ"
#include "higher-inductive-inverse-sort-diagrams.typ"
#include "higher-inductive-display-fibrations.typ"
#include "higher-inductive-fibrational-tests.typ"
#include "higher-inductive-path-elimination.typ"
#include "higher-inductive-code-elimination.typ"
#include "higher-inductive-code-rectification.typ"
#include "higher-inductive-code-synchronization.typ"
#include "higher-inductive-code-choice-closure.typ"
#include "higher-inductive-shared-code-elaboration.typ"
#include "higher-inductive-shared-code-comparison.typ"
#include "higher-inductive-code-dependency-orders.typ"
#include "higher-inductive-code-definitional-extensions.typ"
#include "higher-inductive-constructor-transport.typ"
#include "higher-inductive-constructor-composition.typ"
#include "higher-inductive-constructor-associativity.typ"
#include "higher-inductive-displayed-rectification.typ"

#include "higher-inductive-displayed-telescopes.typ"
#include "higher-inductive-transfinite-displayed-rectification.typ"
#include "higher-inductive-output-law-rectification.typ"
#include "higher-inductive-overlapping-laws.typ"
#include "higher-inductive-dependent-output-laws.typ"
#include "higher-inductive-diagrammatic-laws.typ"
#include "higher-inductive-cylinder-resolution.typ"
#include "higher-inductive-strict-law-formation.typ"
#include "higher-inductive-split-parameter-formation.typ"
#include "higher-inductive-local-system-formation.typ"
#include "higher-inductive-labelled-tree-formation.typ"
#include "higher-inductive-equivariant-tree-laws.typ"
#include "higher-inductive-quotient-labels.typ"
#include "higher-inductive-erasable-actions.typ"
#include "higher-inductive-recursive-actions.typ"
#include "higher-inductive-mixed-signature-compiler.typ"
#include "higher-inductive-cavallo-harper-fragment.typ"
#include "higher-inductive-indexed-equivalence-compiler.typ"
#include "higher-inductive-iterated-identity-compiler.typ"
#include "higher-inductive-presented-code-compiler.typ"
#include "higher-inductive-graded-arities.typ"
#include "higher-inductive-hierarchical-arities.typ"
#include "higher-inductive-hierarchical-substitution.typ"
#include "higher-inductive-varying-slots.typ"
#include "higher-inductive-root-boundary-extension.typ"
#include "higher-inductive-prescribed-boxes.typ"
#include "higher-inductive-overlapping-tree-boxes.typ"
#include "higher-inductive-moving-label-boxes.typ"
#include "higher-inductive-chart-entering-boxes.typ"
#include "higher-inductive-chart-transition-squares.typ"
#include "higher-inductive-chart-transition-towers.typ"
#include "higher-inductive-supported-transition-substitution.typ"
#include "higher-inductive-product-transition-quotients.typ"
#include "higher-inductive-selected-transition-retractions.typ"
#include "higher-inductive-dependent-selected-profiles.typ"
#include "higher-inductive-pinned-parameter-cubes.typ"
#include "higher-inductive-pinned-dependent-comparison.typ"
#include "higher-inductive-moving-method-domains.typ"

#include "higher-inductive-relative-structure-transport.typ"

#include "higher-inductive-marked-arity-generation.typ"

#include "higher-inductive-fibrant-mark-replacement.typ"

#include "higher-inductive-dependent-mark-replacement.typ"

#include "higher-inductive-arity-syntax-support.typ"

#include "higher-inductive-normalized-method-blocks.typ"

#include "higher-inductive-branching-method-blocks.typ"

#include "higher-inductive-method-cover-saturation.typ"

#include "higher-inductive-relative-saturation-boundaries.typ"

#include "higher-inductive-chart-latching-lifts.typ"
#include "higher-inductive-relative-comparison-corners.typ"
#include "higher-inductive-diagrammatic-comparison-lifts.typ"
#include "higher-inductive-cellular-diagram-latching.typ"
#include "higher-inductive-prefix-cellular-initiality.typ"
#include "higher-inductive-witnessed-cellular-initiality.typ"
#include "higher-inductive-cyclic-conditional-formation.typ"
#include "higher-inductive-cyclic-displayed-induction.typ"
#include "higher-inductive-cyclic-cellular-candidates.typ"
#include "higher-inductive-value-sensitive-candidates.typ"
#include "higher-inductive-guarded-cellular-candidates.typ"
#include "higher-inductive-polynomial-approximation.typ"
#include "higher-inductive-guarded-corner-descent.typ"
#include "higher-inductive-guarded-corner-grammar.typ"
#include "higher-inductive-guarded-boundary-compiler.typ"
#include "higher-inductive-guarded-definitional-extension.typ"
#include "higher-inductive-mutual-face-initiality.typ"
#include "higher-inductive-growing-face-initiality.typ"
#include "higher-inductive-late-face-congruence.typ"
#include "higher-inductive-forced-domain-congruence.typ"
#include "higher-inductive-dependent-demand-indices.typ"
#include "higher-inductive-simultaneous-index-attachment.typ"
#include "higher-inductive-principal-matching-attachments.typ"
#include "higher-inductive-seed-retractions.typ"
#include "higher-inductive-relative-code-beta.typ"
#include "higher-inductive-large-j-choice-obstruction.typ"
#include "higher-inductive-motive-matching-obstruction.typ"
#include "higher-inductive-coded-nesting.typ"
#include "higher-inductive-parameter-adjoints.typ"
#include "higher-inductive-test-base-change.typ"
#include "higher-inductive-unary-coherence-obstruction.typ"
#include "higher-inductive-derived-descent.typ"
#include "higher-inductive-cech-descent.typ"
#include "higher-inductive-algebra-cech-obstruction.typ"
#include "higher-inductive-local-equivalences.typ"
#include "higher-inductive-completed-sections.typ"
#include "higher-inductive-completed-limits.typ"
#include "higher-inductive-local-deformation.typ"
#include "higher-inductive-coherent-deformation.typ"
#include "higher-inductive-nested-deformation.typ"
