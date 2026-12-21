#import "../../math/notation.typ": *
#import "../../math/formulas.typ": cwfResult, headTranslations, headRoundtrip

= Dependent syntax and judgmental equality <dependent-calculus>

== Explicit structure <structural>

A context is a finite telescope. A substitution $rho:Delta arrow Gamma$ gives a tuple of terms in $Delta$, each typed by substituting the earlier components into its declaration in $Gamma$. The term presentation uses Church annotations and capture-avoiding simultaneous substitution, including in type annotations, motives, and branches. Compare contexts declaration by declaration, converting each next type along the equality already established on the prefix. Compare substitutions by their components at those types.

Write $Gamma . A$ for extension, $pi_(A):Gamma . A arrow Gamma$ for its projection, and $q_(A):A[pi_(A)]$ for its last variable. The sequent presentation has structural constructors $Idmap,!,compose,pi_(A),s_(t),rho^(+A)$ and a node $X[rho]$ on types and proofs. A section $s_(t):Gamma arrow Gamma . A$ fills the new hypothesis with $t:A$ in $Gamma$. The lift $rho^(+A):Delta . A[rho] arrow Gamma . A$ extends $rho:Delta arrow Gamma$ by matching the new variables. In particular the new variable of its source has type $A[rho]$ weakened to $Delta . A[rho]$. In addition to category, terminal and reindexing laws impose
$ pi_(A)s_(t)&∼ Idmap, &q_(A)[s_(t)]&∼ t, \
  pi_(A)rho^(+A)&∼ rho pi_(A[rho]), &q_(A)[rho^(+A)]&∼ q_(A[rho]), \
  tau&∼ (pi_(A)tau)^(+A)s_(q_(A)[tau]) && (tau:Delta arrow Gamma . A). $
The first two rows specify the components of sections and lifts. The last row reconstructs a map into an extended context from its projection and last component. Consequently $⟨rho,t⟩=rho^(+A)s_(t)$, with $t:A[rho]$ in $Delta$, has the prescribed components and is unique on the quotient. For example, if $t:A$ in $Gamma$, both $s_(t) rho$ and $rho^(+A)s_(t[rho])$ have projection $rho$ and last component $t[rho]$, hence they are equal. The same argument gives the pairing composition law and the strict functoriality of lifting.

Induction on the target telescope reconstructs every substitution from the terminal map and one pairing per declaration. Each pairing first applies a section, then a lifted substitution. This gives a decomposition into elementary projections, sections, and lifts. Valid exchanges and contractions act on declaration positions and reindex the dependent suffix. For instance, swapping two adjacent declarations is valid when their types are both over their common prefix. The typed congruence gives a contextual category with families (CwF). The empty context is terminal, types and terms reindex strictly, and each context extension has the pairing property just proved.

== Logical rules and equality

The signature has dependent products with judgmental $beta eta$, dependent sums with induction and judgmental $beta$, and intensional identity types with $J$ and judgmental reflexivity computation. Write $D$ for the parameters of an elimination, including its motive and bound branch where applicable. Write $P_(D)$ for the type of the hypothesis used by the left rule and $R_(D)$ for its result family on $Gamma . P_(D)$. The sequent head $H_(D):R_(D)$ uses the last variable of that context. The eliminator on a proof $u:P_(D)$ in $Gamma$ is the head with that hypothesis filled. Its type is $R_(D)[s_(u)]$:
$ E_(D)(u)=H_(D)[s_(u)]. $
If a continuation $k:K$ is given on $(Gamma . P_(D)) . R_(D)$, the full left rule expands to $k[s_(H_(D))]:K[s_(H_(D))]$ on $Gamma . P_(D)$. The three cases fix the data and principal cuts used below.

- For $P=Pi(A,B)$ with $B$ on $Gamma . A$, the argument is $a:A$ in $Gamma$, and $R=B[⟨pi_(P),a[pi_(P)]⟩]$. Cutting an abstraction $lambda b$ with $b:B$ in $Gamma . A$ into the function hypothesis yields $b[s_(a)]$. The expansion is $lambda E(f[pi_(A)],q_(A)) ∼ f$, with all product data weakened into $Gamma . A$.
- For $P=Sigma(A,B)$ take $C$ on $Gamma . P$ and $d:C[m]$ on $Gamma . A . B$. Here $m=⟨pi pi,pair(x,y)⟩$ maps to $Gamma . P$. The head result is $C$. For $a:A$ and $b:B[s_(a)]$ in $Gamma$, the principal cut against $pair(a,b)$ yields $d[⟨Idmap,a,b⟩]$. The tuple $⟨Idmap,a,b⟩$ first pairs $Idmap$ with $a$ and then extends that map by $b$.
- For $P=Id_(A)(a,b)$ take $C$ on $Theta=(Gamma,x:A,y:A,p:Id_(A)(x,y))$ and $d:C[r_(A)]$ on $Gamma . A$, where $r_(A)=(x,x,refl_(x))$ over $Gamma$. The result is $C[delta]$, with $delta=(a[pi],b[pi],q)$ over $Gamma$. When the endpoints agree judgmentally, the principal cut against $refl_(a)$ yields $d[s_(a)]$, since $delta s_(refl_(a))=r_(A) s_(a)$ by components after conversion.

For a concrete dependent example, let $A$ be a type and let $B(x)$ be a family on $x:A$. In a base context containing $a:A$, the $Pi$ head uses a fresh hypothesis $f:Pi_(x:A) B(x)$ and returns a proof of $B(a)$ weakened along the projection that forgets $f$. The section for a function $u$ in the base context removes that weakening, yielding a proof of $B(a)$ in the base context. This is the dependent application $u(a)$ under the term interpretation.

== Why the cuts stay well typed

The term presentation uses the corresponding ordinary eliminators with the displayed motives and branches. To form the sequent quotient, impose that reindexing exchanges with formation and right rules, lifting the map at every binder. Impose $H_(D)[rho^(+P_(D))] ∼ H_(D[rho])$ and the stated principal and continuation equations. For sum induction, the branch is reindexed along the lifts through $A,B$, and pairing gives $rho^(+P) m' ∼ m rho^(+(A,B))$ for $P=Sigma(A,B)$. For $J$ let $rho^(Theta)$ lift through the two endpoints and the identity type. Its equations are
$ rho^(Theta) r_(A[rho]) ∼ r_(A) rho^(+A), quad rho^(Theta) delta' ∼ delta rho^(+P). $
Here the primes denote the data after reindexing along $rho$. In the first equation the new components on both sides are the same variable twice and its reflexivity proof. In the second they are $a[rho]$ and $b[rho]$ weakened into the principal context, followed by its last variable. These comparisons verify that the motive and branch are reindexed to the required types. For the principal sum cut, the map $m⟨Idmap,a,b⟩$ has the components of $s_(pair(a,b))$, so the stated result has the same type as the cut.

For the product expansion, put $p=pi_(A)$. The weakened function has domain $A[p]$ and family $B[p^(+A)]$. Applying it to $q_(A)$ in $Gamma . A$ has result type $B[p^(+A)][s_(q_(A))]$. The composite $p^(+A)s_(q_(A))$ is the identity on $Gamma . A$ by its components. Thus the result type is $B$, as needed to abstract and recover a proof of the original product type.

The exchanges can be imposed on elementary structural steps. The decomposition of a substitution and functoriality of lifting give the exchanges for its composite. The section law and the head exchange then give the substitution equation for a derived elimination:
$ E_(D)(u)[rho]
    &∼ H_(D)[s_(u) rho] \
    &∼ H_(D)[rho^(+P_(D))][s_(u[rho])] \
    &∼ E_(D[rho])(u[rho]). $

== Tarski universe and strict comparison

The universe is one ambient Tarski type $cal(U)$ with decoding $El$ and codes for $Pi, Sigma, Id$. For example, if $v:cal(U)$ is a code in context $Gamma . El(u)$, the product code $hat(Pi)(u,v)$ in $Gamma$ decodes judgmentally to $Pi(El(u),El(v))$. The sum code has the same parameter telescope. For an identity code the data are $u:cal(U)$ and two terms of $El(u)$ in the base context, and the decoding has those two terms as its endpoints.

Univalence uses the usual equivalence predicate by contractible fibers. For $f:A arrow B$ write
$ Fib(f,y)&=Sigma_(x:A) Id_(B)(f(x),y), \
  isContr(X)&=Sigma_(c:X)Pi_(x:X)Id_(X)(c,x), \
  isEquiv(f)&=Pi_(y:B)isContr(Fib(f,y)), \
  Equiv(A,B)&=Sigma_(f:A arrow B)isEquiv(f). $
The function $idtoequiv_(u,v):Id_(cal(U))(u,v) arrow Equiv(El(u),El(v))$ is $J$ with identity equivalence as diagonal branch. The fiber of the identity over $y$ has center $(y,refl_(y))$. To contract it, eliminate a fiber element as a pair $(x,e)$ and apply $J$ to $e:x=y$. The reflexivity branch is the reflexivity proof at the center. With these definitions, the axiom is one closed term:
$ ua: Pi_(u:cal(U)) Pi_(v:cal(U)) isEquiv(idtoequiv_(u,v)). $
The sequent axiom has the same type expressed using the derived eliminators. We form that type before adding the axiom. Weakening $ua$ uses the terminal map. The signature specifies no additional judgmental computation for $ua$. @hott-book

*Theorem.* The two syntax quotients are strictly isomorphic as CwFs with this structure. For proofs of a common sequent, the local proof congruence is exactly equality of their term images.
#cwfResult

*Proof.* Interpret structure by simultaneous tuples and $X[rho]$ by substitution. In $Gamma . P_(D)$, send $H_(D)$ to the target eliminator with data $F(D)[pi]$ on $q$. The two definitions are
#headTranslations
Applying the section $s_(F(u))$ sends this term to the target eliminator on $F(u)$ with data $F(D)$, since $pi s=Idmap$ and the two successive lifted substitutions on the bound parameters cancel. Hence the local principal cuts map to the three judgmental computations. Lifted substitution verifies the head exchanges, and the continuation expands to the stipulated substitution. The remaining generators map to tuple, abstraction, decoding, and congruence laws.

In reverse, interpret variables by projected last variables, tuples by pairing, and an eliminator by $E_(G(D))(G(u))$. For a term or type $X$ over $Gamma$ and $sigma:Delta arrow Gamma$, prove $G(X[sigma]) ∼ G(X)[G(sigma)]$ by simultaneous induction on typing, judgmental equality, and substitution tuples. A variable reads the corresponding component from the tuple. Under a binder $A$, weaken the old components and adjoin the fresh last variable. By comparing the projection and last-variable components, this gives $G(sigma^(+A))∼G(sigma)^(+G(A))$, using the substitution lemma for the binder type to align their domains. Formation, introduction, and code constructors use their commuting equations. For eliminators, use the substitution equation for $E$ after reindexing its parameters, motive, and branch. In the tuple case, translate the prefix first and apply the expression case to the next type before pairing. Conversion uses the induction hypothesis for the equality of types. This proves substitution preservation with the correct dependent types. The principal cuts give preservation of the three $beta$ equations, the function expansion gives judgmental $eta$ for products, and the decoding equations interpret the judgmental equalities of the universe. Both directions interpret the closed type of $ua$ before interpreting the constant.

The composite $F G$ returns the original variable and tuple components. On an eliminator it recovers its parameters by induction and applies the head to the original principal term by the section calculation. The converse $G F$ has one extra case: the sequent head itself. In the term image, its principal term is already a fresh variable, so the reverse interpretation introduces an explicit cut with that variable.
#headRoundtrip
The first step is the definition of the translations. The second is the head exchange for the base projection. In the last step, $pi^(+P_(D))s_(q)$ is the map with the same components as $Idmap_(Gamma . P_(D))$. Continuations return by their cut expansion and substitutions by uniqueness of pairing. Formation, introduction, and constants return by congruence on their data. This proves both inverse identities. Applying $G$ to a judgmental equality and using the inverse identities gives reflection. Preservation of $Id$, its endpoints, and its terms gives preservation at every finite depth of iteration by induction. $square$

Restricting the rules and the corresponding induction cases gives strict isomorphisms for the product fragment and for the product–sum–identity fragment. Formation-only primitive families over an already formed parameter telescope can exhibit genuine dependence before the universe is added. Their only reindexing equations apply reindexing to each parameter, and their translation is immediate by congruence. The final signature above uses no additional primitive families.

The translation applies to derivation trees of arbitrary depth in the $Pi$, $Sigma$, $Id$, and Tarski core. The translation of each eliminator uses its left head with a cut against the section of the principal term. Reading the resulting tree gives the original written term and dependent result type. The principal cuts read as typed beta equations, which are preserved by simultaneous substitution. The identity function is an equivalence by the fibre centres and their dependent $J$ contractions. Forming $idtoequiv$ determines the closed type of $ua$, whose declaration is stable under reindexing.

The structural comparison also goes back from typed sequent trees to independent term derivations and simultaneous tuples. For a primitive head, the reverse translation applies the corresponding eliminator to the actual newest variable. The compiler reconstructs the head using typed exchange and the equation for cutting a lifted projection with that variable's section. The proof is recursive on all sequent constructors, including continuations and cuts. In the term direction, reading the compiled tree recovers the original derivation by the local term-side equations for dependent substitution and sections. The roundtrip preserves each bound branch of sum and identity elimination, as well as the three-variable identity motive.

At a fixed written judgment the translation and reverse translation give inverse maps on the independently generated structural quotients. They preserve simultaneous substitution and composition. For each of the three beta steps, the principal lexical reduction and the corresponding sequent cut correspond in both directions on those structural classes. For product eta the compiled expanded tree is the checked sequent expansion.

Both presentations include the primitive $ua$ and its substitution rule at the declared closed type. The judgmental category carries dependent product formation, abstraction and application with the beta, eta and reindexing laws. The translations are inverse on the quotients generated by the checked contextual beta and product eta rules at a fixed written type. Those rules include substitution, conversion, and the dependent branch frames of sum and identity elimination.

In the typed judgmental category, dependent sum formation commutes with substitution. Elimination at the generic pair computes to the original branch in the reindexed motive. Identity formation and reflexivity commute with reindexing, and identity elimination computes at the relative reflexivity substitution. The computational quotient handles judgmentally equal arguments of dependent applications, first entries of dependent pairs, and principal data of sum and identity elimination. Both translations check the dependent conversions of the results.

The Tarski universe display carries its generic decoding family. Pulling that family back by the name of a code gives its decoding. Product and sum codes commute with substitution at the level of judgmental code classes, and their decodings are the corresponding dependent products and sums. The construction reads each contextual computation as a typed judgmental equality, with the original written result type on each side. The two readings commute with simultaneous substitution and reach every judgment in the typed quotient.

The construction recovers the genuine premises and principal result type at the head of an arbitrary checked annotated term. For example, inverting a sum elimination identifies its branch under two declarations, even when the original typing ends in simultaneous substitution. The construction uses this inversion to recover the actual sequent cuts for all three principal beta rules. The construction then reflects every generator of typed equality, including reindexing along judgmentally equal tuples and changes of dependent annotations. Two derivation witnesses of the same written term and type represent one judgment in this quotient. As a result, both readbacks are bijections. For substitutions, the construction compares the two independently read sets of coordinates at their actual lookup types. Compilation and reversal are strictly inverse functors, preserving the original telescopes, identities and composition.

The construction equips both categories with split comprehension using their original term classes. The inverse translations preserve type and term reindexing, the chosen context extension, the projection, the generic term and pairing. On a written tuple, their reindexing operations are the original tree substitutions.
