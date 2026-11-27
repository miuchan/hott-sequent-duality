#import "../../shared/notation.typ": *
#import "../../shared/formulas.typ": cwfResult, headTranslations, headRoundtrip

= Dependent syntax and judgmental equality <dependent-calculus>

== Explicit structure <structural>

Write $Gamma . A$ for extension and $q_(A):A[pi_(A)]$ for its last variable. The term presentation uses Church annotations and tuples. The sequent presentation has structural constructors $Idmap,!,compose,pi_(A),s_(t),rho^(+A)$ and a node $X[rho]$ on types and proofs. A section $s_(t):Gamma arrow Gamma . A$ uses $t:A$ in $Gamma$, and $rho^(+A):Delta . A[rho] arrow Gamma . A$ is the lift of $rho:Delta arrow Gamma$. In addition to category, terminal and reindexing laws impose
$ pi_(A)s_(t)&∼ Idmap, &q_(A)[s_(t)]&∼ t, \
  pi_(A)rho^(+A)&∼ rho pi_(A[rho]), &q_(A)[rho^(+A)]&∼ q_(A[rho]), \
  tau&∼ (pi_(A)tau)^(+A)s_(q_(A)[tau]) && (tau:Delta arrow Gamma . A). $
Consequently $⟨rho,t⟩=rho^(+A)s_(t)$, with $t:A[rho]$, has the prescribed projection and last component and is unique on the quotient. Comparing components proves the pairing composition law, strict functoriality of lifting, and $s_(t) rho ∼ rho^(+) s_(t[rho])$. The reconstruction equation inductively decomposes every substitution into projections, sections, and lifts of them. Valid exchanges and contractions act on declaration positions and reindex the dependent suffix. Taking the generated typed congruence therefore gives a contextual CwF.

== Logical rules and equality

The signature has dependent products with judgmental $beta eta$, dependent sums with induction and judgmental $beta$, and intensional identity types with $J$ and judgmental reflexivity computation. For a base context $Gamma$, package the eliminator parameters as $D$, the principal type as $P_(D)$, and the result family as $R_(D)$ on $Gamma . P_(D)$. The sequent head $H_(D):R_(D)$ has the last variable as its principal hypothesis. Cut gives $E_(D)(u)=H_(D)[s_(u)]$, and a continuation expands to $k[s_(H_(D))]$. The three rows below specify all head data.

- For $Pi(A,B)$ the argument is $a:A$ in $Gamma$, and $R=B[⟨pi,a[pi]⟩]$. Cutting into a lambda with body $b$ yields $b[s_(a)]$. The expansion is $lambda E(f[pi_(A)],q_(A)) ∼ f$, with all product data weakened into $Gamma . A$.
- For $P=Sigma(A,B)$ take $C$ on $Gamma . P$ and $d:C[m]$ on $Gamma . A . B$. Here $m=⟨pi pi,pair(x,y)⟩$ maps to $Gamma . P$. The head result is $C$. The principal cut against $pair(a,b)$ yields $d[⟨Idmap,a,b⟩]$.
- For $P=Id_(A)(a,b)$ take $C$ on $Theta=(Gamma,x:A,y:A,p:Id_(A)(x,y))$ and $d:C[r_(A)]$ on $Gamma . A$, where $r_(A)=(x,x,refl_(x))$ over $Gamma$. The result is $C[delta]$, with $delta=(a[pi],b[pi],q)$ over $Gamma$. At $a=b$ the principal cut against $refl_(a)$ yields $d[s_(a)]$, since $delta s_(refl_(a))=r_(A) s_(a)$ by components.

The term presentation uses the corresponding ordinary eliminators with the displayed motives and branches. To form the sequent quotient, impose that reindexing exchanges with formation and right rules, lifting the map at every binder. Impose $H_(D)[rho^(+P_(D))] ∼ H_(D[rho])$ and the stated principal and continuation equations. For sum induction, the branch is reindexed along the lifts through $A,B$, and pairing gives $rho^(+) m' = m rho^(+(A,B))$. For $J$ let $rho^(Theta)$ lift through the two endpoints and the identity type. Its equations are
$ rho^(Theta) r_(A[rho]) ∼ r_(A) rho^(+A), quad rho^(Theta) delta' ∼ delta rho^(+P). $
They follow from the last components $refl$ and $q$ and the two endpoint components. Thus both the motive and the diagonal branch have the required reindexed types. Formation and right-rule commuting equations establish this typing before the head equations are used. The exchanges can be generated on the elementary structural steps and then extended by composition. Together with the section law they imply $E_(D)(u)[rho] ∼ E_(D[rho])(u[rho])$.

The universe is one ambient Tarski type $cal(U)$ with $El$ and codes for $Pi, Sigma, Id$. Decoding each code judgmentally yields the corresponding type former on the decodings. Reindexing the second code of $Pi$ or $Sigma$ lifts across the first decoded type. A closed axiom $ua$ inhabits $Pi_(u:cal(U)) Pi_(v:cal(U)) isEquiv(idtoequiv_(u,v))$. For $f:A arrow B$ write $Fib(f,y)=Sigma_(x:A) Id_(B)(f(x),y)$, $isContr(X)=Sigma_(c:X)Pi_(x:X)Id_(X)(c,x)$, $isEquiv(f)=Pi_(y:B)isContr(Fib(f,y))$, and $Equiv(A,B)=Sigma_(f:A arrow B)isEquiv(f)$. The function $idtoequiv_(u,v):Id_(cal(U))(u,v) arrow Equiv(El(u),El(v))$ is $J$ with identity equivalence as diagonal branch. That equivalence uses the center $(y,refl_(y))$ in the fiber of the identity and $J$ to contract the fiber. The sequent axiom has the same type expressed using the derived eliminators, formed before adjoining the axiom. Weakening $ua$ uses the terminal map. The signature specifies no additional judgmental computation for $ua$. @hott-book

*Theorem.* The two syntax quotients are strictly isomorphic as CwFs with this structure. For proofs of a common sequent, the local proof congruence is exactly equality of their term images.
#cwfResult

*Proof.* Interpret structure by simultaneous tuples and $X[rho]$ by substitution. In $Gamma . P_(D)$, send $H_(D)$ to the target eliminator with data $F(D)[pi]$ on $q$. The two definitions are
#headTranslations
Applying the section $s_(F(u))$ sends this term to the target eliminator on $F(u)$ with data $F(D)$, since $pi s=Idmap$ and the two successive lifted substitutions on the bound parameters cancel. Hence the local principal cuts map to the three judgmental computations. Lifted substitution verifies the head exchanges, and the continuation expands to the stipulated substitution. The remaining generators map to tuple, abstraction, decoding, and congruence laws.

In reverse, interpret variables by projected last variables, tuples by pairing, and an eliminator by $E_(G(D))(G(u))$. The substitution lemma follows by interpreting a term in an arbitrary typed environment. Look up variables in that environment, lift at binders, and use the commuting equation for $E$ in the elimination cases. Interpret a tuple one component at a time, applying this lemma to its next type before pairing. Thus $G$ preserves typing, substitution and each target equation, including $J$ computation and decoding. Both directions interpret the closed type of $ua$ before interpreting the constant. Returning a head uses the lifted projection and its section.
#headRoundtrip
Continuations return by their cut expansion and substitutions by uniqueness of pairing. Ordinary term eliminators return by the section calculation above. The other cases are congruence on parameters. This proves both inverse identities. Applying $G$ to a judgmental equality and using the inverse identities gives reflection. The isomorphism preserves iterated identity types, their terms, and their endpoints at every finite depth. $square$

Restricting the rules and the corresponding induction cases gives strict isomorphisms for the product fragment and for the product–sum–identity fragment. Formation-only primitive families over an already formed parameter telescope can exhibit genuine dependence before the universe is added. Their only reindexing equations apply reindexing to each parameter, and their translation is immediate by congruence. The final signature above uses no additional primitive families.
