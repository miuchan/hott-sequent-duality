#import "../../math/notation.typ": Path, kan
#import "../../math/formulas.typ": cubicalBoundaryPeak, cubicalEmptyFaceSequence

= Global reduction and local judgments <cubical-directed-reduction>

The equality in @cubical-calculus is a congruence of typed expressions. To ask about directed reduction, fix a relation on raw terms equipped with Church annotations. Work up to renaming of bound variables, with dimensions and faces compared in their relative algebras. Take the compatible closure of the displayed constructor, endpoint, system, Kan and principal computation contractions. Compatibility allows a step under a binder or in any branch of a system, in its restricted context. Use judgmental equality to type a term or to validate a rule premise. A conversion of terms is a step only when it is one of the directed computation rules. In particular, locality is a typing and equality rule. This is the raw reduction considered in the following propositions. @cchm

== A peak on a nonzero face

*Proposition.* Raw reduction is not confluent, even at a judgment whose face is nonzero. The counterexample also applies if the usual contracting $eta$ steps are added.

*Proof.* Take $x,y:bb(N)$ and $p:Path^(k)(bb(N), x, y)$, extend the context by $i$, and restrict to $(i=0) or (i=1)$. Call the resulting context $Gamma$. Both summands are proper and their intersection is the zero face. The following two terms have type $bb(N)$ in $Gamma$.
#cubicalBoundaryPeak

The branches of $u$ agree on their intersection by empty-cover locality. On the first face both terms equal $x$ by the system and path endpoint rules. On the second both equal $y$. Locality therefore gives $u equiv v$ in $Gamma$. The constant path abstraction with body $u$, weakened into $Gamma . k$, can use $v$ for both endpoints by conversion. The endpoint in the application head is part of its type data. Its cut against this abstraction at $0$ can contract by $beta$ to $u$, or by the endpoint rule to $v$. These are exactly the two steps shown above.

Neither branch face is full in $Gamma$, so the system has no branch contraction. Its payloads are variables. The principal path in $v$ is a variable and $i$ is equal to neither endpoint in $Gamma$, since the two restricted faces give different endpoint values. Hence $v$ has neither a $beta$ nor an endpoint step. Both terms are irreducible for the stated rules and are distinct as annotated raw terms. The parallel steps to $u$ and $v$ have no common reduct. $square$

The same peak can occur under a partial side in a context with no outer face restriction. Use a type variable $A:cal(U)$ instead of $bb(N)$ and let $psi=(i=0) or (i=1)$. In the context restricted to $psi$, define $u,v,q$ as above, with $v=p(i)$ also defined in the unrestricted context. For a fresh dimension $j$, consider $kan^(j) A[psi mapsto q(0)]v$. The start and side agree on $psi$, as required. The two steps in the side give compositions with $u$ and $v$ respectively as their side. At the outer context $psi$ is not full, and $A$ is a variable, so neither the full-face rule nor a type-specific composition rule applies. Inside the side both terms are still irreducible by the preceding argument. Consequently the two compositions are distinct irreducible terms.

*Consequence for a repair.* Suppose a sound typed relation retains the path $beta$ and endpoint steps for every choice of judgmentally equal annotations. Its confluence on terms at a fixed type is equivalent to joinability of every pair $u equiv v$ at that type. For the forward implication use the same constant path with body $u$ and declared endpoints $v,v$ at type $A$. The two steps at $0$ give $u$ and $v$. For the reverse implication, the two descendants of any term are judgmentally equal by soundness, so the assumed joinability applies. With strong normalization, this criterion would make the normal forms a complete invariant of judgmental equality. In particular, inspecting only syntactic overlaps of principal cuts cannot supply this confluence result.

Treating endpoint equations as symmetric rules for matching can also destroy termination of a quotient reduction. Suppose structural equality identifies an annotated endpoint application with its declared endpoint, and a function $beta$ step $b arrow a$ remains nontrivial in the quotient. Form the constant path $r=⟨k⟩b$ at endpoints $a,a$ by conversion. The endpoint equation identifies $r(0)$ with $a$. If matching modulo that equation also permits the path $beta$ rule at $r(0)$, the class of $a$ steps to the class of $b$, which steps back by the function $beta$ rule. Thus the repaired rule must control matching or representatives, even on a consistent context.

== An infinite sequence on the zero face

*Proposition.* Raw compatible reduction is not strongly normalizing. The failure already uses function $beta$, with no $eta$ expansion.

*Proof.* In $Gamma . 0$ the empty cover types every scoped expression at a well-formed type. In the following terms all applications have the annotated principal type $bb(N) arrow bb(N)$. Thus the variable used as a function in the body of $M$ and each copy of $M$ used as an argument can be given the required type in this context.
#cubicalEmptyFaceSequence

Substituting $M$ for $x$ in the body of $M$ gives $t_0 arrow t_1$. For each $n$, use this same contraction in the rightmost copy of $t_0$ inside $t_n$. The result is $t_(n+1)$. Every term has type $bb(N)$ under the zero face and the sizes strictly increase. The sequence also occurs in the zero-face branch of the system with branches $1 mapsto 0$ and $0 mapsto t_0$, which has type $bb(N)$ in $Gamma$. Compatibility on the overlap holds by empty-cover locality. Reducing within that branch gives the same infinite sequence even when the surrounding face is nonzero. $square$ @cchm

== Resolving a system on the components of a face

There is a finite way to discharge the choice of a system branch for a fixed mask. Write the context mask as its irredundant disjunction of consistent endpoint conjunctions. Regard each conjunction $c$ as a restricted context. If the faces $phi_1,dots,phi_m$ cover the mask, some $phi_j$ is full on $c$. Indeed, substitute the endpoints prescribed by $c$. The disjunction of the resulting $phi_j$ is top in the remaining free face lattice. In disjunctive normal form, top has an empty conjunction, which must come from at least one disjunct. If two branches are full there, their restrictions agree by the overlap premise. Consequently traversing outer system nodes on $c$ terminates by decrease of the tree depth and yields a leaf independent up to judgmental equality of the choices along a cover. To check independence, each selected leaf is equal on $c$ to its parent by the full-face system equation. Refine the mask by applying the same argument to each new conjunction. The selected leaf still denotes the restriction of the original term, so a change of cover preserves its judgmental class on the refinement.

In the peak above, the componentwise leaves of $u$ are $x,y$. The restrictions of $v$ compute to the same pair by the endpoint steps. The zero mask has no components and can be represented by an empty family without visiting a branch. This resolves the two specific obstructions at the level of local presentations. A global directed calculus still requires a typed representation of these families under all constructors and substitutions and a termination proof for their interactions with computation. Sterling and Angiuli's reduction-free theorem for Cartesian cubical type theory uses stabilized neutrals to handle related changes of reducibility under dimension substitution. @sterling-angiuli

#include "cubical-faces.typ"
#include "cubical-dependent-descent.typ"
#include "cubical-dimension-substitution.typ"
#include "cubical-kan.typ"
#include "cubical-kan-decomposition.typ"
#include "cubical-guard-comparison.typ"
#include "cubical-type-skeletons.typ"
#include "cubical-type-inversion.typ"
#include "cubical-computable-instances.typ"
#include "cubical-witnesses.typ"
#include "cubical-renaming-gluing.typ"
#include "cubical-realignment.typ"
#include "cubical-glue-witnesses.typ"
#include "cubical-residuals.typ"
#include "cubical-nat-witnesses.typ"
#include "cubical-natural-rank.typ"
#include "cubical-reflection.typ"
#include "cubical-neutral-codes.typ"
#include "cubical-witness-smallness.typ"
#include "cubical-ranked-dispatch.typ"
#include "cubical-structural-conversion.typ"
#include "cubical-dependent-composition-frames.typ"
#include "cubical-coherent-cast-composition.typ"
#include "cubical-composition-classifier.typ"
#include "cubical-finite-witnesses.typ"
#include "cubical-opaque-composition.typ"
#include "cubical-readback.typ"
#include "cubical-universe-free-normalization.typ"
#include "cubical-predicative-displays.typ"
#include "cubical-effective-interpreter.typ"
#include "cubical-shell-totality.typ"
#include "cubical-russell-normalization.typ"
#include "cubical-universe-endpoint-overlap.typ"
#include "cubical-universe-line-comparison.typ"
#include "cubical-canonical-display-rigidity.typ"

#include "cubical-universe-system-descent.typ"
#include "cubical-eliminator-comparison.typ"
#include "cubical-derivation-coherence.typ"
#include "cubical-normal-codes.typ"
#include "cubical-ready-certificates.typ"
#include "cubical-scheduled-fields.typ"
#include "cubical-checked-kan-judgements.typ"
#include "cubical-recursive-dependent-cuts.typ"
#include "cubical-boundary-normalization.typ"
#include "cubical-masked-wall-compilation.typ"
#include "cubical-recursive-local-systems.typ"
#include "cubical-open-system-cuts.typ"
#include "cubical-value-selected-families.typ"
#include "cubical-open-nat-reduction.typ"
#include "cubical-higher-recursion.typ"
#include "cubical-certified-path-computation.typ"
#include "cubical-ground-constructors.typ"
#include "cubical-open-circle-records.typ"
#include "cubical-glue-equivalence-data.typ"
#include "cubical-open-circle-functions.typ"
#include "cubical-type-checking.typ"
#include "cubical-mixed-confluence.typ"
#include "cubical-first-order-conversion.typ"
#include "cubical-dependent-vector-checking.typ"
#include "cubical-mixed-path-systems.typ"
#include "cubical-local-path-cuts.typ"
#include "cubical-checked-kan.typ"
#include "cubical-nat-product-kan.typ"
#include "cubical-glue-circle-kernels.typ"
#include "cubical-line-equivalence.typ"
#include "cubical-coded-glue.typ"
#include "cubical-glue-sections.typ"
#include "cubical-presheaf-kan.typ"
#include "cubical-cchm-glue.typ"
#include "cubical-glue-base-change.typ"
#include "cubical-representable-russell.typ"
#include "cubical-russell-decoding.typ"
#include "cubical-universe-fibrancy.typ"
#include "cubical-unglue-and-paths.typ"
#include "cubical-univalence-comparisons.typ"
#include "cubical-relative-equivalence.typ"
#include "cubical-guarded-circle-reduction.typ"
#include "cubical-hereditary-circle.typ"
#include "cubical-dependent-contextual-normalization.typ"
#include "cubical-chart-replication.typ"
#include "cubical-local-dependent-observation.typ"
#include "cubical-observation-normalization.typ"

#include "cubical-observation-towers.typ"
