#import "../../math/notation.typ": Map
#let colim = math.op("colim", limits: true)

== Limit stages of recursive test models <hit-recursive-test-towers>

Use the well-ordered signature of @hit-recursive-test-models. For a prefix of length $beta$, write $cal(L)_beta$ for its test algebra localization, $U_beta$ for its forgetful functor to the fixed family category $cal(V)=cal(S)^S$ of spaces, and $F_beta$ for the left adjoint. For $beta <= gamma$, write $R_(gamma,beta)$ for restriction.

*Theorem.* At a nonzero small limit ordinal $lambda$, the canonical restriction
$
  J:cal(L)_lambda arrow lim_(beta<lambda) cal(L)_beta
$
is an equivalence over $cal(V)$. Together with @hit-coherent-recursive-boundaries, this describes the test models by the successive coherent cell extensions, taking limits at limit stages.

*Proof.* Test weak equivalences of cubical presheaves are closed under filtered colimits. They are detected by the nerves of the categories of elements. In each simplicial degree such a nerve records a finite chain of cube maps and a presheaf element, so its formation commutes with filtered colimits. Simplicial weak homotopy equivalences are closed under filtered colimits, for example by the finite-simplex construction of the Kan replacement $upright("Ex")^infinity$ and the finite tests for homotopy groups. Thus ordinary filtered colimits in test carriers compute their derived colimits, by projective replacement as in @hit-finitary-tree-monad. The raw forgetful functors compute filtered colimits on the carriers, and their localized versions preserve them by the same replacement calculation. Restrictions therefore preserve these colimits by detection on the carriers. They also preserve geometric realizations, by the analogous detection argument using @hit-recursive-test-models. Both colimits in the limit category $cal(L)=lim_(beta<lambda) cal(L)_beta$ are consequently computed at its stages. Its forgetful functor $U$ to $cal(V)$ is conservative and preserves geometric realizations: each $U_beta$ has these properties and identifies the restricted carriers with the common carrier.

For a family $V$ in $cal(V)$, define a free candidate $F V$ in $cal(L)$ by setting
$
  (F V)_beta = colim_(beta <= gamma < lambda) R_(gamma,beta) F_gamma(V).
$
The transition map comes from the free term inclusion at $gamma$ into the later prefix. It sends each formal generator to the same labelled leaf. These maps are natural and compose already on the raw free algebras, and their localization is the coherent system used in the formula. Restriction preserves the indicated filtered colimits and passing to a later tail is cofinal, so the formula defines an object of the limit, functorial in $V$.

For $D$ in $cal(L)$, the mapping space from $F V$ to $D$ is the limit of
$
  Map_(cal(L)_beta)(R_(gamma,beta) F_gamma(V),D_beta)
$
over pairs $beta <= gamma < lambda$ with arrows toward componentwise smaller indices. To see the iterated-limit formula, project the pair category to the first index. In the comma category for the right Kan extension at $beta$, an object $(beta',gamma')$ has $beta' <= beta$; sending it to $(beta,max(beta,gamma'))$ is right adjoint to the inclusion of the fibre over $beta$. That fibre is therefore coinitial for the limit, giving the needed inner tail limit. The diagonal $delta mapsto (delta,delta)$ is also coinitial, since its comma category over $(beta,gamma)$ is the opposite tail $delta >= gamma$, with terminal object $gamma$. On the diagonal the free adjunction identifies the mapping spaces with $Map_(cal(V))(V,U D)$. The transitions are those of this same mapping space, because the free term inclusions preserve the labelled leaf that defines the free unit, and the limit data identify the carriers of $D$. This proves the adjunction $F ⊣ U$. Barr–Beck applies to $U$ by the realization and detection properties above. @lurie-higher-algebra

The inclusions of prefix terms into full terms give $F V arrow J F_lambda(V)$. On carriers this is the equivalence from the filtered union of the prefixes to the full free term presheaf. Every finite term uses declarations below some stage, even with nonlinear boundary substitution. No later rule identifies two old normal forms: at each cube it eliminates only a label of its own declaration by earlier data, and the retained labels still give the free signature. Ordinary filtered colimits of carriers compute the derived colimit, so conservativity proves the claimed free comparison. It is compatible with the free units by the same labelled-leaf formula. In particular the comparison on maps from a free source to any algebra in the image of $J$ identifies, under the two free adjunctions, with the identity on the common carrier mapping space.

Finally $J$ preserves geometric realizations stagewise. In either monadic category every algebra is the realization of its simplicial free bar resolution. After forgetting, the augmented resolution has the extra degeneracy from the free unit, so its realization is the original carrier; the conservative forgetful functor preserves realizations. Comparing mapping spaces out of this resolution proves full faithfulness of $J$ from the free-source calculation. Every free object of $cal(L)$ lies in its image, and a simplicial diagram through the full essential image can be lifted along a fully faithful functor. The same bar resolution in $cal(L)$ and preservation of its realization then give essential surjectivity. $square$
