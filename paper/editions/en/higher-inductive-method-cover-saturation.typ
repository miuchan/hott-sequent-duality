#let colim = math.op("colim", limits: true)

== Saturation of low-cofinality method covers <hit-method-cover-saturation>

Use the branching method blocks of @hit-branching-method-blocks, with common continuity bound $kappa$. Let $(I_lambda)$ be a small nonempty directed family of lower ideals covering $I$. The directedness here is ordinary directedness. Fix a starting ideal contained in every $I_lambda$, and let $cal(C)_0$ be its category of models. Write $U_lambda$ for restriction to it and $L_lambda$ for the corresponding free-extension left adjoint. Use the small colimits of the ideal categories given by the universal models under supplied diagrams. We describe a completion using only these local ideal categories.

*Theorem.* Compatible strict maps $X_lambda arrow X_mu|_(I_lambda)$ along the cover admit a universal map into a family obtained by restriction of one full model on $I$. That full model is obtained by $kappa$ rounds of carrier import and local free closure, as below. Starting with the local initial models, or their free extensions under a common supplied model, gives the intrinsic initial or free model on $I$. This construction applies at low cofinality, including when a required method table uses elements accumulated across the whole original cover.

=== One round of carrier import

For a family $X$ with these connecting maps, set
$
  C(X)=colim_lambda U_lambda X_lambda .
$
This colimit is in the common starting category, with its actual operations. Write $a_lambda$ for its cocone. In the category of the ideal $I_lambda$ take the pushout
$
  G(X)_lambda
    = X_lambda union_(L_lambda U_lambda X_lambda) L_lambda C(X).
$
The maps are the adjunction counit and the free image of $a_lambda$. The unit $i_lambda:X_lambda arrow G(X)_lambda$ keeps the supplied local model as a strict input. The other leg gives an underlying import $b_lambda:C(X) arrow U_lambda G(X)_lambda$. They satisfy
$
  b_lambda a_lambda = U_lambda i_lambda .
$
Thus the old operations and all designated face equations are respected, with exactly the identifications forced by the pushout. The local free model has its operations on actual arguments formed from the imported data.

If $lambda<=mu$, the old connecting map followed by the unit into $G(X)_mu$ and the import into $G(X)_mu$ agree on the shared carrier map from $X_lambda$. The pushout gives the required strict connecting map for $G(X)$, and it preserves the import. Uniqueness gives the composition equations. The same pushout argument makes the construction functorial in families.

For any full target, a compatible family of strict maps from $X$ gives one map from $C(X)$ to its starting data. This and the original local maps give a unique compatible family from $G(X)$. Conversely, a compatible extension of the original maps to $G(X)$ must send each import to the same map on $C(X)$: their images agree along the connecting maps, and the family is directed. On every old cocone leg it is forced by the unit equation, so it is the map just constructed. Thus one round has the asserted extension and uniqueness toward full targets.

=== Stabilization and gluing

Start with $X^0=X$, use $G$ at each successor, and take pointwise colimits in the local model categories at limits. The connecting maps at a limit use the universal maps from the earlier stages into the corresponding restricted target colimit. Their equations follow on all colimit legs. In particular, this step only requires the local colimits to exist. At the final $kappa$ stage the local restrictions to the starting category create the colimits, since the ordinal of earlier rounds is $kappa$-filtered.

Write $C^xi=C(X^xi)$, and use $a^xi_lambda,b^xi_lambda$ for the cocone and import at round $xi$. The shared imports give an identity of maps out of $C^xi$:
$
  a^(xi+1)_lambda b^xi_lambda = C(i^xi).
$
Indeed, the left side is independent of $lambda$ by the connecting maps of the new family. On the old cocone leg at each $mu$ it is the next cocone applied to the local unit, by the unit equation. This proves the identity. The imports are compatible with further rounds: for $xi<eta$, carry an import through the carrier of $X^eta_lambda$ and then its unit. Applying $b^eta_lambda a^eta_lambda=U_lambda i^eta_lambda$ and the displayed identity shows that this equals importing the image of $C^xi$ in $C^eta$ directly.

The colimit of the $C^xi$ for $xi<kappa$ is $C(X^kappa)$, since the two colimits commute and the local restrictions compute the final filtered colimit. The compatible imports give a map from that common object to every final local carrier. It is inverse to the final cocone leg. On each earlier local carrier one composite is the identity by the unit equation. On each $C^xi$ the other composite is the identity into the colimit by the displayed identity. These legs detect both equations. Consequently every final connecting map is an isomorphism on the common carrier data. It is a strict isomorphism on the local methods as well: induct on their declared dependencies, using that the arities and prescribed values take earlier isomorphisms to isomorphisms. Transport to the common carrier using these actual isomorphisms. The local methods now agree exactly on their overlaps, so they glue to one full model by @hit-branching-method-blocks.

The extension property of each round, and the limit universal properties, give precisely the maps from the starting family into any full target. For local initial models the starting compatible maps are unique. For local free models under a common prescribed model they are unique among maps under that model. Thus the glued result is the intrinsic initial or free model. The construction performs the additional method closure on each actual ideal before gluing. The comparison for normalized replacements of @hit-branching-method-blocks applies to this final model. $square$

=== A countable table after carrier union

At terminal base use one carrier sort. Include a countable table method $sigma$ in every ideal of a directed cover, together with finitely many independent point declarations $a_n$ in each stage. In the common starting category retain the chosen carrier compositions and leave $sigma$ to the ideals. The underlying starting-category colimit of the local initial models maps to the constant presheaf of finite subsets of the natural numbers. To see this, each local model maps to the subsets of its own finite list of point labels with $sigma$ interpreted by union, and then to finite subsets after restricting to the starting category. These maps agree on the connecting maps: their composites into the full powerset model are strict on each local ideal and therefore agree by initiality. The finite-subset inclusions are monic. The chosen carrier compositions in these constant presheaves retain the cap.

In the full model interpret the $a_n$ by their singletons and $sigma$ by union in the full powerset. The output of $sigma$ on the entire table of point labels then maps to the set of all natural numbers. It cannot be in the image of the first carrier colimit, which maps through finite subsets. In the first import round each local model receiving the common carrier has the entire table of imported points, and its own $sigma$ gives a value on that table. The later compatibility equations give the value in the glued model. This isolates a missing method application even when the first carrier colimit already has all the common starting operations.
