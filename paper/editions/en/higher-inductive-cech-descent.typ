#import "../../math/notation.typ": Fun, Idmap, Map

#let Alg = math.op("Alg")

== Coherent descent over a Čech nerve <hit-coherent-cech-descent>

The strict identifications in @hit-effective-descent are data in a category of presheaf algebras. The homotopy-coherent algebras of @hit-infinity-models admit descent with all levels of coherence. For the cubical carrier localizations, there is a distinction between first descending with the strict data and comparing a limit of already localized categories.

=== Descent in the topos semantics

Let $cal(E)$ be a Grothendieck $(infinity,1)$-topos and let $Xi$ be a well-formed Kaposi–Kovács signature over external parameters in $cal(E)_B$. Use the unbounded family semantics of @hit-infinity-models. For a map $T arrow B$, write $Xi_T$ for its pullback. For an effective epimorphism $v:B' arrow B$, write $B^[n]$ for the $(n+1)$-fold product of $B'$ over $B$. With the projection and repetition maps these form its Čech nerve.

*Theorem.* The canonical comparison is an equivalence of $(infinity,1)$-categories,
$
  Alg_Xi(B) ≃ lim_([n] in Delta) Alg_(Xi_(B^[n]))(B^[n]).
$
It preserves the prefix projections. It identifies the derived section space of a displayed algebra map with the totalization of its local section spaces. In particular this holds for the homotopy-initial algebra and its section points. The algebra comparison also holds for any small colimit diagram of external parameter objects with colimit $B$, using the limit over its opposite indexing category.

*Proof.* For an accumulated external context $C arrow B$ in a declaration, its restriction at $B^[n]$ is $C_n=C times_B B^[n]$. Colimits in the topos are universal, so $C$ is the colimit of the simplicial diagram of the $C_n$. Lurie's Theorem 6.1.3.9 and Proposition 6.1.3.10 say that the contravariant slice functor takes such colimits to limits. The limits in presentable categories with left adjoints are computed in $(infinity,1)$-categories by Proposition 5.5.3.13. Thus
$
  cal(E)_C ≃ lim_([n] in Delta) cal(E)_(C_n).
$
This argument works for the restriction of any small colimit diagram of bases. @lurie-higher-topos

Proceed through the signature. The empty prefix has the terminal algebra category. For the next declaration, its algebra category is the pullback of the prefix category and an extension diagram category over the diagram category of its boundary data, as in @hit-infinity-models. The latter two categories are built from the slices by diagram shapes, pullbacks fixing the identity in a section diagram, or restriction to an equivalence edge in a code identification. Forming diagram categories $Fun(K,-)$ preserves limits. For the restriction to equivalence edges, the slice comparison detects equivalences on all its components, since equivalences in a limit of categories are detected by the projections. Thus both diagram categories obey descent. The boundary functor is compatible with all reindexings: code application and small identity use pullbacks, fixed external products use Beck–Chevalley, and the path eliminations use the relative contractions in the slice interpretation. Accordingly its local functors are its components at the covering levels. Taking the totalization commutes with the pullback of categories, which proves the comparison at the new declaration from the one for the prefix. This also proves compatibility with forgetting to any prefix.

In a limit of categories the mapping space between two given objects is the limit of the corresponding mapping spaces, including the transition maps of their descent data. This follows by taking the fibre of the arrow category at those endpoints, since $Fun([1],-)$ and fibres preserve limits. For a displayed map $p:E arrow A$, apply this to $Map(A,E)$ and $Map(A,A)$ and take the homotopy fibre of composition with $p$ at $Idmap_A$. The resulting totalization retains the commuting triangles and their higher coherences. For the initial algebra, the pullbacks at all levels remain initial by @hit-infinity-models, and strict section substitution, wherever a representative is used at an input, is composition with that input. Composition and identity commute with the comparison, so the evaluation of the section is the descended evaluation. $square$ @kaposi-kovacs-hiits

=== The cubical comparison and its scope

Suppose a map $v:B' arrow B$ in the cubical setting admits a section $s$ as a map of cubical presheaves. Suppose also that the signature has compatible checked reindexings along the augmented Čech diagram and along the splitting maps. In degree $n$, prepend $s(b)$ to a tuple of lifts of $b$ to give the extra degeneracy. It satisfies the splitting identities with deletion and repetition, by $v s=Idmap_B$. The augmented Čech diagram is therefore split. A split augmented simplicial diagram is an absolute colimit diagram, by Lurie's Lemma 6.1.3.16. Its image under the contravariant functor of localized cubical algebra categories is a limit diagram. This proves the coherent Čech comparison for these algebras on split covers. The coherent section-space comparison follows by taking fibres of mapping spaces as above. Without an identification of local initial models with the pulled-back global one, the local section spaces in this statement are over the pullback of the actual target of $p$. @lurie-higher-topos

The corresponding comparison on all localized cubical carriers can fail for an unsplit pointwise surjective uniform fibration. Use the carrier map $q:X arrow B$ of @hit-derived-descent. This map is outside $V_B$, and the ordinary carrier homotopy quotient detects that it is still outside the equivalences of $cal(P)_B[V_B^(-1)]$. Each Čech term projects to $B'$, where $v^*q$ is already a carrier homotopy equivalence. Pullback preserves the interval homotopies, so the image of $q$ is an equivalence in every degree of the totalization. Consequently the comparison on carriers fails to reflect equivalences. This is a carrier example. It exhibits the need to check the weak equivalences when passing from the localization with descent data of @hit-derived-descent to a Čech limit of ordinary localizations.
