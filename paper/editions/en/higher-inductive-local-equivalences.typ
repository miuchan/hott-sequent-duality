#import "../../math/notation.typ": Fun

== Cover-local equivalences and Čech completion <hit-cover-local-repair>

Fix a small category $cal(C)$ of cubical presheaf bases, in a larger universe if needed, with compatible strict reindexing of the checked signature on its arrows. Choose single-map covers containing the identities and closed under composition and pullback in $cal(C)$. These may be the pointwise surjective uniform fibrations for which the reindexing is supplied. Use the Grothendieck topology in which a sieve covers if it contains a chosen cover. In particular all Čech terms of a cover are available in the site.

Let $cal(L)(B)=cal(A)_B[W_B^(-1)]$ be the localized algebra presheaf of @hit-cubical-derived-sections. For a strict map $f$ over $B$, set
$
  W_B^(upright("loc")) =
  { f : "there is a cover" v:T arrow B "with" v^*f in W_T }.
$

*Theorem.* There is a universal map from $cal(L)$ to a presheaf $cal(L)^(upright("sh"))$ of $(infinity,1)$-categories satisfying coherent Čech descent on these covers. Among original strict maps over $B$, exactly $W_B^(upright("loc"))$ becomes equivalences in $cal(L)^(upright("sh"))(B)$. This is the least enlargement forced by Čech descent on the original maps.

*Proof.* Use the complete Segal space presentation
$
  X_n(B)=Fun([n],cal(L)(B))^(upright("core")),
$
where the superscript means the maximal subgroupoid. Apply space-valued sheafification $a$ at every degree. The topology localization is left exact by Lurie's Proposition 6.2.2.7 and Corollary 6.2.1.6, so the Segal pullbacks remain pullbacks. To check completeness, use the object $T_0=X_2 times_(X_1) X_0$, where the two maps are the long edge of a triangle and the identity edge. The two short-edge projections to $X_1$ give two maps from $T_0$. Take their fibre product over $X_1$ to obtain $T arrow X_1$. Its image in $X_1$ is the subobject $E(X)$ of equivalence edges: the two triangles witness a left inverse and a right inverse in the homotopy category. The converse uses triangles for an inverse and the two identities. The fibre product records chosen triangle witnesses, while its image retains only their existence. This computation in presheaves of spaces is pointwise. @lurie-higher-topos @rezk

Sheafification preserves images. It preserves monomorphisms by left exactness and effective epimorphisms by taking Čech realizations, since it preserves finite limits and colimits. Thus $a E(X)$ is the sheaf image of $T(a X) arrow a X_1$. The degeneracy identifies $a X_0$ with this image by the original completeness. In the Segal space $a(X)(B)$, a point of this image is therefore path-connected in degree one to an identity, so it is an equivalence. Conversely, a pointwise equivalence has the two triangle witnesses, and hence belongs to the image. This proves completeness at each $B$, and the levelwise sheaves give $cal(L)^(upright("sh"))$. Mapping into any presheaf presented by complete Segal spaces that are sheaves degreewise factors through this construction, by the degreewise sheafification adjunction in simplicial objects. Satisfying this sheaf condition is equivalent to coherent Čech descent: the Čech nerve of a single-map cover of representables realizes the sieve it generates, and such sieves form a basis. @lurie-higher-topos

For a strict $f$ at $B$, let $S_f$ be the sieve of arrows $u:T arrow B$ for which $u^*f$ is in $W_T$. By saturation in @hit-cubical-derived-sections this is precisely the pullback of $E(X) arrow X_1$ along the point of $X_1$ on the representable $h_B$ classified by $f$. Applying $a$ preserves that pullback. The image of $f$ in $cal(L)^(upright("sh"))(B)$ is an equivalence exactly when the subsheaf $a S_f arrow a h_B$ is an isomorphism. Indeed, factoring its arrow point through the equivalence subobject is equivalent to a section of that monomorphism. By Lurie's Lemma 6.2.2.16 this is exactly the condition that $S_f$ be a covering sieve, or that $S_f$ contain a chosen cover. Every Čech-descent interpretation of $cal(L)$ inverts these original maps, since an equivalence in a Čech limit is detected in its local categories. The stack $cal(L)^(upright("sh"))$ itself inverts exactly these maps, proving the least-class assertion. $square$ @lurie-higher-topos

In a site containing the unsplit cover of @hit-algebra-cech-obstruction, $q$ belongs to $W_B^(upright("loc"))$ and is outside $W_B$. Thus coherent descent forces a change to the original class. The pointwise localization $cal(A)_B[(W_B^(upright("loc")))^(-1)]$ maps to $cal(L)^(upright("sh"))(B)$. The stack construction also glues local objects, arrows and higher coherences, so the pointwise inversion alone does not justify a Čech theorem. If a base-natural relative interpretation in the topos semantics of @hit-coherent-cech-descent sends the chosen covers to effective epimorphisms and respects their Čech diagrams, its factorization through $cal(L)^(upright("sh"))$ follows from this same universal property.
