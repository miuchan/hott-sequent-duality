#import "../../math/notation.typ": Idmap

== A derived section with no identity-leg roof <hit-section-roof-example>

Work over the terminal parameter with the one-sort signature having one point and no prescribed boundaries. Let $A$ be its terminal one-point algebra. Take the cubical carrier $E(K)=2^(V(K))$ of vertex bit labels, with restriction by precomposition on vertices, and take its declared point to have constant zero labels. As in @hit-recursive-section-obstruction, equip it with chosen composition that reads the upper-side bit at vertices where the exterior face is full and complements the cap bit at the other vertices. This formula is uniform under cube maps and satisfies the exact full-side equation. Thus $p:E arrow A$ is a matching fibration, since with one sort its matching map is the ordinary projection to the one-point carrier.

On the underlying carrier the zero point is an inverse up to homotopy. At a generalized cube with labels $x$ and interval expression $r$, take the label at a vertex $v$ to be $x(v)$ when $r(v)=0$, and zero when $r(v)=1$. This commutes with restrictions by vertex precomposition. The endpoint maps are the identity and the constant zero map. Hence $p$ is also a carrier weak equivalence and is an acyclic matching fibration.

There is no strict section $s:A arrow E$. Preservation of the point requires $s(*)$ at the terminal cube to have label zero. The empty-side composition in $A$ returns $*$, whereas the same composition in $E$ at the cap $s(*)$ returns label one. Preservation of this defined application would identify zero and one.

Nevertheless there is a section roof over $A$,
$ A arrow.l^p E arrow^Idmap_E E, $
because its left leg is an acyclic matching fibration and its right leg satisfies $p Idmap_E=p$. It represents a derived section after inversion of the left leg. In the category of such roofs it is terminal. For a roof with middle object $U$ and right leg $u:U arrow E$, a morphism to this roof must have middle map $u$. This map commutes with the left legs by the section-roof condition, and is a weak equivalence by two-out-of-three. An identity-leg roof would be an actual strict section, which the empty-side equation rules out. Thus the cocycle description retains essential roofs even in this elementary signature.
