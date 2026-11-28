== A transported cap can change the initial carrier <hit-cap-transport-failure>

Use the double cover $g:Gamma' arrow Gamma$ of @hit-boundary-reindexing-obstruction and its natural loop $ell_gamma$ starting and ending at $gamma$. Write $E$ for this cover considered as an old external family over $Gamma$. The two values $z$ of $E$ at the terminal cube are exchanged by lifting $ell_gamma$.

Consider the checked signature with trivial result index, a point $a_z$ for every external input $z:E(gamma)$, and a line $c_z(r)$ with faces
$
  c_z(0)=a_z,
  quad c_z(1)=T_(ell_gamma)(a_z).
$
Here $T_l(x)$ is the empty-side composite along $l$ from $x$, using the composition of the algebra under consideration. Both right-hand sides use only the earlier point constructor and a permitted composition. The two declared faces are disjoint. Let $H$ be the initial full algebra.

Over $Gamma'$ pull back the external arity $E$. At a parameter $b$ above $gamma$ let $l_b$ be the terminal lift of $ell_gamma$ ending at $b$. Retain the same point arity and lower face of $c_z$, and prescribe its upper face by
$
  T_(l_b)(T_(bar(l_b))(a_z)),
$
where $bar(l_b)$ reverses the line. This is a checked signature with cap transport as in @hit-boundary-deformation. The cap is first moved from $b$ to $l_b(0)$, so the forward composition has the specified result parameter $b$. Write $H'$ for its initial algebra.

*Proposition.* The fibrant carriers $H'$ and $g^* H$ are not homotopy equivalent over $Gamma'$. There is a strict comparison from $H'$ to $g^* H$ equipped with the corrected, transported-cap line constructors.

*Proof.* For any full algebra and any parameter line $p$, a chosen filler of its empty-side transport from $a_z$ and the line of point constructors $a_(z(i))$ along the lifted arity line $z(i)$ have the same lower value. Add both as sides on the two endpoints of a fresh dimension and compose along $p$. The two full-side equations give a fibrewise path at the terminal parameter between the transported point and $a_(z(1))$. In $H$, apply this to the loop $ell_gamma$. The line $c_z$ and the comparison path connect $a_z$ to the other point at the terminal cube.

To see that these points generate the only component at that cube, let $C subset.eq H$ contain a cube when each of its vertices, in the fibre at its own parameter, is connected by a path zigzag to one of the points. Restrictions preserve this property. At vertices any dimension expression evaluates to $0$ or $1$, so the point and line constructors land in $C$ by their boundary equations and by the path comparison just proved. For composition, restrict the box to a vertex. A full side supplies its upper value directly. For an empty side use the cap's path zigzag to a point. Applying the same empty-side composition to the varying cap transports this zigzag to the upper fibre, by uniformity. The transport of the point is connected to a point there by the comparison using the lift of the actual base line $p$. This proves closure at every vertex, including when the original box has nonempty partial side. Hence $C$ is a full subalgebra. Initiality gives a strict map $H arrow C$ whose composite with the inclusion is the identity. Thus every vertex belongs to $C$, and the fibre of $g^*H$ at either lift of the terminal vertex is connected.

The arity pulled back to $Gamma'$ is the trivial two-sheet family. On any cube, two representatives above the same $Gamma$ value differ by a simultaneous integer shift, and its parity records their relative sheet, naturally under restriction. Construct an algebra of the transported-cap signature on the constant two-element fibre over $Gamma'$. Use the relative sheet for $a_z$. Composition keeps the cap's bit, since a side along a line in a constant fibre has the same bit at both endpoints and agrees with the cap at the lower end. In particular both transports in the new upper face are identity operations on bits. Use the constant line at the sheet bit for $c_z$. The strict map from $H'$ to this algebra separates the two points in each vertex fibre. A path in that fibre would map to a path in a constant two-element set, which has no paths between distinct points. Thus the fibre of $H'$ is disconnected, precluding an equivalence over $Gamma'$.

For the comparison, keep the points and composition on $g^*H$. Along $l_b$, reverse the backward filler from $a_z$ to the transported cap and take the forward filler from that same cap. Their common lower value permits the two-side composition along $l_b$ used above. Its result is a line from $a_z$ to the new upper boundary. Take it as the corrected $c_z$, rather than assuming the original line constructor satisfies the changed equation. This gives a full algebra of the new signature and its strict comparison by initiality. $square$

Relative extensions of terminal lift choices ensure independence of those choices for this repair. There is a different repair preserving the carrier up to homotopy. The earlier point constructors along the lifted old arity line give the composition-free reference $w(i)=a_(z(i))$ of @hit-boundary-deformation. Its upper endpoint labels the other sheet. Reindexing that endpoint retains the original boundary's monodromy and hence preserves the carrier up to homotopy; a line followed by its reverse has the component calculation above.
