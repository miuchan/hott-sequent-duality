#import "../../math/notation.typ": Idmap, Map

== Coherence of a unary word law <hit-unary-coherence-obstruction>

Consider the strict law $s^2=Idmap_X$ for one recursive unary operation. A proposed relaxation in test spaces specifies a self-map $s:X arrow X$ and a path $h:s^2 => Idmap_X$ in $Map(X,X)$. A homotopy coherent action of the cyclic group $C_2$ supplies such a path as the image of the pair of nonidentity elements. It also forces the two paths from $s^3$ to $s$ to agree up to homotopy relative to their endpoints:
$ s h = h s. $
Here and in the following calculation, equality of paths means equality in the fundamental groupoid of the mapping space. Indeed, the triple of nonidentity elements is a 3-simplex in the nerve of the one-object category $B C_2$. In the homotopy coherent nerve, the mapping object from its first vertex to its last is the square of subsets of its two interior vertices. Its boundary compares the two reductions of $s^3$. The edges from the two degenerate faces are constant, and the other edges apply $h$ before or after $s$. The square gives the stated homotopy. This uses the coherent nerve of a category enriched in Kan complexes as in Lurie's Definitions 1.1.5.1 and 1.1.5.5. @lurie-higher-topos

*Proposition.* The specified path of a raw involution can violate this equation, and the violation survives changing the carrier by an equivalence compatible with that path.

*Proof.* For invariance, work in the 2-category obtained by taking the fundamental groupoids of mapping spaces in a Kan-enriched model of spaces. Let $u:X arrow X'$ be an equivalence and $alpha:u s => s' u$ an invertible 2-cell. Put $alpha_n:u s^n => s'^n u$ for the iterated application of $alpha$. Compatibility with the specified paths is the exact 2-cell equation $u h=(h' u) compose alpha_2$. By interchange,
$
  alpha compose u(h s) &= (h' s' u) compose alpha_3, \
  alpha compose u(s h) &= (s' h' u) compose alpha_3.
$
For the first equality, expand $u h s$ by compatibility on the first two copies of $s$, and then move $alpha$ past $h'$. For the second, move $alpha$ past $h$ and then apply compatibility on the last two copies. The two decompositions of $alpha_3$ agree by interchange. Cancelling $alpha$, $alpha_3$ and postcomposition by $u$ proves invariance in both directions.

For the example take the complex unit circle, with $s(z)=bar(z)$ and $h_t(z)=exp(2 pi upright("i") t) z$ for $0 <= t <= 1$. The equality $s^2=Idmap_X$ holds as maps, so this rotation loop is a legal specified path. Evaluating $s h$ and $h s$ at $z=1$ yields loops of winding numbers $-1$ and $1$. A homotopy of the paths fixing their endpoints would give a based homotopy of these loops, which is impossible. $square$

A strict involution supplies the constant path, so the example cannot arise from a strict involution by a carrier equivalence respecting the specified path. The same obstruction excludes it from the data extracted from a homotopy coherent $C_2$-action. Thus adjoining a single path for the word law admits extra data. For the coherent comparison the domain remains the nerve of $B C_2$, including its higher simplices.
