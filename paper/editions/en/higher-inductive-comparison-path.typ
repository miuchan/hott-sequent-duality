#import "../../math/notation.typ": fill, kan

== Evaluation and composition after parameter change <hit-parameter-comparison-path>

The dependent-product construction in @hit-homotopy-change gives an adjunction on constructor maps. Evaluation is generally unable to preserve a freely chosen composition strictly, as in @hit-presheaf-base-change. It nonetheless admits a path comparing the two composition results, obtained by comparing the parameter lifts before doing the composition. @cchm

Let both maps $v:B' arrow B$ and $E arrow B'$ be equipped with uniform composition. For a line $b(i)$ in $B$, write $A(i)$ for the fibre of $v$ over it. The family in the dependent product $Pi_v E$ along that line has value $Pi_(x:A(i)) E(x)$. Fix a lifted line $l(i):A(i)$ and a box in this family with extent $psi$, side $u(i)$ and start $a_0$. Evaluation of the inputs along $l$ gives one composite in $E(l(1))$. Evaluation of the product composite at $z=l(1)$ gives another. The latter composite uses the backward filler $l_b(i)$ with terminal value $z$, in place of $l(i)$.

*Proposition.* The two evaluation results are connected by a path in $E(z)$ that is constant on $psi$. The construction is natural under mixed reindexing of the base data. More generally compatible partial parameter lifts on an original CCHM face, or a finite system on such faces, with a globally given common terminal value $z$, can be extended to lifts with that same terminal value. Evaluated compositions then extend the corresponding family of upper results.

*Proof.* To compare $l$ with $l_b$, use a fresh dimension $j$. Reverse the line $A(i)$, so its start has type $A(1)$. Give the reversed box the cap $z$ and the two sides $l(1-i)$ on $(j=0)$ and $l_b(1-i)$ on $(j=1)$. They agree with the cap, and the two side faces are disjoint. Fill that box in the reversed line and reverse the filled dimension back. The resulting family $h(i,j)$ has $h(i,0)=l(i)$ and $h(i,1)=l_b(i)$ judgmentally, and $h(1,j)=z$. This uses the cap and side equations of the CCHM filler. The same proof, using an arbitrary compatible partial family as the side, gives the asserted extension of lifts. @cchm

For each $j$ form the term
$ w(j)=kan^(i) E(h(i,j))[psi mapsto u(i)(h(i,j))] (a_0(h(0,j))). $
The side and cap agree on $psi$ by the original product box condition evaluated at the same argument. Because $h(1,j)=z$, the result always lies in $E(z)$. Its two endpoint terms are the evaluated box over $l$ and the product formula at $z$, respectively. On $psi$, full-side computation gives the constant term $u(1)(z)$. For a partial family of lifts the same formula recovers the corresponding composites by their restriction laws. Reversal, filler, evaluation and composition all reindex with their stated binders, giving the claimed naturality. $square$

=== Correcting a constructor on its prescribed boundary

*Proposition.* Suppose the preliminary value $c_0$ of a constructor is natural in its arity data. Let $b$ be its required boundary value on the union $phi$ of the prescribed faces. Suppose a compatible family $p(j)$ of paths from $c_0|_phi$ to $b$ has been supplied on those faces, with a common result type in the target family. There is a corrected constructor value that satisfies the boundary judgmentally and is naturally homotopic to $c_0$, by a path restricting to $p$ on $phi$.

*Proof.* Glue the supplied paths on the prescribed faces to one partial line on $phi$. With the arity data and the result type fixed in the fresh dimension $j$, take the filler of the box with cap $c_0$ and side $p(j)$ on $phi$. It is well typed by $p(0)=c_0|_phi$. Its value at $1$ is the corrected constructor, and the side equation gives $b$ on every prescribed face. The whole filler is the claimed relative homotopy. This construction uses the same uniform operation on every extent, including zero, so a substitution making the side empty requires no separate reduction choice. It makes no constant-family regularity assumption. $square$ @cchm

The evaluation comparison supplies the first path for a composition occurrence in a constructor boundary. The correction proposition converts compatible boundary paths into strict constructor boundaries. The remaining step for the entire boundary language is to produce those paths with agreement on overlaps, coherently with the corrected earlier constructors and with mixed substitution.
