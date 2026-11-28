#import "../../math/notation.typ": kan, tr

#let dkan = math.op("dcomp")

== Decomposing Kan composition and comparing its choices <cubical-kan-decomposition>

Coquand, Huber and Mörtberg's transport and homogeneous composition determine a heterogeneous composition with the required full-face rule. Start instead with the exact CCHM operation and derive these two operations from it. The following comparison separates the path law of the reconstructed composition from the judgmental equation that a transfer of normalization would need. @cchm @coquand-huber-mortberg-hits

=== A composite reconstructed inside CCHM

For a line $A$ with lower endpoint $A(0)$, suppose that $chi$ implies $A(i) equiv A(0)$ along the whole line. Define $tr_(chi)^i(A,a_0) = kan^(i) A[chi mapsto a_0]a_0$. The constant side is typed by that specific equality, and the full-face rule gives $a_0$ on $chi$. For a constant type $B$ define $h_B^i[phi mapsto v]b_0 = kan^(i) B[phi mapsto v]b_0$. These are abbreviations in the original theory.

For $b:A(r)$ put $F_A(r,b) = tr_((r=1))^j(A[i:=r or j],b)$ with fresh $j$. The line goes from $A(r)$ to $A(1)$. It is constant on $(r=1)$ because $1 or j=1$. Therefore $F_A(1,b) equiv b$ by the side rule, without a transport regularity law. Define the reconstructed operation by
$
  dkan^i A[phi mapsto u]a_0
    = h_(A(1))^i [phi mapsto F_A(i,u(i))] F_A(0,a_0).
$
On the exterior face, the translated side at zero agrees with the new start since $u(0) equiv a_0$ there and forward transport is uniform. The lower and upper types of the transport ensure that the entire translated box is in $A(1)$. On a full exterior face the result is $F_A(1,u(1)) equiv u(1)$. Each expression commutes with substitution using its fresh dimension binder. Hence the reconstructed operation supplies a uniform composition, with the same boundary as the original one. It is not an expansion of the original operation by judgmental equality. @coquand-huber-mortberg-hits

*Proposition.* In the context $B:cal(U), a:B$, the empty-side composite in the constant $B$ and its reconstruction above are not judgmentally equal. The empty-side composite itself is not judgmentally equal to $a$.

*Proof.* Use the CCHM cubical presheaf model of Sections 8.2–8.3. Fix $D={0,1,2}$ with increment modulo three. For each representable cube $K$ let $V(K)$ be the functions from its vertices to $D$, restricted by precomposition on vertices. A uniform composition in the constant type $V$ acts at a vertex $v$ as follows. If the exterior face is full at $v$, choose the given upper side value there. Otherwise return the increment of the lower start at $v$. After any cube substitution the test and selected value are those at its composite vertex. If a substitution makes the face full, every vertex of that restriction uses precisely the upper side. This verifies both the uniformity and full-face equations of CCHM Definition 13. Thus $V$ is a small type with a chosen composition. CCHM Definition 18 places this choice in the universe without identifying it with other choices on the same presheaf. @cchm

The separation also holds in the signature with the circle used here. Interpret the circle by the small, internally initial circle algebra with point, loop endpoints and uniform homogeneous composition constructed in Coquand, Huber and Mörtberg's Propositions 6–7. Here a globally constant circle type uses its homogeneous operation as heterogeneous composition. In dependent elimination the displayed family composes over the circle filler. The first projection of that displayed composition is the circle operation, and the second gives the stated computation rule. Internal induction supplies these operations in arbitrary contexts, with substitution stability. The universe of small fibrant types already contains this circle and still allows the specified choice on $V$. The remaining constructors and their equations use the original presheaf interpretation. @coquand-huber-mortberg-hits @cchm

Now interpret $B$ by that code for $V$ and $a$ by the label zero at the terminal cube. With an empty side, the primitive composite gives label $1$. In the reconstruction $F_B(0,a)$ also gives label $1$, since its constraint $(0=1)$ is empty and its line is constant. The outer homogeneous composition then gives label $2$. Soundness for judgmental equality would identify these distinct labels. The same interpretation separates the primitive composite's label $1$ from the input label $0$. The discrepancy also occurs over the proper nonzero face $(k=0)$ of a fresh dimension, taking the side constantly $a$. At the vertex $k=1$ one observes the two empty-side computations above by uniformity. $square$

=== Relative paths and coherent choices of composition

*Proposition.* The two outputs of any box in the original operation and the reconstructed operation are connected by a path in $A(1)$ which is constant on its exterior face, naturally in base substitution.

*Proof.* Use the connection formula of @cubical-calculus to fill the box with each of the two operations, obtaining $v_0(i)$ and $v_1(i)$. The proof of the filler equations uses the full-face rule and the equations of the connections only. It applies to the reconstructed operation as just verified. At the upper endpoint the added lower face has become zero. Restricting the resulting side to its extent then recovers the old side, by full branch selection and locality. Thus the two fillers have the originally stated lower, side and upper boundaries. For fresh $k$, form the path whose value at $k$ is
$
  kan^(i) A[phi mapsto u,(k=0) mapsto v_0,(k=1) mapsto v_1]a_0.
$
The two new branches agree with the old side on their intersections by the filler side equation. Their mutual intersection is empty. All starts equal $a_0$. The full-face equations at $k=0,1$ give the two outputs. On $phi$ the result is $u(1)$ independently of $k$. Each substitution lifts through the two fresh dimensions, so the path commutes with reindexing. $square$ @cchm

The same construction extends partial families of composition choices. Fix a dependent family over a parameter context, with one uniform composition choice. On an original face $theta$ of the parameter context take another choice on the restricted family, uniform for all its boxes. For a given parameter line $gamma$ in the composition dimension $i$, add the side on $delta=forall i . theta[gamma]$ obtained by filling with the partial choice. This face guarantees that the entire line lies in its domain. The old side and the added filler agree on their intersection and start at the same cap, so the base choice composes this enlarged box. On $delta$ full-face computation returns exactly the partial composite. The guard $delta$ is stable under lifted substitution by @cubical-interval-adjoints, hence the construction gives a uniform choice extending the partial one. Opposite endpoint faces of an extra dimension can prescribe two different choices, which proves their pathwise comparison as operations. More generally the same extension works on any original face of the base. This operation on composition choices takes place above the given family and does not identify different choices judgmentally. The countermodel explains why pathwise comparison alone cannot transfer normalization of the judgmental equality from a decomposed signature.
