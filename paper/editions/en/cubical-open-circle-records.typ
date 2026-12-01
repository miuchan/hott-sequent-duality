#import "../../math/notation.typ": base, hcomp, loop, Path

== Open circle records with path applications <cubical-open-circle-records>

Work in the full CCHM signature of @cubical-calculus. After the dimension names and any original face restriction, allow a finite telescope of ordinary declarations of the forms $x:S^1$ and $p:Path_(S^1)(a_0,a_1)$. The endpoints are terms of the following fragment in the preceding telescope. A circle term uses a circle variable, $base$, $loop(r)$, $hcomp$, a system, or application $p(r)$ of a declared path variable at a dimension expression. The fragment refers to the input expressions. Equality is the judgmental equality of the full signature.

*Theorem.* Equality of well-typed circle terms of this fragment is decidable by a finite comparison on canonical charts. In addition to the constructor records of @cubical-ground-constructors, the records have leaves for circle variables and for applications of path variables at nonendpoints. Distinct records on a chart can be separated by a substitution of constructor terms and paths into its ordinary telescope. The proof uses the free circle interpretation and the independent separation of its ground records.

=== Normalizing the records

Use the ordered canonical chart table at a face restriction. On a face-free chart, a variable is a leaf and a loop at an endpoint returns $base$. A path-variable application at $r=e$, for $e=0,1$, reads its declared endpoint $a_e$ in the preceding telescope and weakens the result. At a nonendpoint keep the variable index and the dimension expression. A full system or box selects its branch, with the side evaluated at the upper endpoint for a box. A retained box stores its proper extent, the cap record and the ordered table of side records under the fresh dimension, as in @cubical-ground-constructors. Canonical dimension codes compare the arguments of loop records and path leaves. The path endpoint step can expand the input syntax, but takes place in a shorter ordinary telescope. All other recursive inspections use proper constructor fields, after geometric restriction. Thus the lexicographic measure of telescope length and constructor depth proves termination. The empty chart table handles the zero face.

Reconstruct a record by the same constructors and leaves, with a system for each chart table. Induction on the preceding measure shows that this reconstructs the input up to judgmental equality. The endpoint, full-face and system rules give soundness at selections, and congruence and locality give soundness for reconstructed boxes and tables. In particular equal records give judgmentally equal terms. For completeness it suffices to separate distinct records on a chart.

=== Substitution by circle and path markers

Write $H(z)=hcomp^(i)[]z$ for the empty-side constructor. Its connection fill is the path
$
  F_z(s)=hcomp^(i)[(s=0) mapsto z]z
$
from $z$ to $H(z)$. Paths between circle constructor terms can be concatenated within the constructor fragment. If $alpha:a arrow b$ and $beta:b arrow c$ are such lines, use
$
  (alpha ⋅ beta)(s)=hcomp^(i)[(s=0) mapsto a,(s=1) mapsto beta(i)]alpha(s).
$
The two lower-edge equations give its typing, and the full-face equations give its endpoints. Reversal substitutes the reversed interval coordinate. Let $R_N$ be the reverse of the finite concatenation of $F_(H^k(base))$ for $0 <= k < N$, with the constant line for $N=0$. It goes from $H^N(base)$ to $base$.

There is also a constructor line from $base$ to any ground circle record at any cube. For $base$ take the constant line, and for $loop(r)$ use $s mapsto loop(s and r)$. For a box concatenate the earlier line to its cap with the connection fill of that box. The recursion is on the cap record. This gives the exact endpoints even when the record depends on the outer dimension names.

Fix two records on a chart, and a bound $d$ on their constructor depths, counting every occurrence of $H$. Number the ordinary declarations of the chart by $j >= 1$ and set $N_j=(d+1)j$. Assign each circle variable $x_j$ the constant-in-dimensions term $H^(N_j)(base)$. Assign each path variable in declaration order. Its already substituted endpoint $a_e^*$ is a ground constructor term, since all preceding assigned terms and paths are constructor expressions. Choose a line $R_(j,e)$ from $H^(N_j)(base)$ to $a_e^*$ by concatenating $R_(N_j)$ with the line just constructed from $base$ to the endpoint record. To assign $p_j$ take the path abstracting $i$ in
$
  P_j(i)=hcomp^(k)[(i=0) mapsto R_(j,0)(k),(i=1) mapsto R_(j,1)(k)] H^(N_j)(loop(i)).
$
The lower boundary on either endpoint face is $H^(N_j)(base)$ by the loop endpoint rules, and the endpoint faces are disjoint. On each of those faces the full-side rule gives exactly $a_e^*$. These assignments therefore define one well-typed substitution from the dimension chart into its ordinary telescope.

At a nonendpoint expression $r$ on a face-free cube, the extent $(r=0) or (r=1)$ is proper. If it were full the identity of the cube would factor through one endpoint face, making $r$ that endpoint. It is nonzero because a vertex substitution evaluates $r$ to an endpoint. Hence the ground record of $P_j(r)$ is a retained box of nonzero extent whose cap is $H^(N_j)(loop(r))$. This description also holds on each smaller chart where $r$ is still a nonendpoint. Circle-variable markers remain the same under every geometric restriction.

=== Decoding and separation

Decode the substituted ground records as follows. Strip the leading empty-side $H$ constructors. An original chain has length $k <= d$. If the resulting chain length is greater than $d$, it came from an original chain ending at a circle variable: its length is $k+N_j$ and it ends at $base$. Division by $d+1$ recovers $j$ and $k$. For lengths at most $d$ keep the chain and inspect its final head. A nonempty box whose cap is a chain of more than $d$ empty-side constructors ending at a nonendpoint $loop(r)$ encodes $p_j(r)$, with $N_j$ the cap's chain length. No substituted ordinary box has this cap signature: a cap grown from a circle variable ends in $base$, one grown from a path application ends in a nonempty box, and one ending in an original loop has at most $d$ empty-side constructors. A cap is inspected at the chart of the box itself. For the remaining nonempty boxes, keep the extent and decode the cap and each ordered side record recursively. Point and loop heads are read directly. This describes an inverse to the substitution on records of depth at most $d$, by induction over their constructor nodes. A geometric extent is independent of ordinary arguments, so substitution retains the extent and the side-chart order of every original proper box.

If the input terms are judgmentally equal on the chosen chart, the substituted ground terms are judgmentally equal by substitution. They have identical records by @cubical-ground-constructors. Decoding gives identical open records. This holds on each chart, so the chart comparison decides equality. Its soundness and completeness use only the indicated constructor computations and ground record separation, even if the given equality derivation uses the rest of the signature. $square$
