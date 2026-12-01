#import "../../math/notation.typ": Equiv, Glue, Path, base, glue, hcomp, kan
#let Fib = math.op("Fib")

== Equivalence data in Glue computation <cubical-glue-equivalence-data>

The comparison of Glue displays in @cubical-structural-conversion includes the centres and contracting paths of the partial equivalence. Both fields can affect the resulting constructor record. Work in the full CCHM signature, and use the empty-side circle operation $H(x)=hcomp^(i)[]x$ and its connection fill $F_x:Path_(S^1)(x,H(x))$ from @cubical-open-circle-records.

=== Changing the fibre centre

For the forward identity on $S^1$, CCHM Section 5.3 takes its fibre at $y$ to be $Fib_y=Sigma_(x:S^1) Path_(S^1)(y,x)$. Its usual centre is $c_0(y)=(y,upright("refl")_y)$. The contraction from this centre to $(x,p)$ is the line
$
  K_y(x,p)(s)=(p(s), t mapsto p(s and t)).
$
A second centre is $c_1(y)=(H(y),F_y)$. To contract from $c_1(y)$ to an arbitrary pair, concatenate the reverse of $K_y(c_1(y))$ with the usual contraction. Both endpoints of this concatenation are exact, by path concatenation using composition with the endpoint sides. These give two terms $e_0,e_1:Equiv(S^1,S^1)$ with the same forward identity.

*Proposition.* The Glue lines $D_j(i)=Glue[(i=1) mapsto (S^1,e_j)]S^1$ give distinct empty-side composites from the common lower cap $glue[bot mapsto base]base$. They are respectively $H^2(base)$ and $H^3(base)$.

*Proof.* At $i=0$ the two partial equivalence data are on the empty face, and locality there gives a common cap type. Ungluing the cap yields $base$. The base composite in CCHM Section 6.2 and Appendix A is therefore $y=H(base)$. The uniform internal face $forall i . (i=1)$ is empty, and the exterior side is empty. By CCHM Lemma 7, the extension of the fibre pair is composition in the constant family $Fib_y$ from the centre $c_j(y)$ with empty extent. The first projection of this sum composition is circle composition from the first projection of the centre, hence $H(y)$ for $j=0$ and $H(H(y))$ for $j=1$. The upper Glue face is full, so the final introduction returns this projection. The ground circle records of @cubical-ground-constructors distinguish the two results in the full signature. $square$ @cchm

=== Changing the contraction with centre fixed

Keep the forward map and centre $c_0$ fixed. Write $h_y(b)(s)=K_y(b)(s)$ for the first contraction at a pair $b$ in $Fib_y$. For the second contraction use the path
$
  h'_y(b)(s)=kan^(k) Fib_y[(s=0) or (s=1) mapsto h_y(b)(s)]h_y(b)(s),
$
with the side constant in $k$. At both endpoints of $s$ the extent is full, so the two contractions have exactly the same endpoints. Write $e$ and $e'$ for the resulting equivalences.

*Proposition.* In outer dimension $u$, use either equivalence in the Glue line with face $(u=0) or (i=1)$, base and partial type $S^1$, exterior side empty and cap $glue[(u=0) mapsto base]base$. The two upper terms have different circle records.

*Proof.* The base composite is again $y=H(base)$, and the uniform internal face is $(u=0)$. On that face the partial composite equals $y$. The preservation path of CCHM Lemma 6 there is
$
  omega(s)=hcomp^(i)[(s=1) mapsto F_(base)(i)]base.
$
Its lower end is $H(base)=y$, and its upper end is $F_(base)(1)=y$. Thus the prescribed fibre pair is $b=(y,omega)$ on $(u=0)$. Extension from the common centre uses $h_y(b)$ or $h'_y(b)$ on that face. The first projection of $h_y(b)(s)$ is $omega(s)$. The first projection of the padded contraction $h'_y(b)(s)$ is
$
  hcomp^(k)[(s=0) or (s=1) mapsto omega(s)]omega(s)
$
by the first-projection rule for sum composition. Since the upper Glue face is full, the result is the first projection of the extended pair, a circle box with cap $y$ and exterior face $(u=0)$ using the respective side just calculated. At the generic side dimension $s$ on that chart, the two side records have proper, distinct root extents $(s=1)$ and $(s=0) or (s=1)$. The outer box retains its side record because $(u=0)$ is proper at the generic $u$. The free circle separation gives the claim. $square$ @cchm

These examples test a proposed comparison that discards equivalence witness fields while keeping the same types, face and forward map. The exact conversion and composition in @cubical-structural-conversion keep the fields used in both calculations.
