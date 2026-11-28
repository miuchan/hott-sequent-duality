#import "notation.typ": Id, Path, Sect, Sys, app, eqToPath, refl, tr, transp

// Named displays are included once per edition. Labels follow the mathematical
// statements, so prose can change without changing the equations themselves.
#let cwfResult = [
  $ cal(S)_(bb(H)) ≅_(upright("CwF")) cal(L)_(bb(H)),
    quad
    pi_(1) ∼ pi_(2) ⇔ F(pi_(1)) ≡ F(pi_(2)). $ <eq-cwf>
]

#let headTranslations = [
  $ F(H_(D)) = E^(T)_(F(D)[pi])(q),
    quad
    G(E^(T)_(D)(u)) = H_(G(D))[s_(G(u))]. $ <eq-head>
]

#let headRoundtrip = [
  $ G F(H_(D)) ∼ H_(D[pi])[s_(q)]
      ∼ H_(D)[pi^(+P_(D))][s_(q)] ∼ H_(D). $ <eq-roundtrip>
]

#let sectionEquivalence = [
  $ Sect^(infinity)_(X)(D_(a,b)) ≃ Path_(M)(overline(a),overline(b)),
    quad D_(a,b) = X times_(E times_(B) E) P^(B)_(E). $ <eq-sections>
]

#let sectionPullback = align(center, block(breakable: false, grid(
  columns: (auto, auto, auto, auto),
  align: center + horizon,
  column-gutter: 0.5em,
  row-gutter: 0.24em,
  $D_(a,b)$, $arrow.r.long$, $P^(B)_(E)$, [],
  $arrow.b$, [], $arrow.b$, $(s,t)$,
  $X$, $attach(arrow.r.long, t: (a,b))$, $E times_(B) E$, [],
)))

#let sphereTower = [
  $ Omega_(k+1) &= Id_(Omega_(k))(r_(k),r_(k)),
    & r_(k+1)&=refl_(r_(k)), \
    K_(k+1)(p)&=Id_(K_(k)(r_(k)))(tr_(K_(k))(p,b_(k)),b_(k)),
    & b_(k+1)&=refl_(b_(k)). $ <eq-spheres>
]

#let cubicalResult = [
  $ cal(S)_(square) ≅ cal(L)_(square),
    quad
    t ∼ u ⇔ F(t) ≡ F(u). $ <eq-cubical>
]

#let univalenceFormula = [
  $ transp^(i) (eqToPath(f)(i)) a
      ≡ T_(B)(T_(B)(T_(B)(f(a)))). $ <eq-ua>
]

#let cubicalBoundaryPeak = [
  $ u &= Sys[(i=0) mapsto x, (i=1) mapsto y], & v &= p(i), \
    q &= ⟨k⟩u : Path^(k)(bb(N), v, v), &
    u &arrow.l q(0) arrow v. $
]

#let cubicalEmptyFaceSequence = [
  $ M &= lambda (x:bb(N)). app(x,app(x,x)), \
    t_0 &= app(M,M), & t_(n+1) &= app(M,t_n). $
]

#let nestedPolynomialFormula = [
  $
    P(X) &= Sigma_(s:S)(E(s) arrow X),
    Q(X) &= Sigma_(t:T)(B(t) arrow X), \
    S' &= Sigma_(s:S)(E(s) arrow T),
    E'(s,g) &= Sigma_(e:E(s)) B(g(e)).
  $
]
