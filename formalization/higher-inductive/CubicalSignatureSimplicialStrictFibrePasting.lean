import CubicalSignatureSimplicialStrictFibreRectification
import CubicalSignatureSimplicialCompletionCylinder

namespace NatCubical.Glue.Sections.SignatureSimplicialStrictFibreRectification

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialNamedHomotopyFibre (completed fibre pathFactor projection)
open SignatureSimplicialHornCompletion (factorizes left_injective left_lifts right_kan)
open SignatureSimplicialKanHomotopyCategory (complete unit)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

namespace FactorMap

variable {X Y X' Y' X'' Y'' : Simplicial.{u}}
  {f : Simplicial.Map X Y} {g : Simplicial.Map X' Y'} {h : Simplicial.Map X'' Y''}
  {t : Simplicial.Map Y Y'} {v : Simplicial.Map Y' Y''}

/-- Paste maps of actual chosen factors, retaining the original
    completed base readbacks. -/
def thenMap (first : FactorMap f g t) (next : FactorMap g h v) : FactorMap f h (t.thenMap v) where
  base := first.base.thenMap next.base
  total := first.total.thenMap next.total
  base_reads := (congrArg (· |> fun m => m.thenMap next.base) first.base_reads).trans (congrArg t.thenMap next.base_reads)
  over := (congrArg first.total.thenMap next.over).trans (congrArg (· |> fun m => m.thenMap next.base) first.over)

theorem onFibre_thenMap (first : FactorMap f g t) (next : FactorMap g h v)
    (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y')
    (r : Simplicial.Map Simplicial.Point Y'') (pq : p.thenMap t = q) (qr : q.thenMap v = r) :
    (first.thenMap next).onFibre p r ((congrArg (· |> fun m => m.thenMap v) pq).trans qr) =
      (first.onFibre p q pq).thenMap (next.onFibre q r qr) := rfl

end FactorMap

section Compare

variable {X Y X' Y' : Simplicial.{u}}
  {f : Simplicial.Map X Y} {g : Simplicial.Map X' Y'}
  {t v : Simplicial.Map Y Y'} (first : FactorMap f g t) (next : FactorMap f g v)
  (baseAgree : t = v)
  (capAgree : (pathFactor f).thenMap first.total = (pathFactor f).thenMap next.total)

private def baseCap : Simplicial.Homotopy ((unit Y).thenMap first.base) ((unit Y).thenMap next.base) where
  value y _ := (unit Y').apply (t.apply y)
  zero y := congrArg (fun map => map.apply y) first.base_reads.symm
  one y := (congrArg (fun map => (unit Y').apply (map.apply y)) baseAgree).trans
    (congrArg (fun map => map.apply y) next.base_reads.symm)
  natural a y _ := (t.thenMap (unit Y')).natural a y

private def extendedBase :=
  SignatureSimplicialCompletionCylinder.extendRelative (K := complete Y') (unit Y)
    (left_injective (Simplicial.point Y)) first.base next.base (baseCap first next baseAgree)
    (fun C => SignatureSimplicialHornProductReduction.boundaryProduct basicProducts 1 C)
    (fun test mark => left_lifts (Simplicial.point Y) test (Classical.choice mark))

private def factorBase :
    Simplicial.Homotopy (first.total.thenMap (projection g)) (next.total.thenMap (projection g)) where
  value x time := (extendedBase first next baseAgree).homotopy.value ((projection f).apply x) time
  zero x := ((extendedBase first next baseAgree).homotopy.zero ((projection f).apply x)).trans
    (congrArg (fun map => map.apply x) first.over.symm)
  one x := ((extendedBase first next baseAgree).homotopy.one ((projection f).apply x)).trans
    (congrArg (fun map => map.apply x) next.over.symm)
  natural a x time :=
    (congrArg (fun y => (extendedBase first next baseAgree).homotopy.value y (a.comp time)) ((projection f).natural a x)).trans
      ((extendedBase first next baseAgree).homotopy.natural a ((projection f).apply x) time)

private def factorCap :
    Simplicial.Homotopy ((pathFactor f).thenMap first.total) ((pathFactor f).thenMap next.total) where
  value x _ := first.total.apply ((pathFactor f).apply x)
  zero _ := rfl
  one x := congrArg (fun map => map.apply x) capAgree
  natural a x _ := ((pathFactor f).thenMap first.total).natural a x

private theorem factorCap_over {n : Nat} (x : X.grade n) (time : OrdinalMap n 1) :
    (projection g).apply ((factorCap first next capAgree).value x time) =
      (factorBase first next baseAgree).value ((pathFactor f).apply x) time := by
  let y := f.apply x
  have original := congrArg (fun map => map.apply x) (factorizes (completed f))
  have route := (congrArg (fun map => map.apply ((pathFactor f).apply x)) first.over).trans
      ((congrArg first.base.apply original).trans (congrArg (fun map => map.apply y) first.base_reads))
  have fixed : (factorBase first next baseAgree).value ((pathFactor f).apply x) time =
      (unit Y').apply (t.apply y) :=
    (congrArg (fun point => (extendedBase first next baseAgree).homotopy.value point time) original).trans
      ((extendedBase first next baseAgree).reads y time)
  exact route.trans fixed.symm

private def totalMotion :=
  SignatureSimplicialRelativeFibreCylinder.extend (pathFactor f) (left_injective (completed f)) (projection g)
    first.total next.total (factorBase first next baseAgree) (factorCap first next capAgree)
    (factorCap_over first next baseAgree capAgree)
    (fun test mark => left_lifts (completed f) test (Classical.choice mark)) (right_kan (completed g))

variable (p : Simplicial.Map Simplicial.Point Y) (q : Simplicial.Map Simplicial.Point Y')
  (namedFirst : p.thenMap t = q) (namedNext : p.thenMap v = q)

/-- Actual maps of chosen factors with the same original cap and
    base map induce homotopic maps on the named fibres. The full
    completed base homotopy is constant on all original named
    points, by a relative cylinder lift. -/
def homotopyOfCaps :
    Simplicial.Homotopy (first.onFibre p q namedFirst) (next.onFibre p q namedNext) where
  value x time := ⟨((totalMotion first next baseAgree capAgree).motion.value x.val.1 time, x.val.2), by
    have over := (totalMotion first next baseAgree capAgree).over x.val.1 time
    let raw := p.apply x.val.2
    have restricted := congrArg (fun y => (extendedBase first next baseAgree).homotopy.value y time) x.property
    have fixed := (extendedBase first next baseAgree).reads raw time
    have name := congrArg (fun m : Simplicial.Map Simplicial.Point Y' => (unit Y').apply (m.apply x.val.2)) namedFirst
    exact over.trans (restricted.trans (fixed.trans name))⟩
  zero x := Subtype.ext (Prod.ext ((totalMotion first next baseAgree capAgree).motion.zero x.val.1) rfl)
  one x := Subtype.ext (Prod.ext ((totalMotion first next baseAgree capAgree).motion.one x.val.1) rfl)
  natural a x time := Subtype.ext (Prod.ext ((totalMotion first next baseAgree capAgree).motion.natural a x.val.1 time) rfl)

end Compare

open SignatureSimplicialStrictFibreNaturality (stationary)

variable {X0 Y0 X1 Y1 X2 Y2 X3 Y3 : Simplicial.{u}}

/-- A commuting square before any horn factorization is chosen. -/
structure StrictSquare {X Y X' Y' : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y') where
  source : Simplicial.Map X X'
  target : Simplicial.Map Y Y'
  commutes : source.thenMap g = f.thenMap target

namespace StrictSquare

variable {f : Simplicial.Map X0 Y0} {g : Simplicial.Map X1 Y1} (square : StrictSquare f g)
  (p : Simplicial.Map Simplicial.Point Y0) (q : Simplicial.Map Simplicial.Point Y1) (named : p.thenMap square.target = q)

private abbrev exactFactor := strictCap f g square.source square.target square.commutes

/-- The actual original named-fibre comparison associated to a
    strictly commuting square. -/
def original : Simplicial.Map (fibre f p) (fibre g q) :=
  named ▸ SignatureSimplicialFibreComparison.map f g square.source square.target
    (stationary f g square.source square.target square.commutes) p

private theorem realizedRectify :
    nativeRealization.functor.map ((exactFactor square).onFibre p q named) =
      nativeRealization.functor.map (original square p q named) :=
  (nativeRealization.homotopy (comparison f g square.source square.target square.commutes p q named)).trans
    (congrArg nativeRealization.functor.map (originalFactor_reads f g square.source square.target square.commutes p q named))

end StrictSquare

section Rectangle

open StrictSquare

variable {f : Simplicial.Map X0 Y0} {g : Simplicial.Map X1 Y1} {h : Simplicial.Map X2 Y2} {k : Simplicial.Map X3 Y3}
  (upper : StrictSquare f g) (right : StrictSquare g k) (left : StrictSquare f h) (lower : StrictSquare h k)
  (sourceAgree : upper.source.thenMap right.source = left.source.thenMap lower.source)
  (targetAgree : upper.target.thenMap right.target = left.target.thenMap lower.target)
  (p : Simplicial.Map Simplicial.Point Y0) (q : Simplicial.Map Simplicial.Point Y1)
  (r : Simplicial.Map Simplicial.Point Y2) (z : Simplicial.Map Simplicial.Point Y3)
  (upName : p.thenMap upper.target = q) (rightName : q.thenMap right.target = z)
  (leftName : p.thenMap left.target = r) (lowName : r.thenMap lower.target = z)

private theorem routeCap {I J K M N P : Simplicial.{u}}
    {f : Simplicial.Map I J} {g : Simplicial.Map K M} {h : Simplicial.Map N P}
    (first : StrictSquare f g) (next : StrictSquare g h) :
    (pathFactor f).thenMap ((exactFactor first).thenMap (exactFactor next)).total =
      (first.source.thenMap next.source).thenMap (pathFactor h) :=
  (congrArg (· |> fun m => m.thenMap (exactFactor next).total)
    (strictCap_reads f g first.source first.target first.commutes)).trans
    (congrArg first.source.thenMap (strictCap_reads g h next.source next.target next.commutes))

include sourceAgree in
private theorem exactRouteCap :
    (pathFactor f).thenMap ((exactFactor upper).thenMap (exactFactor right)).total =
      (pathFactor f).thenMap ((exactFactor left).thenMap (exactFactor lower)).total :=
  (routeCap upper right).trans
    ((congrArg (· |> fun m => m.thenMap (pathFactor k)) sourceAgree).trans (routeCap left lower).symm)

include targetAgree sourceAgree in
/-- For an actual commuting rectangle of strict squares, the
    two composites of selected named-fibre comparison maps agree
    under native realization. All four original maps may use
    independent Kan completion choices. -/
theorem realizedRectangle :
    nativeRealization.functor.map ((original upper p q upName).thenMap (original right q z rightName)) =
      nativeRealization.functor.map ((original left p r leftName).thenMap (original lower r z lowName)) := by
  let F := nativeRealization.functor
  let across := (exactFactor upper).thenMap (exactFactor right)
  let down := (exactFactor left).thenMap (exactFactor lower)
  let agreeLeft : p.thenMap (upper.target.thenMap right.target) = z := (congrArg (· |> fun m => m.thenMap right.target) upName).trans rightName
  let agreeRight : p.thenMap (left.target.thenMap lower.target) = z := (congrArg (· |> fun m => m.thenMap lower.target) leftName).trans lowName
  let K := SignatureSimplicialKanHomotopyCategory.category
  have up := realizedRectify upper p q upName
  have next := realizedRectify right q z rightName
  have first := realizedRectify left p r leftName
  have last := realizedRectify lower r z lowName
  have pairs {U V W : K.Obj} {a c : K.Hom U V} {b d : K.Hom V W}
      (source : a = c) (target : b = d) : K.thenDo a b = K.thenDo c d :=
    (congrArg (· |> fun f => K.thenDo f b) source).trans (congrArg (K.thenDo c) target)
  have leftCompare := (F.map_comp (original upper p q upName) (original right q z rightName)).trans
    ((pairs up.symm next.symm).trans
      ((F.map_comp ((exactFactor upper).onFibre p q upName) ((exactFactor right).onFibre q z rightName)).symm.trans
        (congrArg F.map (FactorMap.onFibre_thenMap (exactFactor upper) (exactFactor right) p q z upName rightName).symm)))
  have rightCompare := (F.map_comp (original left p r leftName) (original lower r z lowName)).trans
    ((pairs first.symm last.symm).trans
      ((F.map_comp ((exactFactor left).onFibre p r leftName) ((exactFactor lower).onFibre r z lowName)).symm.trans
        (congrArg F.map (FactorMap.onFibre_thenMap (exactFactor left) (exactFactor lower) p r z leftName lowName).symm)))
  exact leftCompare.trans ((nativeRealization.homotopy
    (homotopyOfCaps across down targetAgree (exactRouteCap upper right left lower sourceAgree) p z agreeLeft agreeRight)).trans
    rightCompare.symm)

end Rectangle
end
end NatCubical.Glue.Sections.SignatureSimplicialStrictFibreRectification
