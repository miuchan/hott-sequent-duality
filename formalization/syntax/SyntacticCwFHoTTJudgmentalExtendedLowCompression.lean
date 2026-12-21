import SyntacticCwFHammockLowEndpointGeometry
import SyntacticCwFHammockFixedShapeTail
import SyntacticCwFHoTTJudgmentalLowCompression
import SyntacticCwFHoTTJudgmentalExtendedDecoration
import SyntacticCwFHoTTJudgmentalTailDecoration

namespace SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Extended

open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.LowCompression
open SyntacticCwF.Hammock.LowCompression.IdentitySeam (Short)
open SyntacticCwF.Hammock.MovingEndpointLeg (OverMap)
open FunctionalReversals
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

private abbrev D := Judgmental.category
private abbrev M := HammockRoofWords.contextualMarking

variable {k l : Nat} {X Y : TelescopeContext} (position : Fin (l+1))
  (Z : TelescopeContext) (direction : Direction)

private abbrev long := seam k l X Y
private abbrev short := (Short.insertion M k l X Y).comp (long (k := k) (l := l) (X := X) (Y := Y))
private abbrev longTip := EndpointGeometry.rowEndpoint M (k := k) (X := X) (Y := Y) position
private abbrev shortTip := EndpointGeometry.shortEndpoint M (k := k) (X := X) (Y := Y) position

private noncomputable abbrev LongDecorated := Decoration.category (long (k := k) (l := l) (X := X) (Y := Y))
private noncomputable abbrev ShortDecorated := Decoration.category (short (k := k) (l := l) (X := X) (Y := Y))
private noncomputable abbrev longDecoratedTip := (Decoration.project (long (k := k) (l := l) (X := X) (Y := Y))).comp
  (longTip (k := k) (l := l) (X := X) (Y := Y) position)
private noncomputable abbrev shortDecoratedTip := (Decoration.project (short (k := k) (l := l) (X := X) (Y := Y))).comp
  (shortTip (k := k) (l := l) (X := X) (Y := Y) position)

private noncomputable def addDecoration :
    Functor (ShortDecorated (k := k) (l := l) (X := X) (Y := Y)) (LongDecorated (k := k) (l := l) (X := X) (Y := Y)) where
  obj point := ⟨point.diagram.insert, point.reversed⟩
  map move := ⟨move.diagram, move.reversed, move.agreed⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def shortInput :
    Functor (ShortDecorated (k := k) (l := l) (X := X) (Y := Y)) (IdentitySeam.category RoofDenominator M k l X Y) where
  obj point :=
    let annotated := compressionInput.obj (addDecoration.obj point)
    ⟨point.diagram, annotated.apex, annotated.cover, annotated.coverCertified,
      annotated.exit, annotated.enter, annotated.enterMarked, annotated.coverRead, annotated.exitRead⟩
  map move := compressionInput.map (addDecoration.map move)
  map_id point := (addDecoration.comp compressionInput).map_id point
  map_comp first next := (addDecoration.comp compressionInput).map_comp first next

private theorem coverWeak {A B : TelescopeContext} (arrow : Arrow A B) (cover : RoofDenominator arrow) :
    Weak arrow :=
  WeakUnderPullback.weak cover.2

private theorem cancelRight {A B C : TelescopeContext} {first : Arrow A B} {next : Arrow B C}
    (weak : Weak next) (both : Weak (comp first next)) :
    Weak first :=
  (weak_two_of_three first next).2.2 weak both

private theorem cancelLeft {A B C : TelescopeContext} {first : Arrow A B} {next : Arrow B C}
    (weak : Weak first) (both : Weak (comp first next)) :
    Weak next :=
  (weak_two_of_three first next).2.1 weak both

private noncomputable def longInputOver :
    OverMap (longDecoratedTip (k := k) (X := X) (Y := Y) position)
      (EndpointGeometry.decoratedEndpoint M position RoofDenominator (k := k) (X := X) (Y := Y)) :=
  ⟨compressionInput, fun _ => rfl, fun _ => HEq.rfl⟩

private noncomputable def shortInputOver :
    OverMap (shortDecoratedTip (k := k) (X := X) (Y := Y) position)
      (EndpointGeometry.insertedEndpoint M position RoofDenominator (k := k) (X := X) (Y := Y)) :=
  ⟨shortInput, fun _ => rfl, fun _ => HEq.rfl⟩

private noncomputable def addDecorationOver :
    OverMap (shortDecoratedTip (k := k) (X := X) (Y := Y) position)
      (longDecoratedTip (k := k) (X := X) (Y := Y) position) :=
  ⟨addDecoration, fun _ => rfl, fun _ => HEq.rfl⟩

/-- Insert the literal backward identity while retaining the additional
    signed leg at the actual original suffix vertex. -/
def extendedInsertion :=
  (EndpointGeometry.insertion M (k := k) (X := X) (Y := Y) position).extend M Z direction

private noncomputable def longProject :=
  Decoration.forgetExtended (long (k := k) (X := X) (Y := Y))
    (longTip (k := k) (X := X) (Y := Y) position) Z direction

private noncomputable def shortProject :=
  Decoration.forgetExtended (short (k := k) (X := X) (Y := Y))
    (shortTip (k := k) (X := X) (Y := Y) position) Z direction

private noncomputable def shortToLong :=
  (addDecorationOver (k := k) (X := X) (Y := Y) position).extend M Z direction

private noncomputable def compressed :=
  ((longInputOver (k := k) (X := X) (Y := Y) position).extend M Z direction).comp
    ((EndpointGeometry.compressed M position (k := k) (X := X) (Y := Y) sectionHypercoverSystem
      coverWeak cancelRight).extend M Z direction)

private noncomputable def middle :=
  ((longInputOver (k := k) (X := X) (Y := Y) position).extend M Z direction).comp
    ((EndpointGeometry.middle M position (k := k) (X := X) (Y := Y) sectionHypercoverSystem
      coverWeak cancelRight).extend M Z direction)

private def precompose {A B C : SortCategory} {first next : Functor B C}
    (comparison : Transformation first next) (before : Functor A B) :
    Transformation (before.comp first) (before.comp next) where
  component x := comparison.component (before.obj x)
  natural f := comparison.natural (before.map f)

private noncomputable def toOriginal :
    Transformation (middle (k := k) (X := X) (Y := Y) position Z direction)
      (longProject (k := k) (X := X) (Y := Y) position Z direction) :=
  precompose (EndpointGeometry.extendedOriginal M position (k := k) (X := X) (Y := Y) Z direction sectionHypercoverSystem
    coverWeak cancelRight)
      ((longInputOver (k := k) (X := X) (Y := Y) position).extend M Z direction)

private noncomputable def toCompressed :
    Transformation (middle (k := k) (X := X) (Y := Y) position Z direction)
      ((compressed (k := k) (X := X) (Y := Y) position Z direction).comp
        (extendedInsertion (k := k) (X := X) (Y := Y) position Z direction)) :=
  precompose (EndpointGeometry.extendedCompressed M position (k := k) (X := X) (Y := Y) Z direction sectionHypercoverSystem
    coverWeak cancelRight cancelLeft)
      ((longInputOver (k := k) (X := X) (Y := Y) position).extend M Z direction)

private noncomputable def shortCompare :
    Transformation (shortProject (k := k) (X := X) (Y := Y) position Z direction)
      ((shortToLong (k := k) (X := X) (Y := Y) position Z direction).comp
        (compressed (k := k) (X := X) (Y := Y) position Z direction)) :=
  precompose (EndpointGeometry.extendedShort M position (k := k) (X := X) (Y := Y) Z direction sectionHypercoverSystem
    coverWeak cancelRight)
      ((shortInputOver (k := k) (X := X) (Y := Y) position).extend M Z direction)

private def invertSquare {T : SortCategory} {A B A' B' : T.Obj}
    {i : T.Hom A B} {d : T.Hom B' A} {p : T.Hom A' A} {q : T.Hom B' B} {j : T.Hom A' B'}
    (pInv : Inverse p) (qInv : Inverse q) (long : T.thenDo d i = q)
    (short : T.thenDo j d = p) (square : T.thenDo p i = T.thenDo j q) : Inverse i where
  inv := T.thenDo qInv.inv d
  inv_forward := (T.assoc _ _ _).trans ((congrArg (T.thenDo qInv.inv) long).trans qInv.inv_forward)
  forward_inv := by
    apply Inverse.cancel_left pInv
    calc
      _ = T.thenDo (T.thenDo p i) (T.thenDo qInv.inv d) := (T.assoc _ _ _).symm
      _ = T.thenDo (T.thenDo j q) (T.thenDo qInv.inv d) := congrArg (fun f => T.thenDo f (T.thenDo qInv.inv d)) square
      _ = T.thenDo j (T.thenDo q (T.thenDo qInv.inv d)) := T.assoc _ _ _
      _ = T.thenDo j (T.thenDo (T.thenDo q qInv.inv) d) := congrArg (T.thenDo j) (T.assoc _ _ _).symm
      _ = T.thenDo j (T.thenDo (T.id B') d) := congrArg (fun f => T.thenDo j (T.thenDo f d)) qInv.forward_inv
      _ = T.thenDo j d := congrArg (T.thenDo j) (T.id_then _)
      _ = p := short
      _ = _ := (T.then_id _).symm

/-- The native realization inverts the contextual Low insertion after
    attaching either signed leg at any original suffix vertex, even while
    that vertex moves along the vertical refinements of the old diagram. -/
noncomputable def realizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap
      (extendedInsertion (k := k) (X := X) (Y := Y) position Z direction))) := by
  let eval := nativeRealization
  let r := eval.nerveFunctor
  let p0 := shortProject (k := k) (X := X) (Y := Y) position Z direction
  let p1 := longProject (k := k) (X := X) (Y := Y) position Z direction
  let i := extendedInsertion (k := k) (X := X) (Y := Y) position Z direction
  let j := shortToLong (k := k) (X := X) (Y := Y) position Z direction
  let d := compressed (k := k) (X := X) (Y := Y) position Z direction
  have longEq : r.map (d.comp i) = r.map p1 :=
    (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (toCompressed _ _ _)))).symm.trans
      (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (toOriginal _ _ _))))
  have shortEq : r.map (j.comp d) = r.map p0 :=
    (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (shortCompare _ _ _)))).symm
  have square : p0.comp i = j.comp p1 := rfl
  exact invertSquare
    (Decoration.realizedExtendedProjection (short (k := k) (X := X) (Y := Y))
      (shortTip (k := k) (X := X) (Y := Y) position) Z direction)
    (Decoration.realizedExtendedProjection (long (k := k) (X := X) (Y := Y))
      (longTip (k := k) (X := X) (Y := Y) position) Z direction)
    ((r.map_comp d i).symm.trans longEq)
    ((r.map_comp j d).symm.trans shortEq)
    ((r.map_comp p0 i).symm.trans ((congrArg r.map square).trans (r.map_comp j p1)))

section Tail

variable {T : SortCategory.{0,0}} (start : Functor T D)

/-- Extend by an entire strict ladder diagram at the moving suffix
    vertex. This allows an arbitrary finite signed continuation. -/
def tailInsertion :=
  MovingEndpointTail.extend start (EndpointGeometry.insertion M (k := k) (X := X) (Y := Y) position)

private noncomputable def tailLongProject :=
  Decoration.forgetJoined (long (k := k) (X := X) (Y := Y))
    (longTip (k := k) (X := X) (Y := Y) position) start

private noncomputable def tailShortProject :=
  Decoration.forgetJoined (short (k := k) (X := X) (Y := Y))
    (shortTip (k := k) (X := X) (Y := Y) position) start

private noncomputable def tailShortToLong :=
  MovingEndpointTail.extend start (addDecorationOver (k := k) (X := X) (Y := Y) position)

private noncomputable def tailCompressed :=
  (MovingEndpointTail.extend start (longInputOver (k := k) (X := X) (Y := Y) position)).comp
    (MovingEndpointTail.extend start (EndpointGeometry.compressed M position (k := k) (X := X) (Y := Y)
      sectionHypercoverSystem coverWeak cancelRight))

private noncomputable def tailMiddle :=
  (MovingEndpointTail.extend start (longInputOver (k := k) (X := X) (Y := Y) position)).comp
    (MovingEndpointTail.extend start (EndpointGeometry.middle M position (k := k) (X := X) (Y := Y)
      sectionHypercoverSystem coverWeak cancelRight))

private noncomputable def tailToOriginal :
    Transformation (tailMiddle (k := k) (X := X) (Y := Y) position start)
      (tailLongProject (k := k) (X := X) (Y := Y) position start) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.middle M position sectionHypercoverSystem coverWeak cancelRight)
      (next := EndpointGeometry.original M position RoofDenominator)
      (SyntacticCwF.Hammock.LowCompression.toOriginal sectionHypercoverSystem coverWeak cancelRight)
      (fun d => heq_of_eq (EndpointGeometry.toOriginal_stationary M position sectionHypercoverSystem
        coverWeak cancelRight d)))
    (MovingEndpointTail.extend start (longInputOver (k := k) (X := X) (Y := Y) position))

private noncomputable def tailToCompressed :
    Transformation (tailMiddle (k := k) (X := X) (Y := Y) position start)
      ((tailCompressed (k := k) (X := X) (Y := Y) position start).comp
        (tailInsertion (k := k) (X := X) (Y := Y) position start)) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.middle M position sectionHypercoverSystem coverWeak cancelRight)
      (next := EndpointGeometry.compressedInserted M position sectionHypercoverSystem coverWeak cancelRight)
      (SyntacticCwF.Hammock.LowCompression.toCompressed sectionHypercoverSystem coverWeak cancelRight cancelLeft)
      (fun d => heq_of_eq (EndpointGeometry.toCompressed_stationary M position sectionHypercoverSystem
        coverWeak cancelRight cancelLeft d)))
    (MovingEndpointTail.extend start (longInputOver (k := k) (X := X) (Y := Y) position))

private noncomputable def tailShortCompare :
    Transformation (tailShortProject (k := k) (X := X) (Y := Y) position start)
      ((tailShortToLong (k := k) (X := X) (Y := Y) position start).comp
        (tailCompressed (k := k) (X := X) (Y := Y) position start)) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.shortOriginal M position RoofDenominator)
      (next := EndpointGeometry.shortCompressed M position sectionHypercoverSystem coverWeak cancelRight)
      (IdentitySeam.toCompressed sectionHypercoverSystem coverWeak cancelRight)
      (fun d => heq_of_eq (EndpointGeometry.shortStationary M position sectionHypercoverSystem
        coverWeak cancelRight d)))
    (MovingEndpointTail.extend start (shortInputOver (k := k) (X := X) (Y := Y) position))

/-- The contextual insertion is inverted after adjoining the whole
    actual moving continuation. All continuation data and every one of
    its vertical components are retained by the exact comparison. -/
noncomputable def tailRealizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap
      (tailInsertion (k := k) (X := X) (Y := Y) position start))) := by
  let eval := nativeRealization
  let r := eval.nerveFunctor
  let p0 := tailShortProject (k := k) (X := X) (Y := Y) position start
  let p1 := tailLongProject (k := k) (X := X) (Y := Y) position start
  let i := tailInsertion (k := k) (X := X) (Y := Y) position start
  let j := tailShortToLong (k := k) (X := X) (Y := Y) position start
  let d := tailCompressed (k := k) (X := X) (Y := Y) position start
  have longEq : r.map (d.comp i) = r.map p1 :=
    (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (tailToCompressed _ _)))).symm.trans
      (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (tailToOriginal _ _))))
  have shortEq : r.map (j.comp d) = r.map p0 :=
    (eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (tailShortCompare _ _)))).symm
  have square : p0.comp i = j.comp p1 := rfl
  exact invertSquare
    (Decoration.realizedJoinedProjection (short (k := k) (X := X) (Y := Y))
      (shortTip (k := k) (X := X) (Y := Y) position) start)
    (Decoration.realizedJoinedProjection (long (k := k) (X := X) (Y := Y))
      (longTip (k := k) (X := X) (Y := Y) position) start)
    ((r.map_comp d i).symm.trans longEq)
    ((r.map_comp j d).symm.trans shortEq)
    ((r.map_comp p0 i).symm.trans ((congrArg r.map square).trans (r.map_comp j p1)))

end Tail

variable {n : Nat} (sign : Fin n → Direction)

/-- The actual fixed-sign continuation, with all of its original
    arrows and marked ladder components, can meet the original Low
    row at any of its moving suffix vertices. -/
noncomputable def fixedTailRealizedInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap
      (tailInsertion (k := k) (X := X) (Y := Y) position (FixedShapeTail.start M sign Z)))) :=
  tailRealizedInverse (k := k) (X := X) (Y := Y) position (FixedShapeTail.start M sign Z)

end SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.Extended
