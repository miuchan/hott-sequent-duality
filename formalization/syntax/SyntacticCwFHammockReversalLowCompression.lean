import SyntacticCwFHammockLowEndpointGeometry
import SyntacticCwFHammockReversalTailDecoration

namespace SyntacticCwF.Hammock.LowCompression.WithReversals

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open SyntacticCwF.Hammock.LowCompression.IdentitySeam (Short)
open SyntacticCwF.Hammock.MovingEndpointLeg (OverMap)
open Reversals (WeakArrow ReversalSystem)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) {k l : Nat} {X Y : C.Obj}
local infixr:70 " ≫ " => C.thenDo

def seam : Functor (Row.category M k l X Y) (WeakArrow.category M) where
  obj row := ⟨row.suffix.obj 0, row.tip, row.backward, row.backwardMarked⟩
  map move := ⟨move.suffix.component 0, move.tip, move.suffixMarked 0, move.tipMarked, move.backward.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def shortSeam : Functor (Short.category M k l X Y) (WeakArrow.category M) :=
  (Short.insertion M k l X Y).comp (seam M)

variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop)

private abbrev LongSource := Reversals.Decoration.category V good (seam M (k := k) (l := l) (X := X) (Y := Y))
private abbrev ShortSource := Reversals.Decoration.category V good (shortSeam M (k := k) (l := l) (X := X) (Y := Y))

def addInsertion : Functor (ShortSource M V good (k := k) (l := l) (X := X) (Y := Y)) (LongSource M V good (k := k) (l := l) (X := X) (Y := Y)) where
  obj row := ⟨row.diagram.insert, row.reversal⟩
  map f := ⟨f.diagram, f.reversal, f.agrees⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
  (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (C.thenDo f g) → M.weak f)

private def longInputObject
    (chosen : (LongSource M V good (k := k) (l := l) (X := X) (Y := Y)).Obj) : Decorated V M k l X Y :=
  ⟨chosen.diagram, chosen.reversal.apex, chosen.reversal.cover, chosen.reversal.coverIn,
    chosen.reversal.exit, chosen.reversal.unit, chosen.reversal.unitWeak,
    chosen.reversal.coverRead, chosen.reversal.exitRead⟩

include coverWeak cancelRight in
private def longInputMove {first next : (LongSource M V good (k := k) (l := l) (X := X) (Y := Y)).Obj}
    (move : (LongSource M V good).Hom first next) :
    Decorated.Move (longInputObject M V good first) (longInputObject M V good next) := by
  have tip : move.reversal.square.target = move.diagram.tip :=
    congrArg (fun square : WeakArrow.Square ((seam M).obj first.diagram) ((seam M).obj next.diagram) =>
      square.target) move.agrees
  have start : move.reversal.square.source = move.diagram.suffix.component 0 :=
    congrArg (fun square : WeakArrow.Square ((seam M).obj first.diagram) ((seam M).obj next.diagram) =>
      square.source) move.agrees
  have cover := move.reversal.cover.trans (congrArg (C.thenDo first.reversal.cover) tip)
  have exit := move.reversal.exit.trans (congrArg (C.thenDo first.reversal.exit) start)
  have enter := move.reversal.unit.trans (congrArg (· ≫ next.reversal.unit) start)
  exact ⟨move.diagram, move.reversal.apex,
    cancelRight (coverWeak _ next.reversal.coverIn)
      (show M.weak (move.reversal.apex ≫ next.reversal.cover) from
        cover.symm ▸ M.compose (coverWeak _ first.reversal.coverIn) move.diagram.tipMarked),
    cover, exit, enter.symm⟩

def longInput : Functor (LongSource M V good (k := k) (l := l) (X := X) (Y := Y)) (Decorated.category V M k l X Y) where
  obj := longInputObject M V good
  map := longInputMove M V good coverWeak cancelRight
  map_id _ := by apply Decorated.Move.ext <;> rfl
  map_comp _ _ := by apply Decorated.Move.ext <;> rfl

def shortInput : Functor (ShortSource M V good (k := k) (l := l) (X := X) (Y := Y)) (IdentitySeam.category V M k l X Y) where
  obj row :=
    let chosen := (longInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y)).obj ((addInsertion M V good (k := k) (l := l) (X := X) (Y := Y)).obj row)
    ⟨row.diagram, chosen.apex, chosen.cover, chosen.coverCertified, chosen.exit, chosen.enter,
      chosen.enterMarked, chosen.coverRead, chosen.exitRead⟩
  map f := (longInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y)).map ((addInsertion M V good (k := k) (l := l) (X := X) (Y := Y)).map f)
  map_id row := ((addInsertion M V good (k := k) (l := l) (X := X) (Y := Y)).comp (longInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y))).map_id row
  map_comp f g := ((addInsertion M V good (k := k) (l := l) (X := X) (Y := Y)).comp (longInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y))).map_comp f g

variable (position : Fin (l+1))

private abbrev rowTip := EndpointGeometry.rowEndpoint M (k := k) (X := X) (Y := Y) position
private abbrev shortTip := EndpointGeometry.shortEndpoint M (k := k) (X := X) (Y := Y) position
private abbrev longSeam := seam M (k := k) (l := l) (X := X) (Y := Y)
private abbrev identitySeam := shortSeam M (k := k) (l := l) (X := X) (Y := Y)

private def longInputOver :
    OverMap ((Reversals.Decoration.project V good (longSeam M (k := k) (l := l) (X := X) (Y := Y))).comp (rowTip M position (k := k) (l := l) (X := X) (Y := Y)))
      (EndpointGeometry.decoratedEndpoint M position V (k := k) (X := X) (Y := Y)) :=
  ⟨longInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y), fun _ => rfl, fun _ => HEq.rfl⟩

private def shortInputOver :
    OverMap ((Reversals.Decoration.project V good (identitySeam M (k := k) (l := l) (X := X) (Y := Y))).comp (shortTip M position (k := k) (l := l) (X := X) (Y := Y)))
      (EndpointGeometry.insertedEndpoint M position V (k := k) (X := X) (Y := Y)) :=
  ⟨shortInput M V good coverWeak cancelRight (k := k) (l := l) (X := X) (Y := Y), fun _ => rfl, fun _ => HEq.rfl⟩

private def addDecorationOver :
    OverMap ((Reversals.Decoration.project V good (identitySeam M (k := k) (l := l) (X := X) (Y := Y))).comp (shortTip M position (k := k) (l := l) (X := X) (Y := Y)))
      ((Reversals.Decoration.project V good (longSeam M (k := k) (l := l) (X := X) (Y := Y))).comp (rowTip M position (k := k) (l := l) (X := X) (Y := Y))) :=
  ⟨addInsertion M V good (k := k) (l := l) (X := X) (Y := Y), fun _ => rfl, fun _ => HEq.rfl⟩

private def precompose {A B K : SortCategory.{u,u}} {F G : Functor B K}
    (t : Transformation F G) (f : Functor A B) : Transformation (f.comp F) (f.comp G) :=
  ⟨fun x => t.component (f.obj x), fun m => t.natural (f.map m)⟩

variable (system : HypercoverSystem (D := C) V)
  (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (C.thenDo f g) → M.weak g)

variable {J : SortCategory.{u,u}} (start : Functor J C)

def tailInsertion :=
  MovingEndpointTail.extend start (EndpointGeometry.insertion M (k := k) (X := X) (Y := Y) position)

private def tailLongProject :=
  Reversals.Decoration.forgetJoined V good (longSeam M (k := k) (l := l) (X := X) (Y := Y)) (rowTip M position (k := k) (X := X) (Y := Y)) start

private def tailShortProject :=
  Reversals.Decoration.forgetJoined V good (identitySeam M (k := k) (l := l) (X := X) (Y := Y)) (shortTip M position (k := k) (X := X) (Y := Y)) start

private def tailShortToLong :=
  MovingEndpointTail.extend start (addDecorationOver M V good position (k := k) (X := X) (Y := Y))

private def tailCompressed :=
  (MovingEndpointTail.extend start (longInputOver M V good coverWeak cancelRight position (k := k) (X := X) (Y := Y))).comp
    (MovingEndpointTail.extend start (EndpointGeometry.compressed M position (k := k) (X := X) (Y := Y)
      system coverWeak cancelRight))

private def tailMiddle :=
  (MovingEndpointTail.extend start (longInputOver M V good coverWeak cancelRight position (k := k) (X := X) (Y := Y))).comp
    (MovingEndpointTail.extend start (EndpointGeometry.middle M position (k := k) (X := X) (Y := Y)
      system coverWeak cancelRight))

private def tailToOriginal :
    Transformation (tailMiddle M V good coverWeak cancelRight position system start (k := k) (X := X) (Y := Y))
      (tailLongProject M V good position start (k := k) (X := X) (Y := Y)) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.middle M position system coverWeak cancelRight)
      (next := EndpointGeometry.original M position V)
      (LowCompression.toOriginal system coverWeak cancelRight)
      (fun d => heq_of_eq (EndpointGeometry.toOriginal_stationary M position system coverWeak cancelRight d)))
    (MovingEndpointTail.extend start (longInputOver M V good coverWeak cancelRight position (k := k) (l := l) (X := X) (Y := Y)))

private def tailToCompressed :
    Transformation (tailMiddle M V good coverWeak cancelRight position system start (k := k) (X := X) (Y := Y))
      ((tailCompressed M V good coverWeak cancelRight position system start (k := k) (l := l) (X := X) (Y := Y)).comp (tailInsertion M position start (k := k) (l := l) (X := X) (Y := Y))) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.middle M position system coverWeak cancelRight)
      (next := EndpointGeometry.compressedInserted M position system coverWeak cancelRight)
      (LowCompression.toCompressed system coverWeak cancelRight cancelLeft)
      (fun d => heq_of_eq (EndpointGeometry.toCompressed_stationary M position system coverWeak cancelRight cancelLeft d)))
    (MovingEndpointTail.extend start (longInputOver M V good coverWeak cancelRight position (k := k) (l := l) (X := X) (Y := Y)))

private def tailShortCompare :
    Transformation (tailShortProject M V good position start (k := k) (X := X) (Y := Y))
      ((tailShortToLong M V good position start (k := k) (l := l) (X := X) (Y := Y)).comp (tailCompressed M V good coverWeak cancelRight position system start (k := k) (l := l) (X := X) (Y := Y))) :=
  precompose
    (MovingEndpointTail.extendTransformation start
      (first := EndpointGeometry.shortOriginal M position V)
      (next := EndpointGeometry.shortCompressed M position system coverWeak cancelRight)
      (IdentitySeam.toCompressed system coverWeak cancelRight)
      (fun d => heq_of_eq (EndpointGeometry.shortStationary M position system coverWeak cancelRight d)))
    (MovingEndpointTail.extend start (shortInputOver M V good coverWeak cancelRight position (k := k) (l := l) (X := X) (Y := Y)))

private def invertSquare {T : SortCategory.{v,w}} {A B Aplus Bplus : T.Obj}
    {insert : T.Hom A B} {compress : T.Hom Bplus A} {projectShort : T.Hom Aplus A}
    {projectLong : T.Hom Bplus B} {insertPlus : T.Hom Aplus Bplus}
    (p0 : Inverse projectShort) (p1 : Inverse projectLong)
    (long : T.thenDo compress insert = projectLong) (short : T.thenDo insertPlus compress = projectShort)
    (square : T.thenDo projectShort insert = T.thenDo insertPlus projectLong) : Inverse insert where
  inv := T.thenDo p1.inv compress
  inv_forward := (T.assoc _ _ _).trans ((congrArg (T.thenDo p1.inv) long).trans p1.inv_forward)
  forward_inv := by
    apply Inverse.cancel_left p0
    calc
      _ = T.thenDo (T.thenDo projectShort insert) (T.thenDo p1.inv compress) := (T.assoc _ _ _).symm
      _ = T.thenDo (T.thenDo insertPlus projectLong) (T.thenDo p1.inv compress) :=
        congrArg (fun f => T.thenDo f (T.thenDo p1.inv compress)) square
      _ = T.thenDo insertPlus (T.thenDo projectLong (T.thenDo p1.inv compress)) := T.assoc _ _ _
      _ = T.thenDo insertPlus (T.thenDo (T.thenDo projectLong p1.inv) compress) :=
        congrArg (T.thenDo insertPlus) (T.assoc _ _ _).symm
      _ = T.thenDo insertPlus (T.thenDo (T.id Bplus) compress) :=
        congrArg (fun f => T.thenDo insertPlus (T.thenDo f compress)) p1.forward_inv
      _ = T.thenDo insertPlus compress := congrArg (T.thenDo insertPlus) (T.id_then compress)
      _ = projectShort := short
      _ = _ := (T.then_id projectShort).symm

/-- Low's positive-length insertion, with a moving signed continuation.
    The geometric premises are only the chosen covers, the actual
    strict reversal-fibre contractions and the actual reversal pullbacks. -/
def tailInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (reversals : ReversalSystem M V good) :
    Inverse (eval.functor.map (Simplicial.nerveMap (tailInsertion M position start (k := k) (X := X) (Y := Y)))) := by
  let r := eval.nerveFunctor
  let p0 := tailShortProject M V good position start (k := k) (X := X) (Y := Y)
  let p1 := tailLongProject M V good position start (k := k) (X := X) (Y := Y)
  let i := tailInsertion M position start (k := k) (X := X) (Y := Y)
  let j := tailShortToLong M V good position start (k := k) (X := X) (Y := Y)
  let d := tailCompressed M V good coverWeak cancelRight position system start (k := k) (X := X) (Y := Y)
  have longEq : r.map (d.comp i) = r.map p1 :=
    (eval.homotopy (Simplicial.nerveHomotopy
      (Nerve.transformationHomotopy (tailToCompressed M V good coverWeak cancelRight position system cancelLeft start (k := k) (l := l) (X := X) (Y := Y))))).symm.trans
      (eval.homotopy (Simplicial.nerveHomotopy
        (Nerve.transformationHomotopy (tailToOriginal M V good coverWeak cancelRight position system start (k := k) (l := l) (X := X) (Y := Y)))))
  have shortEq : r.map (j.comp d) = r.map p0 :=
    (eval.homotopy (Simplicial.nerveHomotopy
      (Nerve.transformationHomotopy (tailShortCompare M V good coverWeak cancelRight position system start (k := k) (l := l) (X := X) (Y := Y))))).symm
  have square : p0.comp i = j.comp p1 := rfl
  exact invertSquare (Reversals.Decoration.realizedJoinedProjection _ _ _ _ _ eval reversals)
    (Reversals.Decoration.realizedJoinedProjection _ _ _ _ _ eval reversals)
    ((r.map_comp d i).symm.trans longEq) ((r.map_comp j d).symm.trans shortEq)
    ((r.map_comp p0 i).symm.trans ((congrArg r.map square).trans (r.map_comp j p1)))

end SyntacticCwF.Hammock.LowCompression.WithReversals
