import SyntacticCwFHammockLowIdentitySeam
import SyntacticCwFHoTTJudgmentalDecoratedZigzags
import SyntacticCwFHoTTJudgmentalHammockRoofWords
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.HoTTComprehension.Judgmental.LowCompression

open SyntacticCwF.Hammock.LowCompression (Row Decorated)
open HammockRoofWords (contextualMarking)
open FunctionalReversals (WeakArrow)
open WeakRoofReplacement (includeFunctionalAcyclic)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags (SimplicialZigzag)
open SyntacticCwF.Hammock.LowCompression
open SyntacticCwF.Hammock.LowCompression.IdentitySeam (Short)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

private abbrev M := HammockRoofWords.contextualMarking
private abbrev D := Judgmental.category

/-- Select the actual interior backward substitution of a marked
    ladder, including its original two moving endpoints. -/
def seam (k l : Nat) (X Y : TelescopeContext) :
    Functor (Row.category M k l X Y) WeakArrow.category where
  obj row := ⟨row.suffix.obj 0, row.tip, row.backward, row.backwardMarked⟩
  map move := ⟨move.suffix.component 0, move.tip, move.suffixMarked 0, move.tipMarked, move.backward.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k l : Nat} {X Y : TelescopeContext}

private noncomputable abbrev Source := FunctionalReversals.Decoration.category (seam k l X Y)

/-- The genuine functional reversals produce precisely the data used
    by the chosen pullback compression of a decorated zigzag. -/
noncomputable def compressionInput :
    Functor (Source (k := k) (l := l) (X := X) (Y := Y))
      (Decorated.category RoofDenominator M k l X Y) where
  obj decorated :=
    let reversal := decorated.reversed
    let acyclic := (includeFunctionalAcyclic decorated.diagram.tip (decorated.diagram.suffix.obj 0)).obj reversal.roof
    ⟨decorated.diagram, reversal.roof.val.apex, reversal.roof.val.left, acyclic.cover,
      reversal.roof.val.right, reversal.unit, reversal.unit_weak, reversal.left_unit, reversal.right_unit⟩
  map move := by
    have tipRead : move.reversed.square.target = move.diagram.tip := congrArg (fun arrow => arrow.target) move.agreed
    have suffixRead : move.reversed.square.source = move.diagram.suffix.component 0 :=
      congrArg (fun arrow => arrow.source) move.agreed
    refine
      ⟨move.diagram, move.reversed.middle, move.reversed.middle_weak,
        move.reversed.left.trans (congrArg (comp _) tipRead),
        move.reversed.right.trans (congrArg (comp _) suffixRead), ?_⟩
    exact ((congrArg (fun a => comp a _) suffixRead.symm).trans move.reversed.unit.symm)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the chosen functional reversal of the interior weak
    arrow is inverted by the actual Kan-completion realization. -/
noncomputable def projectionInverse :
    Inverse ((NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization).functor.map
      (Simplicial.nerveMap (FunctionalReversals.Decoration.project (seam k l X Y)))) :=
  FunctionalReversals.Decoration.realizedProjection (seam k l X Y)
    NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization

private abbrev shortSeam (k l : Nat) (X Y : TelescopeContext) :=
  (Short.insertion M k l X Y).comp (seam k l X Y)

private noncomputable abbrev ShortSource := FunctionalReversals.Decoration.category (shortSeam k l X Y)

private noncomputable def insertDecorated : Functor (ShortSource (k := k) (l := l) (X := X) (Y := Y)) (Source (k := k) (l := l) (X := X) (Y := Y)) where
  obj row := ⟨row.diagram.insert, row.reversed⟩
  map f := ⟨f.diagram, f.reversed, f.agreed⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def identityInput :
    Functor (ShortSource (k := k) (l := l) (X := X) (Y := Y)) (IdentitySeam.category RoofDenominator M k l X Y) where
  obj row :=
    let annotated := compressionInput.obj (insertDecorated.obj row)
    ⟨row.diagram, annotated.apex, annotated.cover, annotated.coverCertified, annotated.exit, annotated.enter,
      annotated.enterMarked, annotated.coverRead, annotated.exitRead⟩
  map f := compressionInput.map (insertDecorated.map f)
  map_id row := (insertDecorated.comp compressionInput).map_id row
  map_comp f g := (insertDecorated.comp compressionInput).map_comp f g

private theorem coverWeak {X Y : TelescopeContext} (f : Arrow X Y) (marked : RoofDenominator f) : Weak f :=
  WeakUnderPullback.weak marked.2

private theorem cancelRight {X Y Z : TelescopeContext} {f : Arrow X Y} {g : Arrow Y Z}
    (next : Weak g) (total : Weak (comp f g)) : Weak f :=
  (weak_two_of_three f g).2.2 next total

private theorem cancelLeft {X Y Z : TelescopeContext} {f : Arrow X Y} {g : Arrow Y Z}
    (first : Weak f) (total : Weak (comp f g)) : Weak g :=
  (weak_two_of_three f g).2.1 first total

private noncomputable def compressed :
    Functor (Source (k := k) (l := l) (X := X) (Y := Y)) (Short.category M k l X Y) :=
  compressionInput.comp (IdentitySeam.compress sectionHypercoverSystem coverWeak cancelRight)

private theorem longComparison :
    SimplicialZigzag (FunctionalReversals.Decoration.project (seam k l X Y))
      ((compressed (k := k) (l := l) (X := X) (Y := Y)).comp (Short.insertion M k l X Y)) :=
  (SyntacticCwF.Hammock.LowCompression.comparison (V := RoofDenominator) (M := M)
    (k := k) (l := l) (X := X) (Y := Y) sectionHypercoverSystem coverWeak cancelRight cancelLeft).whiskerBefore
      (compressionInput (k := k) (l := l) (X := X) (Y := Y))

private theorem shortComparison :
    SimplicialZigzag (FunctionalReversals.Decoration.project (shortSeam k l X Y))
      ((insertDecorated (k := k) (l := l) (X := X) (Y := Y)).comp compressed) :=
  (SimplicialZigzag.step
    (IdentitySeam.insertedComparison (V := RoofDenominator) (M := M) (k := k) (l := l) (X := X) (Y := Y)
      sectionHypercoverSystem coverWeak cancelRight)).whiskerBefore (identityInput (k := k) (l := l) (X := X) (Y := Y))

universe u v

private def insertionInverse {T : SortCategory.{u,v}} {A B Aplus Bplus : T.Obj}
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
      _ = T.thenDo (T.thenDo projectShort insert) (T.thenDo p1.inv compress) :=
        (T.assoc _ _ _).symm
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

/-- Low's right-fraction insertion at every positive length of the first
    forward string and every length of the second. This result uses the
    actual Kan-completion realization and selected Cartesian reversals. -/
noncomputable def insertionRealizedInverse (k l : Nat) (X Y : TelescopeContext) :
    Inverse (NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization.functor.map
      (Simplicial.nerveMap (Short.insertion M k l X Y))) := by
  let eval := NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization
  let realize := eval.nerveFunctor
  let p0 := FunctionalReversals.Decoration.project (shortSeam k l X Y)
  let p1 := FunctionalReversals.Decoration.project (seam k l X Y)
  let i := Short.insertion M k l X Y
  let iPlus := insertDecorated (k := k) (l := l) (X := X) (Y := Y)
  let d := compressed (k := k) (l := l) (X := X) (Y := Y)
  have long : realize.map (d.comp i) = realize.map p1 := (eval.nerveZigzag longComparison).symm
  have short : realize.map (iPlus.comp d) = realize.map p0 := (eval.nerveZigzag shortComparison).symm
  have square : p0.comp i = iPlus.comp p1 := rfl
  exact insertionInverse
    (FunctionalReversals.Decoration.realizedProjection (shortSeam k l X Y) eval)
    (projectionInverse (k := k) (l := l) (X := X) (Y := Y))
    ((realize.map_comp d i).symm.trans long)
    ((realize.map_comp iPlus d).symm.trans short)
    ((realize.map_comp p0 i).symm.trans ((congrArg realize.map square).trans (realize.map_comp iPlus p1)))

end SyntacticCwF.HoTTComprehension.Judgmental.LowCompression
