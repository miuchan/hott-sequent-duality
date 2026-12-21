import CubicalSignatureNativeCheckedTorusProofNames

namespace NatCubical.Glue.Sections.SignatureNativeTorusJTransport

open BoundSides (CubeSub)
open SquareAxes (closeJ dropBoth restrict_weakenLift_liftLift)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusCheckedFillers (data ambient loopsAt loop filler filler_natural filler_result_concat)
open SignatureNativeTorusActualMotive (CheckedComposition emitted_value)
open SignatureNativeTorusSquareDecode (readLoop)
open SignatureNativeTorusCells (Loops CompositeFiller BasedSquare)
open SignatureNativeCheckedTorusProofNames (SquaresAt nameAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

section ComparisonBox

variable {A E : Context.{u}} {over : Map E A} (kan : Kan Cofibrations.original over)
  {d : Nat} {parameter : A.At d} {loops : Loops over parameter} (selected : CompositeFiller loops)

private theorem namedAt : over.apply selected.value = A.restrict loops.box.line CubeSub.weaken.lift :=
  selected.atBase.trans (A.compose parameter CubeSub.weaken CubeSub.weaken.lift).symm

private theorem namedSide (side : Bool) :
    E.restrict selected.value (closeJ d side) = loops.box.walls side :=
  (selected.sides side).trans (loops.box_side side).symm

private abbrev comparisonBox :=
  loops.box.compareFillerBox kan selected.value (namedAt selected) selected.method (namedSide selected)

private theorem comparisonBox_pull {e : Nat} (sub : CubeSub d e) :
    (comparisonBox kan selected).pull sub = comparisonBox kan (selected.reindex sub) := by
  apply FourWallBox.eq_fields
  · exact restrict_weaken_lift A parameter sub
  · exact restrict_weaken_lift E loops.first sub.lift
  · intro side
    cases side
    · exact loops.fill_pull kan sub
    · rfl
  · intro side
    exact (restrict_weakenLift_liftLift E (loops.box.walls side) sub).trans
      (congrArg (fun cube => E.restrict cube CubeSub.weaken.lift)
        (congrArg (fun box : TwoWallBox over e => box.walls side) (loops.box_pull sub)))

/-- The based comparison of two fillings of the same original horn
    commutes with every exterior cubical substitution. -/
theorem compare_pull {e : Nat} (sub : CubeSub d e) :
    E.restrict (selected.compareChosen kan).value sub.lift.lift =
      ((selected.reindex sub).compareChosen kan).value :=
  ((comparisonBox kan selected).composite_natural kan sub).trans
    (congrArg (fun box : FourWallBox over e => box.composite kan) (comparisonBox_pull kan selected sub))

private theorem compareRetag {e : Nat} {left right : A.At e} (base : left = right)
    {first : Loops over left} {next : Loops over right} (named : HEq first next)
    (one : CompositeFiller first) (two : CompositeFiller next) (same : one.value = two.value) :
    (one.compareChosen kan).value = (two.compareChosen kan).value := by
  subst right
  cases eq_of_heq named
  exact congrArg (fun fill => (fill.compareChosen kan).value) (CompositeFiller.ext same)

end ComparisonBox

variable {oldHost nextHost : Host.{u}} {oldScope nextScope : Scope.{u}}
  (old : PrefixRead oldHost oldScope) (next : PrefixRead nextHost nextScope)
  {S : Context.{u}} (fromSite : Map S oldScope.total) (toSite : Map S nextScope.total)
  {base : Map oldScope.total nextScope.total}
  (family : FamilyMap (data old).over (data next).over base)

def loopName {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope) (side : Bool) :
    Map scope.total (paths (data reader).total) :=
  ⟨(loop reader side).line, (loop reader side).natural⟩

/-- The reached original point and both whole loop reads are strict.
    The ordinary family map need not preserve the selected Kan operation. -/
structure OriginalReads : Prop where
  index : fromSite.thenMap base = toSite
  point : (fromSite.thenMap (data old).point).thenMap family.value = toSite.thenMap (data next).point
  loops : ∀ side, (fromSite.thenMap (loopName old side)).thenMap (applyPaths family.value) =
    toSite.thenMap (loopName next side)

variable (reads : OriginalReads old next fromSite toSite family)

include reads in
private theorem point_reads {d : Nat} (point : S.At d) :
    family.value.apply ((data old).point.apply (fromSite.apply point)) =
      (data next).point.apply (toSite.apply point) :=
  congrArg (fun name => name.apply point) reads.point

include reads in
private theorem loop_reads {d : Nat} (side : Bool) (point : S.At d) :
    family.value.apply ((loop old side).line (fromSite.apply point)) =
      (loop next side).line (toSite.apply point) :=
  congrArg (fun name => name.apply point) (reads.loops side)

/-- Map the actual selected source filler as a whole. Its original cap,
    two walls, and exterior base are those of the demanded target horn. -/
def transported {d : Nat} (side : Bool) (point : S.At d) :
    CompositeFiller (loopsAt next side (toSite.apply point)) where
  value := family.value.apply (filler old side (fromSite.apply point)).value
  atBase := by
    let first := filler old side (fromSite.apply point)
    exact (family.over first.value).trans ((congrArg base.apply first.atBase).trans
      ((base.natural (fromSite.apply point) (dropBoth d)).symm.trans
        (congrArg (fun cube => nextScope.total.restrict cube (dropBoth d))
          (congrArg (fun name => name.apply point) reads.index))))
  method := by
    let first := filler old side (fromSite.apply point)
    exact (family.value.natural first.value (CubeSub.close false)).trans
      ((congrArg family.value.apply first.method).trans (loop_reads old next fromSite toSite family reads side point))
  sides sign := by
    let first := filler old side (fromSite.apply point)
    have here := (family.value.natural first.value (closeJ d sign)).trans (congrArg family.value.apply (first.sides sign))
    cases sign
    · exact here.trans ((family.value.natural ((data old).point.apply (fromSite.apply point)) CubeSub.weaken).symm.trans
        (congrArg (fun cube => (data next).total.restrict cube CubeSub.weaken) (point_reads old next fromSite toSite family reads point)))
    · exact here.trans (loop_reads old next fromSite toSite family reads (!side) point)

theorem transported_natural {d e : Nat} (side : Bool) (point : S.At d) (sub : CubeSub d e) :
    (data next).total.restrict (transported old next fromSite toSite family reads side point).value sub.lift.lift =
      (transported old next fromSite toSite family reads side (S.restrict point sub)).value :=
  (family.value.natural _ sub.lift.lift).trans (congrArg family.value.apply
    ((filler_natural old side (fromSite.apply point) sub).trans
      (congrArg (fun cube => (filler old side cube).value) (fromSite.natural point sub))))

variable (oldConverts : Reflexive oldHost) (nextConverts : Reflexive nextHost)
  (oldComposites : ∀ side, CheckedComposition old oldConverts side)
  (nextComposites : ∀ side, CheckedComposition next nextConverts side)

private theorem output_is_result {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
    (converts : Reflexive host) (calls : ∀ side, CheckedComposition reader converts side)
    {d : Nat} (side : Bool) (point : scope.total.At d) :
    readLoop reader (calls side).output point = (filler reader side point).result :=
  emitted_value reader side converts (calls side).call (calls side).output (calls side).returned point

/-- Compare the actual emitted source and target members for either
    written composition order. Both vertical sides are the fixed
    image of the original point. -/
def compare {d : Nat} (side : Bool) (point : S.At d) :
    BasedSquare (data next).over (toSite.apply point) ((data next).point.apply (toSite.apply point))
      (family.value.apply (readLoop old (oldComposites side).output (fromSite.apply point)))
      (readLoop next (nextComposites side).output (toSite.apply point)) :=
  let selected := transported old next fromSite toSite family reads side point
  let joined := (selected.compareChosen (ambient next)).reverse
  ⟨joined.value, joined.atBase, joined.lower.trans
    ((family.value.natural (filler old side (fromSite.apply point)).value (CubeSub.close true)).trans
      (congrArg family.value.apply (output_is_result old oldConverts oldComposites side (fromSite.apply point)).symm)),
    joined.upper.trans ((filler_result_concat next side (toSite.apply point)).symm.trans
      (output_is_result next nextConverts nextComposites side (toSite.apply point)).symm),
    joined.side⟩

private theorem comparison_loops {d e : Nat} (side : Bool) (point : S.At d) (sub : CubeSub d e) :
    HEq ((loopsAt next side (toSite.apply point)).pull sub)
      (loopsAt next side (toSite.apply (S.restrict point sub))) := by
  have moved : (loopsAt next side (toSite.apply point)).pull sub =
      loopsAt next side (nextScope.total.restrict (toSite.apply point) sub) :=
    Loops.ext ((data next).point.natural _ _) ((loop next side).natural _ _) ((loop next (!side)).natural _ _)
  exact (heq_of_eq moved).trans (by
    have names := toSite.natural point sub
    rw [names])

theorem compare_natural {d e : Nat} (side : Bool) (point : S.At d) (sub : CubeSub d e) :
    (data next).total.restrict
      (compare old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites side point).value
      sub.lift.lift =
    (compare old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites
      side (S.restrict point sub)).value := by
  let before := transported old next fromSite toSite family reads side point
  let after := transported old next fromSite toSite family reads side (S.restrict point sub)
  change (data next).total.restrict ((before.compareChosen (ambient next)).reverse).value sub.lift.lift =
    ((after.compareChosen (ambient next)).reverse).value
  change (data next).total.restrict ((data next).total.restrict (before.compareChosen (ambient next)).value
    (reverseLineSub (d+1))) sub.lift.lift =
    (data next).total.restrict (after.compareChosen (ambient next)).value (reverseLineSub (e+1))
  refine (restrict_reverseLine_lift (data next).total (before.compareChosen (ambient next)).value sub.lift).trans ?_
  exact congrArg (fun cube => (data next).total.restrict cube (reverseLineSub (e+1)))
    ((compare_pull (ambient next) before sub).trans (compareRetag (ambient next) (toSite.natural point sub)
      (comparison_loops next toSite side point sub) (before.reindex sub) after
      (transported_natural old next fromSite toSite family reads side point sub)))


section Join

variable {A E : Context.{u}} {over : Map E A} (kan : Kan Cofibrations.original over)
  {d e : Nat} {p : A.At d} {q : A.At e} {a : E.At d} {b : E.At e}
  {first middle last : E.At (d+1)} {movedFirst movedMiddle movedLast : E.At (e+1)}
  (sub : CubeSub d e) (atBase : A.restrict p sub = q) (atPoint : E.restrict a sub = b)

include atBase atPoint in
private theorem concatenate_natural
    (left : BasedSquare over p a first middle) (right : BasedSquare over p a middle last)
    (left' : BasedSquare over q b movedFirst movedMiddle)
    (right' : BasedSquare over q b movedMiddle movedLast)
    (leftReads : E.restrict left.value sub.lift.lift = left'.value)
    (rightReads : E.restrict right.value sub.lift.lift = right'.value) :
    E.restrict (BasedSquare.thenDo kan left right).value sub.lift.lift =
      (BasedSquare.thenDo kan left' right').value := by
  subst q
  subst b
  exact BasedSquare.thenDo_pull kan sub left right left' right' leftReads rightReads

end Join

variable (relation : SquaresAt old (oldComposites false).output (oldComposites true).output fromSite)

/-- The middle leg of the transport is exactly the image of the
    declared source relation, before its two endpoints are adjusted. -/
def imageRelation {d : Nat} (point : S.At d) :
    BasedSquare (data next).over (toSite.apply point) ((data next).point.apply (toSite.apply point))
      (family.value.apply (readLoop old (oldComposites false).output (fromSite.apply point)))
      (family.value.apply (readLoop old (oldComposites true).output (fromSite.apply point))) where
  value := family.value.apply (relation.square point).value
  atBase := (family.over (relation.square point).value).trans ((congrArg base.apply (relation.square point).atBase).trans
    ((base.natural (fromSite.apply point) (dropBoth d)).symm.trans
      (congrArg (fun cube => nextScope.total.restrict cube (dropBoth d))
        (congrArg (fun name => name.apply point) reads.index))))
  lower := (family.value.natural _ (CubeSub.close false)).trans (congrArg family.value.apply (relation.square point).lower)
  upper := (family.value.natural _ (CubeSub.close true)).trans (congrArg family.value.apply (relation.square point).upper)
  side sign := (family.value.natural _ (closeJ d sign)).trans
    ((congrArg family.value.apply ((relation.square point).side sign)).trans
      ((family.value.natural ((data old).point.apply (fromSite.apply point)) CubeSub.weaken).symm.trans
        (congrArg (fun cube => (data next).total.restrict cube CubeSub.weaken) (point_reads old next fromSite toSite family reads point))))

private theorem image_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (data next).total.restrict (imageRelation old next fromSite toSite family reads oldConverts oldComposites relation point).value
      sub.lift.lift =
    (imageRelation old next fromSite toSite family reads oldConverts oldComposites relation (S.restrict point sub)).value :=
  (family.value.natural _ sub.lift.lift).trans (congrArg family.value.apply (relation.natural point sub))

private abbrev chosenCompare {d : Nat} (side : Bool) (point : S.At d) :=
  compare old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites side point
private abbrev chosenImage {d : Nat} (point : S.At d) :=
  imageRelation old next fromSite toSite family reads oldConverts oldComposites relation point

private theorem reverse_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (data next).total.restrict ((chosenCompare old next fromSite toSite family reads oldConverts nextConverts
      oldComposites nextComposites false point).reverse).value sub.lift.lift =
    ((chosenCompare old next fromSite toSite family reads oldConverts nextConverts
      oldComposites nextComposites false (S.restrict point sub)).reverse).value :=
  (restrict_reverseLine_lift (data next).total _ sub.lift).trans
    (congrArg (fun cube => (data next).total.restrict cube (reverseLineSub (e+1)))
      (compare_natural old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites false point sub))

/-- Transport the full declared relation by its two endpoint
    comparisons. The middle square is the strict image of the source,
    and the outside ends are exactly the selected target J results. -/
def transport : SquaresAt next (nextComposites false).output (nextComposites true).output toSite where
  square point :=
    BasedSquare.thenDo (ambient next)
      (chosenCompare old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites false point).reverse
      (BasedSquare.thenDo (ambient next) (chosenImage old next fromSite toSite family reads oldConverts oldComposites relation point)
        (chosenCompare old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites true point))
  natural point sub := by
    have atPoint := ((data next).point.natural (toSite.apply point) sub).trans
      (congrArg (data next).point.apply (toSite.natural point sub))
    exact concatenate_natural (ambient next) sub (toSite.natural point sub) atPoint _ _ _ _
      (reverse_natural old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites point sub)
      (concatenate_natural (ambient next) sub (toSite.natural point sub) atPoint _ _ _ _
        (image_natural old next fromSite toSite family reads oldConverts oldComposites relation point sub)
        (compare_natural old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites true point sub))

open SignatureNativeTorusSquareDecode (identity code_reads)
open SignatureNativeCheckedTorusProofNames (observe nameAt_whole)
open SignatureNativeTorusCompositeSource (squareCode)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureSurface (Term MemberAt)

/-- Reconstruct a member of the actual target J relation after
    transporting the whole original declared relation. -/
def targetProof : MemberAt (toSite.thenMap (identity next (nextComposites false).output (nextComposites true).output).code) :=
  nameAt next (nextComposites false).output (nextComposites true).output toSite
    (transport old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites relation)

theorem targetCode :
    RawTerm.code nextHost nextScope squareCode =
      some (Term.named (identity next (nextComposites false).output (nextComposites true).output).code) :=
  code_reads next nextConverts (nextComposites false) (nextComposites true)

theorem targetProof_whole {d : Nat} (point : S.At d) :
    observe next (nextComposites false).output (nextComposites true).output
      ((SignatureLexical.decodedMap toSite (identity next (nextComposites false).output (nextComposites true).output).code).value.apply
        ((targetProof old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites relation).term.name.apply point)) =
      ((transport old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites relation).square point).value :=
  nameAt_whole next (nextComposites false).output (nextComposites true).output toSite
    (transport old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites relation) point


/-- Restrict an actual declared source proof to the demanded site
    before transporting its whole native square. -/
def sourceSquares (certificate : MemberAt
    (identity old (oldComposites false).output (oldComposites true).output).code) :
    SquaresAt old (oldComposites false).output (oldComposites true).output fromSite where
  square point := (SignatureNativeCheckedTorusProofNames.read old _ _ certificate).square (fromSite.apply point)
  natural point sub :=
    let selected := SignatureNativeCheckedTorusProofNames.read old _ _ certificate
    (selected.natural (fromSite.apply point) sub).trans
      (congrArg (fun cube => (selected.square cube).value) (fromSite.natural point sub))

/-- A declared source proof at the originally checked code gives a
    native target proof over the changed arity. -/
def transportDeclared (certificate : MemberAt
    (identity old (oldComposites false).output (oldComposites true).output).code) :
    MemberAt (toSite.thenMap (identity next (nextComposites false).output (nextComposites true).output).code) :=
  targetProof old next fromSite toSite family reads oldConverts nextConverts oldComposites nextComposites
    (sourceSquares old fromSite oldConverts oldComposites certificate)

end
end NatCubical.Glue.Sections.SignatureNativeTorusJTransport
