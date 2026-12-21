import CubicalSignatureKaposiKovacsDisplayedCodeJNativeSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJPathSpecialization

open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedDisplay openedErase PathInput)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder relativePointed relativeCode pointPredicate promotedPoint liftedPoint liftedPoint_projects liftedPoint_predicate
   readPointPredicate displayedPointed universalPredicates)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (codePointedMap)
open BasedIdentity (PointedFamily PointedMap)
open BoundSides (CubeSub)

universe u

noncomputable section

section Frames

variable {host : Host.{u}} {first next : Scope.{u}} {P Q : Context.{u}}
  {before : Map P first.total} {after : Map Q next.total}
  {oldSource nextSource : RawTerm} (old : CheckedCode host before oldSource)
  (current : CheckedCode host after nextSource) (change : Map Q P)

/-- The comparison changes only the contextual parameter in the
displayed code family. The full universal predicate is retained. -/
def valueMap : Map (displayedPointed current).total (displayedPointed old).total where
  apply value := ⟨⟨change.apply value.1.1, value.1.2⟩, value.2⟩
  natural value sub :=
    Sigma.ext (Sigma.ext (change.natural value.1.1 sub) (heq_of_eq rfl)) (heq_of_eq rfl)

theorem value_map_reads :
    (valueMap old current change).thenMap (readPointPredicate old) = readPointPredicate current :=
  Map.equal_of_apply_eq fun _ => rfl

variable (promoted : promotedPoint current = change.thenMap (promotedPoint old))

include promoted in
theorem promoted_name :
    after.thenMap current.code.name = change.thenMap (before.thenMap old.code.name) :=
  current.witness.over.symm.trans
    ((congrArg (fun map => map.thenMap (universalPredicates.{u}).family.projection) promoted).trans
      (congrArg change.thenMap old.witness.over))

/-- A strict comparison of the chosen start predicates determines the
displayed pointed frame map. -/
def pointedMap : PointedMap (displayedPointed current) (displayedPointed old) change where
  values := ⟨valueMap old current change, fun _ => rfl⟩
  point entry := by
    apply ((universalPredicates.{u}).family.reindexLift (relativeCode old)).ext
    · let ordinary := codePointedMap change (before.thenMap old.code.name) (after.thenMap current.code.name)
        (promoted_name old current change promoted).symm
      exact (congrArg ordinary.values.value.apply (liftedPoint_projects current entry)).trans
        ((ordinary.point entry).trans (liftedPoint_projects old (change.apply entry)).symm)
    · exact (liftedPoint_predicate current entry).trans
        ((congrArg (fun map => map.apply entry) promoted).trans (liftedPoint_predicate old (change.apply entry)).symm)

/-- Replacing the contextual parameter and erasing the predicate
commute on the entire based argument. -/
theorem erasure_square (native : Map next.total first.total)
    (names : native.thenMap old.code.name = current.code.name)
    (square : change.thenMap before = after.thenMap native) :
    (pointedMap old current change promoted).basedMap.thenMap (openedErase old) =
      (openedErase current).thenMap (codePointedMap native old.code.name current.code.name names).basedMap := by
  apply Map.equal_of_apply_eq
  intro d input
  exact PointedFamily.Based.equal (congrArg (fun map => map.apply input.parameter) square)
    (Sigma.ext (congrArg (fun map => map.apply input.path.1.1) square) (heq_of_eq rfl))

end Frames

section Extensionality

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source : RawTerm} (annotation : CheckedCode host over source)

/-- The whole displayed based argument is determined by its parameter
and the complete universal predicate cube. -/
theorem based_equal {d : Nat} {left right : (openedDisplay annotation).At d}
    (parameter : left.parameter = right.parameter)
    (predicate : (readPointPredicate annotation).apply left.path =
      (readPointPredicate annotation).apply right.path) :
    left = right := by
  apply PointedFamily.Based.equal parameter
  apply ((universalPredicates.{u}).family.reindexLift (relativeCode annotation)).ext
  · apply Sigma.ext
    · exact (left.along.trans (congrArg (fun point => P.restrict point CubeSub.weaken) parameter)).trans right.along.symm
    · exact heq_of_eq (congrArg Sigma.fst predicate)
  · exact predicate

end Extensionality

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (boundInput)

abbrev outerParameter := motiveParameter domain

theorem inherited_native_name :
    inheritedBody.code.name = (binder domain).forget.thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive previous (binder domain)).variable_code domain.checked)).2

theorem inherited_promoted :
    promotedPoint inheritedBody = outerParameter.thenMap (promotedPoint domain) := rfl

/-- The actual later universe frame projects to the original frame. -/
abbrev inheritedPointedMap := pointedMap domain inheritedBody outerParameter inherited_promoted

theorem inherited_erases :
    inheritedPointedMap.basedMap.thenMap (openedErase domain) =
      (openedErase inheritedBody).thenMap
        (codePointedMap (binder domain).forget domain.code.name inheritedBody.code.name inherited_native_name.symm).basedMap :=
  erasure_square domain inheritedBody outerParameter inherited_promoted
    (binder domain).forget inherited_native_name.symm (opening_square domain)

private theorem bound_path_predicate {d : Nat} (entry : (openedDisplay domain).At d) :
    (readPointPredicate inheritedBody).apply ((boundInput.displayed.apply entry).path) =
      (readPointPredicate domain).apply entry.path := rfl

/-- Comparing the displayed frames takes the proof bound in the outer
motive, after specializing at displayed reflexivity, to the complete
actual displayed reflexivity argument of the original elimination. -/
theorem actual_path_specializes :
    ((displayedPointed domain).reflexivity.thenMap boundInput.displayed).thenMap inheritedPointedMap.basedMap =
      (PathInput.reflexive domain rfl).displayed := by
  apply Map.equal_of_apply_eq
  intro d entry
  apply based_equal domain rfl
  let actual := (displayedPointed domain).reflexivity.apply entry
  exact (congrArg (fun map => map.apply ((boundInput.displayed.apply actual).path))
    (value_map_reads domain inheritedBody outerParameter)).trans (bound_path_predicate actual)

end Actual
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJPathSpecialization
