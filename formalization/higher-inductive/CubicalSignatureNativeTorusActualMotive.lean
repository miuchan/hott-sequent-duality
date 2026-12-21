import CubicalSignatureNativeTorusMotiveName
import CubicalSignatureNativeCodedPathMotive

namespace NatCubical.Glue.Sections.SignatureNativeTorusActualMotive

open BoundSides (CubeSub)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeTorusCells (Cell BasedSquare)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex)
open SignatureNativeTorusCheckedFillers (data loop motive basedArgument filler)
open SignatureNativeTorusMotiveName (originalFamily canonical)
open BasedIdentity.CodedPathMotive (encoding encodeDecoded encoding_precompose filler_read eliminate_read)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope) (side : Bool)

private theorem line_ext {P C F : Presheaf.{u}} {over : Map F C} {first next : PathLine P over}
    (sameLine : @first.line = @next.line) (sameEnds : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases sameLine
  cases sameEnds
  rfl

/-- Whenever a simultaneous argument substitution keeps the exterior
    parameter and returns to the point, the whole written motive path
    specializes to the original loop family. -/
theorem specialized_line (sub : Map scope.total prefixRead.binder.scope)
    (parameter : sub.thenMap prefixRead.binder.forget = Map.identityMap scope.total)
    (endpoint : sub.thenMap prefixRead.binder.endpoint = prefixRead.point.term.name) :
    (canonical prefixRead side).precompose sub = prefixRead.loopIdentity.line := by
  apply line_ext
  · funext d point
    exact congrArg (fun name => scope.total.restrict (name.apply point) CubeSub.weaken) parameter
  · funext face
    apply Map.equal_of_apply_eq
    intro d point
    cases face
    · have first := SignatureNativeTorusCheckedFillers.loop_end prefixRead side false
      exact (congrArg (fun map => map.apply (prefixRead.binder.forget.apply (sub.apply point))) first).trans
        (congrArg (fun map => prefixRead.point.term.name.apply (map.apply point)) parameter)
    · exact congrArg (fun map => map.apply point) endpoint

theorem reflexive_line :
    (canonical prefixRead side).precompose prefixRead.binder.refl = prefixRead.loopIdentity.line :=
  specialized_line prefixRead side prefixRead.binder.refl
    (Map.equal_of_apply_eq prefixRead.binder.refl_over) (Map.equal_of_apply_eq prefixRead.binder.refl_endpoint)

theorem argument_line :
    (canonical prefixRead side).precompose (prefixRead.writtenArguments side).identity = prefixRead.loopIdentity.line :=
  specialized_line prefixRead side (prefixRead.writtenArguments side).identity
    (Map.equal_of_apply_eq (prefixRead.writtenArguments side).parameter_at)
    (Map.equal_of_apply_eq (prefixRead.writtenArguments side).endpoint_at)

section Recode

variable {d : Nat} {line : PathLine scope.total (originalFamily prefixRead).family.projection}
  (same : line = prefixRead.loopIdentity.line)
  (value : (Russell.decodeFibrant prefixRead.loopCode).family.total.At d)

private def recode : (Russell.decodeFibrant (StrictSmallDisplayedPaths.code (originalFamily prefixRead) line)).family.total.At d :=
  same.symm ▸ value

private theorem recode_parameter : (recode prefixRead same value).1 = value.1 := by
  cases same
  rfl

private theorem recode_observation :
    (Russell.decoded.reindexFamilyMap (StrictSmallDisplayedPaths.code (originalFamily prefixRead) line)).value.apply
      (recode prefixRead same value) =
        (Russell.decoded.reindexFamilyMap prefixRead.loopCode).value.apply value := by
  cases same
  rfl

include same in
private theorem recode_path :
    ((encodeDecoded (originalFamily prefixRead) line).value.apply (recode prefixRead same value)).2.value =
      (prefixRead.loopIdentity.proofDecode.apply value).2.value := by
  cases same
  let meaning := prefixRead.loopIdentity
  have compare (source : Fibrant.{u+1,u} scope.total) (equal : source = meaning.family)
      (point : source.family.total.At d) :
      ((show FamilyMap source.family.projection meaning.line.displayed.projection (Map.identityMap _) from
        equal.symm ▸ (StrictSmallDisplayedPaths.presentation meaning.ambient meaning.line).encode).value.apply point).2.value =
      ((SmallDisplayedPaths.encodeMap meaning.ambient meaning.line).apply
        ((show Map source.family.total meaning.family.family.total from
          equal ▸ Map.identityMap source.family.total).apply point)).2.value := by
    subst source
    rfl
  exact compare _ meaning.code_decodes value

end Recode

variable (converts : Reflexive host)
variable (call : JRead host scope (prefixRead.center converts).start SignatureNativeTorusCompositeSource.motive
  (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))))

abbrev coded := (prefixRead.original converts side call).fixed.premises.data.decoded

abbrev readPath :=
  encoding (originalFamily prefixRead) (canonical prefixRead side) (coded prefixRead side converts call)
    (SignatureNativeTorusMotiveName.prepared_code prefixRead side converts call)

/-- The prepared method of the actual native J reads exactly the
    canonical method of the ambient path motive. -/
theorem method_reads :
    (coded prefixRead side converts call).method.thenMap (readPath prefixRead side converts call).value =
      (motive prefixRead side).method := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let closure := coded prefixRead side converts call
  let methodValue := closure.method.apply parameter
  let selected := (prefixRead.loop side).term.name.apply parameter
  let same := reflexive_line prefixRead side
  let old := recode prefixRead same selected
  have oldAt : old.1 = parameter :=
    (recode_parameter prefixRead same selected).trans ((prefixRead.loop side).atParameter parameter)
  have atRefl : methodValue.1 = prefixRead.binder.refl.apply old.1 :=
    (closure.overMethod parameter).trans (congrArg prefixRead.binder.refl.apply oldAt).symm
  have observed :
      (Russell.decoded.reindexFamilyMap closure.codes).value.apply methodValue =
        (Russell.decoded.reindexFamilyMap
          (StrictSmallDisplayedPaths.code (originalFamily prefixRead)
            ((canonical prefixRead side).precompose prefixRead.binder.refl))).value.apply old :=
    (congrArg (fun map => map.apply parameter) (prefixRead.original_method converts side call)).symm.trans
      (recode_observation prefixRead same selected).symm
  have encoded := encoding_precompose (originalFamily prefixRead) (canonical prefixRead side) closure
    (SignatureNativeTorusMotiveName.prepared_code prefixRead side converts call)
    prefixRead.binder.refl old methodValue atRefl observed
  have base : ((readPath prefixRead side converts call).value.apply methodValue).1 =
      ((motive prefixRead side).method.apply parameter).1 :=
    ((readPath prefixRead side converts call).over methodValue).trans (closure.overMethod parameter)
  exact Sigma.ext base (PathLine.Member.heq_value base
    (encoded.trans (recode_path prefixRead same selected)))

theorem actual_filler {d : Nat} (parameter : scope.total.At d) :
    (readPath prefixRead side converts call).value.apply
      ((coded prefixRead side converts call).motive.filler
        ((prefixRead.original converts side call).fixed.result.arguments.identity.apply parameter)) =
      (motive prefixRead side).filler (basedArgument prefixRead side parameter) := by
  let standard := motive prefixRead side
  exact (filler_read (originalFamily prefixRead) (canonical prefixRead side) (coded prefixRead side converts call)
    (SignatureNativeTorusMotiveName.prepared_code prefixRead side converts call)
    standard.method standard.atMethod (method_reads prefixRead side converts call) _).trans
      (congrArg standard.filler
        (SignatureNativeTorusCheckedFillers.argument_from_check prefixRead converts side call parameter))

theorem actual_elimination {d : Nat} (parameter : scope.total.At d) :
    (readPath prefixRead side converts call).value.apply
      ((coded prefixRead side converts call).motive.eliminate
        ((prefixRead.original converts side call).fixed.result.arguments.identity.apply parameter)) =
      (motive prefixRead side).eliminate (basedArgument prefixRead side parameter) := by
  let standard := motive prefixRead side
  exact (eliminate_read (originalFamily prefixRead) (canonical prefixRead side) (coded prefixRead side converts call)
    (SignatureNativeTorusMotiveName.prepared_code prefixRead side converts call)
    standard.method standard.atMethod (method_reads prefixRead side converts call) _).trans
      (congrArg standard.eliminate
        (SignatureNativeTorusCheckedFillers.argument_from_check prefixRead converts side call parameter))

/-- The emitted lexical member, decoded by its actual loop-type
    chart, is the top edge of the canonical whole J filler. -/
theorem emitted_value (output : MemberAt prefixRead.loopCode)
    (returned : call.result.output = .member prefixRead.loopCode output)
    {d : Nat} (parameter : scope.total.At d) :
    (prefixRead.loopIdentity.proofDecode.apply (output.term.name.apply parameter)).2.value =
      (filler prefixRead side parameter).result := by
  let closure := coded prefixRead side converts call
  let sub := (prefixRead.writtenArguments side).identity
  let computed := closure.motive.eliminate (sub.apply parameter)
  let selected := output.term.name.apply parameter
  let same := argument_line prefixRead side
  let old := recode prefixRead same selected
  have oldAt : old.1 = parameter :=
    (recode_parameter prefixRead same selected).trans (output.atParameter parameter)
  have atArgument : computed.1 = sub.apply old.1 :=
    (closure.motive.eliminate_at (sub.apply parameter)).trans (congrArg sub.apply oldAt).symm
  have view := prefixRead.original_result converts side call
  rw [returned] at view
  have seen :
      (Russell.decoded.reindexFamilyMap closure.codes).value.apply computed =
        (Russell.decoded.reindexFamilyMap prefixRead.loopCode).value.apply selected :=
    congrArg (fun map => map.apply parameter) (Option.some.inj view).symm
  have encoded := encoding_precompose (originalFamily prefixRead) (canonical prefixRead side) closure
    (SignatureNativeTorusMotiveName.prepared_code prefixRead side converts call) sub old computed atArgument
    (seen.trans (recode_observation prefixRead same selected).symm)
  have canonicalRead : (readPath prefixRead side converts call).value.apply computed =
      (motive prefixRead side).eliminate (basedArgument prefixRead side parameter) := by
    have actual := actual_elimination prefixRead side converts call parameter
    rw [prefixRead.original_arguments converts side call] at actual
    exact actual
  exact ((encoded.trans (recode_path prefixRead same selected)).symm.trans
    (congrArg (fun member => member.2.value) canonicalRead)).trans
      (SignatureNativeTorusCheckedFillers.filler_result prefixRead side parameter).symm

/-- Each raw composition order has its original checked J and its
    ordinary emitted member at the complete loop code. -/
structure CheckedComposition (prefixRead : PrefixRead host scope) (converts : Reflexive host) (side : Bool) where
  call : JRead host scope (prefixRead.center converts).start SignatureNativeTorusCompositeSource.motive
    (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side)))
  output : MemberAt prefixRead.loopCode
  returned : call.result.output = .member prefixRead.loopCode output

theorem checked_composition : Nonempty (CheckedComposition prefixRead converts side) := by
  obtain ⟨⟨center, call⟩, output, _, named, exactCenter⟩ := prefixRead.composite_reads converts side
  change center = prefixRead.center converts at exactCenter
  subst center
  exact ⟨⟨call, output, Value.core.inj named⟩⟩

/-- At every exterior cube, the literal torus cell is equivalent to an
    identity between the genuinely emitted results of the two original
    written native J calls, with both endpoints fixed. -/
theorem cell_iff_emitted (first : CheckedComposition prefixRead converts false)
    (next : CheckedComposition prefixRead converts true) {d : Nat} (parameter : scope.total.At d) :
    Nonempty (Cell (SignatureNativeTorusCheckedFillers.loopsAt prefixRead false parameter)) ↔
      Nonempty (BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
        (prefixRead.loopIdentity.proofDecode.apply (first.output.term.name.apply parameter)).2.value
        (prefixRead.loopIdentity.proofDecode.apply (next.output.term.name.apply parameter)).2.value) := by
  rw [emitted_value prefixRead false converts first.call first.output first.returned parameter,
    emitted_value prefixRead true converts next.call next.output next.returned parameter]
  exact SignatureNativeTorusCheckedFillers.cell_iff_canonical_composites prefixRead parameter

end
end NatCubical.Glue.Sections.SignatureNativeTorusActualMotive
