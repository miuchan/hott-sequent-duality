import CubicalSignatureNativeMixedCornerReplay
import CubicalSignatureNativeTorusCornerReplay
import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeTorusMixedCornerExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex loopAnnotation motive composite atMember_of_core)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap meet)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeCornerPrimitiveReplay (Codes Members)
open SignatureNativeMixedCornerReplay (method_check reflect_congr reflect)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {host : Host.{u}} {old : Scope.{u}} (before : PrefixRead host old) (side : Bool)

/-- The extra local is a copy of the exact already checked method value.
    Appending it leaves the four original torus variable positions fixed. -/
structure MethodAlias where
  value : Value old.total
  selected : RawTerm.elaborate host old (.variable (loopIndex side)) = some value
  erased : value.eraseCore = some (.member before.loopCode (before.loop side))

def alias : MethodAlias before side := by
  have existsRead : Nonempty (MethodAlias before side) := by
    obtain ⟨value, found, erased⟩ := Option.bind_eq_some_iff.mp (before.loopAt side)
    exact ⟨⟨value, found, erased⟩⟩
  exact Classical.choice existsRead

variable {before side} (selected : MethodAlias before side)

namespace MethodAlias

def scope : Scope.{u} := { old with locals := old.locals ++ [selected.value] }

abbrev newSlot (_selected : MethodAlias before side) : Nat := old.locals.length

private theorem oldValue {slot : Nat} {value : Value old.total}
    (read : RawTerm.elaborate host old (.variable slot) = some value) :
    RawTerm.elaborate host selected.scope (.variable slot) = some value := by
  have before : old.locals[slot]? = some value := read
  obtain ⟨active, _⟩ := List.getElem?_eq_some_iff.mp before
  exact (List.getElem?_append_left active).trans before

private theorem oldMember {slot : Nat} {found : Synthesized old.total}
    (read : (RawTerm.elaborate host old (.variable slot)).bind Value.eraseCore = some found) :
    (RawTerm.elaborate host selected.scope (.variable slot)).bind Value.eraseCore = some found := by
  obtain ⟨value, localAt, erased⟩ := Option.bind_eq_some_iff.mp read
  exact Option.bind_eq_some_iff.mpr ⟨value, selected.oldValue localAt, erased⟩

def retained : PrefixRead host selected.scope where
  domain := before.domain
  domainAt := by
    apply code_iff_erase.mpr
    exact selected.oldMember (code_iff_erase.mp before.domainAt)
  point := before.point
  pointAt := selected.oldMember before.pointAt
  loop := before.loop
  loopAt side := selected.oldMember (before.loopAt side)

theorem appended : (RawTerm.elaborate host selected.scope (.variable selected.newSlot)).bind Value.eraseCore =
    some (.member selected.retained.loopCode (selected.retained.loop side)) := by
  apply Option.bind_eq_some_iff.mpr
  refine ⟨selected.value, ?_, selected.erased⟩
  change (old.locals ++ [selected.value])[old.locals.length]? = some selected.value
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The alternate term is genuine different source syntax. Its method
    occurs at a new original lexical address. -/
def alternate : RawTerm :=
  .memberJ (.variable 3) (.variable 2) motive (.variable selected.newSlot) (.variable 2) (.variable (loopIndex (!side)))

theorem alternate_distinct : selected.alternate ≠ composite side := by
  intro same
  change RawTerm.memberJ _ _ _ (.variable selected.newSlot) _ _ = RawTerm.memberJ _ _ _ (.variable (loopIndex side)) _ _ at same
  have sameIndex : selected.newSlot = loopIndex side := RawTerm.variable.inj (RawTerm.memberJ.inj same).2.2.2.1
  have present : old.locals[loopIndex side]? = some selected.value := selected.selected
  obtain ⟨bounded, _⟩ := List.getElem?_eq_some_iff.mp present
  exact (Nat.lt_irrefl old.locals.length) (by simpa only [← sameIndex] using bounded)

theorem alternate_reads (converts : Reflexive host) :
    RawTerm.elaborate host selected.scope selected.alternate = RawTerm.elaborate host selected.scope (composite side) := by
  obtain ⟨original, chosen, _, _, _⟩ := selected.retained.composite_reads converts side
  have method : (RawTerm.elaborate host selected.scope (.variable selected.newSlot)).bind Value.eraseCore =
      some original.fixed.premises.method :=
    selected.appended.trans ((selected.retained.loopAt side).symm.trans original.fixed.premises.methodAt)
  exact (method_check original method).trans original.checks.symm

abbrev firstWritten : RawTerm := .memberRefl loopAnnotation (composite side)

def secondWritten : RawTerm := .memberRefl loopAnnotation selected.alternate

theorem written_distinct : firstWritten (side := side) ≠ selected.secondWritten := by
  intro same
  exact selected.alternate_distinct (RawTerm.memberRefl.inj same).2.symm

theorem nested_reads (converts : Reflexive host) :
    RawTerm.elaborate host selected.scope selected.secondWritten =
      RawTerm.elaborate host selected.scope (firstWritten (side := side)) :=
  reflect_congr (selected.alternate_reads converts)

end MethodAlias

variable (converts : Reflexive host)

/-- Distinct written nested terms share a checked replay at their actual
    original lexical corner. The top code is recovered from native checking. -/
structure CommonRead (face : CofibrantParameterFace Cofibrations.original selected.scope.base) where
  code : Map selected.scope.total russellUniverse.{u}
  first : Checked host selected.scope (MethodAlias.firstWritten (side := side)) code
  second : Checked host selected.scope selected.secondWritten code
  common : Checked host (restrictScope selected.scope face) (MethodAlias.firstWritten (side := side))
    ((lexicalMap selected.scope face).thenMap code)
  left : MemberChart (lexicalMap selected.scope face) first.member common.member
  right : MemberChart (lexicalMap selected.scope face) second.member common.member

private theorem retag_checked {S : Scope.{u}} {source : RawTerm} {first next : Map S.total russellUniverse.{u}}
    (same : first = next) (read : Checked host S source first) :
    ∃ retagged : Checked host S source next, observeMember retagged.member = observeMember read.member := by
  cases same
  exact ⟨read, rfl⟩

/-- Replay the actual dependent J, and then its enclosing native
    reflexivity, on the original face. The alternate parent is accepted
    from exact child congruence, rather than a supplied proof chart. -/
def commonRead (face : CofibrantParameterFace Cofibrations.original selected.scope.base) : CommonRead selected face := by
  have existence : Nonempty (CommonRead selected face) := by
    let change := lexicalMap selected.scope face
    let transport := SignatureNativeTorusCornerReplay.restrictPrefix selected.retained face
    let bases := SignatureNativeTorusCornerReplay.replay (next := restrictScope selected.scope face)
      selected.retained change transport converts side
    let domain : Codes (old := selected.scope) (next := restrictScope selected.scope face) host change loopAnnotation :=
      ⟨Term.named selected.retained.loopCode, Term.named transport.after.loopCode,
        selected.retained.loopAnnotation_reads converts, transport.after.loopAnnotation_reads converts,
        memberMeaning_code_along transport.point transport.point⟩
    let point : Members (old := selected.scope) (next := restrictScope selected.scope face) host change (composite side) :=
      ⟨selected.retained.loopCode, change.thenMap selected.retained.loopCode, bases.original.member, bases.shifted.member,
        Option.bind_eq_some_iff.mpr ⟨_, bases.original.checked, bases.original.erased⟩,
        Option.bind_eq_some_iff.mpr ⟨_, bases.shifted.checked, bases.shifted.erased⟩, bases.chart⟩
    let actual := reflect (old := selected.scope) (next := restrictScope selected.scope face)
      (type := loopAnnotation) (point := composite side) change
      (ConversionReplay.of_reflexive (fun _ code => converts code)) domain point
      (atMember_of_core converts (code := domain.first) point.read)
    obtain ⟨firstValue, firstAt, firstErase⟩ := Option.bind_eq_some_iff.mp actual.read
    obtain ⟨cornerValue, cornerAt, cornerErase⟩ := Option.bind_eq_some_iff.mp actual.reread
    let first : Checked host selected.scope (MethodAlias.firstWritten (side := side)) actual.oldCode :=
      ⟨firstValue, firstAt, actual.first, firstErase⟩
    let next : Checked host (restrictScope selected.scope face) (MethodAlias.firstWritten (side := side)) actual.nextCode :=
      ⟨cornerValue, cornerAt, actual.second, cornerErase⟩
    obtain ⟨corner, observed⟩ := retag_checked actual.chart.code_exact next
    let originalChart : MemberChart change first.member corner.member := ⟨rfl, observed.trans actual.chart.observed⟩
    exact ⟨⟨actual.oldCode, first,
      ⟨firstValue, (selected.nested_reads converts).trans firstAt, actual.first, firstErase⟩,
      corner, originalChart, originalChart⟩⟩
  exact Classical.choice existence


section ActualMixed

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck cornerFace RefinedRead refinementLeft refinementRight)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeIdentityTranslation (erase_member)

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {site : Site P.paths selected.scope} {declared : RawTerm} {target : Target entry host site declared}

abbrev Spelling (written : RawTerm) :=
  written = MethodAlias.firstWritten (side := side) ∨ written = selected.secondWritten

include converts in
private theorem normalized (clause : Clause target motion) (fits : Spelling selected clause.written) :
    RawTerm.elaborate host selected.scope (MethodAlias.firstWritten (side := side)) = some clause.read.lexical := by
  rcases fits with first | second
  · exact (congrArg (RawTerm.elaborate host selected.scope) first).symm.trans clause.read.checked
  · exact (selected.nested_reads converts).symm.trans
      ((congrArg (RawTerm.elaborate host selected.scope) second).symm.trans clause.read.checked)

private def checkedAt {A E : Scope.{u}} {source : RawTerm} {first next : Map A.total russellUniverse.{u}}
    (change : Map E.total A.total) (before : MemberAt first) (after : MemberAt next)
    (same : Synthesized.member first before = .member next after)
    (shifted : Checked host E source (change.thenMap first)) (chart : MemberChart change before shifted.member) :
    {read : Checked host E source (change.thenMap next) // MemberChart change after read.member} := by
  cases same
  exact ⟨shifted, chart⟩

/-- Derive the corner's actual checked value at the old declared output
    code, regardless of which original lexical spelling requested it. -/
def onClause (clause : Clause target motion) (fits : Spelling selected clause.written) (face : Guard selected.scope.base) :
    {read : Checked host (restrictScope selected.scope face) (MethodAlias.firstWritten (side := side))
      ((lexicalMap selected.scope face).thenMap target.code.name) //
      MemberChart (lexicalMap selected.scope face) clause.selected read.member} :=
  let shared := commonRead selected converts face
  let exactValue := Option.some.inj (shared.first.checked.symm.trans (normalized selected converts clause fits))
  let erased := Option.some.inj (shared.first.erased.symm.trans
    ((congrArg Value.eraseCore exactValue).trans (erase_member host clause.checked)))
  checkedAt (A := selected.scope) (E := restrictScope selected.scope face) (source := MethodAlias.firstWritten (side := side))
    (lexicalMap selected.scope face) shared.first.member clause.selected erased shared.common shared.left

def faceCheck (clause : Clause target motion) (fits : Spelling selected clause.written) : FaceCheck clause :=
  let found := onClause selected converts clause fits clause.face
  ⟨MethodAlias.firstWritten (side := side), found.val, found.property⟩

include converts in
private theorem selected_same (first next : Clause target motion)
    (left : Spelling selected first.written) (right : Spelling selected next.written) :
    first.selected = next.selected := by
  have lexical := Option.some.inj ((normalized selected converts first left).symm.trans (normalized selected converts next right))
  have same := Option.some.inj ((erase_member host first.checked).symm.trans
    ((congrArg Value.eraseCore lexical).trans (erase_member host next.checked)))
  exact eq_of_heq (Synthesized.member.inj same).2

variable {I : Type v} (clauses : I → Clause target motion) (fits : ∀ i, Spelling selected (clauses i).written)
  (i j : I) {J : Type u} (refinements : J → Guard selected.scope.base) (cover : Cover (cornerFace clauses i j) refinements)

/-- These two original spellings can occur in any order at a mixed
    corner. The ordinary Čech assembler gets both actual replay charts. -/
def refinedRead (k : J) : RefinedRead clauses (fun i => faceCheck selected converts (clauses i) (fits i))
    i j refinements cover k := by
  let actual := onClause selected converts (clauses i) (fits i) (refinements k)
  let first := faceCheck selected converts (clauses i) (fits i)
  let next := faceCheck selected converts (clauses j) (fits j)
  have common := selected_same selected converts (clauses i) (clauses j) (fits i) (fits j)
  refine ⟨MethodAlias.firstWritten (side := side), _, actual.val, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · exact actual.property.observed.trans
      (congrArg (refinementLeft clauses i j refinements cover k).thenMap first.original.observed.symm)
  · exact actual.property.observed.trans
      ((congrArg (fun member => (lexicalMap selected.scope (refinements k)).thenMap (observeMember member)) common).trans
        (congrArg (refinementRight clauses i j refinements cover k).thenMap next.original.observed.symm))

open SignatureNativePrefixCheckedBoundaryCech (patches refinedCornerCover)
open SignatureNativeLexicalCechDescent (CornerCover)

variable (full : Guard selected.scope.base) (wholeCover : Cover full (fun i => (clauses i).face))

def literalCorner : CornerCover
    (patches clauses full wholeCover (fun i => faceCheck selected converts (clauses i) (fits i)) i)
    (patches clauses full wholeCover (fun i => faceCheck selected converts (clauses i) (fits i)) j) :=
  let refinements : PUnit.{u+1} → Guard selected.scope.base := fun _ => cornerFace clauses i j
  let cover : Cover (cornerFace clauses i j) refinements := ⟨fun _ =>
    ⟨fun active => ⟨PUnit.unit, active⟩, fun ⟨_, active⟩ => active⟩⟩
  refinedCornerCover clauses full wholeCover (fun i => faceCheck selected converts (clauses i) (fits i))
    i j refinements cover (refinedRead selected converts clauses fits i j refinements cover)

/-- Compile an original guard union whose clauses mix the two different
    checked nested spellings, with no supplied common replay. -/
def compile := SignatureNativePrefixCheckedBoundaryCech.rule clauses full wholeCover
  (fun i => faceCheck selected converts (clauses i) (fits i))
  (fun i j => literalCorner selected converts clauses fits i j full wholeCover)

end ActualMixed

section Closed

open SignatureNativePrefixSignedClockSystems (ClockCube face face_holds)
open SignatureNativePrefixSignedCornerCharts (meet_holds)
open SignatureNativeCheckedTorus (equalityHost prefixRead)

private abbrev initial := Scope.empty (ClockCube.{0} 2)

/-- The closed host and its four real native torus declarations select
    the method alias. No synthetic method or identity proof is supplied. -/
def closedAlias := alias (prefixRead initial equalityHost) false

private abbrev leftFace := face (0 : Fin 2) false
private abbrev rightFace := face (1 : Fin 2) true

def mixedFace : CofibrantParameterFace Cofibrations.original closedAlias.scope.base := meet leftFace rightFace

/-- This original intersection is a genuine mixed signed corner, with
    the lower first coordinate and upper second coordinate. -/
theorem mixedFace_inhabited : ∃ point : closedAlias.scope.base.At 0, mixedFace.Holds point := by
  let name : (ClockCube.{0} 2).At 0 := ⟨Quot.mk _ (Fin.cases .bottom (fun _ => .top))⟩
  exact ⟨name, (meet_holds leftFace rightFace name).mpr
    ⟨(face_holds (0 : Fin 2) false name).mpr rfl, (face_holds (1 : Fin 2) true name).mpr rfl⟩⟩

/-- Both distinct written nested clauses recheck at the literal
    lower/upper intersection in the closed native host. -/
def closedMixed : CommonRead closedAlias mixedFace := commonRead closedAlias (fun _ => rfl) mixedFace

theorem closed_distinct : MethodAlias.firstWritten (side := false) ≠ closedAlias.secondWritten :=
  closedAlias.written_distinct

end Closed

end
end NatCubical.Glue.Sections.SignatureNativeTorusMixedCornerExample
