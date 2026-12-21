import CubicalSignatureNativeTorusCompositeSource
import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureDeclaredVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorus

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType SignatureDerives checkSignature_iff)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureLexicalChartReindex (MemberChart eraseCore_weaken_member)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureSurface.Binding (memberMeaning)
open SignatureNativeTorusCompositeSource (Reflexive PrefixRead loopIndex squareCode squareType)

universe u

noncomputable section

private structure MemberEntry (scope : Scope.{u}) (index : Nat) (type : Map scope.total russellUniverse.{u}) where
  value : Value scope.total
  lookup : scope.locals[index]? = some value
  member : MemberAt type
  erased : value.eraseCore = some (.member type member)

namespace MemberEntry

variable {scope : Scope.{u}} {index : Nat} {type : Map scope.total russellUniverse.{u}}
  (entry : MemberEntry scope index type)

private theorem reads (host : Host.{u}) :
    (RawTerm.elaborate host scope (.variable index)).bind Value.eraseCore = some (.member type entry.member) :=
  Option.bind_eq_some_iff.mpr ⟨_, entry.lookup, entry.erased⟩

private def retag {next : Map scope.total russellUniverse.{u}} (same : type = next) : MemberEntry scope index next :=
  same ▸ entry

private abbrev decoded (code : Term scope.total russellUniverse.{u}) : TypeForm scope.total := .decoded code

private def fresh (code : Term scope.total russellUniverse.{u}) :
    MemberEntry (scope.bind (decoded code)) 0 ((baseProjection (decoded code)).thenMap code.name) :=
  ⟨Value.boundVariable (TypeAt.here (decoded code)), rfl,
    SignatureLexical.member (baseProjection (decoded code)) code.name (hereMap (decoded code)).value
      (hereMap (decoded code)).over, rfl⟩

variable (form : TypeForm scope.total)
  {nextType : Map (scope.bind form).total russellUniverse.{u}} (same : nextType = (baseProjection form).thenMap type)

include same in
private theorem weakened : ∃ next : MemberAt nextType,
    (entry.value.weaken (baseProjection form)).eraseCore = some (.member nextType next) ∧
      MemberChart (baseProjection form) entry.member next := by
  obtain ⟨shifted, next, erased, chart⟩ := eraseCore_weaken_member (baseProjection form) entry.erased
  have equal := chart.code_exact.trans same.symm
  subst shifted
  exact ⟨next, erased, chart⟩

private def weaken : MemberEntry (scope.bind form) (index + 1) nextType where
  value := entry.value.weaken (baseProjection form)
  lookup := ((ScopeWeakening.bind scope form).locals index).trans (congrArg (Option.map _) entry.lookup)
  member := Classical.choose (entry.weakened form same)
  erased := (Classical.choose_spec (entry.weakened form same)).1

private theorem weaken_chart : MemberChart (baseProjection form) entry.member (entry.weaken form same).member :=
  (Classical.choose_spec (entry.weakened form same)).2

end MemberEntry

private structure Frame (scope : Scope.{u}) (typeIndex pointIndex : Nat) where
  domain : CodeEntry scope typeIndex
  point : MemberEntry scope pointIndex domain.code.name

namespace Frame

variable {scope : Scope.{u}} {typeIndex pointIndex : Nat} (frame : Frame scope typeIndex pointIndex)

private abbrev loopCode := Term.named (memberMeaning frame.point.member frame.point.member).code
private abbrev loopFormation : TypeForm scope.total := .decoded frame.loopCode
private abbrev loopScope := scope.bind frame.loopFormation

private def under (form : TypeForm scope.total) : Frame (scope.bind form) (typeIndex + 1) (pointIndex + 1) :=
  ⟨frame.domain.weaken form, frame.point.weaken form (frame.domain.weaken_name form)⟩

private theorem loop_weakens (form : TypeForm scope.total) :
    (frame.under form).loopCode.name = (baseProjection form).thenMap frame.loopCode.name :=
  memberMeaning_code_along (frame.point.weaken_chart form (frame.domain.weaken_name form))
    (frame.point.weaken_chart form (frame.domain.weaken_name form))

private def freshLoop : MemberEntry frame.loopScope 0 (frame.under frame.loopFormation).loopCode.name :=
  (MemberEntry.fresh frame.loopCode).retag (frame.loop_weakens frame.loopFormation).symm

private theorem loop_checks (host : Host.{u}) (converts : Reflexive host) :
    RawType.Derives host scope
      (.decode (.memberIdentity (.variable typeIndex) (.variable pointIndex) (.variable pointIndex))) frame.loopFormation := by
  have finds := SignatureNativeTorusCompositeSource.atMember_of_core converts (code := frame.domain.code) (frame.point.reads host)
  apply RawType.Derives.decode
  exact code_iff_erase.mpr
    (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨frame.domain.code, frame.domain.read host, frame.point.member, frame.point.member, finds, finds, rfl⟩, rfl⟩)

end Frame

variable (initial : Scope.{u})

private abbrev universeScope := initial.bind .universeType
private abbrev originalCode := CodeEntry.fresh initial
private abbrev pointFormation : TypeForm (universeScope initial).total := .decoded (originalCode initial).code

private def pointed : Frame ((universeScope initial).bind (pointFormation initial)) 1 0 :=
  ⟨(originalCode initial).weaken (pointFormation initial),
    (MemberEntry.fresh (originalCode initial).code).retag
      ((originalCode initial).weaken_name (pointFormation initial)).symm⟩

private abbrev firstLoop := (pointed initial).under (pointed initial).loopFormation
private abbrev secondLoop := (firstLoop initial).under (firstLoop initial).loopFormation

/-- The actual bound context containing the two independent generic
    loops, the generic point and the generic universe. -/
abbrev loopScope : Scope.{u} := (firstLoop initial).loopScope

private abbrev pRead : MemberEntry (loopScope initial) 1 (secondLoop initial).loopCode.name :=
  (pointed initial).freshLoop.weaken (firstLoop initial).loopFormation
    ((firstLoop initial).loop_weakens (firstLoop initial).loopFormation)

private abbrev qRead : MemberEntry (loopScope initial) 0 (secondLoop initial).loopCode.name :=
  (firstLoop initial).freshLoop

variable (host : Host.{u})

/-- Recover every operand of the two composites from the four actual
    declarations. No lexical term or selected loop is supplied by the host. -/
def prefixRead : PrefixRead host (loopScope initial) where
  domain := (secondLoop initial).domain.code
  domainAt := (secondLoop initial).domain.read host
  point := (secondLoop initial).point.member
  pointAt := (secondLoop initial).point.reads host
  loop side := if side then (qRead initial).member else (pRead initial).member
  loopAt side := by
    cases side
    · exact (pRead initial).reads host
    · exact (qRead initial).reads host

def written : List RawType :=
  [.typeUniverse, .decode (.variable 0),
    .decode (.memberIdentity (.variable 1) (.variable 0) (.variable 0)),
    .decode (.memberIdentity (.variable 2) (.variable 1) (.variable 1)), squareType]

/-- The original checker reaches the four live operands of the final
    identity at the exact prefix scope. -/
theorem prefix_checks (converts : Reflexive host) :
    SignatureKaposiKovacsSyntax.checkSignature host initial written.dropLast = some (loopScope initial) :=
  (checkSignature_iff host).mpr (.extend (.typeUniverse initial)
    (.extend (.decode ((originalCode initial).read host))
      (.extend ((pointed initial).loop_checks host converts)
        (.extend ((firstLoop initial).loop_checks host converts) (.empty _)))))

/-- The five written Kaposi–Kovács declarations pass the original
    native checker, including the higher identity of the two written J terms. -/
theorem checks (converts : Reflexive host) :
    ∃ (square : Term (loopScope initial).total russellUniverse.{u}),
      RawTerm.code host (loopScope initial) squareCode = some square ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial written =
        some ((loopScope initial).bind (.decoded square)) := by
  obtain ⟨square, found⟩ := (prefixRead initial host).square_reads converts
  refine ⟨square, found, (checkSignature_iff host).mpr ?_⟩
  exact .extend (.typeUniverse initial)
    (.extend (.decode ((originalCode initial).read host))
      (.extend ((pointed initial).loop_checks host converts)
        (.extend ((firstLoop initial).loop_checks host converts) (.extend (.decode found) (.empty _)))))

/-- The comparison can be instantiated with equality as the host
    conversion judgement, with no external declarations or applications. -/
def equalityHost : Host.{u} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  smallProduct _ _ := none
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by
      intro _ _ _
      constructor
      · intro impossible
        cases impossible
      · exact False.elim
    converts := Eq
    decide := fun first next => Classical.propDecidable (first = next)
    sound := fun equality => equality }

theorem checks_closed (base : Context.{u}) :
    ∃ finish, SignatureKaposiKovacsSyntax.checkSignature equalityHost (Scope.empty base) written = some finish := by
  obtain ⟨square, _, checked⟩ := checks (Scope.empty base) equalityHost (fun _ => rfl)
  exact ⟨(loopScope (Scope.empty base)).bind (.decoded square), checked⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorus
