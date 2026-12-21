import CubicalSignatureNativeCheckedGuardedSeedTelescope
import CubicalSignatureNativePrefixProductSpineSections

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentLexicalContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixProductSpineSections (curryGraph applyGraph apply_curry)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_old boundSite_fresh)
open SignatureNativeSmallAttachmentModels (Attachment)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativeSmallAttachmentPrefix (extend weaken weakenMap guardedMotion)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead Continuation installed rule)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue fits oldLeg newLeg)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

noncomputable section

section Retained

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity) (motion : Motion attached)

def weakenGenerated : {T : Shape P.paths} → Generated P.paths T →
    Generated (extend attached motion).paths (weaken attached motion T)
  | _, .index => .index
  | _, .total => .total
  | _, .fixed K => .fixed K
  | _, .paths body => .paths (weakenGenerated body)
  | _, .products parts choices => .products (fun j => weaken attached motion (parts j))
      (fun j => weakenGenerated (choices j))
  | _, .compatible left right first next common =>
      .compatible (weakenMap attached motion left) (weakenMap attached motion right)
        (weakenGenerated first) (weakenGenerated next) (weakenGenerated common)
  | _, .table q coordinate body =>
      .table q (weakenMap attached motion coordinate) (weakenGenerated body)
  | _, .guard profile face body =>
      .guard (weakenMap attached motion profile) face (weakenGenerated body)

/-- The previous chart and all its generated arguments are read
    unchanged on the original old-model coordinate. -/
def retain {scope : Scope.{u}} (site : Site P.paths scope) : Site (extend attached motion).paths scope where
  input := weaken attached motion site.input
  generated := weakenGenerated attached motion site.generated
  parameter := weakenMap attached motion site.parameter
  chart X := site.chart X.old
  over X := site.over X.old

end Retained

section Terminal

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (X : P.models.Obj)

/-- The small old result value is supplied only at the terminal
    arity. It is typed in the very seed used by the original boundary. -/
structure TerminalSection where
  value : Map ((rule head).input.space X) (head.seed.family X).family.total
  over : value.thenMap (head.seed.family X).family.projection = (rule head).result.map X
  boundary : (includeGuard (rule head) X).thenMap value = guardValue (rule head) X

private theorem exists_section (lifts : Lifts (includeGuard (rule head) X)) :
    ∃ value : Map ((rule head).input.space X) (head.seed.family X).family.total,
      (includeGuard (rule head) X).thenMap value = guardValue (rule head) X ∧
      value.thenMap (head.seed.family X).family.projection = (rule head).result.map X :=
  lifts _ (head.seed.family X).kan (guardValue (rule head) X) ((rule head).result.map X) (fits (rule head) X)

/-- A left-lifting original attaching face supplies the natural old
    value throughout the opened input by the original chosen result Kan. -/
def TerminalSection.ofLifts (lifts : Lifts (includeGuard (rule head) X)) : TerminalSection head X :=
  let selected := Classical.choose_spec (exists_section head X lifts)
  ⟨Classical.choose (exists_section head X lifts), selected.2, selected.1⟩

/-- In particular a total guard supplies the old value with no filler
    choice. -/
def TerminalSection.ofFull (full : ∀ {d : Nat} (point : ((rule head).input.space X).At d),
    (rule head).originalArity.face X |>.Holds point) : TerminalSection head X where
  value := ⟨fun point => (guardValue (rule head) X).apply ⟨point, full point⟩,
    fun point sub => (guardValue (rule head) X).natural ⟨point, full point⟩ sub⟩
  over := Map.equal_of_apply_eq fun point => congrArg (fun name => name.apply ⟨point, full point⟩) (fits (rule head) X)
  boundary := Map.equal_of_apply_eq fun _ => rfl

variable (sectionValue : TerminalSection head X)

private abbrev source := head.terminalSite.chart X
private abbrev lexicalFamily := Russell.decodeFibrant head.named.code.name
private abbrev pulledSeed := (head.seed.family X).reindex ((rule head).result.map X)

private theorem type_reads : (lexicalFamily head).reindex (source head X) = pulledSeed head X :=
  (Russell.decodeFibrant_reindex _ _).trans (head.named.decoded X)

private theorem readSame_projects {E : Context.{u}} {first next : Fibrant.{u+1,u} E} (same : first = next) :
    (readSame same).thenMap first.family.projection = next.family.projection := by
  cases same
  rfl

private theorem fitsSection {d : Nat} (point : ((rule head).input.space X).At d) :
    (head.seed.family X).family.projection.apply (sectionValue.value.apply point) = ((rule head).result.map X).apply point :=
  congrArg (fun named => named.apply point) sectionValue.over

private def localMember : Map ((rule head).input.space X) (pulledSeed head X).family.total :=
  liftMap ((head.seed.family X).family.reindexLift ((rule head).result.map X))
    (Map.identityMap _) sectionValue.value (fitsSection head X sectionValue)

/-- The terminal value reads in the literally decoded original result
    family, using the checked target's classifier equality. -/
def terminalGraph : Graph (.decoded head.named.code) (source head X) where
  value := ((localMember head X sectionValue).thenMap (readSame (type_reads head X))).thenMap
    ((lexicalFamily head).family.reindexFamilyMap (source head X)).value
  over := Map.equal_of_apply_eq fun point =>
    (((lexicalFamily head).family.reindexFamilyMap (source head X)).over
      ((readSame (type_reads head X)).apply ((localMember head X sectionValue).apply point))).trans
        (congrArg (source head X).apply
          ((congrArg (fun map => map.apply ((localMember head X sectionValue).apply point))
            (readSame_projects (type_reads head X))).trans
              (((head.seed.family X).family.reindexLift ((rule head).result.map X)).lift_parameter _ _
                (fitsSection head X sectionValue point))))


private theorem readSame_classifies {E : Context.{u}} {first next : Fibrant.{u+1,u} E} (same : first = next) :
    (readSame same).thenMap (Russell.classifyTotal first).value = (Russell.classifyTotal next).value := by
  cases same
  rfl

/-- The exact universal observation of the curried body is the
    original native seed member at this reached argument. -/
theorem terminal_observation :
    (terminalGraph head X sectionValue).value.thenMap (Russell.decoded.reindexFamilyMap head.named.code.name).value =
      sectionValue.value.thenMap (Russell.classifyTotal (head.seed.family X)).value := by
  let code := head.named.code.name
  let term := localMember head X sectionValue
  let lexical := lexicalFamily head
  let rename := readSame (type_reads head X)
  have earlier : term.thenMap ((head.seed.family X).family.reindexFamilyMap ((rule head).result.map X)).value =
      sectionValue.value :=
    Map.equal_of_apply_eq fun point =>
      ((head.seed.family X).family.reindexLift ((rule head).result.map X)).lift_value _ _
        (fitsSection head X sectionValue point)
  let classify := (Russell.classifyTotal (head.seed.family X)).value
  exact (congrArg (term.thenMap rename).thenMap
      (SignatureKaposiKovacsDisplayedPathOverChange.classify_relative code (source head X)).symm).trans
    ((congrArg term.thenMap (readSame_classifies (type_reads head X))).trans
      ((congrArg term.thenMap (SignatureKaposiKovacsDisplayedPathOverChange.ambient_universal
        (head.seed.family X) (pulledSeed head X) ((rule head).result.map X) rfl).symm).trans
          (congrArg (fun map => map.thenMap classify) earlier)))

/-- An interpreted extension of the original boundary gives an exact
    read of the whole raw attachment back in the original seed. -/
def TerminalSection.rawRead :
    FamilyMap ((attachment (rule head)).project X) (head.seed.family X).family.projection (Map.identityMap _) :=
  SignatureNativePrefixCellAttachment.Cocone.name (includeGuard (rule head) X) (guardValue (rule head) X)
    (fits (rule head) X) ⟨Map.identityMap _, sectionValue.value, rfl, sectionValue.over, sectionValue.boundary.symm⟩

theorem rawRead_old : (oldLeg (rule head) X).thenMap (TerminalSection.rawRead head X sectionValue).value = Map.identityMap _ := rfl

theorem rawRead_new : (newLeg (rule head) X).thenMap (TerminalSection.rawRead head X sectionValue).value = sectionValue.value := rfl


end Terminal

section Continuations

variable {B : Context.{u}} (stage : Stage (B := B)) {scope : Scope.{u}} (site : Site stage.old.paths scope)
  {host : Host.{u}} {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (sections : ∀ X, TerminalSection head X)

private abbrev earlier := retain (attachment (rule head)) (guardedMotion (rule head)) site

private def sectionsAt (X : (installed head).models.Obj) : Graph formed ((earlier stage site head).chart X) :=
  curryGraph head.opened X.old (terminalGraph head X.old (sections X.old))

/-- The actual native terminal read generates the next lexical chart:
    retain all the original arguments and curry through every checked binder. -/
def continuation : Continuation stage site head where
  site := boundSite (earlier stage site head) (sectionsAt stage site head sections)
  arguments := Morphism.id _
  lexical X := boundSite_old (earlier stage site head) (sectionsAt stage site head sections) X

private def fresh (X : (installed head).models.Obj) : Graph formed (site.chart X.old) where
  value := ((continuation stage site head sections).site.chart X).thenMap (Section.fresh (original := scope) formed).term.name
  over := (congrArg (fun map => map.thenMap formed.formed.projection)
    (boundSite_fresh (earlier stage site head) (sectionsAt stage site head sections) X)).trans (sectionsAt stage site head sections X).over

/-- Reopening the literal fresh slot at its actual arguments recovers
    the full old result observation returned by the terminal chart. -/
theorem fresh_application (X : (installed head).models.Obj) :
    applyGraph head.opened X.old (fresh stage site head sections X) =
      terminalGraph head X.old (sections X.old) :=
  (congrArg (applyGraph head.opened X.old)
    (Graph.ext (boundSite_fresh (earlier stage site head) (sectionsAt stage site head sections) X))).trans
      (apply_curry head.opened X.old (terminalGraph head X.old (sections X.old)))

/-- On the original guarded inputs the actual new model selects the
    earlier member read by the continuation, after its original seed name. -/
theorem selected_on_guard (X : (installed head).models.Obj) :
    (includeGuard (rule head) X.old).thenMap ((SignatureNativeCheckedGuardedTelescope.selected head).map X) =
      ((((includeGuard (rule head) X.old).thenMap (sections X.old).value).thenMap (oldLeg (rule head) X.old)).thenMap X.name.value) :=
  (SignatureNativeSmallAttachmentPrefix.selectedCell_guard (rule head) X).trans
    (congrArg (fun map => (map.thenMap (oldLeg (rule head) X.old)).thenMap X.name.value) (sections X.old).boundary.symm)

def ofLeftLifting (lifts : ∀ X, Lifts (includeGuard (rule head) X)) : Continuation stage site head :=
  continuation stage site head fun X => TerminalSection.ofLifts head X (lifts X)

def ofFullGuard (full : ∀ (X : stage.old.models.Obj) {d} (point : ((rule head).input.space X).At d),
    (rule head).originalArity.face X |>.Holds point) : Continuation stage site head :=
  continuation stage site head fun X => TerminalSection.ofFull head X (full X)

end Continuations

section Tape

open SignatureNativeCheckedGuardedSeedTelescope (Admission install Tape)

variable {B : Context.{u}} {stage : Stage (B := B)} {scope : Scope.{u}} {site : Site stage.old.paths scope}
  {host : Host.{u}} {written : RawType} {formed : TypeForm scope.total} {rest : List RawType}
  {last : Stage (B := B)} {ending : Scope.{u}} (head : CheckedHead.{u,v} host site written formed)
  (ready : Admission head) (lifts : ∀ X, Lifts (includeGuard (rule head) X))

/-- Install the head into the actual checked seed tape using only its
    original left-lifting face test, with no supplied next lexical chart. -/
def next
    (tail : Tape host (first := install head ready stage rfl)
      (ofLeftLifting stage site head lifts).site rest last ending) :
    Tape host site (written :: rest) last ending :=
  .next head ready (ofLeftLifting stage site head lifts) tail

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentLexicalContinuation
