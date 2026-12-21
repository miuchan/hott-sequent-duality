import CubicalSignatureKaposiKovacsDisplayedCodeMotiveScope
import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveJ
import CubicalSignatureKaposiKovacsDisplayedCompoundProductOrigin
import CubicalSignatureKaposiKovacsDisplayedComputedProductOrigin
import CubicalSignatureKaposiKovacsDisplayedMotiveProof

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedMotiveScope (Opening)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberIdentityChecked)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members Stage tryLiftAt tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedExternal (arguments retain smallProduct)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductSource ProductOrigin compile readCanonicalInfinitaryApplyFrom readCanonicalInfinitaryApplyFrom_noHead
    openedCodeProduct openedMemberProduct codeJ_productResidual memberJ_productResidual
    CoreProductResidual selectedPredicate)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes CodePaths MemberBetas MemberJs CodeRules Readback SmallApplications evaluateWith noMemberBetas noMemberJs noCodeRules
    evaluate_code_j_hook evaluate_code_beta_hook evaluate_infinitary_apply_hook evaluate_infinitary_product_hook
    readMemberJ readCodeBeta)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath eraseCore_weaken_path)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase PathInput)

universe u

noncomputable section

/-- The checked operands available in one actual displayed scope. -/
structure Reader (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) where
  environment : Environment host over
  roots : Roots host over
  members : Members host over
  paths : CodePaths host over
  productSources : Nat → Option ProductSource := fun _ => none
  productOrigins : Nat → Option (ProductOrigin host) := fun _ => none

section Lexical

variable {host : Host.{u}} {old new : Scope.{u}} {P Q : Context.{u}} {over : Map P old.total} {nextOver : Map Q new.total}
  (binding : ScopeWeakening old new) (shown : Map Q P) (square : shown.thenMap over = nextOver.thenMap binding.map)

private theorem shifted_variable {slot : Nat} {value : Value old.total}
    (found : RawTerm.elaborate host old (.variable slot) = some value) :
    RawTerm.elaborate host new (.variable (slot + binding.offset)) = some (value.weaken binding.map) := by
  change new.locals[slot + binding.offset]? = _
  change old.locals[slot]? = some value at found
  rw [binding.locals, found]
  rfl

/-- An inherited lexical cursor keeps the actual native coordinate and the displayed value. -/
private def weakenStage {slot : Nat} : Stage host over (.variable slot) → Stage host nextOver (.variable (slot + binding.offset))
  | .code staged => .code { staged with cursor :=
      { staged.cursor with
        change := binding.map.thenMap staged.cursor.change
        term := SignatureLargeApplication.weakenTerm binding.map staged.cursor.term
        atChange := fun entry => staged.cursor.atChange (binding.map.apply entry)
        sourceRead := shifted_variable binding staged.cursor.sourceRead
        displayed := shown.thenMap staged.cursor.displayed
        reads := (congrArg shown.thenMap staged.cursor.reads).trans
          (congrArg (fun map => map.thenMap staged.cursor.term.name) square) } }
  | .decoded staged => .decoded { staged with cursor :=
      { staged.cursor with
        change := binding.map.thenMap staged.cursor.change
        term := SignatureLargeApplication.weakenTerm binding.map staged.cursor.term
        atChange := fun entry => staged.cursor.atChange (binding.map.apply entry)
        sourceRead := shifted_variable binding staged.cursor.sourceRead
        displayed := shown.thenMap staged.cursor.displayed
        reads := (congrArg shown.thenMap staged.cursor.reads).trans
          (congrArg (fun map => map.thenMap staged.cursor.term.name) square) } }
  | .member reading => .member (reading.weakenVariable binding shown square)

/-- Carry an inherited bound code identity through any checked lexical weakening. -/
private def weakenPath {slot : Nat} (path : DeclaredPath (host := host) (over := over) (.variable slot)) :
    DeclaredPath (host := host) (over := nextOver) (.variable (slot + binding.offset)) := by
  apply path.reindex binding.map shown square
  have original : (old.locals[slot]?).bind Value.eraseCore = _ := path.checked
  cases found : old.locals[slot]? with
  | none => simp [found] at original
  | some selected =>
    rw [found, Option.bind_some] at original
    change (new.locals[slot + binding.offset]?).bind Value.eraseCore = _
    rw [binding.locals, found, Option.map_some]
    exact eraseCore_weaken_path binding.map selected path.native original

/-- A retained nonvariable path can also be used when the actual native checker replays its whole line. -/
private def recheckPath {source : RawTerm} (path : DeclaredPath (host := host) (over := over) source)
    (written : RawTerm) : Option (DeclaredPath (host := host) (over := nextOver) written) := by
  classical
  let line := path.native.substitute binding.map
  exact if accepted : (RawTerm.elaborate host new written).bind Value.eraseCore =
      some (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩) then
    some (path.reindex binding.map shown square accepted)
  else none

end Lexical

namespace Reader

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over)

def codes : Codes host over
  | .variable index => (reader.environment.locals index).orElse (fun _ => reader.environment.codes (.variable index))
  | source => reader.environment.codes source

private def inheritedPaths (opening : Opening over) : CodePaths host opening.erase
  | .variable (slot+2) => (reader.paths (.variable slot)).map fun path => path.weakenMotive opening
  | _ => none

private def inherit (opening : Opening over) : Reader host opening.erase where
  environment := opening.codes reader.environment
  roots := opening.roots reader.roots
  members := opening.members reader.members
  paths := reader.inheritedPaths opening
  productSources
    | 0 | 1 => none
    | slot+2 => (reader.productSources slot).map (fun source => source.weaken 2)
  productOrigins
    | 0 | 1 => none
    | slot+2 => reader.productOrigins slot

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening opening openedMembers proofReading) in
def openMember {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) :
    Reader host (scope := opened domain point) (eraseOpening domain point) :=
  { reader.inherit (opening domain point) with
    members := openedMembers domain point reader.members (proofReading domain point) }

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase) in
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening boundEndpointCode boundCodeProof) in
def openCode {type : RawTerm} (domain : CheckedCode host over type) :
    Reader host (scope := openedScope domain) (openedErase domain) :=
  let inherited := reader.inherit (opening domain)
  { inherited with
    environment := {
      inherited.environment with
      locals := fun
        | 1 => some (boundEndpointCode domain)
        | slot => inherited.environment.locals slot }
    paths := fun
      | .variable 0 => some (boundCodeProof domain)
      | source => inherited.paths source }

section External

variable (domain : Fibrant.{u+1,u} scope.base)

private abbrev externalProjection := (arguments scope domain over).family.projection

private theorem external_commutes : (externalProjection (over := over) domain).thenMap over =
    (retain scope domain over).value.thenMap (ScopeWeakening.external scope domain).map :=
  Map.equal_of_apply_eq fun point => ((retain scope domain over).over point).symm

/-- Open the actual external domain over a displayed scope. Unlike a motive binder,
    this adds no signature variables. -/
def openExternal : Reader host (scope := scope.underExternal domain) (retain scope domain over).value :=
  let weakens := ScopeWeakening.external scope domain
  let shown := externalProjection (over := over) domain
  let square := external_commutes (over := over) domain
  { environment := reader.environment.weaken weakens shown square
    roots := fun slot => (reader.roots slot).map (weakenStage weakens shown square)
    members := fun source => (reader.members source).bind fun reading =>
      reading.recheck weakens.map shown square source
    paths := fun
      | .variable slot => (reader.paths (.variable slot)).map (weakenPath weakens shown square)
      | written => (reader.paths written).bind fun path => recheckPath weakens shown square path written
    productSources := reader.productSources
    productOrigins := reader.productOrigins }


/-- External opening introduces no new signature slots. -/
theorem productSources_openExternal (slot : Nat) :
    (reader.openExternal domain).productSources slot = reader.productSources slot := rfl

theorem productOrigins_openExternal (slot : Nat) :
    (reader.openExternal domain).productOrigins slot = reader.productOrigins slot := rfl

end External

/-- Each motive opening adds its actual proof and endpoint before the inherited fields. -/
theorem productSources_openCode {type : RawTerm} (domain : CheckedCode host over type) (slot : Nat) :
    (reader.openCode domain).productSources (slot+2) =
      (reader.productSources slot).map (fun source => source.weaken 2) := rfl

theorem productOrigins_openCode {type : RawTerm} (domain : CheckedCode host over type) (slot : Nat) :
    (reader.openCode domain).productOrigins (slot+2) = reader.productOrigins slot := rfl

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
theorem productSources_openMember {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) (slot : Nat) :
    (reader.openMember domain point).productSources (slot+2) =
      (reader.productSources slot).map (fun source => source.weaken 2) := rfl

theorem productOrigins_openMember {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) (slot : Nat) :
    (reader.openMember domain point).productOrigins (slot+2) = reader.productOrigins slot := rfl

end Reader

/-- Opening a motive changes its context, while its source body is
read by the same code evaluator. -/
abbrev BodyReader (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
    Reader host over → (source : RawTerm) → Option (CheckedCode host over source)

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over) (readBody : BodyReader host)

/-- Use the exact checked body in the actual external scope to form the displayed product. -/
def readInfinitaryProduct (token : Nat) (body : RawTerm) : Option (CheckedCode host over (.infinitaryProduct token body)) :=
  match found : host.external.type scope.base token with
  | none => none
  | some domain => (readBody (reader.openExternal domain) body).map (compile over found)

/-- The constructor accepts exactly the displayed body reads at the actual native external domain. -/
theorem infinitaryProduct_iff {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (found : host.external.type scope.base token = some domain) (selected : CheckedCode host over (.infinitaryProduct token body)) :
    readInfinitaryProduct reader readBody token body = some selected ↔
      ∃ checked, readBody (reader.openExternal domain) body = some checked ∧ compile over found checked = selected := by
  have exactRead : readInfinitaryProduct reader readBody token body =
      (readBody (reader.openExternal domain) body).map (compile over found) := by
    unfold readInfinitaryProduct
    split
    · rename_i missing
      cases missing.symm.trans found
    · rename_i actual read
      cases Option.some.inj (read.symm.trans found)
      rfl
  rw [exactRead]
  exact Option.map_eq_some_iff


def memberBetas : MemberBetas host over :=
  fun domain selected method motive => do
    let point ← tryLiftAtCompatible domain selected
    let body ← readBody (reader.openMember domain point) motive
    SignatureKaposiKovacsDisplayedGeneralMotive.readBeta domain point body method

def memberCalls : MemberJs host over :=
  fun domain selected method motive endpoint proof => do
    let point ← tryLiftAtCompatible domain selected
    let body ← readBody (reader.openMember domain point) motive
    let reached ← endpoint ()
    let path ← proof ()
    SignatureKaposiKovacsDisplayedGeneralMotive.readJ domain point body method reached path

def universeRules : CodeRules host over where
  beta := fun domain method motive => do
    let body ← readBody (reader.openCode domain) motive
    SignatureKaposiKovacsDisplayedGeneralCodeMotive.readBeta domain body method
  elim := fun domain method endpoint motive proof readProof => do
    let body ← readBody (reader.openCode domain) motive
    let input ← (SignatureKaposiKovacsDisplayedCodeMotiveScope.readReflexivePath domain endpoint proof).orElse
      fun _ => (readProof ()).bind fun found => found.checkInput domain endpoint
    SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body method endpoint input
  paths := reader.paths
  product := readInfinitaryProduct reader readBody

/-- Recheck historical product formations on their own finite syntax, independently of small applications. -/
private def evaluateFormation {host : Host.{u}} :
    (depth : Nat) → ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
      Reader host over → (source : RawTerm) → Option (Readback host over source)
  | 0, _, _, _, reader, source =>
    evaluateWith reader.roots reader.codes reader.members noMemberBetas source noMemberJs
      { noCodeRules with paths := reader.paths }
  | depth+1, _, _, _, reader, source =>
    let readBody : BodyReader host := fun opened body => (evaluateFormation depth opened body).bind Readback.asCode
    evaluateWith reader.roots reader.codes reader.members (memberBetas reader readBody) source
      (memberCalls reader readBody) (universeRules reader readBody)

/-- The historical body uses a depth determined by its own term size. -/
def readHistoricalProductBody (reader : Reader host over) (body : RawTerm) : Option (CheckedCode host over body) :=
  (evaluateFormation (sizeOf body) reader body).bind Readback.asCode

theorem readHistoricalProductBody_variable (reader : Reader host over) (slot : Nat)
    {value : CheckedCode host over (.variable slot)} (found : reader.codes (.variable slot) = some value) :
    readHistoricalProductBody reader (.variable slot) = some value := by
  unfold readHistoricalProductBody
  generalize sizeOf (RawTerm.variable slot) = depth
  cases depth <;>
    change ((((reader.codes (.variable slot)).map Readback.code).orElse (fun _ =>
      (reader.members (.variable slot)).map Readback.member)).orElse (fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asCode = _ <;>
    rw [found] <;> rfl

/-- Discover and recheck the inherited small product at its actual current lexical slot. -/
def Reader.readInfinitaryApplication (reader : Reader host over) : SmallApplications host over
  | .variable slot, selected, token =>
    ((reader.productSources slot).bind fun product =>
      readCanonicalInfinitaryApplyFrom
        (fun domain body => readHistoricalProductBody (reader.openExternal domain) body) selected product token).orElse
      fun _ => (reader.productOrigins slot).bind fun origin => origin.readApplication selected token
  | _, selected, token => ProductOrigin.readCompoundApplication reader.productOrigins selected token

theorem Reader.readInfinitaryApplication_variable (reader : Reader host over) {slot : Nat} {product : ProductSource}
    (selected : Reading host over (.variable slot)) (token : Nat) (found : reader.productSources slot = some product) :
    reader.readInfinitaryApplication selected token =
      (readCanonicalInfinitaryApplyFrom
        (fun domain body => readHistoricalProductBody (reader.openExternal domain) body) selected product token).orElse
        (fun _ => (reader.productOrigins slot).bind fun origin => origin.readApplication selected token) := by
  simp only [Reader.readInfinitaryApplication, found, Option.bind_some]

theorem Reader.readInfinitaryApplication_of_origin (reader : Reader host over) {slot : Nat} {product : ProductSource}
    {origin : ProductOrigin host} (selected : Reading host over (.variable slot)) (token : Nat)
    (found : reader.productSources slot = some product)
    (original : reader.productOrigins slot = some origin)
    (missing : host.smallProduct scope.total selected.ordinaryCode = none) :
    reader.readInfinitaryApplication selected token = origin.readApplication selected token := by
  rw [reader.readInfinitaryApplication_variable selected token found]
  rw [readCanonicalInfinitaryApplyFrom_noHead _ _ _ _ missing, original]
  rfl

theorem Reader.readInfinitaryApplication_compound (reader : Reader host over) {source : RawTerm}
    (selected : Reading host over source) (token : Nat) (compound : ∀ index, source ≠ .variable index) :
    reader.readInfinitaryApplication selected token =
      ProductOrigin.readCompoundApplication reader.productOrigins selected token := by
  cases source with
  | «variable» index => exact (compound index rfl).elim
  | _ => rfl

/-- Reread an actual subexpression in its actual displayed scope. -/
abbrev ScopeReader (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
    Reader host over → (source : RawTerm) → Option (Readback host over source)

/-- The selected function together with its original checked product
and the reader at that product's declaration or motive. -/
structure ComputedProduct {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} {source : RawTerm} (written : Reading host over source) where
  origin : ProductOrigin host
  reader : Reader host (scope := origin.scope) origin.over
  observed : Reading host over source
  observed_eq : observed = written
  residual : CoreProductResidual observed origin

/-- Apply the current cut's substitutions to a product recovered at
an original codomain chart. Check the actual result at that chart. -/
def ComputedProduct.advanceTo {function : RawTerm} {first : Reading host over function}
    (before : ComputedProduct first) (token : Nat)
    (written : Reading host over (.infinitaryApply function token))
    (inner : ProductOrigin host) (innerReader : Reader host (scope := inner.scope) inner.over)
    (nativeTo : Map (before.origin.scope.underExternal before.origin.domain).total inner.scope.total)
    (shownTo : Map (arguments before.origin.scope before.origin.domain before.origin.over).family.total inner.context) :
    Option (ComputedProduct written) := by
  classical
  let outer := before.origin
  exact match outer.originalArgument token, host.external.term scope.base token with
  | some shownArgument, some ⟨currentExternal, supplied⟩ =>
    let original := smallProduct outer.body.code
    if fits : currentExternal.reindex scope.parameters = original.domain.reindex before.residual.native then
      let argument : Argument (original.domain.reindex before.residual.native) :=
        fits ▸ pullArgument scope.parameters supplied
      let native := (argument.term.name.thenMap
        (original.domain.family.reindexFamilyMap before.residual.native).value).thenMap nativeTo
      let shown := (before.residual.selection.bodyParameter shownArgument).thenMap shownTo
      if commute : shown.thenMap inner.over = over.thenMap native then
        if code : written.ordinaryCode = native.thenMap inner.code.code.name then
          if predicate : selectedPredicate written = shown.thenMap (promoteWitness inner.code.witness) then
            some ⟨inner, innerReader, written, rfl, ⟨native, shown, commute, code, predicate⟩⟩
          else none
        else none
      else none
    else none
  | _, _ => none

/-- The advanced product uses both composed projections and checks
the actual code and predicate selected by the preceding cut. -/
theorem ComputedProduct.advanceTo_replays {function : RawTerm} {first : Reading host over function}
    (before : ComputedProduct first) (token : Nat)
    (written : Reading host over (.infinitaryApply function token))
    (inner : ProductOrigin host) (innerReader : Reader host (scope := inner.scope) inner.over)
    (nativeTo : Map (before.origin.scope.underExternal before.origin.domain).total inner.scope.total)
    (shownTo : Map (arguments before.origin.scope before.origin.domain before.origin.over).family.total inner.context)
    (originalArgument : Argument before.origin.domain)
    (originalRead : host.external.term before.origin.scope.base token = some ⟨before.origin.domain, originalArgument⟩)
    {currentExternal : Fibrant.{u+1,u} scope.base} (supplied : Argument currentExternal)
    (currentRead : host.external.term scope.base token = some ⟨currentExternal, supplied⟩)
    (fits : currentExternal.reindex scope.parameters = (smallProduct before.origin.body.code).domain.reindex before.residual.native) :
    let argument : Argument ((smallProduct before.origin.body.code).domain.reindex before.residual.native) :=
      fits ▸ pullArgument scope.parameters supplied
    let native := (argument.term.name.thenMap
      ((smallProduct before.origin.body.code).domain.family.reindexFamilyMap before.residual.native).value).thenMap nativeTo
    let shown := (before.residual.selection.bodyParameter originalArgument).thenMap shownTo
    ∀ (commute : shown.thenMap inner.over = over.thenMap native)
      (code : written.ordinaryCode = native.thenMap inner.code.code.name)
      (predicate : selectedPredicate written = shown.thenMap (promoteWitness inner.code.witness)),
      before.advanceTo token written inner innerReader nativeTo shownTo =
        some ⟨inner, innerReader, written, rfl, ⟨native, shown, commute, code, predicate⟩⟩ := by
  dsimp only
  intro commute code predicate
  unfold ComputedProduct.advanceTo
  dsimp only
  rw [ProductOrigin.originalArgument_reads _ originalArgument originalRead, currentRead]
  dsimp only
  rw [dite_eq_left fits, dite_eq_left commute, dite_eq_left code, dite_eq_left predicate]

/-- A literal inner codomain uses its own original chart. -/
def ComputedProduct.advance {function : RawTerm} {first : Reading host over function}
    (before : ComputedProduct first) (read : ScopeReader host) (token : Nat)
    (written : Reading host over (.infinitaryApply function token)) : Option (ComputedProduct written) := by
  let outer := before.origin
  let base := before.reader.openExternal outer.domain
  exact match outer.source with
  | .infinitaryProduct innerToken body =>
    match checked : host.external.type (outer.scope.underExternal outer.domain).base innerToken with
    | none => none
    | some external => do
      let codomain ← (read (base.openExternal external) body).bind Readback.asCode
      let inner : ProductOrigin host :=
        ⟨outer.scope.underExternal outer.domain, _, (retain outer.scope outer.domain outer.over).value,
          innerToken, body, external, checked, codomain⟩
      before.advanceTo token written inner base (Map.identityMap _) (Map.identityMap _)
  | _ => none

/-- Retain the inner product when its checked code and predicate
are exactly those selected by the first application. -/
theorem ComputedProduct.advance_replays {function : RawTerm} {first : Reading host over function}
    (before : ComputedProduct first) (read : ScopeReader host) (token : Nat)
    (written : Reading host over (.infinitaryApply function token))
    {innerToken : Nat} {body : RawTerm}
    (literal : before.origin.source = .infinitaryProduct innerToken body)
    {external : Fibrant.{u+1,u} (before.origin.scope.underExternal before.origin.domain).base}
    (externalRead : host.external.type (before.origin.scope.underExternal before.origin.domain).base innerToken = some external)
    {codomain : CheckedCode host
      (scope := (before.origin.scope.underExternal before.origin.domain).underExternal external)
      (retain (before.origin.scope.underExternal before.origin.domain) external
        (retain before.origin.scope before.origin.domain before.origin.over).value).value body}
    (bodyRead : (read ((before.reader.openExternal before.origin.domain).openExternal external) body).bind Readback.asCode =
      some codomain)
    (originalArgument : Argument before.origin.domain)
    (originalRead : host.external.term before.origin.scope.base token = some ⟨before.origin.domain, originalArgument⟩)
    {currentExternal : Fibrant.{u+1,u} scope.base} (supplied : Argument currentExternal)
    (currentRead : host.external.term scope.base token = some ⟨currentExternal, supplied⟩)
    (fits : currentExternal.reindex scope.parameters = (smallProduct before.origin.body.code).domain.reindex before.residual.native) :
    let inner : ProductOrigin host :=
      ⟨before.origin.scope.underExternal before.origin.domain, _,
        (retain before.origin.scope before.origin.domain before.origin.over).value,
        innerToken, body, external, externalRead, codomain⟩
    let argument : Argument ((smallProduct before.origin.body.code).domain.reindex before.residual.native) :=
      fits ▸ pullArgument scope.parameters supplied
    let native : Map scope.total inner.scope.total :=
      argument.term.name.thenMap ((smallProduct before.origin.body.code).domain.family.reindexFamilyMap before.residual.native).value
    let shown := before.residual.selection.bodyParameter originalArgument
    ∀ (commute : shown.thenMap inner.over = over.thenMap native)
      (code : written.ordinaryCode = native.thenMap inner.code.code.name)
      (predicate : selectedPredicate written = shown.thenMap (promoteWitness inner.code.witness)),
      before.advance read token written =
        some ⟨inner, before.reader.openExternal before.origin.domain, written, rfl,
          ⟨native, shown, commute, code, predicate⟩⟩ := by
  dsimp only
  intro commute code predicate
  rcases before with ⟨outer, originalReader, actual, recorded, residue⟩
  rcases outer with ⟨outerScope, outerContext, outerOver, outerToken, source, outerDomain, outerChecked, outerBody⟩
  dsimp only at literal
  subst source
  unfold ComputedProduct.advance
  dsimp only
  split
  · rename_i missing
    cases missing.symm.trans externalRead
  · rename_i actual readAt
    have identified := Option.some.inj (readAt.symm.trans externalRead)
    cases identified
    rw (config := { transparency := .default }) [bodyRead]
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold ComputedProduct.advanceTo
    dsimp only
    rw (config := { transparency := .default })
      [ProductOrigin.originalArgument_reads _ originalArgument originalRead, currentRead]
    dsimp only
    rw (config := { transparency := .default })
      [dite_eq_left fits, dite_eq_left commute, dite_eq_left code, dite_eq_left predicate]
    rfl

/-- Recover the small product in the actual checked code J motive. -/
def Reader.readComputedCodeRoot (reader : Reader host over) (read : ScopeReader host)
    {type body method endpoint proof : RawTerm} {token : Nat}
    (written : Reading host over (.codeJ type (.infinitaryProduct token body) method endpoint proof)) :
    Option (ComputedProduct written) := by
  classical
  exact ((read reader type).bind Readback.asCode).bind fun domain =>
    ((read reader method).bind Readback.asMember).bind fun computation =>
    ((read reader endpoint).bind Readback.asCode).bind fun reached =>
    ((readReflexivePath domain reached proof).orElse fun _ =>
      (((read reader proof).bind Readback.asCodePath).orElse fun _ => reader.paths proof).bind
        fun found => found.checkInput domain reached).bind fun input =>
    let opened := reader.openCode domain
    match checked : host.external.type (openedScope domain).base token with
    | none => none
    | some external =>
      ((read (opened.openExternal external) body).bind Readback.asCode).bind fun codomain =>
      let origin := openedCodeProduct domain checked codomain
      (SignatureKaposiKovacsDisplayedGeneralCodeMotive.check domain origin.code computation).bind fun selected =>
      (selected.readJCall reached input).bind fun call =>
      if same : call.reading = written then
      some ⟨origin, opened, call.reading, same,
        codeJ_productResidual domain computation checked codomain selected reached input call⟩
      else none

/-- Recover the small product in the actual checked member J motive. -/
def Reader.readComputedMemberRoot (reader : Reader host over) (read : ScopeReader host)
    {type center body method endpoint proof : RawTerm} {token : Nat}
    (written : Reading host over (.memberJ type center (.infinitaryProduct token body) method endpoint proof)) :
    Option (ComputedProduct written) := by
  classical
  exact ((read reader type).bind Readback.asCode).bind fun domain =>
    ((read reader center).bind Readback.asMember).bind fun center =>
    (tryLiftAtCompatible domain center).bind fun point =>
    ((read reader method).bind Readback.asMember).bind fun computation =>
    ((read reader endpoint).bind Readback.asMember).bind fun reached =>
    ((read reader proof).bind Readback.asMember).bind fun path =>
    let opened := reader.openMember domain point
    match checked : host.external.type (SignatureKaposiKovacsDisplayedProofMotive.opened domain point).base token with
    | none => none
    | some external =>
      ((read (opened.openExternal external) body).bind Readback.asCode).bind fun codomain =>
      let origin := openedMemberProduct domain point checked codomain
      (SignatureKaposiKovacsDisplayedGeneralMotive.check domain point origin.code computation).bind fun selected =>
      (selected.readJCall reached path).bind fun call =>
      if same : call.reading = written then
      some ⟨origin, opened, call.reading, same,
        memberJ_productResidual domain point computation checked codomain selected call⟩
      else none

/-- Recover the checked origin in the original selected J motive. -/
def Reader.readComputedRoot (reader : Reader host over) (read : ScopeReader host) :
    (source : RawTerm) → (written : Reading host over source) → Option (ComputedProduct written)
  | .codeJ _ (.infinitaryProduct _ _) _ _ _, written => reader.readComputedCodeRoot read written
  | .memberJ _ _ (.infinitaryProduct _ _) _ _ _, written => reader.readComputedMemberRoot read written
  | _, _ => none

/-- Recover the selected origin under successive written applications. -/
def Reader.readComputedProduct (reader : Reader host over) (read : ScopeReader host) :
    (source : RawTerm) → (written : Reading host over source) → Option (ComputedProduct written)
  | .infinitaryApply function token, written => do
    let prior ← (read reader function).bind Readback.asMember
    let retained ← reader.readComputedProduct read function prior
    retained.advance read token written
  | root, written => reader.readComputedRoot read root written


/-- Use the recovered origin on the actual selected function. -/
def Reader.readComputedApplication (reader : Reader host over) (read : ScopeReader host) : SmallApplications host over :=
  fun {function} written argument =>
    (reader.readComputedProduct read function written).bind fun product =>
      product.residual.selection.readApplication argument

set_option maxHeartbeats 1000000 in
/-- Replaying the actual code J operands and the external codomain
recovers the original product selected by that same J call. -/
theorem Reader.readComputedCodeProduct_replays (reader : Reader host over) (read : ScopeReader host)
    {type method endpoint proof body : RawTerm} {token : Nat}
    {domain : CheckedCode host over type} (domainRead : (read reader type).bind Readback.asCode = some domain)
    {computation : Reading host over method} (methodRead : (read reader method).bind Readback.asMember = some computation)
    {reached : CheckedCode host over endpoint}
    (endpointRead : (read reader endpoint).bind Readback.asCode = some reached)
    {input : PathInput domain reached proof}
    (pathRead : (readReflexivePath domain reached proof).orElse (fun _ =>
      (((read reader proof).bind Readback.asCodePath).orElse fun _ => reader.paths proof).bind
        fun found => found.checkInput domain reached) = some input)
    {external : Fibrant.{u+1,u} (openedScope domain).base}
    (externalRead : host.external.type (openedScope domain).base token = some external)
    {codomain : CheckedCode host (scope := (openedScope domain).underExternal external)
      (retain (openedScope domain) external (openedErase domain)).value body}
    (bodyRead : (read ((reader.openCode domain).openExternal external) body).bind Readback.asCode = some codomain)
    (selected : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked domain
      (openedCodeProduct domain externalRead codomain).code computation)
    (call : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked.JCall selected reached input)
    (callRead : selected.readJCall reached input = some call) :
    reader.readComputedProduct read (.codeJ type (.infinitaryProduct token body) method endpoint proof) call.reading =
      some ⟨openedCodeProduct domain externalRead codomain, reader.openCode domain, call.reading, rfl,
        codeJ_productResidual domain computation externalRead codomain selected reached input call⟩ := by
  rw (config := { transparency := .default }) [Reader.readComputedProduct.eq_def]
  change reader.readComputedCodeRoot read (type := type) (token := token) (body := body) call.reading = _
  unfold Reader.readComputedCodeRoot
  rw (config := { transparency := .default })
    [domainRead, Option.bind_some, methodRead, Option.bind_some, endpointRead, Option.bind_some, pathRead, Option.bind_some]
  split
  · rename_i missing
    cases missing.symm.trans externalRead
  · rename_i actual found
    have identified := Option.some.inj (found.symm.trans externalRead)
    cases identified
    dsimp only
    rw (config := { transparency := .default })
      [bodyRead, Option.bind_some, selected.replay, Option.bind_some, callRead, Option.bind_some]
    rw [dite_eq_left rfl]

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
set_option maxHeartbeats 1000000 in
/-- Member J replays with the same checked start, endpoint, proof and
external codomain that determine its original product. -/
theorem Reader.readComputedMemberProduct_replays (reader : Reader host over) (read : ScopeReader host)
    {type start method endpoint proof body : RawTerm} {token : Nat}
    {domain : CheckedCode host over type} (domainRead : (read reader type).bind Readback.asCode = some domain)
    {center : Reading host over start} (startRead : (read reader start).bind Readback.asMember = some center)
    {point : LiftedMember over domain.code domain.witness host start}
    (pointRead : tryLiftAtCompatible domain center = some point)
    {computation : Reading host over method} (methodRead : (read reader method).bind Readback.asMember = some computation)
    {reached : Reading host over endpoint} (endpointRead : (read reader endpoint).bind Readback.asMember = some reached)
    {path : Reading host over proof} (proofRead : (read reader proof).bind Readback.asMember = some path)
    {external : Fibrant.{u+1,u} (opened domain point).base}
    (externalRead : host.external.type (opened domain point).base token = some external)
    {codomain : CheckedCode host (scope := (opened domain point).underExternal external)
      (retain (opened domain point) external (eraseOpening domain point)).value body}
    (bodyRead : (read ((reader.openMember domain point).openExternal external) body).bind Readback.asCode = some codomain)
    (selected : SignatureKaposiKovacsDisplayedGeneralMotive.Checked domain point
      (openedMemberProduct domain point externalRead codomain).code computation)
    (call : SignatureKaposiKovacsDisplayedGeneralMotive.Checked.JCall selected endpoint proof)
    (callRead : selected.readJCall reached path = some call) :
    reader.readComputedProduct read (.memberJ type start (.infinitaryProduct token body) method endpoint proof) call.reading =
      some ⟨openedMemberProduct domain point externalRead codomain, reader.openMember domain point, call.reading, rfl,
        memberJ_productResidual domain point computation externalRead codomain selected call⟩ := by
  rw (config := { transparency := .default }) [Reader.readComputedProduct.eq_def]
  change reader.readComputedMemberRoot read (type := type) (center := start) (token := token) (body := body)
    call.reading = _
  unfold Reader.readComputedMemberRoot
  rw (config := { transparency := .default })
    [domainRead, Option.bind_some, startRead, Option.bind_some, pointRead, Option.bind_some,
      methodRead, Option.bind_some, endpointRead, Option.bind_some, proofRead, Option.bind_some]
  split
  · rename_i missing
    cases missing.symm.trans externalRead
  · rename_i actual found
    have identified := Option.some.inj (found.symm.trans externalRead)
    cases identified
    dsimp only
    rw (config := { transparency := .default })
      [bodyRead, Option.bind_some, selected.replay, Option.bind_some, callRead, Option.bind_some]
    rw [dite_eq_left rfl]

/-- The previous code-J application rule is the projection of its selected product. -/
theorem Reader.readComputedCodeApplication_replays (reader : Reader host over) (read : ScopeReader host)
    {type method endpoint proof body : RawTerm} {token argument : Nat}
    {domain : CheckedCode host over type} (domainRead : (read reader type).bind Readback.asCode = some domain)
    {computation : Reading host over method} (methodRead : (read reader method).bind Readback.asMember = some computation)
    {reached : CheckedCode host over endpoint}
    (endpointRead : (read reader endpoint).bind Readback.asCode = some reached)
    {input : PathInput domain reached proof}
    (pathRead : (readReflexivePath domain reached proof).orElse (fun _ =>
      (((read reader proof).bind Readback.asCodePath).orElse fun _ => reader.paths proof).bind
        fun found => found.checkInput domain reached) = some input)
    {external : Fibrant.{u+1,u} (openedScope domain).base}
    (externalRead : host.external.type (openedScope domain).base token = some external)
    {codomain : CheckedCode host (scope := (openedScope domain).underExternal external)
      (retain (openedScope domain) external (openedErase domain)).value body}
    (bodyRead : (read ((reader.openCode domain).openExternal external) body).bind Readback.asCode = some codomain)
    (selected : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked domain
      (openedCodeProduct domain externalRead codomain).code computation)
    (call : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked.JCall selected reached input)
    (callRead : selected.readJCall reached input = some call) :
    reader.readComputedApplication read call.reading argument =
      (codeJ_productResidual domain computation externalRead codomain selected reached input call).selection.readApplication argument := by
  unfold Reader.readComputedApplication
  rw (config := { transparency := .default })
    [reader.readComputedCodeProduct_replays read domainRead methodRead endpointRead pathRead
    externalRead bodyRead selected call callRead, Option.bind_some]

open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening) in
/-- Member J replays with the same checked start, endpoint, proof and
external codomain that determine its original product. -/
theorem Reader.readComputedMemberApplication_replays (reader : Reader host over) (read : ScopeReader host)
    {type start method endpoint proof body : RawTerm} {token argument : Nat}
    {domain : CheckedCode host over type} (domainRead : (read reader type).bind Readback.asCode = some domain)
    {center : Reading host over start} (startRead : (read reader start).bind Readback.asMember = some center)
    {point : LiftedMember over domain.code domain.witness host start}
    (pointRead : tryLiftAtCompatible domain center = some point)
    {computation : Reading host over method} (methodRead : (read reader method).bind Readback.asMember = some computation)
    {reached : Reading host over endpoint} (endpointRead : (read reader endpoint).bind Readback.asMember = some reached)
    {path : Reading host over proof} (proofRead : (read reader proof).bind Readback.asMember = some path)
    {external : Fibrant.{u+1,u} (opened domain point).base}
    (externalRead : host.external.type (opened domain point).base token = some external)
    {codomain : CheckedCode host (scope := (opened domain point).underExternal external)
      (retain (opened domain point) external (eraseOpening domain point)).value body}
    (bodyRead : (read ((reader.openMember domain point).openExternal external) body).bind Readback.asCode = some codomain)
    (selected : SignatureKaposiKovacsDisplayedGeneralMotive.Checked domain point
      (openedMemberProduct domain point externalRead codomain).code computation)
    (call : SignatureKaposiKovacsDisplayedGeneralMotive.Checked.JCall selected endpoint proof)
    (callRead : selected.readJCall reached path = some call) :
    reader.readComputedApplication read call.reading argument =
      (memberJ_productResidual domain point computation externalRead codomain selected call).selection.readApplication argument := by
  unfold Reader.readComputedApplication
  rw (config := { transparency := .default })
    [reader.readComputedMemberProduct_replays read domainRead startRead pointRead methodRead endpointRead proofRead
    externalRead bodyRead selected call callRead, Option.bind_some]

theorem Reader.readComputedApplyProduct_replays (reader : Reader host over) (read : ScopeReader host)
    {function : RawTerm} {token : Nat} {parent : Reading host over function}
    (written : Reading host over (.infinitaryApply function token))
    (parentRead : (read reader function).bind Readback.asMember = some parent)
    {retained : ComputedProduct parent}
    (found : reader.readComputedProduct read function parent = some retained) :
    reader.readComputedProduct read (.infinitaryApply function token) written = retained.advance read token written := by
  rw [Reader.readComputedProduct.eq_def]
  simp only [Option.bind_eq_bind, parentRead, Option.bind_some, found]

theorem Reader.readComputedApplication_of_product (reader : Reader host over) (read : ScopeReader host)
    {function : RawTerm} (written : Reading host over function) (token : Nat)
    {retained : ComputedProduct written}
    (found : reader.readComputedProduct read function written = some retained) :
    reader.readComputedApplication read written token = retained.residual.selection.readApplication token := by
  unfold Reader.readComputedApplication
  rw [found, Option.bind_some]

/-- Retain the two charts witnessing the exact product of an actual
code computation. The displayed witness is compared in its normal form. -/
structure CodeProduct {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} {source : RawTerm} (written : CheckedCode host over source) where
  origin : ProductOrigin host
  reader : Reader host (scope := origin.scope) origin.over
  native : Map scope.total origin.scope.total
  shown : Map P origin.context
  commutes : shown.thenMap origin.over = over.thenMap native
  code_eq : written.code.name = native.thenMap origin.code.code.name
  predicate_eq : promoteWitness written.witness = shown.thenMap (promoteWitness origin.code.witness)

abbrev CodeProductReader (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
    Reader host over → (source : RawTerm) → (written : CheckedCode host over source) → Option (CodeProduct written)

/-- A computed code can reuse a selected operand's product only when
its actual native name and promoted display both agree. -/
def ComputedProduct.asCodeProduct {operand : RawTerm} {selected : Reading host over operand}
    (product : ComputedProduct selected) {source : RawTerm} (written : CheckedCode host over source) :
    Option (CodeProduct written) := by
  classical
  if code : written.code.name = product.residual.native.thenMap product.origin.code.code.name then
    if predicate : promoteWitness written.witness =
        product.residual.shown.thenMap (promoteWitness product.origin.code.witness) then
      exact some ⟨product.origin, product.reader, product.residual.native, product.residual.shown,
        product.residual.commutes, code, predicate⟩
    else exact none
  else exact none

theorem ComputedProduct.asCodeProduct_replays {operand : RawTerm} {selected : Reading host over operand}
    (product : ComputedProduct selected) {source : RawTerm} (written : CheckedCode host over source)
    (code : written.code.name = product.residual.native.thenMap product.origin.code.code.name)
    (predicate : promoteWitness written.witness =
      product.residual.shown.thenMap (promoteWitness product.origin.code.witness)) :
    product.asCodeProduct written = some ⟨product.origin, product.reader, product.residual.native,
      product.residual.shown, product.residual.commutes, code, predicate⟩ := by
  unfold ComputedProduct.asCodeProduct
  rw [dite_eq_left code, dite_eq_left predicate]

/-- First follow literal codomains, then try a recovered product at the
actual checked body which the previous application returned. -/
def Reader.readComputedThrough (reader : Reader host over) (read : ScopeReader host)
    (reveal : CodeProductReader host) :
    (source : RawTerm) → (written : Reading host over source) → Option (ComputedProduct written)
  | .infinitaryApply function token, written => do
    let prior ← (read reader function).bind Readback.asMember
    let kept ← reader.readComputedThrough read reveal function prior
    (kept.advance read token written).orElse fun _ =>
      (reveal (kept.reader.openExternal kept.origin.domain) kept.origin.source kept.origin.body).bind fun body =>
        kept.advanceTo token written body.origin body.reader body.native body.shown
  | root, written => reader.readComputedRoot read root written

theorem Reader.readComputedThrough_codeJ (reader : Reader host over) (read : ScopeReader host)
    (reveal : CodeProductReader host) {type body method endpoint proof : RawTerm}
    (written : Reading host over (.codeJ type body method endpoint proof)) :
    reader.readComputedThrough read reveal _ written = reader.readComputedProduct read _ written := by
  rw [Reader.readComputedThrough.eq_def, Reader.readComputedProduct.eq_def]

theorem Reader.readComputedThrough_memberJ (reader : Reader host over) (read : ScopeReader host)
    (reveal : CodeProductReader host) {type center body method endpoint proof : RawTerm}
    (written : Reading host over (.memberJ type center body method endpoint proof)) :
    reader.readComputedThrough read reveal _ written = reader.readComputedProduct read _ written := by
  rw [Reader.readComputedThrough.eq_def, Reader.readComputedProduct.eq_def]

theorem Reader.readComputedThrough_apply_ofRevealed
    (reader : Reader host over) (read : ScopeReader host) (reveal : CodeProductReader host)
    {function : RawTerm} {token : Nat} {parent : Reading host over function}
    (written : Reading host over (.infinitaryApply function token))
    (parentRead : (read reader function).bind Readback.asMember = some parent)
    {retained : ComputedProduct parent}
    (found : reader.readComputedThrough read reveal function parent = some retained)
    (absent : retained.advance read token written = none)
    {recovered : CodeProduct retained.origin.body}
    (bodyRead : reveal (retained.reader.openExternal retained.origin.domain) retained.origin.source retained.origin.body =
      some recovered) :
    reader.readComputedThrough read reveal (.infinitaryApply function token) written =
      retained.advanceTo token written recovered.origin recovered.reader recovered.native recovered.shown := by
  rw [Reader.readComputedThrough.eq_def]
  simp only [Option.bind_eq_bind, parentRead, Option.bind_some, found, absent, Option.orElse_none, bodyRead]

/-- Search the real application spine of the selected universe code for
a product carried by a checked ordinary operand. -/
def Reader.findProductOperand (reader : Reader host over) (read : ScopeReader host)
    (recover : (source : RawTerm) → (written : Reading host over source) → Option (ComputedProduct written))
    {source : RawTerm} (written : CheckedCode host over source) : RawTerm → Option (CodeProduct written)
  | .positiveApply function operand =>
    (((read reader operand).bind Readback.asMember).bind fun selected =>
      (recover operand selected).bind fun product => product.asCodeProduct written).orElse fun _ =>
        reader.findProductOperand read recover written function
  | .externalApply function _ => reader.findProductOperand read recover written function
  | _ => none

theorem Reader.findProductOperand_positive_replays (reader : Reader host over) (read : ScopeReader host)
    (recover : (source : RawTerm) → (written : Reading host over source) → Option (ComputedProduct written))
    {function operand source : RawTerm} (written : CheckedCode host over source)
    {selected : Reading host over operand} (operandRead : (read reader operand).bind Readback.asMember = some selected)
    {product : ComputedProduct selected} (found : recover operand selected = some product)
    {result : CodeProduct written} (codeRead : product.asCodeProduct written = some result) :
    reader.findProductOperand read recover written (.positiveApply function operand) = some result := by
  rw [Reader.findProductOperand.eq_def]
  simp only [operandRead, Option.bind_some, found, codeRead, Option.orElse_some]

/-- A codomain can expose another product through a checked ordinary
operand. Each such exposure decreases the remaining recovery budget. -/
def revealProductCode {host : Host.{u}} (read : ScopeReader host) :
    Nat → CodeProductReader host
  | 0 => fun _ _ _ => none
  | depth+1 => fun reader source written =>
    reader.findProductOperand read (reader.readComputedThrough read (revealProductCode read depth)) written source

theorem revealProductCode_positive_replays (reader : Reader host over) (read : ScopeReader host) (depth : Nat)
    {function operand : RawTerm} (written : CheckedCode host over (.positiveApply function operand))
    {selected : Reading host over operand} (operandRead : (read reader operand).bind Readback.asMember = some selected)
    {product : ComputedProduct selected}
    (found : reader.readComputedThrough read (revealProductCode read depth) operand selected = some product)
    {result : CodeProduct written} (codeRead : product.asCodeProduct written = some result) :
    revealProductCode read (depth+1) reader (.positiveApply function operand) written = some result :=
  reader.findProductOperand_positive_replays read _ written operandRead found codeRead

/-- Application at a code revealed from an actual operand, with a
budget determined by the written function. -/
def Reader.readRevealedApplication (reader : Reader host over) (read : ScopeReader host) : SmallApplications host over :=
  fun {function} written token =>
    (reader.readComputedThrough read (revealProductCode read (sizeOf function)) function written).bind fun kept =>
      kept.residual.selection.readApplication token

theorem Reader.readRevealedApplication_of_product (reader : Reader host over) (read : ScopeReader host)
    {function : RawTerm} (written : Reading host over function) (token : Nat)
    {retained : ComputedProduct written}
    (found : reader.readComputedThrough read (revealProductCode read (sizeOf function)) function written = some retained) :
    reader.readRevealedApplication read written token = retained.residual.selection.readApplication token := by
  unfold Reader.readRevealedApplication
  rw [found, Option.bind_some]

def Reader.readComputedWithReveal (reader : Reader host over) (read : ScopeReader host) : SmallApplications host over :=
  fun written token =>
    (reader.readComputedApplication read written token).orElse
      fun _ => reader.readRevealedApplication read written token

/-- The computed branch follows the existing checked application
and the existing saved-code and saved-member choices. -/
private def Reader.smallApplicationWith (reader : Reader host over) (read : ScopeReader host) :
    SmallApplications host over :=
  fun {function} selected token =>
    (reader.readInfinitaryApplication selected token).orElse fun _ =>
      let source := RawTerm.infinitaryApply function token
      if (reader.codes source).isSome || (reader.members source).isSome then none
      else reader.readComputedWithReveal read selected token

/-- Recheck a computed function's children with a decreasing scope budget.
Historical declaration bodies use the formation reader. -/
def evaluateRecovered {host : Host.{u}} :
    (depth : Nat) → ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
      Reader host over → (source : RawTerm) → Option (Readback host over source)
  | 0, _, _, _, reader, source =>
    evaluateWith reader.roots reader.codes reader.members noMemberBetas source noMemberJs
      { noCodeRules with paths := reader.paths, smallApply := reader.readInfinitaryApplication }
  | depth+1, _, _, _, reader, source =>
    let read : ScopeReader host := fun opened written => evaluateRecovered depth opened written
    let body : BodyReader host := fun opened written => (read opened written).bind Readback.asCode
    evaluateWith reader.roots reader.codes reader.members (memberBetas reader body) source
      (memberCalls reader body) { universeRules reader body with smallApply := reader.smallApplicationWith read }

/-- Preserve the earlier checked applications before trying a computed product.
The written function determines the independent budget for its proper children. -/
def Reader.readSmallApplication (reader : Reader host over) : SmallApplications host over :=
  fun {function} selected token =>
    reader.smallApplicationWith
      (fun opened written => evaluateRecovered (sizeOf function) opened written) selected token

theorem Reader.readSmallApplication_ofStored (reader : Reader host over) {function : RawTerm}
    (selected : Reading host over function) (token : Nat)
    (found : ((reader.codes (.infinitaryApply function token)).isSome ||
      (reader.members (.infinitaryApply function token)).isSome) = true) :
    reader.readSmallApplication selected token = reader.readInfinitaryApplication selected token := by
  unfold Reader.readSmallApplication Reader.smallApplicationWith
  dsimp only
  rw [found, ite_eq_left rfl]
  cases reader.readInfinitaryApplication selected token <;> rfl

def scopedRules : CodeRules host over :=
  { universeRules reader readBody with smallApply := reader.readSmallApplication }

/-- The core evaluator recurses on ordinary operands. Each motive
opening uses the preceding depth at the new checked scope. -/
def evaluate {host : Host.{u}} :
    (depth : Nat) → ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
      Reader host over → (source : RawTerm) → Option (Readback host over source)
  | 0, _, _, _, reader, source =>
    evaluateWith reader.roots reader.codes reader.members noMemberBetas source noMemberJs
      { noCodeRules with paths := reader.paths, smallApply := reader.readSmallApplication }
  | depth+1, _, _, _, reader, source =>
    let readBody : BodyReader host := fun opened body => (evaluate depth opened body).bind Readback.asCode
    evaluateWith reader.roots reader.codes reader.members (memberBetas reader readBody) source
      (memberCalls reader readBody) (scopedRules reader readBody)

def readCode (depth : Nat) (reader : Reader host over) (source : RawTerm) : Option (CheckedCode host over source) :=
  (evaluate depth reader source).bind Readback.asCode

def readMember (depth : Nat) (reader : Reader host over) (source : RawTerm) : Option (Reading host over source) :=
  (evaluate depth reader source).bind Readback.asMember

def readCodePath (depth : Nat) (reader : Reader host over) (source : RawTerm) :
    Option (DeclaredPath (host := host) (over := over) source) :=
  ((evaluate depth reader source).bind Readback.asCodePath).orElse fun _ => reader.paths source

theorem readCode_variable (depth slot : Nat)
    {value : CheckedCode host over (.variable slot)} (found : reader.codes (.variable slot) = some value) :
    readCode depth reader (.variable slot) = some value := by
  cases depth <;>
    change ((((reader.codes (.variable slot)).map Readback.code).orElse (fun _ =>
      (reader.members (.variable slot)).map Readback.member)).orElse (fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asCode = _ <;>
    rw [found] <;> rfl

theorem readMember_variable (depth slot : Nat)
    {value : Reading host over (.variable slot)} (code : reader.codes (.variable slot) = none)
    (found : reader.members (.variable slot) = some value) :
    readMember depth reader (.variable slot) = some value := by
  cases depth <;>
    change ((((reader.codes (.variable slot)).map Readback.code).orElse (fun _ =>
      (reader.members (.variable slot)).map Readback.member)).orElse (fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asMember = _ <;>
    rw [code, found] <;> rfl

theorem readCodePath_variable (depth slot : Nat)
    {value : DeclaredPath (host := host) (over := over) (.variable slot)}
    (root : reader.roots slot = none) (found : reader.paths (.variable slot) = some value) :
    readCodePath depth reader (.variable slot) = some value := by
  cases depth <;>
    change (((((reader.codes (.variable slot)).map Readback.code).orElse (fun _ =>
      (reader.members (.variable slot)).map Readback.member)).orElse (fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asCodePath).orElse (fun _ => reader.paths (.variable slot)) = _ <;>
    rw [root, found] <;>
    cases reader.codes (.variable slot) <;> cases reader.members (.variable slot) <;> rfl

open SignatureKaposiKovacsDisplayedCodeMotiveScope (boundCodeProof boundEndpointCode) in
theorem readCodePath_boundCode (depth : Nat) {type : RawTerm} (domain : CheckedCode host over type) :
    readCodePath depth (reader.openCode domain) (.variable 0) = some (boundCodeProof domain) :=
  readCodePath_variable (reader.openCode domain) depth 0 rfl rfl

open SignatureKaposiKovacsDisplayedCodeMotiveScope (boundEndpointCode) in
theorem readCode_boundEndpoint (depth : Nat) {type : RawTerm} (domain : CheckedCode host over type) :
    readCode depth (reader.openCode domain) (.variable 1) = some (boundEndpointCode domain) :=
  readCode_variable (reader.openCode domain) depth 1 rfl

open SignatureKaposiKovacsDisplayedProofMotive (proofReading endpointReading) in
theorem readMember_boundProof (depth : Nat) {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) :
    readMember depth (reader.openMember domain point) (.variable 0) = some (proofReading domain point) :=
  readMember_variable (reader.openMember domain point) depth 0 rfl rfl

open SignatureKaposiKovacsDisplayedProofMotive (endpointReading) in
theorem readMember_boundEndpoint (depth : Nat) {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) :
    readMember depth (reader.openMember domain point) (.variable 1) = some (endpointReading domain point) :=
  readMember_variable (reader.openMember domain point) depth 1 rfl rfl

theorem readCode_memberIdentity (depth : Nat) {type left right : RawTerm}
    {domain : CheckedCode host over type} {first : Reading host over left} {next : Reading host over right}
    {start : LiftedMember over domain.code domain.witness host left}
    {finish : LiftedMember over domain.code domain.witness host right}
    (typeRead : readCode depth reader type = some domain)
    (firstRead : readMember depth reader left = some first) (nextRead : readMember depth reader right = some next)
    (firstLift : tryLiftAt domain first = some start) (nextLift : tryLiftAt domain next = some finish) :
    readCode depth reader (.memberIdentity type left right) = some (memberIdentityChecked domain start finish) := by
  cases depth <;>
    (unfold readCode evaluate at typeRead ⊢
     unfold readMember evaluate at firstRead nextRead
     simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, firstRead, nextRead, firstLift, nextLift,
       Option.pure_def, Option.orElse_some]
     rfl)

/-- A successful canonical small application uses the function at the same depth and scope. -/
theorem readMember_withSmallApplication (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : readMember depth reader function = some selected)
    (found : reader.readSmallApplication selected token = some value) :
    readMember depth reader (.infinitaryApply function token) = some value := by
  cases depth with
  | zero =>
    exact congrArg (fun outcome => outcome.bind Readback.asMember)
      (evaluate_infinitary_apply_hook reader.roots reader.codes reader.members noMemberBetas noMemberJs
        { noCodeRules with paths := reader.paths, smallApply := reader.readSmallApplication } functionRead found)
  | succ depth =>
    let bodyAt : BodyReader host := fun opened source => readCode depth opened source
    exact congrArg (fun outcome => outcome.bind Readback.asMember)
      (evaluate_infinitary_apply_hook reader.roots reader.codes reader.members (memberBetas reader bodyAt)
        (memberCalls reader bodyAt) (scopedRules reader bodyAt) functionRead found)

theorem readMember_infinitaryApply (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : readMember depth reader function = some selected)
    (found : reader.readInfinitaryApplication selected token = some value) :
    readMember depth reader (.infinitaryApply function token) = some value :=
  readMember_withSmallApplication reader depth functionRead (by
    unfold Reader.readSmallApplication Reader.smallApplicationWith
    rw [found]
    rfl)

theorem readMember_infinitaryApply_computed (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : readMember depth reader function = some selected)
    (missing : reader.readInfinitaryApplication selected token = none)
    (storedCode : reader.codes (.infinitaryApply function token) = none)
    (storedMember : reader.members (.infinitaryApply function token) = none)
    (found : reader.readComputedApplication
      (fun opened written => evaluateRecovered (sizeOf function) opened written) selected token = some value) :
    readMember depth reader (.infinitaryApply function token) = some value :=
  readMember_withSmallApplication reader depth functionRead (by
    simp [Reader.readSmallApplication, Reader.smallApplicationWith, missing, storedCode, storedMember,
      Reader.readComputedWithReveal, found])

/-- A recovered codomain enters the actual default scoped reader
after both earlier application choices and the saved readings decline. -/
theorem readMember_infinitaryApply_revealed (depth : Nat) {function : RawTerm} {token : Nat}
    {selected : Reading host over function} {value : Reading host over (.infinitaryApply function token)}
    (functionRead : readMember depth reader function = some selected)
    (missing : reader.readInfinitaryApplication selected token = none)
    (storedCode : reader.codes (.infinitaryApply function token) = none)
    (storedMember : reader.members (.infinitaryApply function token) = none)
    (computedMissing : reader.readComputedApplication
      (fun opened written => evaluateRecovered (sizeOf function) opened written) selected token = none)
    (found : reader.readRevealedApplication
      (fun opened written => evaluateRecovered (sizeOf function) opened written) selected token = some value) :
    readMember depth reader (.infinitaryApply function token) = some value :=
  readMember_withSmallApplication reader depth functionRead (by
    simp [Reader.readSmallApplication, Reader.smallApplicationWith, missing, storedCode, storedMember,
      Reader.readComputedWithReveal, computedMissing, found])

/-- A saturated compound function reaches the selected declaration through its written spine.
    Its original bound reading supplies the exact native and displayed application. -/
theorem readMember_infinitaryApply_of_compound (depth : Nat) {function : RawTerm} {token slot : Nat}
    {steps : List SignatureKaposiKovacsDisplayedRecursiveArgument.Argument} {origin : ProductOrigin host}
    (input : ProductOrigin.Input origin over function) {value : Reading host over (.infinitaryApply function token)}
    (compound : ∀ index, function ≠ .variable index)
    (parsed : SignatureKaposiKovacsDisplayedRecursiveArgument.parse function = some (slot, steps))
    (retained : reader.productOrigins slot = some origin)
    (functionRead : readMember depth reader function = some input.reading)
    (applied : input.readApplication token = some value) :
    readMember depth reader (.infinitaryApply function token) = some value := by
  apply readMember_infinitaryApply reader depth functionRead
  rw [reader.readInfinitaryApplication_compound input.reading token compound,
    ProductOrigin.readCompoundApplication_replays reader.productOrigins input.reading token parsed retained]
  exact ProductOrigin.readApplication_replays input applied

/-- The scoped evaluator reads a small external product body at the previous depth in the pulled scope. -/
theorem readCode_infinitaryProduct_succ (depth : Nat) {domain : Fibrant.{u+1,u} scope.base}
    {token : Nat} {body : RawTerm} (external : host.external.type scope.base token = some domain)
    {selected : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value body}
    (bodyRead : readCode depth (reader.openExternal domain) body = some selected) :
    readCode (depth+1) reader (.infinitaryProduct token body) = some (compile over external selected) := by
  let bodyAt : BodyReader host := fun opened source => readCode depth opened source
  have found : (scopedRules reader bodyAt).product token body = some (compile over external selected) :=
    (infinitaryProduct_iff reader bodyAt external _).mpr ⟨selected, bodyRead, rfl⟩
  exact congrArg (fun outcome => outcome.bind Readback.asCode)
    (evaluate_infinitary_product_hook reader.roots reader.codes reader.members (memberBetas reader bodyAt)
      (memberCalls reader bodyAt) (scopedRules reader bodyAt) found)

theorem readMember_codeBeta_succ (depth : Nat) {source motive method : RawTerm}
    {domain : CheckedCode host over source} {methodValue : Reading host over method}
    {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    {value : Reading host over (.codeBeta source motive method)}
    (startRead : readCode (depth+1) reader source = some domain)
    (methodRead : readMember (depth+1) reader method = some methodValue)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (builtIn : readCodeBeta domain methodValue motive = none)
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readBeta domain body methodValue = some value) :
    readMember (depth+1) reader (.codeBeta source motive method) = some value := by
  let bodyAt : BodyReader host := fun opened source => readCode depth opened source
  have result : (scopedRules reader bodyAt).beta domain methodValue motive = some value := by
    unfold scopedRules universeRules
    change ((readCode depth (reader.openCode domain) motive).bind fun body =>
      SignatureKaposiKovacsDisplayedGeneralCodeMotive.readBeta domain body methodValue) = some value
    rw [bodyRead, Option.bind_some, computed]
  exact congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_code_beta_hook reader.roots reader.codes reader.members (memberBetas reader bodyAt)
      (memberCalls reader bodyAt) (scopedRules reader bodyAt) startRead methodRead builtIn result)

theorem readMember_codeJ_succ (depth : Nat) {source motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over source} {methodValue : Reading host over method}
    {reached : CheckedCode host over endpoint} {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
    {input : PathInput domain reached proof} {value : Reading host over (.codeJ source motive method endpoint proof)}
    (startRead : readCode (depth+1) reader source = some domain)
    (methodRead : readMember (depth+1) reader method = some methodValue)
    (endpointRead : readCode (depth+1) reader endpoint = some reached)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (pathRead : (readReflexivePath domain reached proof).orElse (fun _ =>
      (readCodePath (depth+1) reader proof).bind (fun path => path.checkInput domain reached)) = some input)
    (computed : SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body methodValue reached input = some value) :
    readMember (depth+1) reader (.codeJ source motive method endpoint proof) = some value := by
  let bodyAt : BodyReader host := fun opened source => readCode depth opened source
  have result : (scopedRules reader bodyAt).elim domain methodValue reached motive proof
      (fun _ => readCodePath (depth+1) reader proof) = some value := by
    unfold scopedRules universeRules
    change ((readCode depth (reader.openCode domain) motive).bind fun body =>
      ((readReflexivePath domain reached proof).orElse (fun _ =>
        (readCodePath (depth+1) reader proof).bind (fun path => path.checkInput domain reached))).bind
        fun input => SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain body methodValue reached input) = some value
    rw [bodyRead, Option.bind_some, pathRead, Option.bind_some, computed]
  exact congrArg (fun outcome => outcome.bind Readback.asMember)
    (evaluate_code_j_hook reader.roots reader.codes reader.members (memberBetas reader bodyAt)
      (memberCalls reader bodyAt) (scopedRules reader bodyAt) startRead methodRead endpointRead result)

theorem readMember_memberJ_succ_ofBuiltin (depth : Nat) {type point motive method endpoint proof : RawTerm}
    {domain : CheckedCode host over type} {start : Reading host over point} {methodValue : Reading host over method}
    {reached : Reading host over endpoint} {path : Reading host over proof}
    {value : Reading host over (.memberJ type point motive method endpoint proof)}
    (typeRead : readCode (depth+1) reader type = some domain)
    (pointRead : readMember (depth+1) reader point = some start)
    (methodRead : readMember (depth+1) reader method = some methodValue)
    (endpointRead : readMember (depth+1) reader endpoint = some reached)
    (proofRead : readMember (depth+1) reader proof = some path)
    (computed : readMemberJ reader.codes domain start methodValue motive endpoint proof
      (fun _ => some reached) (fun _ => some path) = some value) :
    readMember (depth+1) reader (.memberJ type point motive method endpoint proof) = some value := by
  unfold readCode evaluate at typeRead
  unfold readMember evaluate at pointRead methodRead endpointRead proofRead ⊢
  simp only [evaluateWith, Option.bind_eq_bind, typeRead, Option.bind_some, pointRead, methodRead, endpointRead,
    proofRead, computed, Option.orElse_some, Option.pure_def]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
