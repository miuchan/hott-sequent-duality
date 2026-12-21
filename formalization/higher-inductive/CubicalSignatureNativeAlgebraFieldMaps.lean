import CubicalSignatureNativeAlgebraTelescope
import CubicalSignatureMixedDependentChoices
import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativeAlgebraFieldMaps

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection basePrefix)
open SignatureKaposiKovacsTerminalFields (genericUniverse)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName codeIdentityLine)
open SignatureKaposiKovacsDecodedFields (Field FibreMap FibreLine Arrow LineArrow)
open SignatureNativeIdentityTranslation (codeView_erased)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureMixedDependentChoices (OverMap split)
open SignatureLargeApplication (weakenTerm)

universe u

noncomputable section

variable {X Y : Context.{u}}

/-- A prefix anchor is backed by the actual native lexical lookup and
its actual universe erasure. -/
structure CodeEntry (scope : Scope.{u}) (index : Nat) where
  value : Value scope.total
  lookup : scope.locals[index]? = some value
  code : Term scope.total russellUniverse.{u}
  erased : value.eraseCore = some (.code code)

namespace CodeEntry

variable {scope : Scope.{u}} {index : Nat} (entry : CodeEntry scope index)

theorem read (host : Host.{u}) : RawTerm.code host scope (.variable index) = some entry.code := by
  change (RawTerm.elaborate host scope (.variable index)).bind Host.asCode = _
  rw [← codeView_erased, RawTerm.elaborate, entry.lookup, Option.bind_some, entry.erased]
  rfl

variable (form : TypeForm scope.total)

private theorem weakened :
    ∃ code : Term (scope.bind form).total russellUniverse.{u},
      (entry.value.weaken (baseProjection form)).eraseCore = some (.code code) ∧
      code.name = (baseProjection form).thenMap entry.code.name :=
  Value.eraseCore_weaken_code (baseProjection form) entry.erased

def weaken : CodeEntry (scope.bind form) (index + 1) where
  value := entry.value.weaken (baseProjection form)
  lookup := by
    change (Value.boundVariable (TypeAt.here form) :: scope.locals.map
      (Value.weaken (baseProjection form)))[index + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_map, entry.lookup]
    rfl
  code := Classical.choose (entry.weakened form)
  erased := (Classical.choose_spec (entry.weakened form)).1

theorem weaken_name : (entry.weaken form).code.name = (baseProjection form).thenMap entry.code.name :=
  (Classical.choose_spec (entry.weakened form)).2

def fresh (scope : Scope.{u}) : CodeEntry (scope.bind .universeType) 0 :=
  ⟨Value.boundVariable (TypeAt.here (.universeType (Γ := scope.total))), rfl, genericUniverse scope, rfl⟩

theorem fresh_name {parameter : Map X scope.total} (graph : Graph .universeType parameter) :
    graph.lift.thenMap (fresh scope).code.name = universeName graph := by
  let forgetCode : Map ((TypeForm.universeType (Γ := scope.total)).formed.total) russellUniverse.{u} :=
    ⟨fun point => point.2, fun _ _ => rfl⟩
  exact congrArg (fun map => map.thenMap forgetCode) graph.lift_value

end CodeEntry

variable {first next : Scope.{u}} {parameter : Map X first.total} {targetParameter : Map Y next.total}
  {change : Map X Y}

/-- Keep the interpreted codes and fibre map fixed as a map between
models, while later native declarations change the lexical indices. -/
structure Anchor (parameter : Map X first.total) (targetParameter : Map Y next.total)
    (change : Map X Y) (index : Nat) where
  first : CodeEntry first index
  next : CodeEntry next index
  sourceCode : Map X russellUniverse.{u}
  targetCode : Map Y russellUniverse.{u}
  firstNamed : parameter.thenMap first.code.name = sourceCode
  nextNamed : targetParameter.thenMap next.code.name = targetCode
  fibres : UniverseField.MapOver ⟨X, sourceCode⟩ ⟨Y, targetCode⟩ change

namespace Anchor

variable {index : Nat} (anchor : Anchor parameter targetParameter change index)
  {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
  (source : Graph firstForm parameter) (target : Graph nextForm targetParameter)

private theorem weakened_name {scope : Scope.{u}} {P : Context.{u}} {parameter : Map P scope.total}
    {codeMap : Map P russellUniverse.{u}} {form : TypeForm scope.total} (graph : Graph form parameter)
    (entry : CodeEntry scope index) (named : parameter.thenMap entry.code.name = codeMap) :
    graph.lift.thenMap (entry.weaken form).code.name = codeMap := by
  rw [entry.weaken_name]
  exact (congrArg (fun map => map.thenMap entry.code.name) graph.lift_over).trans named

def weaken : Anchor (first := first.bind firstForm) (next := next.bind nextForm) source.lift target.lift change (index + 1) where
  first := anchor.first.weaken firstForm
  next := anchor.next.weaken nextForm
  sourceCode := anchor.sourceCode
  targetCode := anchor.targetCode
  firstNamed := weakened_name source anchor.first anchor.firstNamed
  nextNamed := weakened_name target anchor.next anchor.nextNamed
  fibres := anchor.fibres

def fresh (source : Graph (TypeForm.universeType (Γ := first.total)) parameter)
    (target : Graph (TypeForm.universeType (Γ := next.total)) targetParameter)
    (fibres : UniverseField.MapOver ⟨X, universeName source⟩ ⟨Y, universeName target⟩ change) :
    Anchor (first := first.bind .universeType) (next := next.bind .universeType) source.lift target.lift change 0 :=
  ⟨CodeEntry.fresh first, CodeEntry.fresh next, universeName source, universeName target,
    CodeEntry.fresh_name source, CodeEntry.fresh_name target, fibres⟩

/-- Original annotation reads identify the exact family of the earlier
universe. Transport only retags those actual named families. -/
def atCodes {code : Term first.total russellUniverse.{u}} {newCode : Term next.total russellUniverse.{u}}
    (firstCode : code = anchor.first.code) (nextCode : newCode = anchor.next.code) :
    FibreMap (weakenTerm parameter code) (weakenTerm targetParameter newCode) change :=
  let firstName : parameter.thenMap code.name = anchor.sourceCode :=
    (congrArg (fun term => parameter.thenMap term.name) firstCode).trans anchor.firstNamed
  let nextName : targetParameter.thenMap newCode.name = anchor.targetCode :=
    (congrArg (fun term => targetParameter.thenMap term.name) nextCode).trans anchor.nextNamed
  cast (congrArg (fun name => UniverseField.MapOver ⟨X, name⟩ ⟨Y, targetParameter.thenMap newCode.name⟩ change) firstName.symm)
    (cast (congrArg (fun name => UniverseField.MapOver ⟨X, anchor.sourceCode⟩ ⟨Y, name⟩ change) nextName.symm) anchor.fibres)

/-- The actual interpreted data retained by an anchor, independently
of how far its native local has been weakened. -/
def interpretation : (a : Map X russellUniverse.{u}) × (b : Map Y russellUniverse.{u}) ×
    UniverseField.MapOver ⟨X, a⟩ ⟨Y, b⟩ change :=
  ⟨anchor.sourceCode, anchor.targetCode, anchor.fibres⟩

end Anchor

abbrev Environment (parameter : Map X first.total) (targetParameter : Map Y next.total) (change : Map X Y) :=
  ∀ index, Option (Anchor parameter targetParameter change index)

namespace Environment

variable (environment : Environment parameter targetParameter change)
  {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
  (source : Graph firstForm parameter) (target : Graph nextForm targetParameter)

def extend (new : Option (Anchor (first := first.bind firstForm) (next := next.bind nextForm) source.lift target.lift change 0)) :
    Environment (first := first.bind firstForm) (next := next.bind nextForm) source.lift target.lift change
  | 0 => new
  | index + 1 => (environment index).map (fun anchor => anchor.weaken source target)

theorem extend_previous (new : Option (Anchor (first := first.bind firstForm) (next := next.bind nextForm) source.lift target.lift change 0)) (index : Nat)
    (anchor : Anchor parameter targetParameter change index) (found : environment index = some anchor) :
    extend environment source target new (index + 1) = some (anchor.weaken source target) := by
  change (environment index).map _ = _
  rw [found]
  rfl

end Environment

section NativeMembers

variable {sourceHost targetHost : Host.{u}} {index : Nat}
  (anchor : Anchor parameter targetParameter change index)

def samplePoint {A : Context.{u}} {code : Term A russellUniverse.{u}} {named : Map X A} (point : Field code named) :
    Field (weakenTerm named code) (Map.identityMap X) :=
  point.pullBase named (Map.identityMap X)

def pointFibre {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    (sourceRead : RawTerm.code sourceHost first (.variable index) = some code)
    (targetRead : RawTerm.code targetHost next (.variable index) = some targetCode) :
    FibreMap (weakenTerm parameter code) (weakenTerm targetParameter targetCode) change :=
  anchor.atCodes (Option.some.inj (sourceRead.symm.trans (anchor.first.read sourceHost)))
    (Option.some.inj (targetRead.symm.trans (anchor.next.read targetHost)))

/-- The original ordinal determines the actual point-map comparison,
including names in the two pulled-back decoded families. -/
def pointArrow {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    (sourceRead : RawTerm.code sourceHost first (.variable index) = some code)
    (targetRead : RawTerm.code targetHost next (.variable index) = some targetCode)
    (source : Field code parameter) (target : Field targetCode targetParameter)
    (agrees : (samplePoint source).value.thenMap (pointFibre anchor sourceRead targetRead).value =
      change.thenMap (samplePoint target).value) :
    Arrow (samplePoint source) (samplePoint target) :=
  ⟨change, change, pointFibre anchor sourceRead targetRead, rfl, agrees⟩

/-- Decode the actual chosen proof of the written identity at the
parameter map, then pull the entire line to its sampled earlier code. -/
def sampleLine {host : Host.{u}} {scope : Scope.{u}} {index : Nat} {low high : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {named : Map X scope.total}
    (read : RawTerm.code host scope (.memberIdentity (.variable index) low high) = some code)
    (entry : CodeEntry scope index) (proof : Field code named) :
    FibreLine (weakenTerm named entry.code) (Map.identityMap X) :=
  let original := CheckedMemberIdentity.ofRead read
  let domain : original.domain = entry.code :=
    Option.some.inj (original.annotationRead.symm.trans (entry.read host))
  let line : FibreLine entry.code named :=
    cast (congrArg (fun selected => FibreLine selected named) domain) (original.lineAt proof)
  line.pullBase named (Map.identityMap X)

def identityArrow {low high : RawTerm}
    {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
    (sourceRead : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some code)
    (targetRead : RawTerm.code targetHost next (.memberIdentity (.variable index) low high) = some targetCode)
    (source : Field code parameter) (target : Field targetCode targetParameter)
    (agrees : ∀ {degree} (point : X.At degree), (anchor.atCodes rfl rfl).value.apply
      ((sampleLine sourceRead anchor.first source).line.value point) =
      (sampleLine targetRead anchor.next target).line.value (change.apply point)) :
    LineArrow (sampleLine sourceRead anchor.first source) (sampleLine targetRead anchor.next target) :=
  ⟨change, change, anchor.atCodes rfl rfl, rfl, agrees⟩

end NativeMembers

section NativeCodeIdentities

variable {sourceHost targetHost : Host.{u}} {lower upper : Nat}
  {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  (source : Graph (.codeIdentity firstLow firstHigh) parameter)
  (target : Graph (.codeIdentity nextLow nextHigh) targetParameter)

def identityAt {A : Context.{u}} {low high : Term A russellUniverse.{u}} {p : Map X A}
    (checked : Graph (.codeIdentity low high) p) : IdentityField.{u} :=
  ⟨X, (codeIdentityLine low high checked).line⟩

variable (low : Anchor parameter targetParameter change lower)
  (high : Anchor parameter targetParameter change upper)
  (firstLower : RawTerm.code sourceHost first (.variable lower) = some firstLow)
  (nextLower : RawTerm.code targetHost next (.variable lower) = some nextLow)
  (firstUpper : RawTerm.code sourceHost first (.variable upper) = some firstHigh)
  (nextUpper : RawTerm.code targetHost next (.variable upper) = some nextHigh)

/-- The two maps of an actual universe identity come from the
previously admitted maps of its written endpoint universes. -/
def CodeIdentityLaw : Prop :=
  (pointFibre low firstLower nextLower).value.thenMap (identityAt target).transport.forward.value =
    (identityAt source).transport.forward.value.thenMap (pointFibre high firstUpper nextUpper).value

def codeSquare (checked : CodeIdentityLaw source target low high firstLower nextLower firstUpper nextUpper) :
    IdentityField.Square (identityAt source) (identityAt target) change :=
  ⟨pointFibre low firstLower nextLower, pointFibre high firstUpper nextUpper, checked⟩

end NativeCodeIdentities

section Steps

variable {sourceHost targetHost : Host.{u}} (environment : Environment parameter targetParameter change)

/-- A rule relates the graphs obtained from the two original model
substitutions at the actual written field. Both endpoint references
index the same threaded environment. -/
inductive Step :
    (written : RawType) → {l : TypeForm first.total} → {r : TypeForm next.total} →
    Graph l parameter → Graph r targetParameter → Type (u + 2) where
  | universe {source : Graph .universeType parameter} {target : Graph .universeType targetParameter}
      (fibres : UniverseField.MapOver ⟨X, universeName source⟩ ⟨Y, universeName target⟩ change) :
      Step .typeUniverse source target
  | point {index : Nat} {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
      {source : Field code parameter} {target : Field targetCode targetParameter}
      (anchor : Anchor parameter targetParameter change index) (found : environment index = some anchor)
      (sourceRead : RawTerm.code sourceHost first (.variable index) = some code)
      (targetRead : RawTerm.code targetHost next (.variable index) = some targetCode)
      (related : (samplePoint source).value.thenMap (pointFibre anchor sourceRead targetRead).value =
        change.thenMap (samplePoint target).value) :
      Step (.decode (.variable index)) source target
  | identity {index : Nat} {low high : RawTerm}
      {code : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
      {source : Field code parameter} {target : Field targetCode targetParameter}
      (anchor : Anchor parameter targetParameter change index) (found : environment index = some anchor)
      (sourceRead : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some code)
      (targetRead : RawTerm.code targetHost next (.memberIdentity (.variable index) low high) = some targetCode)
      (related : ∀ {degree} (point : X.At degree), (anchor.atCodes rfl rfl).value.apply
        ((sampleLine sourceRead anchor.first source).line.value point) =
        (sampleLine targetRead anchor.next target).line.value (change.apply point)) :
      Step (.decode (.memberIdentity (.variable index) low high)) source target
  | codeIdentity {lower upper : Nat}
      {firstLow firstHigh : Term first.total russellUniverse.{u}}
      {nextLow nextHigh : Term next.total russellUniverse.{u}}
      {source : Graph (.codeIdentity firstLow firstHigh) parameter}
      {target : Graph (.codeIdentity nextLow nextHigh) targetParameter}
      (low : Anchor parameter targetParameter change lower) (high : Anchor parameter targetParameter change upper)
      (lowFound : environment lower = some low) (highFound : environment upper = some high)
      (sourceLow : RawTerm.code sourceHost first (.variable lower) = some firstLow)
      (targetLow : RawTerm.code targetHost next (.variable lower) = some nextLow)
      (sourceHigh : RawTerm.code sourceHost first (.variable upper) = some firstHigh)
      (targetHigh : RawTerm.code targetHost next (.variable upper) = some nextHigh)
      (related : CodeIdentityLaw source target low high sourceLow targetLow sourceHigh targetHigh) :
      Step (.codeIdentity (.variable lower) (.variable upper)) source target

namespace Step

def introduced {written} {l : TypeForm first.total} {r : TypeForm next.total}
    {source : Graph l parameter} {target : Graph r targetParameter}
    (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) :
    Option (Anchor (first := first.bind l) (next := next.bind r) source.lift target.lift change 0) := by
  cases step with
  | @«universe» leftGraph rightGraph fibres => exact some (Anchor.fresh leftGraph rightGraph fibres)
  | point | identity | codeIdentity => exact none

def nextEnvironment {written} {l : TypeForm first.total} {r : TypeForm next.total}
    {source : Graph l parameter} {target : Graph r targetParameter}
    (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) :
    Environment (first := first.bind l) (next := next.bind r) source.lift target.lift change :=
  environment.extend source target (introduced environment step)

end Step

end Steps

section Telescopes

variable (sourceHost targetHost : Host.{u}) (change : Map X Y)

/-- A local rule runs at its independently checked native declarations
and the two actual graphs of the selected model substitutions. -/
abbrev Reader :=
  ∀ {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total},
    RawType.Derives sourceHost first written l → RawType.Derives targetHost next written r →
    ∀ {parameter : Map X first.total} {targetParameter : Map Y next.total}
      (environment : Environment parameter targetParameter change)
      (source : Graph l parameter) (target : Graph r targetParameter),
      Option (Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

/-- Each universe declaration is the place where the modeller supplies
an arbitrary fibre map. The three other native rules check the
resulting point, whole-line, or transport equations. -/
abbrev UniverseMaps :=
  ∀ {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total},
    Environment p q change →
    (source : Graph .universeType p) → (target : Graph .universeType q) →
    Option (UniverseField.MapOver ⟨X, universeName source⟩ ⟨Y, universeName target⟩ change)

variable (universes : UniverseMaps change)

def SelectedStep {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
    {p : Map X first.total} {q : Map Y next.total} {environment : Environment p q change}
    {source : Graph l p} {target : Graph r q}
    (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) : Prop := by
  cases step with
  | @«universe» leftGraph rightGraph fibres => exact universes environment leftGraph rightGraph = some fibres
  | point | identity | codeIdentity => exact True

def Reader.ofUniverses : Reader sourceHost targetHost change :=
  fun {_ _ _ _ _} _ _ {_ _} environment source target => by
    classical
    exact if supported : Nonempty {step : Step environment _ source target //
      SelectedStep sourceHost targetHost change universes step} then
      some (Classical.choice supported).val
    else none

theorem Reader.ofUniverses_iff {first next : Scope.{u}} {written : RawType}
    {l : TypeForm first.total} {r : TypeForm next.total}
    (sRead : RawType.Derives sourceHost first written l) (tRead : RawType.Derives targetHost next written r)
    {p : Map X first.total} {q : Map Y next.total} (environment : Environment p q change)
    (source : Graph l p) (target : Graph r q) :
    ((Reader.ofUniverses sourceHost targetHost change universes) sRead tRead environment source target).isSome ↔
      Nonempty {step : Step environment written source target // SelectedStep sourceHost targetHost change universes step} := by
  classical
  unfold Reader.ofUniverses
  split <;> simp_all

theorem Reader.ofUniverses_selected {first next : Scope.{u}} {written : RawType}
    {l : TypeForm first.total} {r : TypeForm next.total}
    (sRead : RawType.Derives sourceHost first written l) (tRead : RawType.Derives targetHost next written r)
    {p : Map X first.total} {q : Map Y next.total} (environment : Environment p q change)
    (source : Graph l p) (target : Graph r q)
    {step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target}
    (found : (Reader.ofUniverses sourceHost targetHost change universes) sRead tRead environment source target = some step) :
    SelectedStep sourceHost targetHost change universes step := by
  classical
  unfold Reader.ofUniverses at found
  split at found
  · rename_i all
    cases (Option.some.inj found).symm
    exact (Classical.choice all).property
  · cases found

variable (reader : Reader sourceHost targetHost change)

set_option genSizeOf false in
/-- The two checked native telescopes are compared in lockstep. The
next lookup table is determined by the actual field morphism and graphs. -/
inductive Trace :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {parameter : Map X first.total} {targetParameter : Map Y next.total},
      OverMap (basePrefix sourceFields) parameter → OverMap (basePrefix targetFields) targetParameter →
      Environment parameter targetParameter change → Type (u+2) where
  | empty {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
      (environment : Environment p q change) :
      Trace (.empty first) (.empty next) source target environment
  | extend {first next : Scope.{u}} {written : RawType} {rest : RawSignature}
      {l : TypeForm first.total} {r : TypeForm next.total}
      {sourceRead : RawType.Derives sourceHost first written l}
      {targetRead : RawType.Derives targetHost next written r}
      {sourceFields : Fields sourceHost (first.bind l) rest} {targetFields : Fields targetHost (next.bind r) rest}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix (.extend l sourceRead sourceFields)) p}
      {target : OverMap (basePrefix (.extend r targetRead targetFields)) q}
      {environment : Environment p q change}
      (morphism : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1)
      (selected : reader sourceRead targetRead environment
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1 = some morphism)
      (tail : Trace sourceFields targetFields
        (split (basePrefix sourceFields) source).2 (split (basePrefix targetFields) target).2
        (Step.nextEnvironment environment morphism)) :
      Trace (.extend l sourceRead sourceFields) (.extend r targetRead targetFields) source target environment

/-- Run the local readers at the exact restrictions of the original
two model substitutions, then recurse in the actual bound scopes. -/
def compile :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {parameter : Map X first.total} {targetParameter : Map Y next.total}
      (source : OverMap (basePrefix sourceFields) parameter) (target : OverMap (basePrefix targetFields) targetParameter)
      (environment : Environment parameter targetParameter change),
      Option (Trace sourceHost targetHost change reader sourceFields targetFields source target environment)
  | _, _, _, .empty _, .empty _, _, _, source, target, environment =>
      some (.empty source target environment)
  | _, _, _, .extend _ sourceRead sourceFields, .extend _ targetRead targetFields, _, _, source, target, environment =>
      let left := split (basePrefix sourceFields) source
      let right := split (basePrefix targetFields) target
      (reader sourceRead targetRead environment left.1 right.1).attach.bind fun selected =>
        (compile sourceFields targetFields left.2 right.2 (Step.nextEnvironment environment selected.val)).map
          (.extend selected.val selected.property)
termination_by structural _ _ _ sourceFields _ _ _ _ _ _ => sourceFields

variable {first next : Scope.{u}} {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {parameter : Map X first.total} {targetParameter : Map Y next.total}
  {source : OverMap (basePrefix sourceFields) parameter} {target : OverMap (basePrefix targetFields) targetParameter}
  {environment : Environment parameter targetParameter change}
  (checked : Trace sourceHost targetHost change reader sourceFields targetFields source target environment)

theorem compile_replays :
    compile sourceHost targetHost change reader sourceFields targetFields source target environment = some checked := by
  induction checked with
  | empty => rfl
  | extend head selected tail induction =>
    rw [compile, Option.attach_eq_some _ ⟨head, selected⟩, Option.bind_some, induction, Option.map_some]

/-- The exact compiler replay accompanies both original signature checks. -/
theorem accepted_checks :
    compile sourceHost targetHost change reader sourceFields targetFields source target environment = some checked ∧
      SignatureKaposiKovacsSyntax.checkSignature sourceHost first written = some sourceFields.finish ∧
      SignatureKaposiKovacsSyntax.checkSignature targetHost next written = some targetFields.finish :=
  ⟨compile_replays sourceHost targetHost change reader checked, sourceFields.checks, targetFields.checks⟩

variable {sourceHost targetHost change reader} in
def Trace.finalEnvironment :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
      {environment : Environment p q change},
    Trace sourceHost targetHost change reader sourceFields targetFields source target environment →
      Environment (first := sourceFields.finish) (next := targetFields.finish) source.val target.val change
  | first, next, _, _, _, p, q, _, _, _, .empty source target environment =>
    let left : source.val = p := source.property
    let right : target.val = q := target.property
    cast (congrArg (fun name => Environment (first := first) (next := next) name target.val change) left.symm)
      (cast (congrArg (fun name => Environment (first := first) (next := next) p name change) right.symm) environment)
  | _, _, _, _, _, _, _, _, _, _, .extend (sourceFields := left) (targetFields := right) _ _ tail =>
    @finalEnvironment _ _ _ left right _ _ _ _ _ tail

private theorem retag_at {L R : Scope.{u}} {p pp : Map X L.total} {q qq : Map Y R.total}
    (left : p = pp) (right : q = qq) (entries : Environment p q change) {index : Nat}
    (anchor : Anchor p q change index) (located : entries index = some anchor) :
    let moved := cast (congrArg (fun name => Environment (first := L) (next := R) name qq change) left)
      (cast (congrArg (fun name => Environment (first := L) (next := R) p name change) right) entries)
    ∃ chosen, moved index = some chosen ∧ chosen.interpretation = anchor.interpretation := by
  cases left
  cases right
  exact ⟨anchor, located, rfl⟩

/-- Every earlier anchor survives the complete recursive map, at its
original de Bruijn index shifted by precisely the checked suffix. -/
theorem Trace.retains {index : Nat} (anchor : Anchor parameter targetParameter change index)
    (found : environment index = some anchor) :
    ∃ chosen, checked.finalEnvironment (index + written.length) = some chosen ∧
      chosen.interpretation = anchor.interpretation := by
  induction checked generalizing index with
  | @empty first next p q source target environment =>
    have left : p = source.val := source.property.symm
    have right : q = target.val := target.property.symm
    simp only [Trace.finalEnvironment, List.length_nil, Nat.add_zero]
    exact retag_at change left right environment anchor found
  | @extend first next written rest l r sourceRead targetRead sourceFields targetFields p q source target environment morphism selected tail induction =>
    let left := (split (basePrefix sourceFields) source).1
    let right := (split (basePrefix targetFields) target).1
    have moved : (Step.nextEnvironment environment morphism) (index + 1) = some (anchor.weaken left right) :=
      Environment.extend_previous environment left right (Step.introduced environment morphism) index anchor found
    have offset : index + 1 + rest.length = index + (written :: rest).length := by
      simp only [List.length_cons]
      omega
    have kept := induction (anchor.weaken left right) moved
    simp only [Trace.finalEnvironment]
    rw [← offset]
    exact kept

end Telescopes

end
end NatCubical.Glue.Sections.SignatureNativeAlgebraFieldMaps
