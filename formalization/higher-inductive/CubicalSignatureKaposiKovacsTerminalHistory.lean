import CubicalSignatureKaposiKovacsTerminalFields
import CubicalSignatureKaposiKovacsDisplayedDeclarativeTelescope
import CubicalSignatureKaposiKovacsScopedConstructorNames

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalHistory

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized Term)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature RawTerm checkSignature)
open SignatureKaposiKovacsBinding (Fields readback readback_from_check)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix baseProjection)
open SignatureKaposiKovacsScopedConstructorNames (lexicalSlot)
open SignatureKaposiKovacsDisplayedCodePathField (eraseCore_weaken_path)
open SignatureBoundUniverseReplay (namedCodeProof)
open SignatureKaposiKovacsTerminalFields (genericUniverse genericCodeLine generic_universe_reads generic_codeIdentity_reads
  generic_codeIdentity_endpoints universeFamily universeFamily_restrict equivalence equivalence_forward_restrict)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawSignature}

/-- Use each actual successive projection, retaining the lexical term
    and the checked historical formation under weakening. -/
def carry : ∀ {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written),
    Value scope.total → Value fields.finish.total
  | _, _, .empty _, value => value
  | _, _, .extend formation _ tail, value => carry tail (value.weaken (baseProjection formation))

theorem carry_local (fields : Fields host scope written) {slot : Nat} {value : Value scope.total}
    (found : scope.locals[slot]? = some value) :
    fields.finish.locals[slot + written.length]? = some (carry fields value) := by
  induction fields generalizing slot with
  | empty scope =>
    change scope.locals[slot + 0]? = some value
    rw [Nat.add_zero]
    exact found
  | @extend scope first rest formation checked tail ih =>
    have moved : (scope.bind formation).locals[slot + 1]? = some (value.weaken (baseProjection formation)) := by
      change (Value.boundVariable (TypeAt.here formation) :: scope.locals.map
        (Value.weaken (baseProjection formation)))[slot + 1]? = _
      rw [List.getElem?_cons_succ, List.getElem?_map, found]
      rfl
    have reads := ih (slot := slot + 1) (value := value.weaken (baseProjection formation)) moved
    have index : slot + 1 + rest.length = slot + (first :: rest).length := by
      simp only [List.length_cons]
      omega
    rw [index] at reads
    exact reads

theorem carry_code (fields : Fields host scope written) {value : Value scope.total}
    {code : Term scope.total russellUniverse.{u}} (found : value.eraseCore = some (.code code)) :
    ∃ next : Term fields.finish.total russellUniverse.{u}, (carry fields value).eraseCore = some (.code next) ∧
      next.name = (basePrefix fields).thenMap code.name := by
  induction fields with
  | empty => exact ⟨code, found, rfl⟩
  | extend formation checked tail ih =>
    obtain ⟨shifted, names, identified⟩ := Value.eraseCore_weaken_code (baseProjection formation) found
    obtain ⟨result, reads, mapped⟩ := ih names
    exact ⟨result, reads, mapped.trans (congrArg (basePrefix tail).thenMap identified)⟩

private theorem line_subst_compose {A B D : Context.{u}} (line : NamedLine A russellUniverse.{u})
    (first : Map B A) (next : Map D B) :
    (line.substitute first).substitute next = line.substitute (next.thenMap first) := rfl

theorem carry_line (fields : Fields host scope written) {value : Value scope.total}
    {line : NamedLine scope.total russellUniverse.{u}}
    (found : value.eraseCore = some (.codePath line.codeIdentity (namedCodeProof line))) :
    let next := line.substitute (basePrefix fields)
    (carry fields value).eraseCore = some (.codePath next.codeIdentity (namedCodeProof next)) := by
  induction fields with
  | empty => exact found
  | extend formation checked tail ih =>
    have next := eraseCore_weaken_path (baseProjection formation) value line found
    have done := ih next
    rw [line_subst_compose] at done
    exact done

def genericValue (scope : Scope.{u}) (formation : TypeForm scope.total) : Value (scope.bind formation).total :=
  Value.boundVariable (TypeAt.here formation)

/-- A checked declaration has an actual value at its terminal slot.
    The suffix projection compares its fresh binder with that slot. -/
structure InstalledField (scope : Scope.{u}) (formation : TypeForm scope.total) (finish : Scope.{u}) (slot : Nat) where
  value : Value finish.total
  projection : Map finish.total (scope.bind formation).total
  lookup : finish.locals[slot]? = some value
  code : ∀ {code : Term (scope.bind formation).total russellUniverse.{u}},
    (genericValue scope formation).eraseCore = some (.code code) →
    ∃ next : Term finish.total russellUniverse.{u}, value.eraseCore = some (.code next) ∧
      next.name = projection.thenMap code.name
  line : ∀ {line : NamedLine (scope.bind formation).total russellUniverse.{u}},
    (genericValue scope formation).eraseCore = some (.codePath line.codeIdentity (namedCodeProof line)) →
    let next := line.substitute projection
    value.eraseCore = some (.codePath next.codeIdentity (namedCodeProof next))

private def installHead (formation : TypeForm scope.total) (tail : Fields host (scope.bind formation) written) :
    InstalledField scope formation tail.finish written.length where
  value := carry tail (genericValue scope formation)
  projection := basePrefix tail
  lookup := Nat.zero_add written.length ▸ carry_local tail (slot := 0) (value := genericValue scope formation) rfl
  code := carry_code tail
  line := carry_line tail

/-- Recover an actual installed field at any native declaration
    ordinal, irrespective of the later fields' types. -/
def install : ∀ {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written)
    (index : Fin written.length),
    InstalledField (fields.locate index).scope (fields.locate index).formation fields.finish (lexicalSlot index)
  | _, _, .empty _, index => Fin.elim0 index
  | _, _ :: _, .extend formation _ tail, index =>
    Fin.cases (installHead formation tail) (fun later => install tail later) index

theorem InstalledField.reads {formation : TypeForm scope.total} {finish : Scope.{u}} {slot : Nat}
    (field : InstalledField scope formation finish slot) :
    RawTerm.elaborate host finish (.variable slot) = some field.value :=
  field.lookup

section InheritedFields

variable {finish : Scope.{u}} {slot : Nat}

/-- The original universe field still classifies the same chosen
    family after pulling it back along the actual suffix. -/
theorem InstalledField.universe (field : InstalledField scope .universeType finish slot) :
    ∃ code : Term finish.total russellUniverse.{u},
      (RawTerm.elaborate host finish (.variable slot)).bind Value.eraseCore = some (.code code) ∧
      code.name = field.projection.thenMap (genericUniverse scope).name ∧
      universeFamily code = (universeFamily (genericUniverse scope)).reindex field.projection := by
  obtain ⟨code, erased, name⟩ := field.code (code := genericUniverse scope) rfl
  rw [field.reads (host := host)]
  refine ⟨code, erased, name, ?_⟩
  unfold universeFamily
  rw [name]
  exact universeFamily_restrict (genericUniverse scope) field.projection

variable (first last : Term scope.total russellUniverse.{u})
  (field : InstalledField scope (.codeIdentity first last) finish slot)

abbrev InstalledField.inheritedLine := (genericCodeLine scope first last).substitute field.projection

/-- The selected lexical slot retains a canonical proof of the
    entire original line, substituted through every later binder. -/
theorem InstalledField.codeIdentity_reads :
    (RawTerm.elaborate host finish (.variable slot)).bind Value.eraseCore =
      some (.codePath (field.inheritedLine first last).codeIdentity (namedCodeProof (field.inheritedLine first last))) := by
  rw [field.reads (host := host)]
  exact field.line (line := genericCodeLine scope first last) rfl

theorem InstalledField.codeIdentity_endpoints (side : Bool) :
    (field.inheritedLine first last).endpoint side =
      field.projection.thenMap ((genericCodeLine scope first last).endpoint side) := rfl

theorem InstalledField.codeIdentity_substitute {Δ : Context.{u}} (change : Map Δ finish.total) :
    (field.inheritedLine first last).substitute change =
      (genericCodeLine scope first last).substitute (change.thenMap field.projection) :=
  line_subst_compose (genericCodeLine scope first last) field.projection change

/-- The forward relative equivalence of the actual inherited code
    identity is the reindexed original forward transport. -/
theorem InstalledField.codeIdentity_forward :
    (equivalence (field.inheritedLine first last)).forward.value.thenMap
      (SignatureLexical.decodedMap field.projection ((genericCodeLine scope first last).endpoint true)).value =
    (SignatureLexical.decodedMap field.projection ((genericCodeLine scope first last).endpoint false)).value.thenMap
      (equivalence (genericCodeLine scope first last)).forward.value :=
  equivalence_forward_restrict (genericCodeLine scope first last) field.projection

end InheritedFields

section Written

variable (fields : Fields host scope written) (index : Fin written.length)

set_option hygiene false in
local notation "At" => fields.locate index

private theorem universe_inverts {formation : TypeForm scope.total}
    (native : RawType.Derives host scope .typeUniverse formation) : formation = .universeType := by
  cases native
  rfl

/-- Recover the semantic field directly from its written universe
    declaration in the actual checker history. -/
def installUniverse (source : written[index.val] = .typeUniverse) :
    InstalledField (At).scope .universeType fields.finish (lexicalSlot index) :=
  universe_inverts (source ▸ (At).field) ▸ install fields index

/-- The two endpoint readings and the original checker-selected
    formation of a large identity survive in the installed record. -/
structure InstalledIdentity (first last : RawTerm) where
  left : Term (At).scope.total russellUniverse.{u}
  right : Term (At).scope.total russellUniverse.{u}
  leftRead : RawTerm.code host (At).scope first = some left
  rightRead : RawTerm.code host (At).scope last = some right
  formation : (At).formation = .codeIdentity left right

namespace InstalledIdentity

variable {fields index} {first last : RawTerm}
  (identity : InstalledIdentity fields index first last)

def field : InstalledField (At).scope (.codeIdentity identity.left identity.right) fields.finish (lexicalSlot index) :=
  identity.formation ▸ install fields index

/-- The original two endpoint code reads still name the signed faces
    in the final scope, along the complete original suffix projection. -/
theorem endpoints (side : Bool) :
    (identity.field.inheritedLine identity.left identity.right).endpoint side =
      ((identity.field.projection.thenMap (baseProjection (.codeIdentity identity.left identity.right))).thenMap
        (if side then identity.right.name else identity.left.name)) := by
  rw [identity.field.codeIdentity_endpoints identity.left identity.right side, generic_codeIdentity_endpoints]
  rfl

end InstalledIdentity

private theorem identity_inverts {first last : RawTerm} {formation : TypeForm scope.total}
    (native : RawType.Derives host scope (.codeIdentity first last) formation) :
    ∃ left right : Term scope.total russellUniverse.{u},
      RawTerm.code host scope first = some left ∧ RawTerm.code host scope last = some right ∧
      formation = .codeIdentity left right := by
  cases native with
  | codeIdentity left right => exact ⟨_, _, left, right, rfl⟩

theorem checkedIdentity {first last : RawTerm} (source : written[index.val] = .codeIdentity first last) :
    Nonempty (InstalledIdentity fields index first last) := by
  obtain ⟨left, right, leftRead, rightRead, formation⟩ := identity_inverts (source ▸ (At).field)
  exact ⟨⟨left, right, leftRead, rightRead, formation⟩⟩

def installIdentity {first last : RawTerm} (source : written[index.val] = .codeIdentity first last) :
    InstalledIdentity fields index first last :=
  Classical.choice (checkedIdentity fields index source)

end Written

section AcceptedDisplay

open SignatureKaposiKovacsDisplayedLocalCodes (Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes)
open SignatureKaposiKovacsDisplayedCompilationTrace (State)
open SignatureKaposiKovacsDisplayedDeclarativeTelescope (runRecursive_suffix_source)

variable {Δ : Context.{u}} {over : Map Δ scope.total} {locals : Locals host over}

/-- The actual displayed state retains the same native field ordinal
    and terminal local. The semantic projection only reads its stored
    native declaration history. -/
abbrev installedIn (state : State locals) (index : Fin state.written.length) :=
  install state.fields index

theorem runRecursive_native_history (start next : State locals) (fallback : OtherCodes host)
    (accepted : State.runRecursive fallback start written = some next) :
    ∃ fields : Fields host start.fields.finish written,
      readback host start.fields.finish written = some fields ∧ fields.finish = next.fields.finish :=
  readback_from_check host (runRecursive_suffix_source start fallback accepted)

/-- A successful displayed run determines the native telescope of its
    appended suffix, with the actual final scope of the returned state. -/
structure AcceptedSuffix (start next : State locals) (written : RawSignature) where
  fields : Fields host start.fields.finish written
  native : readback host start.fields.finish written = some fields
  finish : fields.finish = next.fields.finish

def selectedSuffix (start next : State locals) (fallback : OtherCodes host)
    (accepted : State.runRecursive fallback start written = some next) : AcceptedSuffix start next written :=
  let found := runRecursive_native_history start next fallback accepted
  ⟨Classical.choose found, (Classical.choose_spec found).1, (Classical.choose_spec found).2⟩

namespace AcceptedSuffix

variable {start next : State locals} (suffix : AcceptedSuffix start next written) (index : Fin written.length)

def installed : InstalledField (suffix.fields.locate index).scope (suffix.fields.locate index).formation
    next.fields.finish (lexicalSlot index) :=
  suffix.finish ▸ install suffix.fields index

def universeField (source : written[index.val] = .typeUniverse) :
    InstalledField (suffix.fields.locate index).scope .universeType next.fields.finish (lexicalSlot index) :=
  suffix.finish ▸ installUniverse suffix.fields index source

def identity {first last : RawTerm} (source : written[index.val] = .codeIdentity first last) :=
  installIdentity suffix.fields index source

def identityField {first last : RawTerm} (source : written[index.val] = .codeIdentity first last) :
    InstalledField (suffix.fields.locate index).scope (.codeIdentity (suffix.identity index source).left
      (suffix.identity index source).right) next.fields.finish (lexicalSlot index) :=
  suffix.finish ▸ (suffix.identity index source).field

end AcceptedSuffix

end AcceptedDisplay

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalHistory
