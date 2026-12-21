import CubicalSignatureKaposiKovacsDisplayedCodeIdentityCompiler

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCoverage

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields readback)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes fromCodes_isSome)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

def codeAvailable (available : Nat → Bool) : RawTerm → Bool
  | .variable index => available index
  | _ => false

def push (available : Nat → Bool) (here : Bool) : Nat → Bool
  | 0 => here
  | index + 1 => available index

/-- A syntax-only availability calculation for local code expressions.
External binders do not shift signature slots, whereas positive
binders add a member slot, not a code slot. -/
def typeAvailable (available : Nat → Bool) : RawType → Bool
  | .typeUniverse => true
  | .decode source => codeAvailable available source
  | .codeIdentity first next => codeAvailable available first && codeAvailable available next
  | .positiveProduct domain body =>
    codeAvailable available domain && typeAvailable (push available false) body
  | .externalProduct _ body => typeAvailable available body

def isUniverse : RawType → Bool
  | .typeUniverse => true
  | _ => false

def signatureAvailable (available : Nat → Bool) : RawSignature → Bool
  | [] => true
  | first :: rest =>
    typeAvailable available first && signatureAvailable (push available (isUniverse first)) rest

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

def available (locals : Locals host over) : Nat → Bool :=
  fun index => (locals index).isSome

noncomputable abbrev localCodeIdentities (host : Host.{u}) : CodeIdentities host := fromCodes (noOtherCodes (host := host))
noncomputable abbrev localRules (host : Host.{u}) := rules (noOtherCodes (host := host)) (localCodeIdentities host)

private theorem reads_code_availability {source : RawTerm} {code}
    (known : RawTerm.code host scope source = some code)
    (locals : Locals host over) (value : ValueOver (.decoded code) over Q) :
    ((localRules host).decoded known locals value).isSome = codeAvailable (available locals) source := by
  change (decoded noOtherCodes locals known value).isSome = _
  rw [decoded_isSome]
  cases source <;> rfl

private theorem identity_code_available {source : RawTerm} {code}
    (known : RawTerm.code host scope source = some code) (locals : Locals host over) :
    (evaluatedCode noOtherCodes locals known).isSome = codeAvailable (available locals) source := by
  rw [evaluatedCode_isSome]
  cases source <;> rfl

private theorem shifted_ordinary {next : Scope.{u}} {R : Context.{u}} {nextOver : Map R next.total}
    (locals : Locals host over) (weakens : ScopeWeakening scope next) (shift : weakens.offset = 1)
    (change : Map R P) (square : change.thenMap over = nextOver.thenMap weakens.map) :
    available (locals.weaken weakens change square) = push (available locals) false := by
  funext index
  cases index with
  | zero =>
    unfold available Locals.weaken push
    have notOlder : ¬ weakens.offset ≤ 0 := by rw [shift]; decide
    rw [dite_eq_right notOlder]
    rfl
  | succ index =>
    unfold available push
    have native := congrArg Option.isSome (locals.weaken_lookup weakens change square index)
    rw [Option.isSome_map, shift] at native
    exact native

private theorem shifted_external {next : Scope.{u}} {R : Context.{u}} {nextOver : Map R next.total}
    (locals : Locals host over) (weakens : ScopeWeakening scope next) (shift : weakens.offset = 0)
    (change : Map R P) (square : change.thenMap over = nextOver.thenMap weakens.map) :
    available (locals.weaken weakens change square) = available locals := by
  funext index
  unfold available
  have native := congrArg Option.isSome (locals.weaken_lookup weakens change square index)
  rw [Option.isSome_map, shift, Nat.add_zero] at native
  exact native

/-- For arbitrary checked nesting, these are exactly the local code
lookups needed to generate the display. The type calculation contains
no assumption of availability of a constructor application's code. -/
theorem display_available {written : RawType} {formation : TypeForm scope.total}
    (recipe : Recipe host scope written formation) (locals : Locals host over)
    (value : ValueOver formation over Q) :
    ((localRules host).display recipe locals value).isSome = typeAvailable (available locals) written := by
  induction recipe generalizing P Q with
  | universeType => rfl
  | decoded found => exact reads_code_availability found locals value
  | identity first next =>
    change (fromCodes noOtherCodes first next locals value).isSome = _
    rw [fromCodes_isSome, identity_code_available first locals, identity_code_available next locals] <;> rfl
  | @positive current token body code codomain found tail ih =>
    simp only [Rules.display, typeAvailable]
    split
    · rename_i missing
      have unavailable := (congrArg Option.isSome missing).symm.trans
        (reads_code_availability (host := host) found locals (Rules.ordinaryArgument value))
      rw [← unavailable]
      rfl
    · rename_i predicate picked
      have provided := (congrArg Option.isSome picked).symm.trans
        (reads_code_availability (host := host) found locals (Rules.ordinaryArgument value))
      rw [← provided]
      rw (config := { transparency := .default }) [Option.isSome_map]
      change _ = typeAvailable (push (available locals) false) body
      rw (config := { transparency := .default }) [ih]
      apply congrArg (fun status => typeAvailable status _)
      exact shifted_ordinary locals (ScopeWeakening.decoded current code) rfl _ _
  | @external current token body domain codomain found tail ih =>
    simp only [Rules.display, typeAvailable, Option.isSome_map]
    rw (config := { transparency := .default }) [ih]
    apply congrArg (fun status => typeAvailable status _)
    exact shifted_external locals (ScopeWeakening.external current domain) rfl _ _

private theorem binding_available {formation : TypeForm scope.total} (locals : Locals host over)
    (family : Formed (FieldContext formation over))
    (new : Option (SignatureKaposiKovacsDisplayedLocalCodes.CheckedCode host (fieldErase family) (.variable 0))) :
    available (locals.bind family new) = push (available locals) new.isSome := by
  funext i
  cases i with
  | zero => rfl
  | succ index => exact Option.isSome_map

private theorem field_available {written : RawType} {formation : TypeForm scope.total}
    (recipe : Recipe host scope written formation) (locals : Locals host over) :
    (compileField noOtherCodes (localCodeIdentities host) locals recipe).isSome = typeAvailable (available locals) written := by
  cases recipe <;> simp only [compileField, typeAvailable, Option.isSome_map, Option.isSome_some]
  all_goals first | rfl | exact display_available _ _ _

private theorem field_binding {written : RawType} {formation : TypeForm scope.total}
    (recipe : Recipe host scope written formation) (locals : Locals host over) {field : Step (host := host) formation over}
    (accepted : compileField noOtherCodes (localCodeIdentities host) locals recipe = some field) :
    available field.locals = push (available locals) (isUniverse written) := by
  cases recipe with
  | universeType =>
    cases Option.some.inj accepted
    exact binding_available _ _ _
  | _ =>
    simp only [compileField] at accepted
    obtain ⟨family, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
    exact binding_available locals family none

/-- The entire dependent signature is accepted exactly when its
checked declarations and binders make every required code available.
The returned display retains the actual checked local witnesses. -/
theorem fields_available {written : RawSignature} (fields : Fields host scope written) (locals : Locals host over) :
    (compileFields noOtherCodes (localCodeIdentities host) fields locals).isSome = signatureAvailable (available locals) written := by
  induction fields generalizing P with
  | empty => rfl
  | extend formation checked tail ih =>
    let recipe := Recipe.ofDerives checked
    have availableFirst := field_available recipe locals
    rw [compileFields]
    change ((compileField noOtherCodes (localCodeIdentities host) locals recipe).bind _).isSome = _
    cases choose : compileField noOtherCodes (localCodeIdentities host) locals recipe with
    | none =>
      rw [choose] at availableFirst
      simp only [signatureAvailable, ← availableFirst, Option.isSome_none, Bool.false_and]
      rfl
    | some first =>
      rw [choose] at availableFirst
      have new := field_binding recipe locals choose
      simp only [signatureAvailable, ← availableFirst, Option.bind_some, Option.isSome_some,
        Bool.true_and, Option.isSome_map]
      rw (config := { transparency := .default }) [ih, new]

theorem checked_signature_available {written : RawSignature} {fields : Fields host scope written}
    (locals : Locals host over) (checked : readback host scope written = some fields) :
    (compile noOtherCodes (localCodeIdentities host) locals written).isSome = signatureAvailable (available locals) written := by
  unfold compile
  rw [checked, Option.bind_eq_bind, Option.bind_some]
  change ((compileFields noOtherCodes (localCodeIdentities host) fields locals).map _).isSome = _
  rw [Option.isSome_map]
  exact fields_available fields locals

open SignatureKaposiKovacsDisplayedUniverse (genericCode variable_exact)

def nestedSignature (token : Nat) : RawSignature :=
  [.typeUniverse, .positiveProduct (.variable 0)
    (.externalProduct token (.positiveProduct (.variable 1) (.decode (.variable 2))))]

/-- The native checker reads the same universe declaration through
two positive binders separated by an external binder. The displayed
compiler then generates all three products and their bodies from that
single local predicate, with no separate atomic readers. -/
theorem nested_display_compiles (token : Nat) {domain : Fibrant.{u+1,u} scope.base}
    (found : host.external.type scope.base token = some domain) :
    (compile noOtherCodes (localCodeIdentities host) (Locals.empty : Locals host over) (nestedSignature token)).isSome = true := by
  let start := scope.bind .universeType
  let code := genericCode scope
  have original : RawTerm.code host start (.variable 0) = some code := variable_exact scope
  let inside := start.decoded code
  obtain ⟨later, enters, _⟩ := (ScopeWeakening.decoded start code).variable_code original
  have externalRead : host.external.type inside.base token = some domain := found
  obtain ⟨externalCode, externalEntry, _⟩ := (ScopeWeakening.external inside domain).variable_code enters
  let externalScope := inside.underExternal domain
  obtain ⟨finalCode, returned, _⟩ := (ScopeWeakening.decoded externalScope externalCode).variable_code externalEntry
  let recipe : Recipe host start
      (.positiveProduct (.variable 0) (.externalProduct token (.positiveProduct (.variable 1) (.decode (.variable 2)))))
      (.inductiveProduct code (.externalProduct (domain.reindex inside.parameters)
        (.inductiveProduct externalCode (.decoded finalCode)))) :=
    .positive original (.external externalRead (.positive externalEntry (.decoded returned)))
  let fields : Fields host scope (nestedSignature token) :=
    .extend .universeType (.typeUniverse scope) (.extend _ recipe.derives (.empty _))
  obtain ⟨retained, exactRead, _⟩ := SignatureKaposiKovacsBinding.readback_from_check host fields.checks
  exact checked_signature_available (fields := retained) Locals.empty exactRead

def codePathSignature : RawSignature :=
  [.typeUniverse, .typeUniverse, .codeIdentity (.variable 1) (.variable 0)]

/-- The displayed equality between two universe variables is produced
from their own declared predicates in the original checked prefix. -/
theorem code_path_compiles :
    (compile noOtherCodes (localCodeIdentities host) (Locals.empty : Locals host over) codePathSignature).isSome =
      true := by
  let firstScope := scope.bind .universeType
  have firstCode : RawTerm.code host firstScope (.variable 0) = some (genericCode scope) := variable_exact scope
  obtain ⟨_, shifted, _⟩ := (ScopeWeakening.bind firstScope .universeType).variable_code firstCode
  let fields : Fields host scope codePathSignature :=
    .extend .universeType (.typeUniverse scope) (.extend .universeType (.typeUniverse firstScope)
      (.extend _ (.codeIdentity shifted (variable_exact firstScope)) (.empty _)))
  obtain ⟨retained, exactRead, _⟩ := SignatureKaposiKovacsBinding.readback_from_check host fields.checks
  exact checked_signature_available (fields := retained) Locals.empty exactRead

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCoverage
