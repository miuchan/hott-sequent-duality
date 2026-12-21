import CubicalLexicalElaboration
import CubicalLexicalRenaming

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open BoundSides (CubeSub)
open Russell (decodeFibrant classify_decodeFibrant)
open DependentPaths (Ambient Endpoints endpointSite formPath pathType)

/-- A separated lexical syntax of large Russell code terms. A carrier
can select a code without pretending that the universe is a small type. -/
inductive Code : Nat → Nat → Type
  | name (label : Nat) : Code terms dimensions
  | quote (type : LexicalType terms dimensions) : Code terms dimensions
  | observe (term : LexicalTerm terms dimensions) (meaning : Nat) : Code terms dimensions
  | pi (domain : Code terms dimensions) (codomain : Code (terms + 1) dimensions) :
      Code terms dimensions
  | sigma (domain : Code terms dimensions) (codomain : Code (terms + 1) dimensions) :
      Code terms dimensions
  | path (family : Code terms (dimensions + 1)) (lower upper : LexicalTerm terms dimensions) :
      Code terms dimensions

def Code.weight : Code terms dimensions → Nat
  | .name _ | .quote _ | .observe _ _ => 1
  | .pi head tail | .sigma head tail => head.weight + tail.weight + 1
  | .path family _ _ => family.weight + 1

def Code.rename (code : Code n d) (rho : LexicalRenaming n d m e) : Code m e :=
  match code with
  | .name label => .name label
  | .quote type => .quote (type.rename rho)
  | .observe term label => .observe (term.rename rho) label
  | .pi head tail => .pi (head.rename rho) (tail.rename rho.termBinder)
  | .sigma head tail => .sigma (head.rename rho) (tail.rename rho.termBinder)
  | .path family lower upper => .path (family.rename rho.dimensionBinder) (lower.rename rho) (upper.rename rho)

theorem Code.rename_identity : {n d : Nat} → (code : Code n d) → code.rename LexicalRenaming.identity = code
  | _, _, .name _ => rfl
  | _, _, .quote type => by simp only [Code.rename, type.rename_identity]
  | _, _, .observe term _ => by simp only [Code.rename, term.rename_identity]
  | _, _, .pi head tail | _, _, .sigma head tail => by
    simp only [Code.rename, LexicalRenaming.termBinder_identity, head.rename_identity, tail.rename_identity]
  | _, _, .path family lower upper => by
    simp only [Code.rename, LexicalRenaming.dimensionBinder_identity, family.rename_identity,
      lower.rename_identity, upper.rename_identity]

theorem Code.rename_compose : {n d m e p f : Nat} → (code : Code n d) → (first : LexicalRenaming n d m e) →
    (next : LexicalRenaming m e p f) → (code.rename first).rename next = code.rename (first.thenDo next)
  | _, _, _, _, _, _, .name _, _, _ => rfl
  | _, _, _, _, _, _, .quote type, first, next => by simp only [Code.rename, type.rename_compose first next]
  | _, _, _, _, _, _, .observe term _, first, next => by simp only [Code.rename, term.rename_compose first next]
  | _, _, _, _, _, _, .pi head tail, first, next | _, _, _, _, _, _, .sigma head tail, first, next => by
    simp only [Code.rename, head.rename_compose first next, tail.rename_compose first.termBinder next.termBinder,
      LexicalRenaming.termBinder_compose]
  | _, _, _, _, _, _, .path family lower upper, first, next => by
    simp only [Code.rename, family.rename_compose first.dimensionBinder next.dimensionBinder,
      LexicalRenaming.dimensionBinder_compose, lower.rename_compose first next, upper.rename_compose first next]

/-- The lexical host handles ordinary checked terms. Additional
lookups return actual maps into the native large universe. -/
structure Host where
  lexical : LexicalHost
  name : ∀ {context : Presheaf.{0}} {count : Nat}, Telescope context count →
    Nat → Option (Map context russellUniverse.{0})
  meaning : ∀ {context : Presheaf.{0}} {count : Nat}, Telescope context count →
    (carrier : Small context) → Nat → Option (Map carrier.family.total russellUniverse.{0})

/-- Keep the whole code and its formed small type. The equality includes
the decoded choice of Kan operation, not just the displayed family. -/
structure Reading (context : Presheaf.{0}) where
  code : Map context russellUniverse.{0}
  formed : Lexical.TypeReading context
  decodes : decodeFibrant code = formed.expected.type

namespace Reading

variable {context new : Presheaf.{0}}

def fromFormation (formed : Lexical.TypeReading context) : Reading context :=
  ⟨DependentRussell.quote formed.expected.form, formed, DependentRussell.reuse_quote formed.expected.form⟩

def fromCode (code : Map context russellUniverse.{0}) : Reading context :=
  ⟨code, ⟨⟨decodeFibrant code, DependentRussell.form code⟩, none⟩, rfl⟩

def fromCarrier {carrier : Small context} (member : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) : Reading context :=
  fromCode (DependentRussell.observe member meaning)

/-- Forget the constructor presentation and use the whole code as a
type through the native Russell elimination. -/
def asType (read : Reading context) : ExpectedType context :=
  ⟨decodeFibrant read.code, DependentRussell.form read.code⟩

theorem asType_exact (read : Reading context) :
    read.asType.type = read.formed.expected.type :=
  read.decodes

theorem quote_exact (read : Reading context) :
    DependentRussell.quote read.formed.expected.form = read.code :=
  (congrArg (fun (value : Small context) => value.classify) read.decodes.symm).trans (classify_decodeFibrant read.code)

private theorem convertEquality {first next : Small context} (same : first = next) (member : Section first) :
    convert (cast (congrArg (FibrantIso first) same) (FibrantIso.identity first)) member =
      cast (congrArg Section same) member := by
  subst next
  rfl

/-- Leave a constructor-sensitive checking presentation using only the
literal equality of the decoded fibrant type and the formed one. -/
def atDecodedFormation {scope : Telescope context count} (read : Reading context)
    (checked : SurfaceAt scope read.formed.expected.form) : SurfaceAt scope read.asType.form :=
  let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
    (FibrantIso.identity read.formed.expected.type)
  ⟨convert iso checked.member, .convert read.asType.form iso checked.term, rfl⟩

theorem atDecodedFormation_member {scope : Telescope context count} (read : Reading context)
    (checked : SurfaceAt scope read.formed.expected.form) :
    (read.atDecodedFormation checked).member = cast (congrArg Section read.decodes.symm) checked.member :=
  convertEquality read.decodes.symm checked.member

theorem atDecodedFormation_tree {scope : Telescope context count} (read : Reading context)
    (checked : SurfaceAt scope read.formed.expected.form) :
    (read.atDecodedFormation checked).term.ruleTree = checked.term.ruleTree :=
  rfl

def pi (head : Reading context) (tail : Reading head.formed.expected.type.family.total) : Reading context :=
  fromFormation ⟨⟨_, .pi head.formed.expected.form tail.formed.expected.form⟩, none⟩

def sigma (head : Reading context) (tail : Reading head.formed.expected.type.family.total) : Reading context :=
  fromFormation ⟨⟨_, .sigma head.formed.expected.form tail.formed.expected.form⟩, none⟩

private def pathEndpoints {scope : Telescope context count} {family : Ambient context}
    (form : Derivation _ family) (lower : SurfaceAt scope (.pull form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull form (endpointSite context true))) : Endpoints family
  | false => lower.member
  | true => upper.member

def path {scope : Telescope context count}
    (family : Reading (Russell.UATransport.intervalProduct context))
    (lower : SurfaceAt scope (.pull family.formed.expected.form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull family.formed.expected.form (endpointSite context true))) : Reading context :=
  let form := family.formed.expected.form
  let ends := pathEndpoints form lower upper
  fromFormation ⟨⟨pathType ends, formPath form ends⟩, some (.formed form ends)⟩

/-- Pull a code and its chosen small formation along the very same
parameter map. The code stays a map to the large universe. -/
def pull (read : Reading context) (change : Map new context) : Reading new :=
  ⟨change.thenMap read.code, ⟨⟨_, .pull read.formed.expected.form change⟩, none⟩,
    (DependentRussell.reuse_substitute read.code change).trans
      (congrArg (fun (type : Small context) => type.reindex change) read.decodes)⟩

theorem pull_code (read : Reading context) (change : Map new context) :
    (read.pull change).code = change.thenMap read.code :=
  rfl

theorem pull_formation (read : Reading context) (change : Map new context) :
    (read.pull change).formed.expected.form = .pull read.formed.expected.form change :=
  rfl

theorem atRestriction (read : Reading context) (site : context.At d) (sub : CubeSub d e) :
    (read.code.apply site).reindex (cubeMap sub) = read.code.apply (context.restrict site sub) :=
  read.code.natural site sub

/-- Read the code and the small type at the actual generalized site.
The whole local Fibrant structure is the code at that site. -/
def atSite (read : Reading context) (site : context.At d) : Reading (representable d) :=
  read.pull (nameMap site)

theorem atSite_exact (read : Reading context) (site : context.At d) :
    (read.atSite site).formed.expected.type = read.code.apply site :=
  congrArg (fun (code : Map context russellUniverse.{0}) => code.apply site) read.quote_exact

theorem atSite_formation (read : Reading context) (site : context.At d) :
    (read.atSite site).formed.expected.form = .pull read.formed.expected.form (nameMap site) :=
  rfl

theorem atSite_restrict (read : Reading context) (site : context.At d) (sub : CubeSub d e) :
    ((read.atSite site).formed.expected.type).reindex (cubeMap sub) =
      (read.atSite (context.restrict site sub)).formed.expected.type := by
  rw [read.atSite_exact site, read.atSite_exact (context.restrict site sub)]
  exact read.atRestriction site sub

theorem pull_twice {last : Presheaf.{0}} (read : Reading context)
    (change : Map new context) (later : Map last new) :
    ((read.pull change).pull later).code = (read.pull (later.thenMap change)).code :=
  rfl

theorem observed_pull_code {carrier : Small context} (member : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (change : Map new context) :
    (fromCarrier (member.pull change) ((carrier.family.reindexFamilyMap change).value.thenMap meaning)).code =
      ((fromCarrier member meaning).pull change).code :=
  DependentRussell.observe_substitute (FormationCompiler.Comparison.canonical carrier change) member meaning

/-- The pushed-in formation keeps its actual rebuilt constructor head.
Its code classifies that chosen rebuilt fibrant type. -/
def rebuild (read : Reading context) (change : Map new context) : Reading new :=
  let moved := read.formed.expected.form.rebuild change
  fromFormation ⟨⟨moved.value, moved.tree⟩, none⟩

/-- Actual comparison between the rebuilt code and the pulled code.
A product or a path may have a different chosen presentation after
rebuild, with a Kan-preserving isomorphism to the pulled one. -/
def rebuildIso (read : Reading context) (change : Map new context) :
    FibrantIso (decodeFibrant (read.rebuild change).code) (decodeFibrant (read.pull change).code) :=
  let comparison := (read.formed.expected.form.rebuild change).comparison.iso
  (read.rebuild change).decodes.symm ▸ (read.pull change).decodes.symm ▸ comparison

theorem sigma_pull_code (head : Reading context) (tail : Reading head.formed.expected.type.family.total)
    (change : Map new context) :
    ((head.pull change).sigma
      (tail.pull (head.formed.expected.type.family.reindexFamilyMap change).value)).code =
        ((head.sigma tail).pull change).code := by
  have same := head.formed.expected.type.sigma_reindex tail.formed.expected.type change
  have conditional := congrArg (fun (type : Small new) => type.classify) same
  exact conditional.trans (quote_exact ((head.sigma tail).pull change))

end Reading

/-- Synthesize in the actual counted scope. The binders of a structured
code are inferred before checking the dependent child in its scope. -/
def synthesize (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (source : Code count scope.dimensionCount) : Option (Reading context) := do
  match source with
  | .name label => (host.name scope label).map Reading.fromCode
  | .quote type => (Lexical.inferTypeWithDeclarations host.lexical scope declarations type).map Reading.fromFormation
  | .observe term label =>
    let read ← Lexical.synthesizeWithDeclarations host.lexical scope declarations term
    let interpretation ← host.meaning scope read.type label
    return Reading.fromCarrier read.member interpretation
  | .pi domain codomain =>
    let head ← synthesize host scope declarations domain
    let tail ← synthesize host (.term scope head.formed.expected.type)
      (declarations.termExtension head.formed.expected.form) codomain
    return head.pi tail
  | .sigma domain codomain =>
    let head ← synthesize host scope declarations domain
    let tail ← synthesize host (.term scope head.formed.expected.type)
      (declarations.termExtension head.formed.expected.form) codomain
    return head.sigma tail
  | .path family lower upper =>
    let opened ← synthesize host (.dimension scope) declarations.dimensionExtension family
    let low ← Lexical.checkWithDeclarations host.lexical scope declarations lower
      ⟨⟨_, .pull opened.formed.expected.form (endpointSite context false)⟩, none⟩
    let high ← Lexical.checkWithDeclarations host.lexical scope declarations upper
      ⟨⟨_, .pull opened.formed.expected.form (endpointSite context true)⟩, none⟩
    return Reading.path opened low high
termination_by source.weight
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.weight]
  all_goals
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    | omega

theorem synthesize_name_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (label : Nat) (read : Reading context) :
    synthesize host scope declarations (.name label) = some read ↔
      ∃ code, host.name scope label = some code ∧ Reading.fromCode code = read := by
  rw [synthesize]
  exact Option.map_eq_some_iff

theorem synthesize_quote_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (type : LexicalType count scope.dimensionCount) (read : Reading context) :
    synthesize host scope declarations (.quote type) = some read ↔
      ∃ formed, Lexical.inferTypeWithDeclarations host.lexical scope declarations type = some formed ∧
        Reading.fromFormation formed = read := by
  rw [synthesize]
  exact Option.map_eq_some_iff

theorem synthesize_observed_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (term : LexicalTerm count scope.dimensionCount)
    (label : Nat) (read : Reading context) :
    synthesize host scope declarations (.observe term label) = some read ↔
      ∃ carrier, Lexical.synthesizeWithDeclarations host.lexical scope declarations term = some carrier ∧
        ∃ interpretation, host.meaning scope carrier.type label = some interpretation ∧
          Reading.fromCarrier carrier.member interpretation = read := by
  rw [synthesize]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

theorem synthesize_pi_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (domain : Code count scope.dimensionCount)
    (codomain : Code (count+1) scope.dimensionCount) (read : Reading context) :
    synthesize host scope declarations (.pi domain codomain) = some read ↔
      ∃ head, synthesize host scope declarations domain = some head ∧
        ∃ tail, synthesize host (.term scope head.formed.expected.type)
          (declarations.termExtension head.formed.expected.form) codomain = some tail ∧ head.pi tail = read := by
  rw [synthesize]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

theorem synthesize_sigma_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (domain : Code count scope.dimensionCount)
    (codomain : Code (count+1) scope.dimensionCount) (read : Reading context) :
    synthesize host scope declarations (.sigma domain codomain) = some read ↔
      ∃ head, synthesize host scope declarations domain = some head ∧
        ∃ tail, synthesize host (.term scope head.formed.expected.type)
          (declarations.termExtension head.formed.expected.form) codomain = some tail ∧ head.sigma tail = read := by
  rw [synthesize]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

theorem synthesize_path_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (family : Code count (scope.dimensionCount + 1))
    (lower upper : LexicalTerm count scope.dimensionCount) (read : Reading context) :
    synthesize host scope declarations (.path family lower upper) = some read ↔
      ∃ opened, synthesize host (.dimension scope) declarations.dimensionExtension family = some opened ∧
        ∃ low : SurfaceAt scope (.pull opened.formed.expected.form (endpointSite context false)),
          Lexical.checkWithDeclarations host.lexical scope declarations lower
            ⟨⟨_, .pull opened.formed.expected.form (endpointSite context false)⟩, none⟩ = some low ∧
          ∃ high : SurfaceAt scope (.pull opened.formed.expected.form (endpointSite context true)),
            Lexical.checkWithDeclarations host.lexical scope declarations upper
              ⟨⟨_, .pull opened.formed.expected.form (endpointSite context true)⟩, none⟩ = some high ∧
            Reading.path opened low high = read := by
  rw [synthesize]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

structure CheckedUse {context : Presheaf.{0}} (scope : Telescope context count) where
  reading : Reading context
  checked : SurfaceAt scope reading.asType.form

/-- A lexical operand checks at the formed presentation of the code
and is returned at its literal Russell decoding. In particular, an
ordinary introduction can see a structured code's small head. -/
def checkUse (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (code : Code count scope.dimensionCount)
    (term : LexicalTerm count scope.dimensionCount) : Option (CheckedUse scope) := do
  let reading ← synthesize host scope declarations code
  let checked ← Lexical.checkWithDeclarations host.lexical scope declarations term reading.formed
  return ⟨reading, reading.atDecodedFormation checked⟩

theorem checkUse_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (code : Code count scope.dimensionCount)
    (term : LexicalTerm count scope.dimensionCount) (result : CheckedUse scope) :
    checkUse host declarations code term = some result ↔
      ∃ (reading : Reading context), synthesize host scope declarations code = some reading ∧
        ∃ checked : SurfaceAt scope reading.formed.expected.form,
          Lexical.checkWithDeclarations host.lexical scope declarations term reading.formed = some checked ∧
            (⟨reading, reading.atDecodedFormation checked⟩ : CheckedUse scope) = result := by
  unfold checkUse
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell
