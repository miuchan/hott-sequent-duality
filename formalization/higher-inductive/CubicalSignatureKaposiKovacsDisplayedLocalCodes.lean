import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCodes

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedUniverse
open SignatureKaposiKovacsDisplayedRules (predicatesFor predicateArgumentsFor predicateCodeFor)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureLargeFormations (Formed)

universe u

/-- The actual predicate read from a displayed universe variable.
Its parameter context is retained through subsequent scope changes. -/
structure CodeWitness {Δ : Context.{u}} (actual : Map Δ russellUniverse.{u}) where
  context : Context.{u}
  code : Map context russellUniverse.{u}
  predicate : Map Δ (predicatesFor code).family.total
  over : predicate.thenMap ((predicatesFor code).family.projection.thenMap code) = actual

namespace CodeWitness

variable {Δ Ω Ξ : Context.{u}} {actual : Map Δ russellUniverse.{u}} (witness : CodeWitness actual)

noncomputable def reindex (change : Map Ω Δ) : CodeWitness (change.thenMap actual) where
  context := witness.context
  code := witness.code
  predicate := change.thenMap witness.predicate
  over := congrArg change.thenMap witness.over

/-- Use the actual predicate and the original decoded member to
construct the displayed type code at that member. -/
noncomputable def argument (parameter : Map Ξ Δ) (member : Map Ξ Russell.decoded.{u}.total)
    (over : member.thenMap Russell.decoded.projection = parameter.thenMap actual) :
    Map Ξ (predicateArgumentsFor witness.code).family.total :=
  predicateArgument witness.code (parameter.thenMap witness.predicate) member
    (fun point => (congrArg (fun map => map.apply point) over).trans
      (congrArg (fun map => map.apply (parameter.apply point)) witness.over).symm)

theorem argument_reads (parameter : Map Ξ Δ) (member : Map Ξ Russell.decoded.{u}.total)
    (over : member.thenMap Russell.decoded.projection = parameter.thenMap actual) :
    (witness.argument parameter member over).thenMap (readPredicateArgument witness.code) = member :=
  Map.equal_of_apply_eq fun point =>
    predicateArgument_reads witness.code (parameter.thenMap witness.predicate) member
      (fun cube => (congrArg (fun map => map.apply cube) over).trans
        (congrArg (fun map => map.apply (parameter.apply cube)) witness.over).symm) point

noncomputable def apply (parameter : Map Ξ Δ) (member : Map Ξ Russell.decoded.{u}.total)
    (over : member.thenMap Russell.decoded.projection = parameter.thenMap actual) :
    Map Ξ russellUniverse.{u} :=
  (witness.argument parameter member over).thenMap (predicateCodeFor witness.code)

theorem apply_substitute {Φ : Context.{u}} (change : Map Φ Ξ) (parameter : Map Ξ Δ)
    (member : Map Ξ Russell.decoded.{u}.total)
    (over : member.thenMap Russell.decoded.projection = parameter.thenMap actual) :
    witness.apply (change.thenMap parameter) (change.thenMap member) (congrArg change.thenMap over) =
      change.thenMap (witness.apply parameter member over) :=
  Map.equal_of_apply_eq fun _ => rfl

end CodeWitness

section Decode

variable {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  (code : Term scope.total russellUniverse.{u})

noncomputable abbrev memberParameter :=
  (baseProjection (TypeForm.decoded code)).pullbackProjection over

noncomputable def memberValue :
    Map (FieldContext (TypeForm.decoded code) over) Russell.decoded.{u}.total :=
  let formed := (Russell.decodeFibrant code.name).family
  let raw := (baseProjection (TypeForm.decoded code)).pullbackForget over
  raw.thenMap (((formed.reindexFamilyMap (Map.identityMap scope.total)).value).thenMap
    (Russell.decoded.reindexFamilyMap code.name).value)

theorem memberValue_over : (memberValue over code).thenMap Russell.decoded.projection =
    (memberParameter over code).thenMap (over.thenMap code.name) :=
  Map.equal_of_apply_eq fun point => congrArg code.name.apply point.property

/-- The decoded field is obtained by applying the looked-up predicate
to the actual underlying element in the new field. -/
noncomputable def decodedField (witness : CodeWitness (over.thenMap code.name)) :
    Formed (FieldContext (TypeForm.decoded code) over) :=
  .small (Russell.decodeFibrant (witness.apply (memberParameter over code) (memberValue over code)
    (memberValue_over over code)))

end Decode

variable (host : Host.{u}) {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)

structure CheckedCode (source : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  witness : CodeWitness (over.thenMap code.name)

/-- The source-scope half of weakening. Its slot equation says exactly
which old lexical variables survive under a binder. -/
structure ScopeWeakening (scope next : Scope.{u}) where
  map : Map next.total scope.total
  offset : Nat
  locals : ∀ index, next.locals[index + offset]? = (scope.locals[index]?).map (Value.weaken map)

namespace ScopeWeakening

noncomputable def bind (scope : Scope.{u}) (formation : TypeForm scope.total) :
    ScopeWeakening scope (scope.bind formation) where
  map := baseProjection formation
  offset := 1
  locals index := by
    change ((Value.boundVariable (TypeAt.here formation)) :: scope.locals.map (Value.weaken _))[index + 1]? = _
    simp only [List.getElem?_cons_succ, List.getElem?_map] <;> rfl

noncomputable def external (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base) :
    ScopeWeakening scope (scope.underExternal domain) where
  map := (domain.reindex scope.parameters).family.projection
  offset := 0
  locals index := by
    change (scope.locals.map (Value.weaken _))[index]? = _
    exact List.getElem?_map

noncomputable def decoded (scope : Scope.{u}) (code : Term scope.total russellUniverse.{u}) :
    ScopeWeakening scope (scope.decoded code) where
  map := (Russell.decodeFibrant code.name).family.projection
  offset := 1
  locals index := by
    change (_ :: scope.locals.map (Value.weaken _))[index + 1]? = _
    simp only [List.getElem?_cons_succ, List.getElem?_map] <;> rfl

noncomputable def motive (scope : Scope.{u}) (binder : Binder scope.total) : ScopeWeakening scope (scope.underMotive binder) where
  map := binder.forget
  offset := 2
  locals index := by
    change (_ :: _ :: scope.locals.map (Value.weaken _))[index + 1 + 1]? = _
    simp only [List.getElem?_cons_succ, List.getElem?_map] <;> rfl

variable {host} {next : Scope.{u}} (weakens : ScopeWeakening scope next)

private theorem code_reading {Ξ : Context.{u}} (value : Value Ξ) (code : Term Ξ russellUniverse.{u}) :
    Host.asCode value = some code ↔ value.eraseCore = some (.code code) := by
  unfold Host.asCode
  cases seen : value.eraseCore with
  | none => simp
  | some reading => cases reading <;> simp

theorem variable_code {index : Nat} {code : Term scope.total russellUniverse.{u}}
    (found : RawTerm.code host scope (.variable index) = some code) :
    ∃ shifted, RawTerm.code host next (.variable (index + weakens.offset)) = some shifted ∧
      shifted.name = weakens.map.thenMap code.name := by
  change (scope.locals[index]?).bind Host.asCode = some code at found
  obtain ⟨value, localRead, valueAt⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨shifted, checkedShift, exactName⟩ :=
    Value.eraseCore_weaken_code weakens.map ((code_reading value code).mp valueAt)
  refine ⟨shifted, ?_, exactName⟩
  change (next.locals[index + weakens.offset]?).bind Host.asCode = some shifted
  rw [weakens.locals, localRead]
  exact (code_reading _ _).mpr checkedShift

end ScopeWeakening

namespace CheckedCode

variable {host over} {next : Scope.{u}} {Ω : Context.{u}} {nextOver : Map Ω next.total}

noncomputable def weaken {index : Nat} (reading : CheckedCode host over (.variable index))
    (weakens : ScopeWeakening scope next) (change : Map Ω Δ)
    (square : change.thenMap over = nextOver.thenMap weakens.map) :
    CheckedCode host nextOver (.variable (index + weakens.offset)) :=
  let found := weakens.variable_code reading.checked
  let actual := Classical.choose found
  let old := reading.witness.reindex change
  ⟨actual, (Classical.choose_spec found).1,
    ⟨old.context, old.code, old.predicate, old.over.trans
      ((congrArg (fun map => map.thenMap reading.code.name) square).trans
        (congrArg nextOver.thenMap (Classical.choose_spec found).2).symm)⟩⟩

noncomputable def ofUniverse (over : Map Δ scope.total) :
    CheckedCode host (fieldErase (universeDisplay scope over)) (.variable 0) :=
  ⟨genericCode scope, variable_exact scope,
    ⟨_, fieldCode scope over, Map.identityMap _, rfl⟩⟩

end CheckedCode

/-- Only slots whose displayed universe predicates are available are
registered. Lookups still certify the exact original lexical reading. -/
abbrev Locals (host : Host.{u}) {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total) :=
  (index : Nat) → Option (CheckedCode host over (.variable index))

namespace Locals

variable {host} {scope next : Scope.{u}} {Δ Ω : Context.{u}}
  {over : Map Δ scope.total} {nextOver : Map Ω next.total} (locals : Locals host over)

def empty : Locals host over := fun _ => none

noncomputable def weaken (weakens : ScopeWeakening scope next) (change : Map Ω Δ)
    (square : change.thenMap over = nextOver.thenMap weakens.map) : Locals host nextOver :=
  fun index =>
    if old : weakens.offset ≤ index then
      (locals (index - weakens.offset)).map fun entry =>
        Nat.sub_add_cancel old ▸ entry.weaken weakens change square
    else none

theorem weaken_lookup (weakens : ScopeWeakening scope next) (change : Map Ω Δ)
    (square : change.thenMap over = nextOver.thenMap weakens.map)
    (index : Nat) :
    locals.weaken weakens change square (index + weakens.offset) =
      (locals index).map (fun entry => entry.weaken weakens change square) := by
  unfold weaken
  have within : weakens.offset ≤ index + weakens.offset := Nat.le_add_left _ _
  rw [dite_eq_left within]
  have carry (old : Nat) (same : old = index) (shift : old + weakens.offset = index + weakens.offset) :
      (locals old).map (fun entry => shift ▸ entry.weaken weakens change square) =
        (locals index).map (fun entry => entry.weaken weakens change square) := by
    subst old
    rfl
  exact carry _ (Nat.add_sub_cancel _ _) (Nat.sub_add_cancel within)

/-- Extend the valuation along the actual projection of a displayed
field, preserving all older predicates. The new slot can introduce
an actual universe predicate. -/
noncomputable def bind {formation : TypeForm scope.total} (family : Formed (FieldContext formation over))
    (new : Option (CheckedCode host (fieldErase family) (.variable 0))) :
    Locals host (fieldErase family)
  | 0 => new
  | index + 1 => (locals index).map (fun entry =>
    entry.weaken (ScopeWeakening.bind scope formation) (fieldPrefix family) (field_commutes family))

noncomputable def bindUniverse : Locals host (fieldErase (universeDisplay scope over)) :=
  locals.bind (universeDisplay scope over) (some (CheckedCode.ofUniverse over))

theorem bind_universe_here : locals.bindUniverse 0 = some (CheckedCode.ofUniverse over) := rfl

theorem bind_old {formation : TypeForm scope.total} (family : Formed (FieldContext formation over))
    (new : Option (CheckedCode host (fieldErase family) (.variable 0))) (index : Nat) :
    locals.bind family new (index + 1) =
      (locals index).map (fun entry =>
        entry.weaken (ScopeWeakening.bind scope formation) (fieldPrefix family) (field_commutes family)) := rfl

end Locals

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCodes
