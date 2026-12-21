import CubicalSignatureKaposiKovacsSyntax
import CubicalSignatureBindingSyntaxComparison

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsBinding

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureLexicalTypeClosure (TypeForm)
open SignatureBindingSyntaxComparison

universe u

variable (host : Host.{u})

/-- Retain every formation chosen by the two-zone checker, together
with the context in which its written declaration was checked. -/
inductive Fields : Scope.{u} → RawSignature → Type (u+2) where
  | empty (scope : Scope.{u}) : Fields scope []
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature}
      (formation : TypeForm scope.total) (checked : RawType.Derives host scope written formation)
      (tail : Fields (scope.bind formation) rest) : Fields scope (written :: rest)

namespace Fields

variable {host} {scope : Scope.{u}} {written : RawSignature}

noncomputable def finish : ∀ {scope : Scope.{u}} {written : RawSignature}, Fields host scope written → Scope.{u}
  | _, _, .empty scope => scope
  | _, _, .extend _ _ tail => tail.finish

theorem checks (checked : Fields host scope written) :
    checkSignature host scope written = some checked.finish := by
  induction checked with
  | empty => rfl
  | extend _ read _ replay =>
    exact Option.bind_eq_some_iff.mpr ⟨_, (RawType.elaborate_iff host).mpr read, replay⟩

end Fields

noncomputable def readback : ∀ (scope : Scope.{u}) (written : RawSignature), Option (Fields host scope written)
  | scope, [] => some (.empty scope)
  | scope, first :: rest =>
    match found : RawType.elaborate host scope first with
    | none => none
    | some formation => (readback (scope.bind formation) rest).map
      (.extend formation ((RawType.elaborate_iff host).mp found))

theorem readback_exact (scope : Scope.{u}) (written : RawSignature) :
    (readback host scope written).map Fields.finish = checkSignature host scope written := by
  induction written generalizing scope with
  | nil => rfl
  | cons first rest ih =>
    rw [readback, checkSignature]
    split
    · rename_i found
      rw [found]
      rfl
    · rename_i formation found
      refine Eq.trans ?_ (congrArg (fun choice => choice.bind
        (fun value => checkSignature host (scope.bind value) rest)) found).symm
      change ((readback host (scope.bind formation) rest).map _).map Fields.finish =
        checkSignature host (scope.bind formation) rest
      rw [← ih (scope.bind formation)]
      cases readback host (scope.bind formation) rest <;> rfl

theorem readback_from_check {scope finish : Scope.{u}} {written : RawSignature}
    (successful : checkSignature host scope written = some finish) :
    ∃ checked : Fields host scope written, readback host scope written = some checked ∧ checked.finish = finish := by
  exact Option.map_eq_some_iff.mp ((readback_exact host scope written).trans successful)

structure Located {initial : Scope.{u}} {written : RawSignature} (index : Fin written.length) where
  scope : Scope.{u}
  formation : TypeForm scope.total
  readPrefix : checkSignature host initial (written.take index.val) = some scope
  field : RawType.Derives host scope written[index.val] formation

namespace Fields

variable {host}

/-- Recover a declaration with its exact source prefix and its original
formation judgement. The predecessor scopes are the actual bound ones. -/
noncomputable def locate : ∀ {scope : Scope.{u}} {written : RawSignature}, Fields host scope written →
    (index : Fin written.length) → Located host (initial := scope) index
  | _, [], .empty _, index => Fin.elim0 index
  | scope, _ :: _, .extend formation checked tail, index =>
    Fin.cases
      ⟨scope, formation, rfl, checked⟩
      (fun previous =>
        let found := tail.locate previous
        ⟨found.scope, found.formation,
          Option.bind_eq_some_iff.mpr ⟨formation, (RawType.elaborate_iff host).mpr checked, found.readPrefix⟩,
          found.field⟩)
      index

/-- Present the formed fields as generic binding rules over their
recovered prefix contexts. This step introduces rule symbols, and
does not require interpretations of the symbols. -/
noncomputable def bindingPresentation {scope : Scope.{u}} {written : RawSignature}
    (checked : Fields host scope written) : Presentation (Fin written.length) where
  arguments index := (checked.locate index).scope.total
  result index := (checked.locate index).formation.formed

theorem compile_extends_checked_signature {scope : Scope.{u}} {written : RawSignature}
    (checked : Fields host scope written) :
    checkSignature host scope written = some checked.finish ∧
      ∀ (laws : Laws checked.bindingPresentation) {X Y : Context.{u}}
        (left right : Terms checked.bindingPresentation X Y),
        SequentEq laws left.compile right.compile ↔ TermEq laws left right :=
  ⟨checked.checks, fun _ _ _ left right => compile_reflects (left := left) (right := right)⟩

end Fields

theorem checked_signature_comparison {scope finish : Scope.{u}} {written : RawSignature}
    (successful : checkSignature host scope written = some finish) :
    ∃ checked : Fields host scope written, checked.finish = finish ∧
      ∀ (laws : Laws checked.bindingPresentation) {X Y : Context.{u}}
        (left right : Terms checked.bindingPresentation X Y),
        SequentEq laws left.compile right.compile ↔ TermEq laws left right := by
  obtain ⟨checked, _, finishExact⟩ := readback_from_check host successful
  exact ⟨checked, finishExact, (checked.compile_extends_checked_signature).2⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsBinding
