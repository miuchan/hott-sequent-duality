import CubicalSignatureKaposiKovacsDeclarativeProvenance

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeTelescope

open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host RawSignature RawTerm RawType Scope checkSignature)
open SignatureKaposiKovacsDeclarativeFormations (CodeView code_read_exact)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)

universe u

theorem code_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    {code : Term scope.total russellUniverse.{u}} :
    RawTerm.code host scope source = some code ↔
      ∃ value, Derives host scope source value ∧ CodeView value code := by
  rw [code_read_exact]
  simp only [elaborate_iff]

/-- Every code premise uses the complete, independently derived term
    judgment, including all three prioritized small application routes. -/
inductive TypeDerives (host : Host.{u}) : (scope : Scope.{u}) → RawType → TypeForm scope.total → Prop where
  | typeUniverse (scope : Scope.{u}) : TypeDerives host scope .typeUniverse .universeType
  | decoded {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} :
      Derives host scope source value → CodeView value code → TypeDerives host scope (.decode source) (.decoded code)
  | codeIdentity {scope : Scope.{u}} {first next : RawTerm} {a b : Value scope.total}
      {left right : Term scope.total russellUniverse.{u}} :
      Derives host scope first a → CodeView a left → Derives host scope next b → CodeView b right →
      TypeDerives host scope (.codeIdentity first next) (.codeIdentity left right)
  | positive {scope : Scope.{u}} {domain : RawTerm} {body : RawType} {value : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} {codomain : TypeForm (scope.decoded code).total} :
      Derives host scope domain value → CodeView value code → TypeDerives host (scope.decoded code) body codomain →
      TypeDerives host scope (.positiveProduct domain body) (.inductiveProduct code codomain)
  | external {scope : Scope.{u}} {token : Nat} {body : RawType} {domain : Fibrant.{u+1,u} scope.base}
      {codomain : TypeForm (scope.underExternal domain).total} :
      host.external.type scope.base token = some domain → TypeDerives host (scope.underExternal domain) body codomain →
      TypeDerives host scope (.externalProduct token body) (.externalProduct (domain.reindex scope.parameters) codomain)

theorem type_elaborate_iff {host : Host.{u}} {scope : Scope.{u}} {source : RawType} {formation : TypeForm scope.total} :
    RawType.elaborate host scope source = some formation ↔ TypeDerives host scope source formation := by
  rw [RawType.elaborate_iff]
  constructor
  · intro accepted
    induction accepted with
    | typeUniverse => exact .typeUniverse _
    | decode found =>
      obtain ⟨_, typed, view⟩ := code_iff.mp found
      exact .decoded typed view
    | codeIdentity first next =>
      obtain ⟨_, checkedFirst, firstView⟩ := code_iff.mp first
      obtain ⟨_, checkedNext, nextView⟩ := code_iff.mp next
      exact .codeIdentity checkedFirst firstView checkedNext nextView
    | positiveProduct found _ body =>
      obtain ⟨_, typed, view⟩ := code_iff.mp found
      exact .positive typed view body
    | externalProduct found _ body => exact .external found body
  · intro typed
    induction typed with
    | typeUniverse => exact .typeUniverse _
    | decoded found view => exact .decode (code_iff.mpr ⟨_, found, view⟩)
    | codeIdentity first firstView next nextView =>
      exact .codeIdentity (code_iff.mpr ⟨_, first, firstView⟩) (code_iff.mpr ⟨_, next, nextView⟩)
    | positive found view _ body => exact .positiveProduct (code_iff.mpr ⟨_, found, view⟩) body
    | external found _ body => exact .externalProduct found body

/-- Each checked declaration extends the actual prefix by its own
    generic variable before the following declaration is derived. -/
inductive SignatureDerives (host : Host.{u}) : Scope.{u} → RawSignature → Scope.{u} → Prop where
  | empty (scope : Scope.{u}) : SignatureDerives host scope [] scope
  | extend {scope finish : Scope.{u}} {source : RawType} {later : RawSignature} {formation : TypeForm scope.total} :
      TypeDerives host scope source formation → SignatureDerives host (scope.bind formation) later finish →
      SignatureDerives host scope (source :: later) finish

/-- Exact native signature formation with independently derived term and
    type premises, relative to the specified external and conversion host. -/
theorem signature_elaborate_iff {host : Host.{u}} {scope finish : Scope.{u}} {written : RawSignature} :
    checkSignature host scope written = some finish ↔ SignatureDerives host scope written finish := by
  constructor
  · intro accepted
    have checked := (SignatureKaposiKovacsSyntax.checkSignature_iff host).mp accepted
    clear accepted
    induction checked with
    | empty => exact .empty _
    | extend typed _ tail =>
      exact .extend (type_elaborate_iff.mp ((RawType.elaborate_iff host).mpr typed)) tail
  · intro typed
    induction typed with
    | empty => rfl
    | extend form _ tail =>
      exact Option.bind_eq_some_iff.mpr ⟨_, type_elaborate_iff.mpr form, tail⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeTelescope
