import CubicalSignatureKaposiKovacsDisplayedTelescope
import CubicalSignatureKaposiKovacsDisplayedRules

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedIdentityFields

open SignatureIdentityCompiler (Context MemberIdentity CodeIdentity)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedRules
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

variable {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)

section MemberField

variable (identity : MemberIdentity scope.total)
  (motive : Fibrant.{u+1,u+1} identity.ambient.family.total)
  (ends : Endpoints identity.line motive)

noncomputable abbrev memberFormation : TypeForm scope.total := .decoded (Term.named identity.code)

private noncomputable def proofMap :
    Map (FieldContext (memberFormation identity) over) (Russell.decodeFibrant identity.code).family.total :=
  ((baseProjection (memberFormation identity)).pullbackForget over).thenMap
    (((Russell.decodeFibrant identity.code).family.reindexFamilyMap (Map.identityMap scope.total)).value)

/-- Install a displayed method directly over the original checked
higher field and the preceding displayed record. The code decoding
comparison identifies the actual path type, preserving its full cube. -/
noncomputable def memberField : Formed (FieldContext (memberFormation identity) over) :=
  let lineFamily := memberDisplay identity motive ends
  let decodedFamily : Fibrant.{u+1,u+1} (Russell.decodeFibrant identity.code).family.total :=
    cast (congrArg (fun family : Fibrant.{u+1,u} scope.total => Fibrant.{u+1,u+1} family.family.total)
      identity.code_decodes.symm) lineFamily
  .large (decodedFamily.reindex (proofMap over identity))

end MemberField

section CodeField

variable (left right : Term scope.total russellUniverse.{u})

private abbrev codeMeaning : CodeIdentity scope.total := ⟨left.name, right.name⟩

private noncomputable def codeProofMap :
    Map (FieldContext (TypeForm.codeIdentity left right) over) (codeMeaning left right).family.total :=
  ((baseProjection (TypeForm.codeIdentity left right)).pullbackForget over).thenMap
    (((codeMeaning left right).family.reindexFamilyMap (Map.identityMap scope.total)).value)

/-- A displayed equation between two codes is a path of predicates
over the original proof of their equality, then pulled back to the
joint field context of the checked declaration. -/
noncomputable def codeField
    (ends : Endpoints (codeMeaning left right).line (predicates (codeMeaning left right))) :
    Formed (FieldContext (TypeForm.codeIdentity left right) over) :=
  .large ((codeDisplay (codeMeaning left right) ends).reindex (codeProofMap over left right))

end CodeField

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedIdentityFields
