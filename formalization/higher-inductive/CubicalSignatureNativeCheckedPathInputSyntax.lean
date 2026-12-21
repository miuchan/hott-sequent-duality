import CubicalSignatureNativeMemberPathTraceMaps

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputSyntax

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm RawType checkSignature SignatureDerives)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMemberPathTraceMaps
  (initial afterUniverse afterLow beforePath finish lowCode highCode lowType highType pathDomain pathCode pathType
    writtenPath lowRead highRead pathRead pathReading)

universe u

noncomputable section

def writtenField : RawType := .positiveProduct writtenPath (.decode (.variable 3))

def writtenGuard (side : Bool) : RawTerm := if side then .variable 0 else .variable 1

def written : List RawType := [.typeUniverse, .decode (.variable 0), .decode (.variable 1), writtenField]

variable (host : Host.{u}) (B : Context.{u})
  (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name)

def guardMember (side : Bool) : MemberAt (pathDomain B).name :=
  if side then (pathReading host B reflexive).upper else (pathReading host B reflexive).lower

theorem guard_checked (side : Bool) :
    (RawTerm.elaborate host (beforePath B) (writtenGuard side)).bind (host.atMember (pathDomain B)) =
      some (guardMember host B reflexive side) := by
  cases side
  · exact (pathReading host B reflexive).lowerRead
  · exact (pathReading host B reflexive).upperRead

/-- Read the original universe three binders back, at the actual opened proof argument. -/
def resultCode : Term ((beforePath B).decoded (pathCode B)).total russellUniverse.{u} :=
  let universeTerm := Section.fresh (original := initial B) .universeType
  let opened := ((universeTerm.weaken (baseProjection (lowType B))).weaken (baseProjection (highType B))).weaken
    (Russell.decodeFibrant (pathCode B).name).family.projection
  opened.term.follow ⟨fun cube => cube.2, fun _ _ => rfl⟩

theorem resultRead : RawTerm.code host ((beforePath B).decoded (pathCode B)) (.variable 3) = some (resultCode B) := rfl

theorem resultCode_name : (resultCode B).name =
    (Russell.decodeFibrant (pathCode B).name).family.projection.thenMap (pathDomain B).name := rfl

def formation : TypeForm (beforePath B).total := .inductiveProduct (pathCode B) (.decoded (resultCode B))

def fieldRecipe : Recipe host (beforePath B) writtenField (formation B) :=
  .positive (pathRead host B reflexive) (.decoded (resultRead host B))

include reflexive in
theorem field_checked : RawType.elaborate host (beforePath B) writtenField = some (formation B) :=
  (RawType.elaborate_iff host).mpr (fieldRecipe host B reflexive).derives

abbrev complete := (beforePath B).bind (formation B)

include reflexive in
theorem signature : SignatureDerives host (initial B) written (complete B) :=
  .extend (.typeUniverse _) (.extend (.decode (lowRead host B)) (.extend (.decode (highRead host B))
    (.extend (fieldRecipe host B reflexive).derives (.empty _))))

include reflexive in
theorem checked : checkSignature host (initial B) written = some (complete B) :=
  (SignatureKaposiKovacsSyntax.checkSignature_iff host).mpr (signature host B reflexive)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputSyntax
