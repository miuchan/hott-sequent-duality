import CubicalSignatureNativeTorusProfileMotionReadback
import CubicalSignatureNativeExteriorStationaryRoof

namespace NatCubical.Glue.Sections.SignatureNativeTorusProfileMotionReadback

open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureMixedFramePullbacks (constantLine)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRoofLexicalProfile (Roofs)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeTorusMotionCharts (Lex render renderedName)
open SignatureNativeCheckedTorusAnchorNameReadback (Name keepsDisplay)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open SignatureNativeExteriorRoofCompletion (Completion)
open SignatureNativeExteriorStationaryRoof (Vertex endModel end_model_of_reads)
open SignatureNativePrefixRelativeMapSpaces (Product)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y : Model (attachment site.input Globular.{u})} (R : (Roofs site X Y).Obj)
  (done : Completion site.input Globular.{u} R)
  (line : NamedLine (Product Globular.{u} (Lex site host converts (completedRoof site R done)).scope.total)
    (Lex site host converts (completedRoof site R done)).E)
  (fixed : line.map (lexicalRequest site host converts R done) = constantLine
    ((original site host converts (completedRoof site R done).apex).map.value.thenMap (lexicalRequest site host converts R done)))
  (initial : line.endpoint false = (original site host converts (completedRoof site R done).apex).map.value)

abbrev asVertex : Vertex site.input Globular.{u} (X := X) (Y := Y) :=
  ⟨R, done, physical site host converts R done line fixed, starts site host converts R done line fixed initial⟩

private theorem retag_name {A B : Model (attachment site.input Globular.{u})} (read : A.display = B.display) :
    HEq (readName (chosen := A) (original := B) read).value A.name.value := by
  cases A
  cases B
  cases read
  rfl

theorem endpoint_model (side : Bool) (named : Name site host converts (completedRoof site R done).apex)
    (reads : line.endpoint side = named.value) :
    endModel (asVertex site host converts R done line fixed initial) side = render site host converts (completedRoof site R done) named := by
  let V := asVertex site host converts R done line fixed initial
  let model := render site host converts (completedRoof site R done) named
  have same : model.display = (completedRoof site R done).apex.display :=
    keepsDisplay site host converts (completedRoof site R done).apex named
  have typed : HEq (renderedName site host converts (completedRoof site R done) named).value model.name.value :=
    retag_name site same
  refine end_model_of_reads V side model same.symm ?_
  exact (heq_of_eq (endpoint_reifies site host converts R done line fixed side named reads)).trans typed

end
end NatCubical.Glue.Sections.SignatureNativeTorusProfileMotionReadback
