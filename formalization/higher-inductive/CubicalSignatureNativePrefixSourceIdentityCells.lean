import CubicalSignatureNativePrefixSourceIdentity
import CubicalSignatureNativePrefixIdentityCells
import CubicalSignatureNativePrefixRetainedApplications

namespace NatCubical.Glue.Sections.SignatureNativePrefixSourceIdentityCells

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeCompiledTelescope (Prefix Declaration)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism projection weaken)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint sourceType ends typed binder proofAtSite sourceLine reads_source_line)
open SignatureNativePrefixRetainedApplications (Retained Applied Reading)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeGuardedCellModels (Model)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  {host : Host.{u}} {written source first last : RawTerm}

private theorem observation_converted {old next : Map scope.total russellUniverse.{u}}
    (same : old = next) (member : MemberAt old) :
    observeMember (same ▸ member) = observeMember member := by
  cases same
  rfl

/-- The actual checked application of an earlier constructor can provide
    a signed endpoint, with its index and full decoded payload. -/
def endpointOfApplication {old : Retained P} {call : Applied old site} {outcome : Value scope.total}
    (read : CodeRead host site written) (original : Reading call host source outcome)
    (convert : host.identity.converts original.code read.code.name)
    (index : call.index = read.index) : Endpoint read source where
  inferred := outcome
  checked := original.checked
  member := host.identity.sound convert ▸ original.member
  selected := by
    unfold SignatureKaposiKovacsSyntax.Host.atMember
    rw [original.erased]
    exact (SignatureSurface.Host.member_eq_some host.identity _ _).mpr ⟨convert, rfl⟩
  value := call.value
  typed X := (call.over X).trans (congrArg (fun morphism => morphism.map X) index)
  payload X :=
    (congrArg (site.chart X).thenMap (observation_converted (host.identity.sound convert) original.member)).trans
      (original.observed X)

variable (read : CodeRead host site written) (a : Endpoint read first) (b : Endpoint read last)

/-- The actual written member-identity result compiles to a new signed cell.
    The constructor has no proof of its result among its arguments. -/
def declaration : Declaration P :=
  SignatureNativePrefixIdentityCells.declaration read.index (ends read a b)
    (fun side X => typed read a b X side) site.generated

theorem source_checks :
    RawType.elaborate host scope (.decode (.memberIdentity written first last)) =
      some (.decoded (sourceType read a b)) := by
  rw [RawType.elaborate, SignatureNativePrefixSourceIdentity.source_checks read a b]
  rfl

/-- The compiled result is available as a whole proof expression in the
    extended prefix, in the arity of the checked identity binder. -/
def proofValue :
    Morphism (weaken (declaration read a b).rule (declaration read a b).evaluation site.input)
      (weaken (declaration read a b).rule (declaration read a b).evaluation (binder read a b).input) :=
  SignatureNativePrefixIdentityCells.proofValue read.index (ends read a b)
    (fun side X => typed read a b X side) site.generated

variable (cell : Model (declaration read a b).rule)

/-- Read the installed constructor in the real lexical display of its checked type. -/
def output : Map (site.input.space cell.old)
    ((Russell.decodeFibrant (sourceType read a b).name).reindex (site.chart cell.old)).family.total :=
  (SignatureNativePrefixIdentityCells.proof read.index (ends read a b)
    (fun side X => typed read a b X side) site.generated cell).thenMap (proofAtSite read a b cell.old)

/-- The entire checked output proof is the cell at its generic coordinate. -/
theorem reads_whole {d : Nat} (point : (site.input.space cell.old).At d) :
    (sourceLine read a b cell.old).apply ((output read a b cell).apply point) =
      cell.value.apply (SignatureNativePrefixIdentityCells.name
        ((site.input.space cell.old).restrict point BoundSides.CubeSub.weaken) (SignatureNativePathInputRule.newestClock d)) :=
  have reads := congrArg (fun move => move.apply
    ((SignatureNativePrefixIdentityCells.proof read.index (ends read a b)
      (fun side X => typed read a b X side) site.generated cell).apply point)) (reads_source_line read a b cell.old)
  reads

end
end NatCubical.Glue.Sections.SignatureNativePrefixSourceIdentityCells
