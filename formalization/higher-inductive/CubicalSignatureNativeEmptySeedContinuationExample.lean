import CubicalSignatureNativeAttachmentContinuationObstruction

namespace NatCubical.Glue.Sections.SignatureNativeEmptySeedContinuationExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeCheckedOpeningUniformity (ofCartesian)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead Continuation installed rule selected)
open SignatureNativeCheckedGuardedCoverTelescope (Admission install)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

private abbrev point := onePoint.{u+1}
private abbrev vacant := emptyFamily point
private abbrev code : Term point russellUniverse.{u} := Term.named vacant.classify

def sourceScope : Scope.{u} :=
  ⟨point, point, Map.identityMap _, [.core (.code code)]⟩

private abbrev formed := TypeForm.decoded code

variable {B : Context.{u}} (P : Prefix B)

def site : Site P.paths sourceScope where
  input := external P.paths point
  generated := .fixed point
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev seed := fixed (P := P.paths) vacant

private def motion : Motions (seed P) where
  value _ := constant vacant.family.total
  projects _ := Map.equal_of_apply_eq fun value => (vacant.family.projection.natural value CubeSub.weaken).symm
  lower _ := constant_endpoint _ false
  upper _ := constant_endpoint _ true
  graph _ := rfl

variable (host : Host.{u})

private def earlier : Target (seed P) host (site P) (.variable 0) where
  code := code
  checked := rfl
  index := Morphism.id _
  names _ := rfl

private def noClause (label : PEmpty.{u+1}) : Clause (earlier P host) (motion P) :=
  label.elim

private def system : Presentation (motion := motion P) (earlier P host) (empty point) PEmpty.{u+1} where
  clauses := noClause P host
  cover := ⟨fun _ => ⟨fun active => (Extent.empty_elim active).elim, fun ⟨label, _⟩ => label.elim⟩⟩
  recheck label := label.elim
  corners label _ := label.elim

/-- The original checker admits this empty-code point declaration:
    its unguarded constructor is about to be freely installed. -/
def head : CheckedHead.{u,u} host (site P) (.decode (.variable 0)) formed where
  recipe := .decoded (earlier P host).checked
  terminalScope := sourceScope
  terminalSite := site P
  resultSource := .variable 0
  result := external P.paths point
  seed := seed P
  motions := motion P
  named := earlier P host
  opened := .done _ _
  originalIndex := Morphism.id _
  retainedIndex := Morphism.ext rfl
  face := empty point
  clauses := PEmpty.{u+1}
  boundary := system P host

private theorem pointSmall : Small.{u} point :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, fun value => ⟨PUnit.unit, by cases value; rfl⟩⟩⟩

private def admitted : Admission (head P host) where
  result := {
    supports := P.generated_supported (site P).generated
    small _ := pointSmall
    uniform _ _ := UniformFillers.identity point Cofibrations.original }
  beforeSmall _ := pointSmall
  beforeUniform f _ := ofCartesian f (Morphism.id _) (SignatureNativeCheckedOpeningCartesian.identity f _)
  seed _ _ := FamilyMap.identityLift vacant.family.projection

section Installed

variable (stage : Stage (B := B))
private abbrev checked := head stage.old host
private abbrev result := install (checked host stage) (admitted stage.old host) stage rfl

/-- The original reached free model, available for later checked transport. -/
abbrev reachedModel := (result host stage).center

/-- On the actual reached free model the new selected constructor
    exists, although its former lexical code is empty. -/
def freshPoint : (result host stage).center.family.family.total.At 0 :=
  ((selected (checked host stage)).map (result host stage).center).apply PUnit.unit

/-- An original-code continuation cannot retain the old argument even
    for this one checked point head at its actual installed model. -/
theorem no_retained_continuation :
    ¬ ∃ next : Continuation stage (site stage.old) (checked host stage),
      ∃ keep : Map ((site stage.old).input.space (result host stage).center.old)
          (next.site.input.space (result host stage).center),
        keep.thenMap (next.arguments.map (result host stage).center) = Map.identityMap _ := by
  rintro ⟨next, keep, reads⟩
  exact SignatureNativeAttachmentContinuationObstruction.empty_fibre stage (site stage.old)
    (checked host stage) next (result host stage).center keep reads (d := 0) PUnit.unit
    (fun value _ => value.2.elim)

end Installed
end
end NatCubical.Glue.Sections.SignatureNativeEmptySeedContinuationExample
