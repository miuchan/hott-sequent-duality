import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativePrefixCodeLineContractedRoofs
import CubicalSignatureNativePrefixTableUniformity
import CubicalSignatureNativeCodeVertexEmptiness

namespace NatCubical.Glue.Sections.SignatureNativeCodeProjectionUniform

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshUniverse_endpoint retainUniverse_endpoint shiftVariable_endpoint along_endpoint)
open SignatureNativePrefixExternalEndpointArguments (opened lower upper readOpened)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativePrefixCodeLineContractedRoofs (reindexUniform)
open SignatureNativePrefixTableUniformity (tableUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SmallDisplayedProducts (encodeMap decodeMap decodeMap_encodeMap)
open DependentProduct (Section)

universe u

noncomputable section

section Tables

variable {A : Context.{u}} (D : Displayed.{u+1,u} A) (E : Displayed.{u+1,u} D.total)

private abbrev IdTables := DependentProduct.displayed D.projection (Map.identityMap D.total)

private def canonicalSection (base : A.At d) :
    Section D.projection (Map.identityMap D.total) base where
  apply _ value _ := value
  atArgument _ _ _ := rfl
  natural _ _ _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def canonical : Map A (IdTables D).total where
  apply base := ⟨base, canonicalSection D base⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

private def identityUniform : UniformFillers (over := (IdTables D).projection) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := (IdTables D).projection
    backDomain := canonical D
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := fun point => Sigma.ext rfl (heq_of_eq (Section.ext fun sub arg over =>
      (point.2.atArgument sub arg over).symm))
    baseCancel _ := rfl } (UniformFillers.identity A Cofibrations.original)

/-- The original dependent small product has uniform projection fillers
    whenever its body projection does. The domain itself need not be
    uniformly fibrant or inhabited, and arbitrary small domains are used. -/
def tableProjection (fill : UniformFillers (over := E.projection) Cofibrations.original) :
    UniformFillers (over := (SmallDisplayedProducts.displayed D E).projection) Cofibrations.original := by
  let large := DependentProduct.displayed D.projection E.projection
  let same : E.projection.thenMap (Map.identityMap D.total) = E.projection := rfl
  let lifted : UniformFillers (over := large.projection) Cofibrations.original :=
    (tableUniform D.projection E.projection same fill).compose (identityUniform D)
  exact UniformFillers.retract (larger := large.projection) {
    intoDomain := encodeMap D E
    backDomain := decodeMap D E
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := decodeMap_encodeMap D E
    baseCancel _ := rfl } lifted

end Tables

variable {B : Context.{u}} {P : Prefix B}

section Endpoints

variable {D : Shape P.paths}

abbrev Modelwise (entry : Endpoint D) : Prop :=
  ∀ X : P.models.Obj, Nonempty (UniformFillers (over := (entry.family X).family.projection) Cofibrations.original)

theorem reindex_modelwise {A : Shape P.paths} (entry : Endpoint D) (sub : Morphism A D)
    (prior : Modelwise (P := P) entry) : Modelwise (P := P) (reindex entry sub) := by
  intro X
  obtain ⟨fill⟩ := prior X
  exact ⟨reindexUniform (entry.family X) (sub.map X) fill⟩

/-- Relative and absolute tests meet over the literal relative matching
    target. The absolute projection property can therefore be pulled
    backwards along an earlier marked arrow from a model where it holds. -/
def sourceUniform (entry : Endpoint D) {X Y : P.models.Obj} (f : P.models.Hom X Y)
    (targetFill : UniformFillers (over := (entry.family Y).family.projection) Cofibrations.original)
    (relative : UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original) :
    UniformFillers (over := (entry.family X).family.projection) Cofibrations.original := by
  let target := (entry.family Y).family.projection
  let base := D.change f
  let targetPull := target.pullbackProjection base
  let index := base.pullbackForget target
  have lift : UniformFillers (over := index) Cofibrations.original :=
    UniformFillers.retract (larger := targetPull) {
      intoDomain := ⟨fun pair => ⟨(pair.val.2, pair.val.1), pair.property.symm⟩, fun _ _ => rfl⟩
      backDomain := ⟨fun pair => ⟨(pair.val.2, pair.val.1), pair.property.symm⟩, fun _ _ => rfl⟩
      intoBase := Map.identityMap (D.space X)
      backBase := Map.identityMap (D.space X)
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := rfl } (targetFill.pullback base)
  exact relative.compose lift

theorem modelwise_of_anchors (entry : Endpoint D) (preserves : Preserves (P := P) entry)
    (anchors : ∀ X : P.models.Obj, ∃ Y : P.models.Obj, ∃ f : P.models.Hom X Y, P.Marked f ∧
      Nonempty (UniformFillers (over := (entry.family Y).family.projection) Cofibrations.original)) :
    Modelwise (P := P) entry := by
  intro X
  obtain ⟨_, f, mark, ⟨target⟩⟩ := anchors X
  obtain ⟨relative⟩ := preserves f mark
  exact ⟨sourceUniform entry f target relative⟩

end Endpoints

section Product

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm} {token : Nat}
  {domain : Fibrant.{u+1,u} scope.base}

theorem product_modelwise (lookup : host.external.type scope.base token = some domain)
    (body : Meaning host (opened site domain) source) (fill : Modelwise (P := P) body.endpoint) :
    Modelwise (P := P) (product lookup body).endpoint := by
  rw [product_endpoint]
  intro X
  obtain ⟨uniform⟩ := fill X
  exact ⟨tableProjection ((lower site domain).family X).family ((upper site domain body.endpoint).family X).family
    (reindexUniform (body.endpoint.family X) (readOpened site domain X) uniform)⟩

/-- An external Π over a vacant argument display is uniformly fibrant
    even when the body would not meet that condition at an inhabited
    argument. It suffices to see vacancy only at reached vertices. -/
theorem product_vacant (lookup : host.external.type scope.base token = some domain)
    (body : Meaning host (opened site domain) source)
    (vacant : ∀ X : P.models.Obj, ((lower site domain).family X).family.total.At 0 → False) :
    Modelwise (P := P) (product lookup body).endpoint := by
  rw [product_endpoint]
  intro X
  let D := ((lower site domain).family X).family
  let E := ((upper site domain body.endpoint).family X).family
  let empty {d : Nat} (point : D.total.At d) : False := SignatureNativeCodeVertexEmptiness.noCube_of_noVertex (vacant X) point
  let fill : UniformFillers (over := E.projection) Cofibrations.original := {
    lifts := fun _ _ point _ _ => (empty point).elim
    natural := fun _ point _ _ _ _ => (empty point).elim }
  exact ⟨tableProjection D E fill⟩

end Product

variable {host : Host.{u}}

/-- A modelwise certificate for the original code tree. All reindexings
    and external Π nodes inherit it directly. The leaves retain the
    actual required projection fillers of their own displays. -/
def Certificate {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Prop := by
  induction tree with
  | @known old scope site source meaning => exact Modelwise (P := old) meaning.endpoint
  | fresh site =>
    exact ∀ X : (SignatureNativePrefixUniverseModels.category site.input).Obj,
      Nonempty (UniformFillers (over := X.family.family.projection) Cofibrations.original)
  | retainUniverse _ recursive => exact recursive
  | shift _ _ _ _ recursive => exact recursive
  | positive _ _ recursive => exact recursive
  | decodedPositive _ _ recursive => exact recursive
  | @externalProduct old current atSite _ domain _ _ _ recursive =>
    exact (∀ X : old.models.Obj, ((lower atSite domain).family X).family.total.At 0 → False) ∨ recursive

theorem modelwise {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Certificate tree → Modelwise (P := P) tree.evaluate.endpoint := by
  induction tree with
  | known _ => exact id
  | @fresh old scope site =>
    intro fill
    change Modelwise (P := old.adjoinUniverse site.input)
      (SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint
    rw [freshUniverse_endpoint]
    exact fill
  | @retainUniverse old scope site _ tree ih =>
    intro fill
    change Modelwise (P := old.adjoinUniverse site.input)
      (SignatureNativePrefixCodeMeaningSubstitution.retainUniverse tree.evaluate).endpoint
    rw [retainUniverse_endpoint]
    exact fun X => ih fill X.old
  | shift sub weakens fits tree ih =>
    intro fill
    change Modelwise (P := _) (SignatureNativePrefixCodeMeaningSubstitution.shiftVariable sub _ tree.evaluate weakens fits).endpoint
    rw [shiftVariable_endpoint]
    exact reindex_modelwise tree.evaluate.endpoint sub.arity (ih fill)
  | positive step tree ih =>
    intro fill
    change Modelwise (P := _) (step.interpret tree.evaluate).endpoint
    rw [show (step.interpret tree.evaluate).endpoint = reindex tree.evaluate.endpoint step.substitution.arity from
      (step.body tree.evaluate).apply_endpoint step.operand step.picked step.index]
    exact reindex_modelwise tree.evaluate.endpoint step.substitution.arity (ih fill)
  | decodedPositive step tree ih =>
    intro fill
    change Modelwise (P := _) (step.interpret tree.evaluate).endpoint
    rw [show (step.interpret tree.evaluate).endpoint = reindex tree.evaluate.endpoint step.substitution.arity from
      along_endpoint tree.evaluate step.substitution (step.interpret tree.evaluate).checked (step.name tree.evaluate)]
    exact reindex_modelwise tree.evaluate.endpoint step.substitution.arity (ih fill)
  | externalProduct selected tree ih =>
    intro fill
    rcases fill with vacant | inherited
    · exact product_vacant selected tree.evaluate vacant
    · exact product_modelwise selected tree.evaluate (ih inherited)

end
end NatCubical.Glue.Sections.SignatureNativeCodeProjectionUniform
