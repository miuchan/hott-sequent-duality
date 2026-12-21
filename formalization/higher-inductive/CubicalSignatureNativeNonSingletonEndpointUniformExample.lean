import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativeRawTapeCompilerExample
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeNonSingletonEndpointUniformExample

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex pre evaluate_subst)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse_endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixCodeLineKanRealignment (checkedLine)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeRawTapeCompiler (Head RepresentedLine readHead)
open SignatureNativeCodeSlotResolver (resolver)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves representedEnds)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)

noncomputable section

private abbrev toTerminal (A : Context.{0}) : Map A Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

/-- Two different vertex labels in each degree-zero fibre, with all
    higher mixed vertex labels present and the original chosen Kan data. -/
def labels (A : Context.{0}) : Fibrant.{1,0} A :=
  (VertexLabelKernel.family Bool).reindex (toTerminal A)

private def stretch {d : Nat} (table : Vertex d → Bool) (v : Vertex (d+1)) : Bool :=
  if v 0 then table (fun i => v i.succ) else false

def labelContraction (A : Context.{0}) : ContractedFibres (labels A).family.projection where
  centre := ⟨fun point => ⟨point, fun _ => false⟩, fun _ _ => rfl⟩
  sectionAt _ := rfl
  line point := ⟨A.restrict point.1 CubeSub.weaken, stretch point.2⟩
  overLine _ := rfl
  lower point := Sigma.ext (restrict_weaken_close A point.1 false) (heq_of_eq (funext fun _ => rfl))
  upper point := Sigma.ext (restrict_weaken_close A point.1 true) (heq_of_eq (funext fun _ => rfl))
  natural point sub := by
    refine Sigma.ext (restrict_weaken_lift A point.1 sub) (heq_of_eq ?_)
    funext v
    change stretch point.2 (pre sub.lift v) = stretch (fun w => point.2 (pre sub w)) v
    have tail : (fun i => pre sub.lift v i.succ) = pre sub (fun i => v i.succ) := by
      funext i
      exact evaluate_subst (sub i) CubeSub.weaken v
    unfold stretch
    rw [tail]
    rfl

theorem different_labels {A : Context.{0}} (parameter : A.At 0) :
    (⟨parameter, fun _ => false⟩ : (labels A).family.total.At 0) ≠ ⟨parameter, fun _ => true⟩ :=
  fun equal => Bool.noConfusion (congrArg (fun point : (labels A).family.total.At 0 => point.2 Fin.elim0) equal)

section Diagrams

variable {B : Context.{0}} (P : Prefix B) (arity : Shape P.paths)

/-- The parameter can vary along any preceding native model arrow. Each
    fibre carries the same Boolean vertex tables with their chosen Kan
    operations; the strict comparison keeps the complete original table. -/
def labelEndpoint : Endpoint arity where
  family X := labels (arity.space X)
  change f := ⟨⟨fun point => ⟨(arity.change f).apply point.1, point.2⟩,
    fun point sub => Sigma.ext ((arity.change f).natural point.1 sub) HEq.rfl⟩, fun _ => rfl⟩
  map_id X := Map.equal_of_apply_eq fun point => Sigma.ext
    (congrArg (fun map => map.apply point.1) (arity.change_id X)) HEq.rfl
  map_comp f g := Map.equal_of_apply_eq fun point => Sigma.ext
    (congrArg (fun map => map.apply point.1) (arity.change_comp f g)) HEq.rfl

def labelCartesian {X Y : P.models.Obj} (f : P.models.Hom X Y) : ((labelEndpoint P arity).change f).Lift where
  lift parameter value _ := ⟨parameter, value.2⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ fits := Sigma.ext fits.symm HEq.rfl
  ext base value := Sigma.ext base (heq_of_eq (congrArg (fun item : (labels (arity.space Y)).family.total.At _ => item.2) value))

theorem labelPreserves : Preserves (P := P) (labelEndpoint P arity) :=
  SignatureNativeCheckedEndpointMatchingUniform.cartesian_preserves _ (fun f _ => labelCartesian P arity f)

abbrev ends : Bool → Endpoint arity := fun _ => labelEndpoint P arity

def fills (X : P.models.Obj) (side : Bool) :
    UniformFillers (over := ((ends P arity side).family X).family.projection) Cofibrations.original :=
  (labelContraction (arity.space X)).toUniformFillers (labels (arity.space X)).kan

theorem markedEnd {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) (side : Bool) :
    Nonempty (UniformFillers (over := matchingMap (interpretedArrow (ends P arity side) f)) Cofibrations.original) :=
  labelPreserves P arity f mark

end Diagrams

section Checked

variable {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}} (site : Site P.paths scope) (host : Host.{0})

private abbrev old := P.adjoinUniverse site.input
private abbrev first : Head host site .typeUniverse := .universe
private abbrev fresh : CodeDerivation (P := old site) host (freshSite site) (.variable 0) := .fresh site

def declaration : RepresentedLine (P := old site) host (freshSite site) (.variable 0) (.variable 0) :=
  ⟨fresh site host, fresh site host,
    checkedLine (fresh site host) (fresh site host) PUnit.unit PUnit.unit PUnit.unit PUnit.unit trivial trivial⟩

private abbrev driver := resolver (SignatureNativeRawTapeCompilerExample.emptyFaces B host)
private abbrev initialSlots : (driver (B := B) host).State site := ⟨fun _ => none⟩
private abbrev state := (driver (B := B) host).advance (initialSlots site host) (first site host)

/-- The original resolver selects the literal signed code line on the
    fresh declared family, before any contraction hypothesis is used. -/
theorem selected : readHead (driver (B := B) host) (state site host)
      (.codeIdentity (.variable 0) (.variable 0)) = some (.codeLine (declaration site host)) := rfl

theorem original_relative_uniform : ∀ side, Preserves (P := old (P := P) site)
    (SignatureNativeCheckedMixedTelescope.lineEnds (declaration site host).lower.evaluate
      (declaration site host).upper.evaluate side) :=
  representedEnds (declaration site host) trivial trivial

variable (X : P.models.Obj)

def withLabels : (old site).models.Obj := ⟨X, labels (site.input.space X)⟩
def withUnit : (old site).models.Obj := ⟨X, unitFamily (site.input.space X)⟩

def collapse : (old site).models.Hom (withLabels site X) (withUnit site X) where
  old := P.models.id X
  value := ⟨⟨fun value => ⟨(site.input.change (P.models.id X)).apply value.1, PUnit.unit⟩,
    fun value sub => Sigma.ext ((site.input.change (P.models.id X)).natural value.1 sub) HEq.rfl⟩, fun _ => rfl⟩

private def request : Map (site.input.space X) (matchingTarget (collapse site X)) where
  apply value := ⟨(⟨(site.input.change (P.models.id X)).apply value, PUnit.unit⟩, value), rfl⟩
  natural value sub := Subtype.ext (Prod.ext (Sigma.ext ((site.input.change (P.models.id X)).natural value sub) HEq.rfl) rfl)

private theorem request_reads (value : (matchingTarget (collapse site X)).At d) :
    (request site X).apply value.val.2 = value :=
  Subtype.ext (Prod.ext (Sigma.ext value.property HEq.rfl) rfl)

/-- The checked native family mark admits genuine collapsed labels.
    Its original relative matching target still keeps the source index. -/
theorem collapse_marked : (old site).Marked (collapse site X) := by
  refine ⟨P.identityMarked X, ⟨UniformFillers.retract (larger := (labels (site.input.space X)).family.projection) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := ⟨fun point => point.val.2, fun _ _ => rfl⟩
    backBase := request site X
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := request_reads site X } ((labelContraction (site.input.space X)).toUniformFillers (labels _).kan)⟩⟩

def unitContraction (A : Context.{0}) : ContractedFibres (unitFamily A).family.projection where
  centre := ⟨fun point => ⟨point, PUnit.unit⟩, fun _ _ => rfl⟩
  sectionAt _ := rfl
  line point := ⟨A.restrict point.1 CubeSub.weaken, PUnit.unit⟩
  overLine _ := rfl
  lower point := Sigma.ext (restrict_weaken_close A point.1 false) HEq.rfl
  upper point := by cases point with | mk parameter value => cases value; exact Sigma.ext (restrict_weaken_close A parameter true) HEq.rfl
  natural point sub := Sigma.ext (restrict_weaken_lift A point.1 sub) HEq.rfl

/-- A strict comparison of two contracted displays may select just one
    label of the target. Its old arrow is the actual old identity. -/
def selectFalse : (old site).models.Hom (withUnit site X) (withLabels site X) where
  old := P.models.id X
  value := ⟨⟨fun value => ⟨(site.input.change (P.models.id X)).apply value.1, fun _ => false⟩,
    fun value sub => Sigma.ext ((site.input.change (P.models.id X)).natural value.1 sub) HEq.rfl⟩, fun _ => rfl⟩

/-- The source and target have the displayed natural contractions above,
    but a relative matching request at the true target label cannot lift. -/
theorem selectFalse_no_relative_uniform (point : (site.input.space X).At 0) :
    ¬ Nonempty (UniformFillers (over := matchingMap (selectFalse site X)) Cofibrations.original) := by
  rintro ⟨fill⟩
  let demand : (matchingTarget (selectFalse site X)).At 0 :=
    ⟨(⟨(site.input.change (P.models.id X)).apply point, fun _ => true⟩, point), rfl⟩
  have found := fill.contractedFibres.sectionAt demand
  exact Bool.noConfusion (congrArg (fun (item : (matchingTarget (selectFalse site X)).At 0) =>
    item.val.1.2 Fin.elim0) found)

/-- At its labelled model, the actual checked endpoint has a natural
    contraction and two distinct members over any selected vertex. -/
def endpointContracted :
    ContractedFibres ((fresh site host).evaluate.endpoint.family (withLabels site X)).family.projection := by
  change ContractedFibres ((SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint.family
    (withLabels site X)).family.projection
  rw [freshUniverse_endpoint]
  exact labelContraction _

private def HasTwo {A : Context.{0}} (family : Fibrant.{1,0} A) (point : A.At 0) : Prop :=
  ∃ left right : family.family.total.At 0, family.family.projection.apply left = point ∧
    family.family.projection.apply right = point ∧ left ≠ right

theorem endpoint_not_singleton (point : (site.input.space X).At 0) :
    HasTwo ((fresh site host).evaluate.endpoint.family (withLabels site X)) point := by
  change HasTwo ((SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint.family
    (withLabels site X)) point
  rw [freshUniverse_endpoint]
  exact ⟨⟨point, fun _ => false⟩, ⟨point, fun _ => true⟩, rfl, rfl, different_labels point⟩

theorem endpoint_matching_at_collapse :
    Nonempty (UniformFillers (over := matchingMap (interpretedArrow (fresh site host).evaluate.endpoint
      (collapse site X))) Cofibrations.original) :=
  SignatureNativeCheckedEndpointMatchingUniform.preserves (fresh site host) trivial _ (collapse_marked site X)

end Checked
end
end NatCubical.Glue.Sections.SignatureNativeNonSingletonEndpointUniformExample
