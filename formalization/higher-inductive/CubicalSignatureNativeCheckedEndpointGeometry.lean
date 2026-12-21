import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativeGuardedHeadResolution
import CubicalSignatureNativeReindexedEndpointPathActions
import CubicalSignatureNativePrefixCodeDerivationMotions
import CubicalSignatureNativePrefixDisplayPresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedEndpointGeometry

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativeRoofResolutionGeometry (Geometry universeStep)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total ofExact)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths interpretedArrow)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves cartesian_preserves reindex_preserves)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixExternalEndpointArguments.Native (fixed)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixCodeDerivation (CodeDerivation PositiveStep freshMotions retainedMotions shiftedMotions)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshSite freshUniverse freshEndpoint freshUniverse_endpoint freshUniverse_paths retainUniverse retainUniverse_endpoint
    shiftVariable shiftVariable_endpoint along_endpoint)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- Structural sources test the actual decoded endpoint and its
    chosen complete trajectory on the original prefix geometry. -/
structure Source (geometry : Geometry P) {D : Shape P.paths} (entry : Endpoint D) (motion : Motions entry) : Prop where
  square : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) (total entry motion)
  reverse : ∀ X : P.models.Obj, Reverses (P.models.id X) (geometry.reversal.flip X) (total entry motion)
  marked : Preserves (P := P) entry

namespace Source

variable {geometry : Geometry P} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}

def output (source : Source geometry entry motion) {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original :=
  Classical.choice (source.marked f marked)

theorem generated (geometry : Geometry P) (witness : Generated P.paths (total entry motion))
    (matching : Preserves (P := P) entry) : Source geometry entry motion :=
  ⟨fun square => geometry.square.generatedMotion square witness,
    SignatureNativePrefixIdentityReversal.ofGenerated geometry.reversal witness, matching⟩

theorem cartesian (geometry : Geometry P) (witness : Generated P.paths (total entry motion))
    (lift : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (entry.change f).Lift) :
    Source geometry entry motion := generated geometry witness (cartesian_preserves entry lift)

/-- A complete injective read into a generated result carries the
    actual motion equations, including the reversed full path. -/
theorem observed (geometry : Geometry P) {A : Shape P.paths} (witness : Generated P.paths A)
    (read : Morphism (total entry motion) A)
    (retains : ∀ (X : P.models.Obj) {d}, Function.Injective (@(read.map X).apply d))
    (matching : Preserves (P := P) entry) : Source geometry entry motion where
  square square := Map.equal_of_apply_eq fun point =>
    retains _ (congrArg (fun map => map.apply point) (SignatureNativeGeneratedPathSquares.observe read
      (geometry.square.generatedMotion square witness)))
  reverse X := Map.equal_of_apply_eq fun point =>
    retains X (congrArg (fun map => map.apply point) (SignatureNativeGeneratedPathReversal.observe read
      (SignatureNativePrefixIdentityReversal.ofGenerated geometry.reversal witness X)))
  marked := matching

/-- Present a generated evaluated projection by its actual small
    family and transport both whole trajectories through that chart. -/
theorem presented (geometry : Geometry P) {A D : Shape P.paths} {over : Morphism A D}
    (display : SignatureNativePrefixDisplayPresentation.Presentation over) (witness : Generated P.paths A)
    (matching : Preserves (P := P) display.endpoint) : Source geometry display.endpoint display.motions :=
  observed geometry witness display.unpack
    (fun X {_} _ _ same => ((display.read X).backward_forward _).symm.trans
      ((congrArg (display.read X).backward.apply same).trans ((display.read X).backward_forward _))) matching

theorem transport {next : Endpoint D} (same : entry = next) (source : Source geometry entry motion) :
    Source geometry next (same ▸ motion) := by
  cases same
  exact source

/-- Ordinary evaluated substitution carries both complete motions and
    the original matched lifting condition through its Cartesian chart. -/
theorem reindexAlong {A : Shape P.paths} (site : Morphism A D) (generated : Generated P.paths A)
    (source : Source geometry entry motion) : Source geometry (reindex entry site) (reindexMotions entry site motion) where
  square square := SignatureNativeReindexedEndpointPathActions.compatible entry site motion
    (geometry.square.generatedMotion square generated) (source.square square)
  reverse X := SignatureNativeReindexedEndpointPathActions.reverses entry site motion
    (SignatureNativePrefixIdentityReversal.ofGenerated geometry.reversal generated X) (source.reverse X)
  marked := reindex_preserves entry site source.marked

def guardedComparison (source : Source geometry entry motion) (rule : Rule entry motion)
    (generated : Generated P.paths rule.input)
    (contracted : ∀ target : Model rule, ContractedFibres (entry.family target.old).family.projection) :
    SignatureNativeGuardedHeadResolution.Comparison rule :=
  ⟨geometry, fun square => geometry.square.generatedMotion square generated, source.square, source.output, contracted⟩

end Source

section Constant

variable (geometry : Geometry P) {K : Context.{u}} (family : Fibrant.{u+1,u} K)

/-- A fixed external family uses its actual constant whole path. Its
    fibre can have arbitrary nonempty or higher structure. -/
def fixedMotion : Motions (fixed (P := P.paths) family) where
  value _ := constant family.family.total
  projects _ := Map.equal_of_apply_eq fun point => (family.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint family.family.total false
  upper _ := constant_endpoint family.family.total true
  graph _ := rfl

theorem fixedSource : Source geometry (fixed (P := P.paths) family) (fixedMotion family) :=
  Source.cartesian geometry (show Generated P.paths (external P.paths family.family.total) from .fixed _)
    (fun _ _ => FamilyMap.identityLift family.family.projection)

/-- Evaluate a fixed external family at a generated actual arity. -/
theorem evaluatedFixed {A : Shape P.paths} (site : Morphism A (external P.paths K)) (generated : Generated P.paths A) :
    Source geometry (reindex (fixed family) site) (reindexMotions (fixed family) site (fixedMotion family)) :=
  (fixedSource geometry family).reindexAlong site generated

end Constant

section ReindexedContraction

variable {A K : Context.{u}} (family : Fibrant.{u+1,u} K) (site : Map A K)

private abbrev literal := family.family.projection.pullback site
private abbrev displayed := (family.reindex site).family
private abbrev pull := family.family.reindexLift site
private abbrev chart := family.family.reindexFamilyMap site

private def intoLiteral : Map (displayed family site).total (literal family site) where
  apply point := ⟨(point.1, (chart family site).value.apply point), (chart family site).over point⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chart family site).value.natural point sub))

private def nameLiteral : Map (literal family site) (displayed family site).total :=
  SignatureKaposiKovacsDisplayedExternal.liftMap (pull family site) (family.family.projection.pullbackProjection site)
    (family.family.projection.pullbackForget site) (fun point => point.property)

/-- Transfer the original uniform filler to the actual dependent
    reindexing, through the literal Cartesian lifting maps. -/
def reindexedUniform (uniform : UniformFillers (over := family.family.projection) Cofibrations.original) :
    UniformFillers (over := (displayed family site).projection) Cofibrations.original :=
  UniformFillers.retract (larger := family.family.projection.pullbackProjection site) {
    intoDomain := intoLiteral family site
    backDomain := nameLiteral family site
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare := fun _ => rfl
    backSquare := fun point => (pull family site).lift_parameter point.val.1 point.val.2 point.property
    domainCancel := fun point =>
      let original := (intoLiteral family site).apply point
      (pull family site).ext ((pull family site).lift_parameter _ _ original.property)
        ((pull family site).lift_value _ _ original.property)
    baseCancel := fun _ => rfl } (uniform.pullback site)

def reindexedContraction (contracted : ContractedFibres family.family.projection) :
    ContractedFibres (family.reindex site).family.projection :=
  (reindexedUniform family site (contracted.toUniformFillers family.kan)).contractedFibres

end ReindexedContraction

section FixedRule

variable (geometry : Geometry P) {A : Shape P.paths} {K : Context.{u}}
  (site : Morphism A (external P.paths K)) (generated : Generated P.paths A) (family : Fibrant.{u+1,u} K)
  (rule : Rule (reindex (fixed family) site) (reindexMotions (fixed family) site (fixedMotion family)))

/-- Compute the complete guarded comparison for a fixed external
    result with contracted fibres, independently of the input values. -/
def fixedComparison (input : Generated P.paths rule.input) (contracted : ContractedFibres family.family.projection) :
    SignatureNativeGuardedHeadResolution.Comparison rule :=
  (evaluatedFixed geometry family site generated).guardedComparison rule input
    (fun target => reindexedContraction family (site.map target.old) contracted)

end FixedRule

section Syntax

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} (geometry : Geometry P)

private theorem exactMotion_transport {S : Shape P.paths} {entry next : Endpoint S}
    (same : entry = next) (chosen : ExactPaths entry) : ofExact next (same ▸ chosen) = same ▸ ofExact entry chosen := by
  cases same
  rfl

/-- Fresh syntax reads the actual new declared family with the complete
    motion, reversal, and matching lift of that same universe step. -/
theorem fresh (host : Host.{u}) (site : Site P.paths scope) :
    Source (universeStep geometry site.generated) (freshUniverse host site).endpoint (freshMotions host site) := by
  let chosen : ExactPaths (freshEndpoint site) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let source : Source (universeStep geometry site.generated) (freshEndpoint site) (ofExact _ chosen) :=
    ⟨SignatureNativePrefixUniversePathSquareAction.declared_motion geometry.square site.generated,
      SignatureNativePrefixIdentityReversal.declared_reverses geometry.reversal site.generated, fun _ marked => marked.2⟩
  let align := (freshUniverse_endpoint host site).symm
  exact (congrArg (Source (universeStep geometry site.generated) (freshUniverse host site).endpoint)
    (exactMotion_transport (P := P.adjoinUniverse site.input) align chosen)).mpr (source.transport align)

variable {slot : Nat} (older : Meaning host site (.variable slot)) (motion : Motions older.endpoint)

private def inheritedEndpoint : Endpoint (freshSite site).input where
  family X := older.endpoint.family X.old
  change f := older.endpoint.change f.old
  map_id X := older.endpoint.map_id X.old
  map_comp f g := older.endpoint.map_comp f.old g.old

private def inheritedMotion : Motions (inheritedEndpoint older) :=
  ⟨fun f => motion.value f.old, fun f => motion.projects f.old, fun f => motion.lower f.old,
    fun f => motion.upper f.old, fun f => motion.graph f.old⟩

theorem retainUniverse (source : Source geometry older.endpoint motion) :
    Source (universeStep geometry site.generated) (SignatureNativePrefixCodeMeaningSubstitution.retainUniverse older).endpoint
      (retainedMotions older motion) :=
  (show Source (universeStep geometry site.generated) (inheritedEndpoint older) (inheritedMotion older motion) from
    ⟨fun square => source.square ⟨square.source.old, square.target.old, congrArg SignatureNativePrefixUniverseModels.Arrow.old square.commutes⟩,
      fun X => source.reverse X.old, fun f marked => source.marked f.old marked.1⟩).transport (retainUniverse_endpoint older).symm

variable {target : Scope.{u}} {prior : Site P.paths target} (sub : Substitution site prior)
  (body : Meaning host prior (.variable slot)) (weakens : ScopeWeakening target scope) (fits : weakens.map = sub.lexical)

theorem shift (motion : Motions body.endpoint) (source : Source geometry body.endpoint motion) :
    Source geometry (shiftVariable sub slot body weakens fits).endpoint (shiftedMotions sub body weakens fits motion) :=
  (source.reindexAlong sub.arity site.generated).transport (shiftVariable_endpoint sub slot body weakens fits).symm

variable {function argument written : RawTerm}

theorem positive (step : PositiveStep host site function argument written) (body : Meaning host step.binder written)
    (motion : Motions body.endpoint) (source : Source geometry body.endpoint motion) :
    Source geometry (step.interpret body).endpoint (step.motions body motion) :=
  (source.reindexAlong step.substitution.arity site.generated).transport
    ((step.body body).apply_endpoint step.operand step.picked step.index).symm

theorem decodedPositive (step : SignatureNativePrefixDecodedPositiveStep.Step host site function argument written)
    (body : Meaning host step.binder written) (motion : Motions body.endpoint) (source : Source geometry body.endpoint motion) :
    Source geometry (step.interpret body).endpoint (step.motions body motion) :=
  (source.reindexAlong step.substitution.arity site.generated).transport
    (along_endpoint body step.substitution (step.interpret body).checked (step.name body)).symm

end Syntax

section Recursive

variable (host : Host.{u})

/-- Recognize the syntax constructors whose actual motion is supported
    by the chosen prefix geometry. An opaque leaf supplies its own
    source; an external product supplies generation of its actual total. -/
inductive Recognized :
    ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
      (tree : CodeDerivation host site written), Geometry P → tree.LeafMotions → Prop where
  | known {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
      {meaning : Meaning host site written} {geometry : Geometry P} {motion : Motions meaning.endpoint} :
      Source geometry meaning.endpoint motion → Recognized (.known meaning) geometry motion
  | fresh {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (geometry : Geometry P) :
      Recognized (.fresh site) (universeStep geometry site.generated) PUnit.unit
  | retain {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {slot : Nat}
      {tree : CodeDerivation host site (.variable slot)} {geometry : Geometry P} {leaves : tree.LeafMotions} :
      Recognized tree geometry leaves → Recognized (.retainUniverse tree) (universeStep geometry site.generated) leaves
  | shift {P : Prefix B} {scope target : Scope.{u}} {site : Site P.paths scope} {prior : Site P.paths target}
      {slot : Nat} {tree : CodeDerivation host prior (.variable slot)} {geometry : Geometry P} {leaves : tree.LeafMotions}
      (sub : Substitution site prior) (weakens : ScopeWeakening target scope) (fits : weakens.map = sub.lexical) :
      Recognized tree geometry leaves → Recognized (.shift sub weakens fits tree) geometry leaves
  | positive {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {function argument written : RawTerm}
      (step : PositiveStep host site function argument written)
      {tree : CodeDerivation host step.binder written} {geometry : Geometry P} {leaves : tree.LeafMotions} :
      Recognized tree geometry leaves → Recognized (.positive step tree) geometry leaves
  | decodedPositive {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {function argument written : RawTerm}
      (step : SignatureNativePrefixDecodedPositiveStep.Step host site function argument written)
      {tree : CodeDerivation host step.binder written} {geometry : Geometry P} {leaves : tree.LeafMotions} :
      Recognized tree geometry leaves → Recognized (.decodedPositive step tree) geometry leaves
  | externalProduct {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm} {token : Nat}
      {domain : Fibrant.{u+1,u} scope.base} {tree : CodeDerivation host (site.externalBinder domain) written}
      {geometry : Geometry P} {leaves : tree.LeafMotions} (lookup : host.external.type scope.base token = some domain) :
      Generated P.paths (total (CodeDerivation.externalProduct lookup tree).evaluate.endpoint
        ((CodeDerivation.externalProduct lookup tree).motions leaves)) →
      Recognized tree geometry leaves → Recognized (.externalProduct lookup tree) geometry leaves

namespace Recognized

variable {host} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
  {tree : CodeDerivation host site written} {geometry : Geometry P} {leaves : tree.LeafMotions}

/-- Read the original recursive syntax without replacing its actual
    decoded families or choosing alternative complete motions. -/
theorem source (witness : Recognized host tree geometry leaves) : Source geometry tree.evaluate.endpoint (tree.motions leaves) := by
  induction witness with
  | known source => exact source
  | fresh site geometry => exact SignatureNativeCheckedEndpointGeometry.fresh geometry host site
  | retain _ ih => exact retainUniverse _ _ _ ih
  | shift sub weakens fits _ ih => exact SignatureNativeCheckedEndpointGeometry.shift _ sub _ weakens fits _ ih
  | positive step _ ih => exact SignatureNativeCheckedEndpointGeometry.positive _ step _ _ ih
  | decodedPositive step _ ih => exact SignatureNativeCheckedEndpointGeometry.decodedPositive _ step _ _ ih
  | externalProduct lookup generated _ ih =>
    exact Source.generated _ generated (SignatureNativeCheckedEndpointMatchingUniform.product_preserves lookup _ ih.marked)

end Recognized
end Recursive

end
end NatCubical.Glue.Sections.SignatureNativeCheckedEndpointGeometry
