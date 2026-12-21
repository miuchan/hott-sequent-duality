import CubicalSignatureNativeGuardedHeadResolution
import CubicalSignatureNativeCodeProjectionUniform
import CubicalSignatureNativeGuardedEndpointRoofLifting

namespace NatCubical.Glue.Sections.SignatureNativeGuardedResultSynthesis

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeRawTapeCompiler (Represented Head)
open SignatureNativeGuardedHeadResolution (Comparison Checked)
open SignatureNativeRoofResolutionGeometry (Geometry guardStep)
open SignatureNativeGeneratedPathReversal (Reverses)
open SignatureNativeGuardedEndpointRoofLifting (CoveredAt boundaryModel)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves cartesian_preserves)
open SignatureNativeCodeProjectionUniform (Modelwise)
open SignatureNativePrefixExternalEndpointArguments (opened lower upper)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open DependentProduct (Section)
open SmallDisplayedProducts (encodeMap decodeMap decodeMap_encodeMap)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}

/-- The guarded comparison uses the original marked relative lifting
    test and the uniformity of the result projection at every model. -/
structure Result (entry : Endpoint D) : Prop where
  relative : Preserves (P := P) entry
  projection : Modelwise (P := P) entry

namespace Result

variable {entry : Endpoint D} (evidence : Result (P := P) entry)

def marked {X Y : P.models.Obj} (f : P.models.Hom X Y) (covered : P.Marked f) :
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original :=
  Classical.choice (evidence.relative f covered)

def contracted (X : P.models.Obj) : ContractedFibres (entry.family X).family.projection :=
  (Classical.choice (evidence.projection X)).contractedFibres

end Result

/-- Structural matching and projection derivations concern the same
    checked tree. This reads both tests in the actual installed result. -/
theorem ofTree {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}
    (tree : CodeDerivation host site code)
    (matching : SignatureNativeCheckedEndpointMatchingUniform.Certificate tree)
    (absolute : SignatureNativeCodeProjectionUniform.Certificate tree) :
    Result (P := P) tree.evaluate.endpoint :=
  ⟨SignatureNativeCheckedEndpointMatchingUniform.preserves tree matching,
    SignatureNativeCodeProjectionUniform.modelwise tree absolute⟩

/-- Literal uniqueness at an index applies to complete cubes of the
    displayed result, with no quotient or truncation test. -/
def Thin (entry : Endpoint D) : Prop :=
  ∀ X : P.models.Obj, ∀ {d : Nat}, Function.Injective (@(entry.family X).family.projection.apply d)

variable {entry : Endpoint D}

private def thinLift (uniform : Modelwise (P := P) entry) (thin : Thin (P := P) entry)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) : (entry.change f).Lift :=
  let chosen := (Classical.choice (uniform X)).contractedFibres
  { lift := fun point _ _ => chosen.centre.apply point
    lift_parameter := fun point _ _ => chosen.sectionAt point
    lift_value := fun point _ fits =>
      thin Y (((entry.change f).over (chosen.centre.apply point)).trans
        ((congrArg (D.change f).apply (chosen.sectionAt point)).trans fits.symm))
    ext := fun agrees _ => thin X agrees }

theorem ofThin (uniform : Modelwise (P := P) entry) (thin : Thin (P := P) entry) : Result (P := P) entry :=
  ⟨cartesian_preserves entry (fun f _ => thinLift uniform thin f), uniform⟩

section VacantProduct

private theorem table_thin {A : Context.{u}} (H : Displayed.{u+1,u} A) (E : Displayed.{u+1,u} H.total)
    (vacant : H.total.At 0 → False) {d : Nat} :
    Function.Injective (@(SmallDisplayedProducts.displayed H E).projection.apply d) := by
  intro first next same
  let encode := encodeMap H E
  let decode := decodeMap H E
  have thinWide {first next : (DependentProduct.displayed H.projection E.projection).total.At d}
      (named : first.1 = next.1) : first = next := by
    obtain ⟨base, first⟩ := first
    obtain ⟨after, next⟩ := next
    change base = after at named
    cases named
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro _ _ value _
    exact (SignatureNativeCodeVertexEmptiness.noCube_of_noVertex vacant value).elim
  have reads : encode.apply first = encode.apply next := thinWide same
  exact (decodeMap_encodeMap H E first).symm.trans
    ((congrArg decode.apply reads).trans (decodeMap_encodeMap H E next))

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm} {token : Nat}
  {domain : Fibrant.{u+1,u} scope.base}
  (lookup : host.external.type scope.base token = some domain) (body : Meaning host (opened site domain) code)
  (vacant : ∀ X : P.models.Obj, ((lower site domain).family X).family.total.At 0 → False)

include vacant in
theorem vacant_thin : Thin (P := P) (product lookup body).endpoint := by
  rw [product_endpoint]
  intro X d
  exact table_thin ((lower site domain).family X).family ((upper site domain body.endpoint).family X).family (vacant X)

include vacant in
/-- The typed vacant-domain constructor synthesizes both tests
    without a marked or absolute filler for its body. -/
theorem vacantProduct : Result (P := P) (product lookup body).endpoint :=
  ofThin (SignatureNativeCodeProjectionUniform.product_vacant lookup body vacant) (vacant_thin lookup body vacant)

end VacantProduct

section Heads

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}
  (head : Represented host site code)
  (evidence : Result (P := P) head.tree.evaluate.endpoint)
  (thin : Thin (P := P) head.tree.evaluate.endpoint)

/-- At a thin result the original boundary automatically agrees with
    the selected uniform name, at each indicated guard cube. -/
def field (X : P.models.Obj) : Model head.boundary.rule where
  old := X
  value := (head.boundary.rule.result.map X).thenMap (evidence.contracted X).centre
  over := Map.equal_of_apply_eq fun point => (evidence.contracted X).sectionAt ((head.boundary.rule.result.map X).apply point)
  onBoundary := Map.equal_of_apply_eq fun point =>
    thin X (((evidence.contracted X).sectionAt ((head.boundary.rule.result.map X).apply point.val)).trans
      (congrArg (fun name => (name.map X).apply point) head.boundary.rule.describes).symm)

variable (geometry : Geometry P)

include thin in
theorem resultSquare {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    (square : Square P f g) :
    Compatible f g square.target (geometry.square.map square) (total head.tree.evaluate.endpoint (head.tree.motions head.leaves)) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply thin V
  exact congrArg (fun map => map.apply point)
    (SignatureNativeGeneratedPathSquares.observe (projection head.tree.evaluate.endpoint (head.tree.motions head.leaves))
      (geometry.square.generatedMotion square site.generated))

/-- The original checked head, including its guarded name and supports,
    is supplied with the synthesized geometric comparison. -/
def comparison : Comparison head.boundary.rule where
  geometry := geometry
  input square := geometry.square.generatedMotion square site.generated
  resultSquare square := resultSquare head thin geometry square
  output f mark := evidence.marked f mark
  result target := evidence.contracted target.old

def checked (X : P.models.Obj) : Checked head.boundary.rule X :=
  SignatureNativeGuardedHeadResolution.represented head (field head evidence thin X) rfl
    (comparison head evidence thin geometry)

include thin in
/-- The same uniquely read result derives the whole reversal test
    for continued resolution geometry after this checked field. -/
theorem resultReverses (X : P.models.Obj) :
    Reverses (P.models.id X) (geometry.reversal.flip X) (total head.tree.evaluate.endpoint (head.tree.motions head.leaves)) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply thin X
  exact congrArg (fun map => map.apply point)
    (SignatureNativeGeneratedPathReversal.observe (projection head.tree.evaluate.endpoint (head.tree.motions head.leaves))
      (SignatureNativePrefixIdentityReversal.ofGenerated geometry.reversal site.generated X))

def geometryAfter : Geometry (Head.represented head).next :=
  guardStep geometry site.generated (resultSquare head thin geometry) (resultReverses head thin geometry)
    head.declaration.naming head.declaration.fibres (P.generated_supported site.generated) head.declaration.support

/-- A fully covered head can install its actual checked boundary
    instead of selecting values from the result contractions. The
    two structural tests still provide the comparison hypotheses. -/
def checkedCovered (X : P.models.Obj) (covered : CoveredAt head.boundary.rule X)
    (compatible : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
      (square : Square P f g), Compatible f g square.target (geometry.square.map square)
        (total head.tree.evaluate.endpoint (head.tree.motions head.leaves))) : Checked head.boundary.rule X :=
  SignatureNativeGuardedHeadResolution.represented head (boundaryModel head.boundary.rule X covered) rfl
    { geometry := geometry
      input square := geometry.square.generatedMotion square site.generated
      resultSquare := compatible
      output f mark := evidence.marked f mark
      result target := evidence.contracted target.old }

end Heads

end
end NatCubical.Glue.Sections.SignatureNativeGuardedResultSynthesis
