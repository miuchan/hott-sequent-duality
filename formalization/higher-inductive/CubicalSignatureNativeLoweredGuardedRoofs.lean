import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeLoweredGuardedRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Leaf Checked)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeGuardedCellModels (Rule Model Arrow category forget)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (rule : Rule P.carrier)

def CoveredAt (X : P.models.Obj) : Prop :=
  ∀ {d : Nat} (point : (rule.arity.space X).At d), (rule.arity.face X).Holds point

theorem covered_before {A X : P.models.Obj} (f : P.models.Hom A X) (covered : CoveredAt rule X) : CoveredAt rule A := by
  intro d point
  have active := covered ((rule.arity.change f).apply point)
  change ((rule.arity.face X).extent ((rule.arity.change f).apply point)).holds _ at active
  change ((rule.arity.face A).extent point).holds _
  rwa [rule.arity.face_change f point] at active

def field (X : P.models.Obj) (covered : CoveredAt rule X) : Model rule where
  old := X
  value := ⟨fun point => (rule.boundary X).apply ⟨point, covered point⟩,
    fun point sub => (rule.boundary X).natural ⟨point, covered point⟩ sub⟩
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨point, covered point⟩) (rule.boundary_over X)
  onBoundary := Map.equal_of_apply_eq fun _ => rfl

private def arrow {X Y : Model rule} (f : P.models.Hom X.old Y.old) (covered : CoveredAt rule X.old) : Arrow X Y where
  old := f
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let guarded : (SignatureNativeGuardedCellFilling.faceContext (rule.arity.face X.old)).At d := ⟨point, covered point⟩
    have sourceRead := congrArg (fun map => map.apply guarded) X.onBoundary
    have boundaryRead := congrArg (fun map => map.apply guarded) (rule.boundary_natural f)
    have targetRead := congrArg (fun map => map.apply ((rule.arity.guardMap f).apply guarded)) Y.onBoundary
    exact (congrArg (P.carrier.map f).total.value.apply sourceRead).trans (boundaryRead.trans targetRead.symm)

private abbrev marks {X Y : Model rule} (f : Arrow X Y) := P.Marked f.old

variable {start : P.models.Obj} (covered : CoveredAt rule start) (target : Model rule)

private abbrev source := field rule start covered
private abbrev Before := Cocycle.category (D := P.models) P.Marked start target.old
private abbrev After := Cocycle.category (D := category rule) (marks rule) (source rule covered) target

def project : Functor (After rule covered target) (Before rule (start := start) target) :=
  SignatureGraphRoofPostcomparison.render (forget rule) (marks rule) P.Marked (fun _ marked => marked) _ target

private def restoreRoof (roof : (Before rule (start := start) target).Obj) : (After rule covered target).Obj :=
  let atApex : CoveredAt rule roof.apex := covered_before rule roof.left covered
  ⟨field rule roof.apex atApex, arrow rule roof.left atApex, arrow rule roof.right atApex, roof.cover⟩

def restore : Functor (Before rule (start := start) target) (After rule covered target) where
  obj := restoreRoof rule covered target
  map {first _} f := ⟨arrow rule f.value (covered_before rule first.left covered), Arrow.ext f.left, Arrow.ext f.right⟩
  map_id _ := Cocycle.Refinement.ext (D := category rule) (marks rule) (Arrow.ext rfl)
  map_comp _ _ := Cocycle.Refinement.ext (D := category rule) (marks rule) (Arrow.ext rfl)

def originalToRestored : Transformation (RoofNerves.Nerve.identity (After rule covered target))
    ((project rule covered target).comp (restore rule covered target)) where
  component roof := ⟨arrow rule (P.models.id roof.apex.old) (covered_before rule roof.left.old covered),
    Arrow.ext (P.models.id_then _), Arrow.ext (P.models.id_then _)⟩
  natural f := Cocycle.Refinement.ext (D := category rule) (marks rule)
    (Arrow.ext ((P.models.then_id f.value.old).trans (P.models.id_then _).symm))

private abbrev RoofModel (old : Prefix B) := SignatureNativeRawRoofInitiality.Model old

/-- A lowered carrier-valued field needs guard coverage only at the
    reached model. Each marked apex reads the exact original boundary. -/
def install (evaluate : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), Evaluation rule (P.paths f))
    (prior : RoofModel P) (covered : CoveredAt rule prior.object) : RoofModel (P.guard rule evaluate) where
  object := field rule prior.object covered
  outgoing target := (prior.outgoing target.old).retractAlong (project rule covered target) (restore rule covered target)
    (.reverse (.step (RoofNerves.Nerve.transformationHomotopy (originalToRestored rule covered target))))

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}
  {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

def LeafCoveredAt (X : P.models.Obj) : Leaf host P recipe site → Prop
  | .universe _ => True
  | .decoded _ values => CoveredAt values.guard.rule X
  | .identity _ _ => False
  | .namedIdentity _ _ => False

def installLeaf (leaf : Leaf host P recipe site) (prior : RoofModel P) (covered : LeafCoveredAt prior.object leaf) :
    RoofModel leaf.next := by
  cases leaf with
  | «universe» => exact (SignatureNativeRawRoofInitiality.sortStep _).apply prior
  | decoded _ values => exact install values.guard.rule values.guard.evaluation prior covered
  | identity _ _ => exact covered.elim
  | namedIdentity _ _ => exact covered.elim

/-- The higher model is on the actual lowerer's installed prefix,
    after all checked positive and external arguments were opened. -/
def loweredCovered (head : Checked (host := host) site written) (prior : RoofModel P)
    (covered : LeafCoveredAt prior.object head.result.leaf) : RoofModel (Head.lowered head).next :=
  installLeaf head.result.leaf prior covered

end
end NatCubical.Glue.Sections.SignatureNativeLoweredGuardedRoofs
