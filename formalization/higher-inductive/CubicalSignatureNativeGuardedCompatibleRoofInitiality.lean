import CubicalSignatureNativeGuardedEndpointRoofLifting

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompatibleRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeGuardedEndpointRoofLifting (OldRoof FieldRoof RoofLifts projectRoofs)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedHomotopyZigzags (SimplicialZigzag)
open SignatureCocycleNerveInitiality (Contraction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}
  {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (source target : Model rule) (right : RoofLifts rule source target)

private abbrev Earlier := Cocycle.category (D := P.models) P.Marked source.old target.old
private abbrev Field := Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule)
  (fun {_ _} move => P.Marked move.old) source target

/-- After pulling the right field back, the only additional condition on a
    roof is equality of its actual output with the prescribed left field. -/
def Fits (roof : OldRoof rule source target) : Prop :=
  (right roof).value.thenMap (entry.change roof.left).value = (rule.input.change roof.left).thenMap source.value

def compatible : SortCategory where
  Obj := {roof : OldRoof rule source target // Fits source target right roof}
  Hom first next := (Earlier source target).Hom first.val next.val
  id X := (Earlier source target).id X.val
  thenDo first next := (Earlier source target).thenDo first next
  id_then := (Earlier source target).id_then
  then_id := (Earlier source target).then_id
  assoc := (Earlier source target).assoc

def includeEarlier : Functor (compatible source target right) (Earlier source target) where
  obj roof := roof.val
  map move := move
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev original (roof : FieldRoof rule source target) := (projectRoofs rule source target).obj roof

private def intoValue (roof : FieldRoof rule source target) :
    Arrow roof.apex ((right (original source target roof)).model rule) :=
  ⟨P.models.id roof.apex.old,
    (right (original source target roof)).factors _ roof.right (P.models.id_then _)⟩

private theorem into_reads (roof : FieldRoof rule source target) :
    roof.apex.value = (right (original source target roof)).value :=
  (congrArg roof.apex.value.thenMap (entry.map_id roof.apex.old)).symm.trans
    ((intoValue source target right roof).preserves.trans
      (congrArg (fun map => map.thenMap (right (original source target roof)).value)
        (rule.input.change_id roof.apex.old)))

theorem original_fits (roof : FieldRoof rule source target) :
    Fits source target right (original source target roof) := by
  change (right (original source target roof)).value.thenMap (entry.change roof.left.old).value =
    (rule.input.change roof.left.old).thenMap source.value
  exact (congrArg (fun map : Map (rule.input.space roof.apex.old) (entry.family roof.apex.old).family.total =>
    map.thenMap (entry.change roof.left.old).value)
    (into_reads source target right roof).symm).trans roof.left.preserves

/-- Keep the underlying earlier roof and its original refinement, retaining
    the necessary restriction as a proof on the object. -/
def project : Functor (Field source target) (compatible source target right) where
  obj roof := ⟨original source target roof, original_fits source target right roof⟩
  map move := (projectRoofs rule source target).map move
  map_id roof := (projectRoofs rule source target).map_id roof
  map_comp first next := (projectRoofs rule source target).map_comp first next

private def liftRoof (roof : (compatible source target right).Obj) : FieldRoof rule source target :=
  let lifted := right roof.val
  ⟨lifted.model rule, ⟨roof.val.left, roof.property⟩, ⟨roof.val.right, lifted.reads⟩, roof.val.cover⟩

/-- The fully faithful inclusion has underlying earlier roofs precisely
    those for which the restored right field also reads the left field. -/
def restore : Functor (compatible source target right) (Field source target) where
  obj := liftRoof source target right
  map {first next} f := ⟨⟨f.value, (right next.val).factors (source := (right first.val).model rule) f.value
    ⟨first.val.right, (right first.val).reads⟩ f.right⟩, Arrow.ext f.left, Arrow.ext f.right⟩
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => P.Marked move.old) (Arrow.ext rfl)
  map_comp _ _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => P.Marked move.old) (Arrow.ext rfl)

theorem restore_project : (restore source target right).comp (project source target right) =
    Nerve.identity (compatible source target right) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- The two functors are inverse up to an explicit simplicial homotopy;
    its components are strict arrows over the old apex identity. -/
def originalToRestore : Transformation (Nerve.identity (Field source target))
    ((project source target right).comp (restore source target right)) where
  component roof := ⟨intoValue source target right roof, Arrow.ext (P.models.id_then _), Arrow.ext (P.models.id_then _)⟩
  natural f := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => P.Marked move.old)
    (Arrow.ext ((P.models.then_id f.value.old).trans (P.models.id_then _).symm))

def contraction (prior : Contraction (compatible source target right)) : Contraction (Field source target) :=
  prior.retractAlong (project source target right) (restore source target right)
    (.reverse (.step (Nerve.transformationHomotopy (originalToRestore source target right))))

/-- It suffices to normalize earlier roofs into compatible ones. The
    comparison is needed only on the compatible subcategory, so the
    normalizer need not preserve the literal earlier roofs. -/
def ofNormalization (prior : Contraction (Earlier source target))
    (normalize : Functor (Earlier source target) (compatible source target right))
    (back : SimplicialZigzag ((includeEarlier source target right).comp normalize)
      (Nerve.identity (compatible source target right))) : Contraction (Field source target) :=
  contraction source target right (prior.retractAlong (includeEarlier source target right) normalize back)

/-- Each target has its own compatible earlier roof category. A chosen
    normalization suffices, with no uniqueness of source fibres. -/
structure Normalization where
  choose : Functor (Earlier source target) (compatible source target right)
  comparison : SimplicialZigzag ((includeEarlier source target right).comp choose)
    (Nerve.identity (compatible source target right))

section Installed

variable (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (supported : P.Supported D) (matching : EndpointSupport P entry)
  (prior : SignatureNativeRawRoofInitiality.Model P) (centre : Model rule) (over : centre.old = prior.object)
  (lifts : ∀ output : Model rule, RoofLifts rule centre output)

/-- Lift higher initiality to the actual guarded prefix using the full
    compatible earlier roof criteria at its unchanged marked arrows. -/
def install (normalize : ∀ output, Normalization centre output (lifts output)) :
    SignatureNativeRawRoofInitiality.Model (adjoin rule names terminal supported matching) where
  object := centre
  outgoing output :=
    let earlier : Contraction (Cocycle.category (D := P.models) P.Marked centre.old output.old) :=
      over.symm ▸ prior.outgoing output.old
    ofNormalization centre output (lifts output) earlier (normalize output).choose (normalize output).comparison

end Installed

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompatibleRoofInitiality
