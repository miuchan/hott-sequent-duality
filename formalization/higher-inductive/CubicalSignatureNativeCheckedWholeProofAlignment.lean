import CubicalSignatureNativeMarkedJMethodComparison
import CubicalRussellPathInduction
import CubicalSignatureNativePathArityRealization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedWholeProofAlignment

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)
open SignatureIdentityCompiler (Binder Context)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open RoofLocalization (Functor)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap)
open SignatureNativeMarkedJMethodComparison (underMark underMark_end)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end)
open SignatureNativePathArityRealization (toPoint)
open SignatureNativeGuardedCellCorners (onePoint)

universe u x y

noncomputable section

section ProofFibre

variable {G : Context.{u}} (code : Map G russellUniverse.{u})

private abbrev lowerRequest := (endpoint onePoint.{u+1} false).pullback (toPoint russellUniverse.{u})
private abbrev lowerMap : Map (paths russellUniverse.{u}) lowerRequest.{u} :=
  relativeLower (toPoint russellUniverse.{u})

private def forgetPoint {d : Nat} (box : Box (toPoint russellUniverse.{u}) d) :
    Box Russell.universeProjection.{u} d :=
  ⟨(), box.extent, box.cap, box.side, rfl, fun _ _ => rfl, box.lower⟩

private def universeKan : Kan Cofibrations.original (toPoint russellUniverse.{u}) where
  compose box allowed := Russell.universeKan.compose (forgetPoint box) allowed
  atUpper _ _ := rfl
  natural box allowed sub := Russell.universeKan.natural (forgetPoint box) allowed sub
  full box allowed active := Russell.universeKan.full (forgetPoint box) allowed active

private def lowerNamed : Map G lowerRequest.{u} where
  apply p := ⟨(code.apply p, PUnit.unit), rfl⟩
  natural p sub := Subtype.ext (Prod.ext (code.natural p sub) rfl)

private abbrev LowerPullback := lowerMap.{u}.pullback (lowerNamed code)

private def lowerChart : Iso (Binder.codes code).scope (LowerPullback code) where
  forward := ⟨fun p => ⟨(p.parameter, p.path.2),
    Subtype.ext (Prod.ext (congrArg Sigma.snd p.starts) rfl)⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun p => PointedFamily.constantPath code p.val.1 p.val.2
    (congrArg (fun value => value.val.1) p.property),
    fun p sub => PointedFamily.constantPath_restrict code p.val.1 p.val.2
      (congrArg (fun value => value.val.1) p.property) sub⟩
  backward_forward p := PointedFamily.Based.equal rfl (Sigma.ext p.along.symm HEq.rfl)
  forward_backward _ := Subtype.ext rfl

/-- The original based-proof projection is a literal pullback of the
    uniform lower-end filling on Russell code paths. -/
def forgetUniform : UniformFillers (over := (Binder.codes code).forget) Cofibrations.original :=
  let chart := lowerChart code
  UniformFillers.retract (larger := lowerMap.{u}.pullbackProjection (lowerNamed code)) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel := chart.backward_forward
    baseCancel _ := rfl }
    ((relativeLowerUniform (toPoint russellUniverse.{u}) universeKan).pullback (lowerNamed code))

/-- Read the actual upper classifier of a based proof. Its lower
    classifier is already fixed by the previous argument. -/
def upper : Map (Binder.codes code).scope russellUniverse.{u} :=
  ⟨fun p => ((Binder.codes code).endpoint.apply p).2,
    fun p sub => congrArg Sigma.snd ((Binder.codes code).endpoint.natural p sub)⟩

end ProofFibre

section Alignment

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}} (previous : Map A G)
  (first last : Map A (Binder.codes code).scope)

/-- A whole comparison of the actual two proofs. Both their completed
    lexical argument and their upper named code are stationary.
    The lower named code is the declared start over that argument. -/
structure Alignment where
  line : RelativeMapHomotopy previous (Binder.codes code).forget
  fromProof : (line.atEnd false).value = first
  toProof : (line.atEnd true).value = last
  fixesUpper : ∀ {d} (point : A.At d),
    (upper code).apply (line.line point) =
      russellUniverse.restrict ((upper code).apply (first.apply point)) CubeSub.weaken

variable {previous first last} (witness : Alignment previous first last)

include witness in
theorem alignment_upper : first.thenMap (upper code) = last.thenMap (upper code) := by
  apply Map.equal_of_apply_eq
  intro d p
  have lastFace := congrArg (fun m => m.apply p) witness.toProof
  exact ((restrict_weaken_close russellUniverse ((upper code).apply (first.apply p)) true).symm.trans
    (congrArg (fun value => russellUniverse.restrict value (CubeSub.close true)) (witness.fixesUpper p)).symm).trans
      (((upper code).natural (witness.line.line p) (CubeSub.close true)).trans
        (congrArg (upper code).apply lastFace))

end Alignment

section Marked

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {X Y : Model S} (comparison : Arrow X Y)
  {A G : Context.{u}} {code : Map G russellUniverse.{u}}
  {previous : Map A G} {first last : Map A (Binder.codes code).scope}

/-- Two checked whole proofs represented in the same actual native
    endpoint display. The original matching request records a common
    source parameter and a common later whole-proof observation. -/
structure Observations where
  parameter : Map A (S.space X.old)
  firstProof : Map A X.total
  lastProof : Map A X.total
  firstOver : firstProof.thenMap X.projection = parameter
  lastOver : lastProof.thenMap X.projection = parameter
  shared : firstProof.thenMap comparison.value.value = lastProof.thenMap comparison.value.value
  read : Map X.total (Binder.codes code).scope
  previousRead : Map (S.space X.old) G
  read_previous : read.thenMap (Binder.codes code).forget = X.projection.thenMap previousRead
  previous_exact : parameter.thenMap previousRead = previous
  upperRead : Map (S.space X.old) russellUniverse.{u}
  read_upper : read.thenMap (upper code) = X.projection.thenMap upperRead
  first_exact : firstProof.thenMap read = first
  last_exact : lastProof.thenMap read = last

variable (mark : UniformFillers (over := matchingMap comparison) Cofibrations.original)
  (reads : Observations comparison (previous := previous) (first := first) (last := last))

private abbrev comparisonLine :=
  underMark comparison reads.parameter reads.firstProof reads.lastProof reads.firstOver reads.lastOver reads.shared mark

/-- Uniform lifting of the native marked matching comparison produces
    a whole proof alignment with both checked endpoints fixed. -/
def alignment : Alignment previous first last where
  line :=
    { line := fun p => reads.read.apply ((comparisonLine comparison mark reads).line p)
      lineAt p :=
        (congrArg (fun m => m.apply ((comparisonLine comparison mark reads).line p)) reads.read_previous).trans
          ((congrArg reads.previousRead.apply ((comparisonLine comparison mark reads).lineAt p)).trans
            ((reads.previousRead.natural (reads.parameter.apply p) CubeSub.weaken).symm.trans
              (congrArg (fun m => G.restrict (m.apply p) CubeSub.weaken) reads.previous_exact)))
      natural p sub := (reads.read.natural ((comparisonLine comparison mark reads).line p) sub.lift).trans
        (congrArg reads.read.apply ((comparisonLine comparison mark reads).natural p sub)) }
  fromProof := Map.equal_of_apply_eq fun p =>
    (reads.read.natural ((comparisonLine comparison mark reads).line p) (CubeSub.close false)).trans
      ((congrArg (fun (m : Map A X.total) => reads.read.apply (m.apply p))
        (underMark_end comparison reads.parameter reads.firstProof reads.lastProof reads.firstOver reads.lastOver reads.shared mark false)).trans
      (congrArg (fun m => m.apply p) reads.first_exact))
  toProof := Map.equal_of_apply_eq fun p =>
    (reads.read.natural ((comparisonLine comparison mark reads).line p) (CubeSub.close true)).trans
      ((congrArg (fun (m : Map A X.total) => reads.read.apply (m.apply p))
        (underMark_end comparison reads.parameter reads.firstProof reads.lastProof reads.firstOver reads.lastOver reads.shared mark true)).trans
      (congrArg (fun m => m.apply p) reads.last_exact))
  fixesUpper p :=
    (congrArg (fun m => m.apply ((comparisonLine comparison mark reads).line p)) reads.read_upper).trans
      ((congrArg reads.upperRead.apply ((comparisonLine comparison mark reads).lineAt p)).trans
        ((reads.upperRead.natural (reads.parameter.apply p) CubeSub.weaken).symm.trans
          (congrArg (fun code => russellUniverse.restrict code CubeSub.weaken)
            ((congrArg reads.upperRead.apply (congrArg (fun m => m.apply p) reads.firstOver)).symm.trans
              ((congrArg (fun m => m.apply (reads.firstProof.apply p)) reads.read_upper).symm.trans
                (congrArg (fun m => (upper code).apply (m.apply p)) reads.first_exact))))))

end Marked

end
end NatCubical.Glue.Sections.SignatureNativeCheckedWholeProofAlignment
