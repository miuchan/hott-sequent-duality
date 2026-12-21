import CubicalSignatureNativeDependentPathSquareMarks
import CubicalSignatureNativeDependentPathReversal
import CubicalSignatureUniformCancellation

namespace NatCubical.Glue.Sections.SignatureNativeDependentMatchingCancellation

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked)
open SignatureNativeDependentFibrations (Chosen mappingPathRight)
open SignatureNativeDependentMappingPaths (right)
open SignatureNativeDependentPathSquares (map map_right)
open SignatureNativeDependentPathSquareMarks (map_marked)
open SignatureNativeDependentPathReversal (upperMarked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Relative

variable {A B C X Y Z : Context.{u}} {a : Map A X} {b : Map B Y} {c : Map C Z} {f : Map X Y} {g : Map Y Z}
  (first : FamilyMap a b f) (next : FamilyMap b c g)

abbrev Target {A B X Y : Context.{u}} {a : Map A X} {b : Map B Y} {f : Map X Y} (_ : FamilyMap a b f) := f.pullback b

def matching {A B X Y : Context.{u}} {a : Map A X} {b : Map B Y} {f : Map X Y}
    (move : FamilyMap a b f) : Map A (Target move) where
  apply point := ⟨(move.value.apply point, a.apply point), (move.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (move.value.natural point sub) (a.natural point sub))

private abbrev Composite := Target (first.thenFamily next)

private def ask : Map (Composite first next) (Target next) where
  apply point := ⟨(point.val.1, f.apply point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl (f.natural point.val.2 sub))

private abbrev Lifted := (matching next).pullback (ask first next)

private def pack : Map (Target first) (Lifted first next) where
  apply point := ⟨(⟨(next.value.apply point.val.1, point.val.2),
      (congrArg g.apply point.property).trans (next.over point.val.1).symm⟩, point.val.1),
    Subtype.ext (Prod.ext rfl point.property.symm)⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (next.value.natural point.val.1 sub) rfl)) rfl)

private def unpack : Map (Lifted first next) (Target first) where
  apply point := ⟨(point.val.2, point.val.1.val.2), (congrArg (fun item => item.val.2) point.property).symm⟩
  natural _ _ := rfl

private abbrev push := (pack first next).thenMap ((matching next).pullbackProjection (ask first next))

private def pushUniform (after : UniformFillers (over := matching next) Cofibrations.original) :
    UniformFillers (over := push first next) Cofibrations.original :=
  UniformFillers.retract (larger := (matching next).pullbackProjection (ask first next)) {
    intoDomain := pack first next
    backDomain := unpack first next
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Subtype.ext (Prod.ext (congrArg (fun item => item.val.1) point.property) rfl)
    domainCancel _ := Subtype.ext rfl
    baseCancel _ := rfl } (after.pullback (ask first next))

/-- The original cancellation calculation for relative matching maps
    is the same calculation after the exact pullback identification. -/
def cancelMatching
    (composite : UniformFillers (over := matching (first.thenFamily next)) Cofibrations.original)
    (after : UniformFillers (over := matching next) Cofibrations.original)
    (fib : Kan Cofibrations.original (matching first)) :
    UniformFillers (over := matching first) Cofibrations.original :=
  SignatureUniformCancellation.cancel (matching first) (push first next) composite (pushUniform first next after) fib

end Relative

section Dependent

variable {K : Context.{u}} {X Y Z : Model K}

private def totalMap (f : Arrow X Y) : FamilyMap X.projection.value Y.projection.value f.index.value :=
  ⟨f.total.value, fun point => (f.commutes_at point).symm⟩

/-- The two original uniform tests cancel through an actual chosen
    fibration of native dependent sorts. -/
theorem cancelMarked (f : Arrow X Y) (g : Arrow Y Z)
    (composite : Marked (f.thenMap g)) (after : Marked g) (fib : Chosen f) : Marked f :=
  ⟨⟨SignatureUniformCancellation.cancel f.index.value g.index.value (Classical.choice composite.1) (Classical.choice after.1) fib.index⟩,
    ⟨cancelMatching (totalMap f) (totalMap g) (Classical.choice composite.2) (Classical.choice after.2) fib.matching⟩⟩

private abbrev native := SignatureNativeDependentSorts.category K

/-- Postcomposing the native square from a marked arrow into a target
    identity path shows its literal upper mapping-path evaluation is marked. -/
theorem rightMarkedOfMarked (f : Arrow X Y) (covered : Marked f) : Marked (right f) := by
  let square : f.thenMap (Arrow.id Y) = f.thenMap (Arrow.id Y) := rfl
  have first := map_marked f (Arrow.id Y) square covered (Marked.identity Y)
  have composed := Marked.thenMap (map f (Arrow.id Y) square) (right (Arrow.id Y)) first (upperMarked Y)
  exact ((map_right f (Arrow.id Y) square).trans ((native (K := K)).then_id (right f))) ▸ composed

/-- A strict refinement triangle whose two original left legs are
    marked gives an ambient marked upper path projection, even when
    the actual refinement itself is not marked. -/
theorem ambientRightMarked (f : Arrow X Y) (last : Arrow Y Z)
    (composite : Marked (f.thenMap last)) (covered : Marked last) : Marked (right f) := by
  let square : f.thenMap last = (Arrow.id X).thenMap (f.thenMap last) := ((native (K := K)).id_then _).symm
  let moved := map (Arrow.id X) last square
  have first := map_marked (Arrow.id X) last square (Marked.identity X) covered
  have composed := Marked.thenMap moved (right (f.thenMap last)) first (rightMarkedOfMarked (f.thenMap last) composite)
  exact cancelMarked (right f) last ((map_right (Arrow.id X) last square) ▸ composed) covered (mappingPathRight f)

end Dependent

end
end NatCubical.Glue.Sections.SignatureNativeDependentMatchingCancellation
