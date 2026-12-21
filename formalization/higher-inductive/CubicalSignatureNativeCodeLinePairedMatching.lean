import CubicalSignatureNativeCodeLineTableMatching
import CubicalSignatureBrownMultiMatching
import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureNativePrefixSigmaEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeCodeLinePairedMatching

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint)
open SignatureNativePrefixSigmaEndpoints (pack)
open SignatureNativeCodeLineTableMatching (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMultiMatching (product productMap uniformProduct)

universe u

noncomputable section

section Pairs

variable {A B : Context.{u}} {F : Bool → Fibrant.{u+1,u} A} {G : Bool → Fibrant.{u+1,u} B}
  {base : Map A B}
  (components : ∀ side, FamilyMap (F side).family.projection (G side).family.projection base)
  (arrow : FamilyMap (paired (F false) (F true)).family.projection
    (paired (G false) (G true)).family.projection base)

def component {C : Context.{u}} {K : Bool → Fibrant.{u+1,u} C} : (side : Bool) →
    Map (paired (K false) (K true)).family.total (K side).family.total
  | false => leftPoint
  | true => rightPoint

theorem component_over {C : Context.{u}} {K : Bool → Fibrant.{u+1,u} C}
    (side : Bool) {d : Nat} (point : (paired (K false) (K true)).family.total.At d) :
    ((component (K := K) side).apply point).1 = point.1 := by cases side <;> rfl

theorem pair_ext {C : Context.{u}} {K : Bool → Fibrant.{u+1,u} C} {d : Nat}
    {one next : (paired (K false) (K true)).family.total.At d}
    (left : (component (K := K) false).apply one = (component (K := K) false).apply next)
    (right : (component (K := K) true).apply one = (component (K := K) true).apply next) : one = next := by
  obtain ⟨index, oldLeft, oldRight⟩ := one
  obtain ⟨base, nextLeft, nextRight⟩ := next
  change (⟨index, oldLeft⟩ : (K false).family.total.At d) = ⟨base, nextLeft⟩ at left
  cases left
  change (⟨index, oldRight⟩ : (K true).family.total.At d) = ⟨index, nextRight⟩ at right
  have tail : oldRight = nextRight := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp right).2
  cases tail
  rfl

private abbrev Two := ULift.{u+1,0} Bool
private abbrev PairTarget := base.pullback (paired (G false) (G true)).family.projection
private abbrev PartTarget (side : Bool) := base.pullback (G side).family.projection

private def requested : Map (PairTarget (G := G) (base := base)) (product (fun side : Two => PartTarget (G := G) (base := base) side.down)) where
  apply point side := ⟨((component side.down).apply point.val.1, point.val.2), point.property.trans (component_over side.down point.val.1).symm⟩
  natural point sub := funext fun side => Subtype.ext (Prod.ext ((component side.down).natural point.val.1 sub) rfl)

private abbrev both := productMap fun side : Two => matching (components side.down)
private abbrev Pulled := (both components).pullback (requested (G := G) (base := base))

variable (parts : ∀ side {d : Nat} (point : (paired (F false) (F true)).family.total.At d),
  (component side).apply (arrow.value.apply point) = (components side).value.apply ((component side).apply point))

private def toPull : Map (paired (F false) (F true)).family.total (Pulled components) where
  apply point := ⟨((matching arrow).apply point, fun side => (component side.down).apply point),
    funext fun side => Subtype.ext (Prod.ext (parts side.down point).symm (component_over side.down point))⟩
  natural point sub := Subtype.ext (Prod.ext ((matching arrow).natural point sub)
    (funext fun side => (component side.down).natural point sub))

private def readPart (side : Bool) : Map (Pulled components) (F side).family.total :=
  ⟨fun point => point.val.2 (ULift.up side), fun _ _ => rfl⟩

private theorem basePart (side : Bool) {d : Nat} (point : (Pulled components).At d) :
    ((readPart components side).apply point).1 = point.val.1.val.2 :=
  congrArg (fun values => (values (ULift.up side)).val.2) point.property

private theorem partPair {d : Nat} (point : (Pulled components).At d) :
    ((readPart components true).apply point).1 = ((readPart components false).apply point).1 :=
  (basePart components true point).trans (basePart components false point).symm

private abbrev nestedLift := (F true).family.reindexLift (F false).family.projection

private def fromPull : Map (Pulled components) (paired (F false) (F true)).family.total :=
  (liftMap (nestedLift (F := F)) (readPart components false) (readPart components true) (partPair components)).thenMap
    (pack (F false) ((F true).reindex (F false).family.projection))

private theorem from_reads (side : Bool) {d : Nat} (point : (Pulled components).At d) :
    (component side).apply ((fromPull components).apply point) = (readPart components side).apply point := by
  cases side with
  | false => exact (nestedLift (F := F)).lift_parameter _ _ (partPair components point)
  | true => exact (nestedLift (F := F)).lift_value _ _ (partPair components point)

private theorem read_base {d : Nat} (point : (Pulled components).At d) :
    ((fromPull components).apply point).1 = point.val.1.val.2 :=
  (congrArg Sigma.fst (from_reads components false point)).trans (basePart components false point)

include parts in
private theorem read_target {d : Nat} (point : (Pulled components).At d) :
    arrow.value.apply ((fromPull components).apply point) = point.val.1.val.1 := by
  apply pair_ext (K := G)
  · exact (parts false _).trans ((congrArg (components false).value.apply (from_reads components false point)).trans
      (congrArg (fun values => (values (ULift.up false)).val.1) point.property))
  · exact (parts true _).trans ((congrArg (components true).value.apply (from_reads components true point)).trans
      (congrArg (fun values => (values (ULift.up true)).val.1) point.property))

/-- Relative uniform fillers for the two components yield uniform
    fillers for the actual common-parameter pair. -/
def pairUniform (fill : ∀ side, UniformFillers (over := matching (components side)) Cofibrations.original) :
    UniformFillers (over := matching arrow) Cofibrations.original :=
  UniformFillers.retract (larger := (both components).pullbackProjection (requested (G := G) (base := base))) {
    intoDomain := toPull components arrow parts
    backDomain := fromPull components
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Subtype.ext (Prod.ext (read_target components arrow parts point) (read_base components point))
    domainCancel point := pair_ext (from_reads components false ((toPull components arrow parts).apply point))
      (from_reads components true ((toPull components arrow parts).apply point))
    baseCancel _ := rfl } ((uniformProduct (fun side : Two => fill side.down)).pullback requested)

end Pairs

section Relabel

variable {A B U V U' V' : Context.{u}} {p : Map U A} {q : Map V B} {p' : Map U' A} {q' : Map V' B} {base : Map A B}
  (arrow : FamilyMap p q base) (other : FamilyMap p' q' base) (left : Iso U U') (right : Iso V V')
  (leftBase : left.forward.thenMap p' = p) (rightBase : right.forward.thenMap q' = q)

private def forwardMatch : Map (base.pullback q) (base.pullback q') where
  apply point := ⟨(right.forward.apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) rightBase).symm⟩
  natural point sub := Subtype.ext (Prod.ext (right.forward.natural point.val.1 sub) rfl)

private def backMatch : Map (base.pullback q') (base.pullback q) where
  apply point := ⟨(right.backward.apply point.val.1, point.val.2), point.property.trans
    ((congrArg q'.apply (right.forward_backward point.val.1)).symm.trans
      (congrArg (fun map => map.apply (right.backward.apply point.val.1)) rightBase))⟩
  natural point sub := Subtype.ext (Prod.ext (right.backward.natural point.val.1 sub) rfl)

/-- Transport uniform matching through the original family charts over
    the same older arrow. -/
def relabelUniform (agrees : arrow.value.thenMap right.forward = left.forward.thenMap other.value)
    (filled : UniformFillers (over := matching other) Cofibrations.original) :
    UniformFillers (over := matching arrow) Cofibrations.original :=
  UniformFillers.retract (larger := matching other) {
    intoDomain := left.forward
    backDomain := left.backward
    intoBase := forwardMatch right rightBase
    backBase := backMatch right rightBase
    intoSquare point := Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) agrees).symm
      (congrArg (fun map => map.apply point) leftBase))
    backSquare point := Subtype.ext (Prod.ext ((right.backward_forward (arrow.value.apply (left.backward.apply point))).symm.trans
      ((congrArg right.backward.apply (congrArg (fun map => map.apply (left.backward.apply point)) agrees)).trans
        (congrArg (fun p => right.backward.apply (other.value.apply p)) (left.forward_backward point))))
      ((congrArg (fun map => map.apply (left.backward.apply point)) leftBase).symm.trans
        (congrArg p'.apply (left.forward_backward point))))
    domainCancel := left.backward_forward
    baseCancel point := Subtype.ext (Prod.ext (right.backward_forward point.val.1) rfl) } filled

end Relabel

end
end NatCubical.Glue.Sections.SignatureNativeCodeLinePairedMatching
