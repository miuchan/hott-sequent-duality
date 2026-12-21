import CubicalSignatureNativePrefixRawArityMonos
import CubicalSignatureNativePrefixGuardedRawTableRule

namespace NatCubical.Glue.Sections.SignatureNativeRawBoundaryExpressions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard includeGuard)
open SignatureNativePrefixRawArityMonos
  (Comparison variableArity vertical compose parameterArity productArity compatible table expectedTable tableParameter)
open SignatureNativePathInputExactness (verticalEndpoint verticalEndpoint_over)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeArityMotionTables (Tables mapTables mapTables_evaluate)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open DependentProduct (evaluate evaluate_eq evaluate_natural)

universe u

noncomputable section

variable {A : Context.{u}} {F G H : Endofunctor A}

def identity (F : Endofunctor A) : Comparison F F where
  value X := Move.id (F.obj X)
  natural _ := rfl

def thenMap (first : Comparison F G) (next : Comparison G H) : Comparison F H where
  value X := (first.value X).thenDo (next.value X)
  natural move := (congrArg (first.value _).thenDo (next.natural move)).trans
    (congrArg (fun arrow => arrow.thenDo (next.value _)) (first.natural move))

/-- Apply a typed raw boundary expression after another evaluated
    arity, retaining its original categorical comparison. -/
def under (inside : Endofunctor A) (map : Comparison F G) : Comparison (compose inside F) (compose inside G) where
  value X := map.value (inside.obj X)
  natural move := map.natural (inside.map move)

def withoutParameter (F : Endofunctor A) (K : Context.{u}) : Comparison (parameterArity F K) F where
  value _ := ⟨⟨fun point => point.1, fun _ _ => rfl⟩, rfl⟩
  natural _ := rfl

def coordinate {J : Type u} (parts : J → Endofunctor A) (j : J) : Comparison (productArity parts) (parts j) where
  value _ := ⟨⟨fun point => point.val.2 j, fun _ _ => rfl⟩,
    Map.equal_of_apply_eq fun point => point.property j⟩
  natural _ := rfl

def compatibleLeft (left : Comparison F H) (right : Comparison G H) : Comparison (compatible left right) F where
  value _ := ⟨⟨fun point => point.val.1, fun _ _ => rfl⟩, rfl⟩
  natural _ := rfl

def compatibleRight (left : Comparison F H) (right : Comparison G H) : Comparison (compatible left right) G where
  value X := ⟨⟨fun point => point.val.2, fun _ _ => rfl⟩, Map.equal_of_apply_eq fun point =>
    ((congrArg (fun map => map.apply point.val.2) (right.value X).property).symm.trans
      (congrArg (H.obj X).project.apply point.property)).trans
      (congrArg (fun map => map.apply point.val.1) (left.value X).property)⟩
  natural _ := rfl

/-- A signed endpoint is a raw operation on the entire stationary
    vertical line, before a choice of any Kan structure. -/
def endpoint (side : Bool) : Comparison (vertical (A := A)) (variableArity A) where
  value X := ⟨verticalEndpoint X.project side, verticalEndpoint_over X.project side⟩
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point => (move.val.natural point.val.2 (CubeSub.close side)).symm)

def fromGuard {K : Context.{u}} (parameter : Parameter F K) (face : CofibrantParameterFace Cofibrations.original K) :
    Comparison (guard F parameter face) F where
  value := includeGuard F parameter face
  natural _ := rfl

section Tables

variable {Q K : Context.{u}} (q : Map Q K) (body : Endofunctor A) (slots : Parameter body Q)
  (face : CofibrantParameterFace Cofibrations.original K) (select : Map (faceContext face) Q)
  (selected : select.thenMap q = inclusion face)

private abbrev arity := table q body slots
private abbrev tableGuard := guard (arity q body slots) (tableParameter q body slots) face

private def slot (X : Object A) : Map ((tableGuard q body slots face).obj X).total Q where
  apply point := select.apply ⟨point.val.val.1.2, point.property⟩
  natural point sub := select.natural ⟨point.val.val.1.2, point.property⟩ sub

include selected in
private theorem slot_at {X : Object A} {d : Nat} (point : ((tableGuard q body slots face).obj X).total.At d) :
    q.apply ((slot q body slots face select X).apply point) = point.val.val.2.1 :=
  (congrArg (fun map => map.apply ⟨point.val.val.1.2, point.property⟩) selected).trans
    (congrArg Sigma.fst point.val.property).symm

private def observes (X : Object A) : Map (body.obj X).total (Product A Q) :=
  ⟨fun point => ((body.obj X).project.apply point, (slots.map X).apply point),
    fun point sub => Prod.ext ((body.obj X).project.natural point sub) ((slots.map X).natural point sub)⟩

include selected in
/-- Read a checked external slot of any generated table body. Its exact
    requested result index follows from the original table equation. -/
def readSlot : Comparison (tableGuard q body slots face) body where
  value X := ⟨{
    apply point := evaluate point.val.val.2 ((slot q body slots face select X).apply point)
      (slot_at q body slots face select selected point)
    natural point sub := by
      let named := slot q body slots face select X
      let next := ((tableGuard q body slots face).obj X).total.restrict point sub
      have here : q.apply (Q.restrict (named.apply point) sub) =
          ((Tables q (slots.map X)).restrict point.val.val.2 sub).1 :=
        (congrArg q.apply (named.natural point sub)).trans (slot_at q body slots face select selected next)
      exact (evaluate_natural point.val.val.2 (named.apply point) (slot_at q body slots face select selected point) sub here).trans
        (evaluate_eq rfl (named.natural point sub) here (slot_at q body slots face select selected next)) },
    Map.equal_of_apply_eq fun point => by
      let picked := (slot q body slots face select X).apply point
      let observed := mapTables q (a := slots.map X) (b := snd A Q) (observes body slots X) (by rfl)
      have onExpected : q.apply picked = point.val.val.1.2 :=
        congrArg (fun map => map.apply ⟨point.val.val.1.2, point.property⟩) selected
      have same : observed.apply point.val.val.2 = (expectedTable q).apply point.val.val.1 := point.val.property
      have reads := (mapTables_evaluate q (a := slots.map X) (b := snd A Q) (observes body slots X) (by rfl) point.val.val.2 picked
        (slot_at q body slots face select selected point)).trans
        (evaluate_eq same rfl (slot_at q body slots face select selected point) onExpected)
      exact (congrArg Prod.fst reads).trans (A.identity point.val.val.1.1)⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point =>
    (mapTables_evaluate q (body.map f).val (slots.natural f) point.val.val.2
      ((slot q body slots face select _).apply point) (slot_at q body slots face select selected point)).symm)

end Tables

section OriginalTable

variable {Q K : Context.{u}} (q : Map Q K) (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selected : select.thenMap q = inclusion face)

/-- For the original compiled table recipe the typed slot read, followed
    by forgetting its slot name, is the actual raw constructor boundary. -/
theorem carrierSlot_replays (X : Object A) :
    (thenMap (readSlot q (parameterArity (variableArity A) Q)
      (SignatureNativePrefixRawArityMonos.parameter (variableArity A) Q) face select selected)
      (withoutParameter (variableArity A) Q)).value X =
        SignatureNativePrefixGuardedRawTableRule.boundary q face select selected X := rfl

end OriginalTable

end
end NatCubical.Glue.Sections.SignatureNativeRawBoundaryExpressions
