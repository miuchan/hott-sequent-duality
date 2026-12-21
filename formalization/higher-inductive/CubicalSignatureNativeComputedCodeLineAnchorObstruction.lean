import CubicalSignatureNativeDiscreteCodeLineObstruction
import CubicalSignatureNativePrefixComputedJCodeLine

namespace NatCubical.Glue.Sections.SignatureNativeComputedCodeLineAnchorObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Model Arrow category)
open SignatureNativePrefixCodeLinePairPath (includeEnd_eq)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixComputedJCodeLine (Computed ends header signature_checks)
open SignatureNativeCheckedTwoPointsFree (labels)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeDiscreteCodeLineObstruction (transportBit transportBit_natural turned turned_transport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureRankedSectionedRoofNerve (discrete)

universe u x y

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} {site : Site paths scope}
  {first last : Computed host site} (low : first.Read) (high : last.Read) (old : C.Obj)

/-- A whole line at a fixed earlier model, retaining the signed
    families evaluated by the two original computed expressions. -/
structure Line where
  family : Fibrant.{u+1,u} (Cylinder (site.input.space old))
  atEnd : ∀ side, family.reindex (endpointMap (site.input.space old) side) = (ends low high side).family old

def installed (X : Line low high old) : Model (ends low high) :=
  ⟨⟨old, X.family⟩, X.atEnd⟩

abbrev Move (X Y : Line low high old) :=
  {f : Arrow (installed low high old X) (installed low high old Y) // f.native.old = C.id old}

/-- The strict fibre over the original earlier model. Its arrows are
    exactly the checked code-line arrows over its identity. -/
def atAnchor : SortCategory where
  Obj := Line low high old
  Hom := Move low high old
  id X := ⟨Arrow.id (installed low high old X), rfl⟩
  thenDo f g := ⟨f.val.thenMap g.val,
    (congrArg (fun step => C.thenDo step g.val.native.old) f.property).trans
      ((congrArg (C.thenDo (C.id old)) g.property).trans (C.id_then _))⟩
  id_then f := Subtype.ext ((category (ends low high)).id_then f.val)
  then_id f := Subtype.ext ((category (ends low high)).then_id f.val)
  assoc f g h := Subtype.ext ((category (ends low high)).assoc f.val g.val h.val)

variable (chosen : ∀ side, (ends low high side).family old = labels (site.input.space old))

private abbrev fixed (site : Site paths scope) (old : C.Obj) :=
  SignatureNativeDiscreteCodeLineObstruction.ends paths (site.input.space old)

private def readLine (X : Line low high old) : Model (fixed site old) :=
  ⟨⟨old, X.family⟩, fun side => (X.atEnd side).trans (chosen side)⟩

private theorem readInclude (X : Line low high old) (side : Bool) :
    (readSame (chosen side)).thenMap ((installed low high old X).includeEnd side).value =
      ((readLine low high old chosen X).includeEnd side).value := by
  let face := endpointMap (site.input.space old) side
  have changed {K L : Fibrant.{u+1,u} (site.input.space old)} (first : X.family.reindex face = K) (last : K = L) :
      (readSame last).thenMap (X.family.family.realizedMap face
        (congrArg Fibrant.family first)).value =
      (X.family.family.realizedMap face (congrArg Fibrant.family (first.trans last))).value := by
    cases last
    rfl
  exact (congrArg (fun (f : Map ((ends low high side).family old).family.total X.family.family.total) =>
    (readSame (chosen side)).thenMap f) (congrArg FamilyMap.value (includeEnd_eq (installed low high old X) side))).trans
    ((changed (X.atEnd side) (chosen side)).trans
      (congrArg FamilyMap.value (includeEnd_eq (readLine low high old chosen X) side)).symm)

private def readMove {X Y : Line low high old} (f : Move low high old X Y) :
    Arrow (readLine low high old chosen X) (readLine low high old chosen Y) where
  native := ⟨f.val.native.old, ⟨f.val.native.value.value, fun p =>
    (f.val.native.value.over p).trans
      (congrArg (fun w => w.apply p.1) ((congrArg ((cylinder site.input).change) f.property).trans
        ((cylinder site.input).change_id old)))⟩⟩
  atEnd side := by
    have identity : ((ends low high side).change f.val.native.old).value =
        Map.identityMap ((ends low high side).family old).family.total :=
      (congrArg (fun f => ((ends low high side).change f).value) f.property).trans
        ((ends low high side).map_id old)
    change ((readLine low high old chosen X).includeEnd side).value.thenMap f.val.native.value.value =
      ((readLine low high old chosen Y).includeEnd side).value
    exact (congrArg (fun m => m.thenMap f.val.native.value.value) (readInclude low high old chosen X side).symm).trans
      ((congrArg (readSame (chosen side)).thenMap (f.val.atEnd side)).trans
        ((congrArg (fun m => (readSame (chosen side)).thenMap (m.thenMap ((installed low high old Y).includeEnd side).value))
          identity).trans (readInclude low high old chosen Y side)))

/-- The original computed endpoint equalities admit both whole transport
    choices at the same earlier model. -/
def model (twist : Bool) : Line low high old :=
  let line := turned (paths := paths) (A := site.input.space old) old twist
  ⟨line.family, fun side => (line.atEnd side).trans (chosen side).symm⟩

private def observe (point : (site.input.space old).At 0) : Functor (atAnchor low high old) (discrete Bool) where
  obj X := transportBit (readLine low high old chosen X) point
  map f := ⟨transportBit_natural (readMove low high old chosen f) point⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem read_model_bit (point : (site.input.space old).At 0) (twist : Bool) :
    (observe low high old chosen point).obj (model low high old chosen twist) = twist :=
  turned_transport (paths := paths) old twist point

include chosen in
/-- The actually written computed code identity checks. At an earlier
    model where its two computed displays are the discrete Boolean
    display, the strict fibre has no weak initial object after any marks. -/
theorem checked_no_weakly_initial (point : (site.input.space old).At 0)
    (mark : ∀ {X Y : Line low high old}, Move low high old X Y → Prop) :
    checkSignature host scope [.codeIdentity first.written last.written] =
      some (scope.bind (header low high).type) ∧
    (¬ ∃ source : Line low high old, ∀ target : Line low high old,
      Nonempty ((Localization.category (D := atAnchor low high old) mark).Hom source target)) := by
  refine ⟨signature_checks low high, ?_⟩
  rintro ⟨source, outgoing⟩
  obtain ⟨left⟩ := outgoing (model low high old chosen false)
  obtain ⟨right⟩ := outgoing (model low high old chosen true)
  let F := observe low high old chosen point
  let V := Localization.descend mark F (fun f _ =>
    ⟨⟨(F.map f).down.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
  have same := (V.map left).down.symm.trans (V.map right).down
  exact Bool.noConfusion ((read_model_bit low high old chosen point false).symm.trans
    (same.trans (read_model_bit low high old chosen point true)))

end
end NatCubical.Glue.Sections.SignatureNativeComputedCodeLineAnchorObstruction
