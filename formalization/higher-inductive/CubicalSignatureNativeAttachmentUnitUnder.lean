import CubicalSignatureMarkedComma
import CubicalSignatureNativeSmallAttachmentSplitEquivalence
import CubicalSignatureNativeLeftLiftHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentUnitUnder

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Arrow Marked category)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt Reads arrow markedFactor)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeLeftLiftHomotopy (connect)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity} {old : P.models.Obj}
  (X Y : DisplayAt attached old) (f : FamilyMap X.family.family.projection Y.family.family.projection (Map.identityMap _))
  (reads : Reads X Y f) (lifting : Lifts f.value)

include lifting in
private theorem hasRetraction : ∃ value : Map Y.family.family.total X.family.family.total,
    f.value.thenMap value = Map.identityMap _ ∧ value.thenMap X.family.family.projection = Y.family.family.projection :=
  lifting X.family.family.projection X.family.kan (Map.identityMap _) Y.family.family.projection
    (Map.equal_of_apply_eq f.over).symm

private abbrev chosen := Classical.choose (hasRetraction X Y f lifting)
private abbrev chosenReads := Classical.choose_spec (hasRetraction X Y f lifting)

def retraction : FamilyMap Y.family.family.projection X.family.family.projection (Map.identityMap _) :=
  ⟨chosen X Y f lifting, fun point => congrArg (fun map => map.apply point) (chosenReads X Y f lifting).2⟩

include reads in
private theorem retractionReads : Reads Y X (retraction X Y f lifting) :=
  (congrArg (fun map => map.thenMap (retraction X Y f lifting).value) reads.symm).trans
    (congrArg X.name.value.thenMap (chosenReads X Y f lifting).1)

private abbrev back := arrow Y X (retraction X Y f lifting) (retractionReads X Y f reads lifting)

theorem splits : (arrow X Y f reads).thenDo (back X Y f reads lifting) = Arrow.id X.model :=
  Arrow.ext (P.models.id_then _) (chosenReads X Y f lifting).1

private abbrev path := connect f.value ((retraction X Y f lifting).thenFamily f)
  (FamilyMap.identityFamily Y.family.family.projection)
  (congrArg (fun map => map.thenMap f.value) (chosenReads X Y f lifting).1) lifting Y.family.kan

def inverseFactor : Localization.MarkedFactor (C := category attached) (fun {_ _} f => Marked attached f) (back X Y f reads lifting) :=
  markedFactor Y X (retraction X Y f lifting) (retractionReads X Y f reads lifting) f (chosenReads X Y f lifting).1
    (path X Y f lifting).whole (path X Y f lifting).lower (path X Y f lifting).upper

variable {C : SortCategory.{v,w}} (observe : Functor (category attached) C) {seed : C.Obj}
  (origin : C.Hom seed (observe.obj X.model))

private abbrev start : MarkedComma.Object observe seed := ⟨X.model, origin⟩
private abbrev finish : MarkedComma.Object observe seed := ⟨Y.model, C.thenDo origin (observe.map (arrow X Y f reads))⟩

def unit : MarkedComma.Arrow (start X observe origin) (finish X Y f reads observe origin) := ⟨arrow X Y f reads, rfl⟩

private def underRetraction : MarkedComma.Arrow (finish X Y f reads observe origin) (start X observe origin) :=
  ⟨back X Y f reads lifting, (C.assoc _ _ _).trans
    ((congrArg (C.thenDo origin) ((observe.map_comp _ _).symm.trans
      ((congrArg observe.map (splits X Y f reads lifting)).trans (observe.map_id _)))).trans (C.then_id _))⟩

/-- A left-lifting unit with the same actual earlier model becomes
    invertible even under a whole prescribed incoming model map. -/
def invert : Inverse ((Localization.includeMaps (D := MarkedComma.category observe seed)
    (fun {_ _} f => Marked attached f.val)).map (unit X Y f reads observe origin)) := by
  let M := MarkedComma.category observe seed
  let marks := fun {X Y : M.Obj} (f : M.Hom X Y) => Marked attached f.val
  let Q := Localization.includeMaps marks
  let L := Localization.category marks
  let first := unit X Y f reads observe origin
  let next := underRetraction X Y f reads lifting observe origin
  let inverted := (MarkedComma.liftFactor observe seed (Marked attached) next (inverseFactor X Y f reads lifting)).inverse
  have split : L.thenDo (Q.map first) (Q.map next) = L.id _ :=
    (Q.map_comp first next).symm.trans ((congrArg Q.map (Subtype.ext (splits X Y f reads lifting))).trans (Q.map_id _))
  refine ⟨Q.map next, split, ?_⟩
  apply Inverse.cancel_right inverted
  exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map next)) split).trans ((L.then_id _).trans (L.id_then _).symm))

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentUnitUnder
