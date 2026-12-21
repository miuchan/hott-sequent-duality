import CubicalSignatureNativePrefixFillerArities
import CubicalSignatureNativePrefixPathConnections

namespace NatCubical.Glue.Sections.SignatureNativePrefixFillerMotiveBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism pullback left right lift square)
open SignatureNativePrefixPathConnections (pair)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section Chosen

open SignatureNativePrefixFillerArities (fillers argument upper reversedFill)

variable {S V Q : Shape P} (over : Morphism V Q) (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false)) (X : C.Obj)

def selectedBox {d : Nat} (point : (S.space X).At d) : Box (over.map X) d :=
  Box.emptyLine ((trace.map X).apply point) ((cap.map X).apply point)
    (congrArg (fun (map : Morphism S Q) => (map.map X).apply point) starts)

private theorem selectedBox_pull {d e : Nat} (point : (S.space X).At d) (sub : CubeSub d e) :
    (selectedBox over cap trace starts X point).pull sub =
      selectedBox over cap trace starts X ((S.space X).restrict point sub) := by
  apply Box.ext_components
  · exact (trace.map X).natural point sub
  · exact Extent.formula_pull .bottom sub
  · exact (cap.map X).natural point sub
  · intro f next _ visible
    exact (Extent.empty_elim visible).elim

variable (kan : Kan Cofibrations.original (over.map X))

/-- At a fixed model the selected composition gives a section of the
    all-filler arity. This is natural under every cubical restriction. -/
def selected : Map (S.space X) ((fillers over cap trace starts).space X) where
  apply {d} point :=
    let box := selectedBox over cap trace starts X point
    ⟨(point, kan.cchmFilling.fill box (Extent.empty_allowed d)), Subtype.ext (Prod.ext
      (kan.cchmFilling.lower box (Extent.empty_allowed d)) (kan.cchmFilling.atParameter box (Extent.empty_allowed d)))⟩
  natural {d e} point sub :=
    let box := selectedBox over cap trace starts X point
    Subtype.ext (Prod.ext rfl ((kan.cchmFilling.natural box (Extent.empty_allowed d) sub).trans
      (kan.cchmFilling.fill_equal (selectedBox_pull over cap trace starts X point sub) _ (Extent.empty_allowed e))))

theorem selected_argument :
    (selected over cap trace starts X kan).thenMap ((argument over cap trace starts).map X) =
      Map.identityMap _ :=
  rfl

theorem selected_upper {d : Nat} (point : (S.space X).At d) :
    ((upper over cap trace starts).map X).apply ((selected over cap trace starts X kan).apply point) =
      kan.compose (selectedBox over cap trace starts X point) (Extent.empty_allowed d) :=
  kan.cchmFilling.upper (selectedBox over cap trace starts X point) (Extent.empty_allowed d)

end Chosen

section Motive

open SignatureNativePrefixFillerArities (fillers argument whole upper reversedFill lower request)

variable {S V Q W : Shape P} (over : Morphism V Q) (select : Morphism W Q)

abbrev pulled := pullback select over

abbrev projection := left select over

abbrev includeMotive := right select over

theorem pullback_square :
    (projection over select).thenMap select = (includeMotive over select).thenMap over :=
  Morphism.ext (funext fun X => square select over X)

variable (cap : Morphism S (pulled over select)) (trace : Morphism S (pathShape W))
  (starts : cap.thenMap (projection over select) = trace.thenMap (endpointMorphism W false))

abbrev ambientCap := cap.thenMap (includeMotive over select)

abbrev ambientTrace := trace.thenMap (pathMorphism select)

include starts in
theorem ambientStarts :
    (ambientCap over select cap).thenMap over = (ambientTrace select trace).thenMap (endpointMorphism Q false) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  have atCap := congrArg (fun (map : Morphism S W) => (map.map X).apply point) starts
  exact ((cap.map X).apply point).property.trans
    ((congrArg (select.map X).apply atCap).trans (((select.map X).natural ((trace.map X).apply point)
      (CubeSub.close false)).symm))

abbrev PulledFillers := fillers (projection over select) cap trace starts

abbrev AmbientFillers := fillers over (ambientCap over select cap) (ambientTrace select trace)
  (ambientStarts over select cap trace starts)

private abbrev pulledArgument := argument (projection over select) cap trace starts

private abbrev pulledWhole := whole (projection over select) cap trace starts

private abbrev ambientArgument := argument over (ambientCap over select cap) (ambientTrace select trace)
  (ambientStarts over select cap trace starts)

private abbrev ambientWhole := whole over (ambientCap over select cap) (ambientTrace select trace)
  (ambientStarts over select cap trace starts)

private theorem forward_matches (X : C.Obj) :
    ((pulledArgument over select cap trace starts).map X).thenMap
      ((request over (ambientCap over select cap) (ambientTrace select trace)
        (ambientStarts over select cap trace starts)).map X) =
    (((pulledWhole over select cap trace starts).thenMap (pathMorphism (includeMotive over select))).map X).thenMap
      ((lower over).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun member : ((pulled over select).space X).At d => member.val.2)
      (congrArg (fun item => item.val.1) point.property).symm
  · have baseRead : point.val.2.val.1 = (trace.map X).apply point.val.1 :=
      congrArg (fun item => item.val.2) point.property
    exact ((congrArg (select.map X).apply baseRead).symm).trans point.val.2.property.symm

/-- Forget only the pulled-back base lift. The original argument and the
    complete charted motive line stay unchanged. -/
def forward : Morphism (PulledFillers over select cap trace starts) (AmbientFillers over select cap trace starts) :=
  lift (request over (ambientCap over select cap) (ambientTrace select trace)
    (ambientStarts over select cap trace starts)) (lower over)
    (pulledArgument over select cap trace starts)
    ((pulledWhole over select cap trace starts).thenMap (pathMorphism (includeMotive over select)))
    (forward_matches over select cap trace starts)

private theorem reconstruct_agrees :
    ((ambientArgument over select cap trace starts).thenMap trace).thenMap (pathMorphism select) =
      (ambientWhole over select cap trace starts).thenMap (pathMorphism over) :=
  (SignatureNativePrefixFillerArities.whole_base over (ambientCap over select cap) (ambientTrace select trace)
    (ambientStarts over select cap trace starts)).symm

private def reconstructed : Morphism (AmbientFillers over select cap trace starts) (pathShape (pulled over select)) :=
  pair select over ((ambientArgument over select cap trace starts).thenMap trace)
    (ambientWhole over select cap trace starts) (reconstruct_agrees over select cap trace starts)

private theorem backward_matches (X : C.Obj) :
    ((ambientArgument over select cap trace starts).map X).thenMap
      ((request (projection over select) cap trace starts).map X) =
    ((reconstructed over select cap trace starts).map X).thenMap ((lower (projection over select)).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun (map : Morphism S W) => (map.map X).apply point.val.1) starts
    · exact (congrArg (fun item => item.val.1) point.property).symm
  · rfl

/-- Recover the complete pulled motive line from the original arity trace
    and its checked whole ambient filler. -/
def backward : Morphism (AmbientFillers over select cap trace starts) (PulledFillers over select cap trace starts) :=
  lift (request (projection over select) cap trace starts) (lower (projection over select))
    (ambientArgument over select cap trace starts) (reconstructed over select cap trace starts)
    (backward_matches over select cap trace starts)

theorem forward_backward :
    (forward over select cap trace starts).thenMap (backward over select cap trace starts) = Morphism.id _ := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    (congrArg (fun item => item.val.2) point.property).symm rfl)))

theorem backward_forward :
    (backward over select cap trace starts).thenMap (forward over select cap trace starts) = Morphism.id _ :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem reads_argument :
    (forward over select cap trace starts).thenMap (ambientArgument over select cap trace starts) =
      pulledArgument over select cap trace starts :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem reads_whole :
    (forward over select cap trace starts).thenMap (ambientWhole over select cap trace starts) =
      (pulledWhole over select cap trace starts).thenMap (pathMorphism (includeMotive over select)) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

/-- Bare Cartesian change retains the actual upper result; no assumption
    about arbitrary maps preserving a chosen filler is needed. -/
theorem reads_upper :
    (forward over select cap trace starts).thenMap
      (upper over (ambientCap over select cap) (ambientTrace select trace) (ambientStarts over select cap trace starts)) =
    (upper (projection over select) cap trace starts).thenMap (includeMotive over select) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem reads_reversed :
    (forward over select cap trace starts).thenMap
      (reversedFill over (ambientCap over select cap) (ambientTrace select trace) (ambientStarts over select cap trace starts)) =
    (reversedFill (projection over select) cap trace starts).thenMap (pathMorphism (includeMotive over select)) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

section ChosenReplay

variable (X : C.Obj) (kan : Kan Cofibrations.original (over.map X))

private abbrev intoAmbient := (over.map X).pullbackFamilyMap (select.map X)

private abbrev pulledKan : Kan Cofibrations.original ((projection over select).map X) :=
  kan.baseChange (select.map X)

private theorem projected_box {d : Nat} (point : (S.space X).At d) :
    (intoAmbient over select X).mapBox (selectedBox (projection over select) cap trace starts X point) =
      selectedBox over (ambientCap over select cap) (ambientTrace select trace)
        (ambientStarts over select cap trace starts) X point := by
  apply Box.ext_components
  · rfl
  · rfl
  · rfl
  · intro e sub _ visible
    exact (Extent.empty_elim visible).elim

/-- The section computed with the literally pulled-back Kan operation
    projects to the original selected full filler. -/
theorem selected_forward :
    (selected (projection over select) cap trace starts X (pulledKan over select X kan)).thenMap
        ((forward over select cap trace starts).map X) =
      selected over (ambientCap over select cap) (ambientTrace select trace)
        (ambientStarts over select cap trace starts) X kan := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext rfl ?_
  let box := selectedBox (projection over select) cap trace starts X point
  have preserved := FamilyMap.Preserves.filling (intoAmbient over select X)
    (((over.map X).pullbackLift (select.map X)).liftKan_preserves kan)
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)
  exact preserved.trans (kan.cchmFilling.fill_equal (projected_box over select cap trace starts X point)
    _ (Extent.empty_allowed d))

end ChosenReplay

end Motive

end
end NatCubical.Glue.Sections.SignatureNativePrefixFillerMotiveBaseChange
