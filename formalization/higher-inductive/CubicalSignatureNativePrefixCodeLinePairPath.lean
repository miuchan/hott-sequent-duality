import CubicalSignatureNativePrefixCodeLineLimits
import CubicalSignatureNativeCodeLinePathUniformity
import CubicalPresheafSigmaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPath

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativePrefixUniversePaths
  (apex apex_family sourceFamily readSource line lowerCap lowerCap_over lowerCap_reads lifted trajectory left)
open SignatureNativeCodeLinePathRestrictions (compare compare_trajectory compare_reindex_maps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

private theorem sigma_compare {A B : Context.{u}} (site : Map A B)
    (first : Fibrant.{u+1,u} B) (second : Fibrant.{u+1,u} first.family.total)
    (newFirst : Fibrant.{u+1,u} A) (newSecond : Fibrant.{u+1,u} newFirst.family.total)
    (names : first.reindex site = newFirst)
    (fibres : newSecond = second.reindex
      (first.family.realizedMap site (congrArg Fibrant.family names)).value) :
    (first.sigma second).reindex site = newFirst.sigma newSecond := by
  cases names
  exact (first.sigma_reindex second site).symm.trans (congrArg (first.reindex site).sigma fibres.symm)

private theorem sigma_reads {A B : Context.{u}} (site : Map A B)
    (first : Fibrant.{u+1,u} B) (second : Fibrant.{u+1,u} first.family.total)
    (newFirst : Fibrant.{u+1,u} A) (newSecond : Fibrant.{u+1,u} newFirst.family.total)
    (names : first.reindex site = newFirst)
    (fibres : newSecond = second.reindex
      (first.family.realizedMap site (congrArg Fibrant.family names)).value) :
    ((first.sigma second).family.realizedMap site
        (congrArg Fibrant.family (sigma_compare site first second newFirst newSecond names fibres))).value.thenMap
      (first.family.sigmaNested second.family).value =
    (newFirst.family.sigmaNested newSecond.family).value.thenMap
      (second.family.realizedMap (first.family.realizedMap site (congrArg Fibrant.family names)).value
        (congrArg Fibrant.family fibres.symm)).value := by
  cases names
  cases fibres
  apply Map.equal_of_apply_eq
  intro d point
  let original := (first.sigma second).family
  let aligned := congrArg Fibrant.family (sigma_compare site first second _ _ rfl rfl)
  let map := original.realizedMap site aligned
  have reads : map.value.apply point = (⟨site.apply point.1, point.2⟩ : original.total.At d) :=
    Sigma.ext (map.over point) (original.realizedMap_value site aligned point)
  exact congrArg (first.family.sigmaNested second.family).value.apply reads

private theorem realized_eq {A B : Context.{u}} (old : Displayed.{u+1,u} B)
    (site : Map A B) {actual : Displayed.{u+1,u} A} (same : old.reindex site = actual)
    (selected : FamilyMap actual.projection old.projection site)
    (observes : ∀ {d} (parameter : A.At d) (x : actual.fibre parameter) (y : (old.reindex site).fibre parameter),
      HEq x y → selected.value.apply ⟨parameter, x⟩ = (old.reindexFamilyMap site).value.apply ⟨parameter, y⟩) :
    old.realizedMap site same = selected := by
  cases same
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (observes point.1 point.2 point.2 HEq.rfl).symm

section Canonical

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (site : Morphism A D) {X Y : C.Obj} (f : C.Hom X Y)
  (first : Fibrant.{u+1,u} (D.space X)) (next : Fibrant.{u+1,u} (D.space Y))
  (upper : FamilyMap first.family.projection next.family.projection (D.change f))
  (lower : FamilyMap (first.reindex (site.map X)).family.projection (next.reindex (site.map Y)).family.projection (A.change f))

private abbrev high : Arrow (⟨X, first⟩ : SignatureNativePrefixUniverseModels.Model D) ⟨Y, next⟩ := ⟨f, upper⟩

private abbrev low :
    Arrow (⟨X, first.reindex (site.map X)⟩ : SignatureNativePrefixUniverseModels.Model A)
      ⟨Y, next.reindex (site.map Y)⟩ := ⟨f, lower⟩

private abbrev apexSite := site.map (P f).apex

private theorem family_agrees :
    (sourceFamily (high f first next upper)).reindex (apexSite site f) = sourceFamily (low site f first next lower) :=
  (first.reindex_compose (D.change (P f).left) (apexSite site f)).trans
    ((congrArg first.reindex (site.natural (P f).left)).trans
      (first.reindex_compose (site.map X) (A.change (P f).left)).symm)

private abbrev stageMap :=
  (sourceFamily (high f first next upper)).family.realizedMap (apexSite site f)
    (congrArg Fibrant.family (family_agrees site f first next upper lower))

private theorem source_agrees :
    (stageMap site f first next upper lower).value.thenMap (readSource (high f first next upper)) =
      (readSource (low site f first next lower)).thenMap (first.family.reindexFamilyMap (site.map X)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let along := stageMap site f first next upper lower
  let highRead := first.family.reindexFamilyMap (D.change (P f).left)
  let lowRead := (first.reindex (site.map X)).family.reindexFamilyMap (A.change (P f).left)
  let out := first.family.reindexFamilyMap (site.map X)
  apply Sigma.ext
  · exact (highRead.over (along.value.apply point)).trans
      ((congrArg (D.change (P f).left).apply (along.over point)).trans
        ((congrArg (fun name => name.apply point.1) (site.natural (P f).left)).trans
          ((out.over (lowRead.value.apply point)).trans
            (congrArg (site.map X).apply (lowRead.over point))).symm))
  · exact (sourceFamily (high f first next upper)).family.realizedMap_value (apexSite site f)
      (congrArg Fibrant.family (family_agrees site f first next upper lower)) point

private theorem whole_agrees {d : Nat} (point : (sourceFamily (low site f first next lower)).family.total.At d) :
    (site.map Y).apply ((line (low site f first next lower)).line point) =
      (line (high f first next upper)).line ((stageMap site f first next upper lower).value.apply point) :=
  (congrArg (fun map => map.apply point.1) (site.preserves f)).symm.trans
    (congrArg (D.motion f).apply ((stageMap site f first next upper lower).over point).symm)

variable (commutes : lower.value.thenMap (next.family.reindexFamilyMap (site.map Y)).value =
  (first.family.reindexFamilyMap (site.map X)).value.thenMap upper.value)

include commutes in
private theorem cap_agrees :
    ((lowerCap (low site f first next lower)).thenMap
        ((line (low site f first next lower)).endInclude (next.reindex (site.map Y)) false).value).thenMap
      (next.family.reindexFamilyMap (site.map Y)).value =
    (stageMap site f first next upper lower).value.thenMap
      ((lowerCap (high f first next upper)).thenMap ((line (high f first next upper)).endInclude next false).value) := by
  apply Map.equal_of_apply_eq
  intro d point
  let nextRead := (next.family.reindexFamilyMap (site.map Y)).value
  let before := readSource (low site f first next lower)
  have names : (readSource (high f first next upper)).apply ((stageMap site f first next upper lower).value.apply point) =
      (first.family.reindexFamilyMap (site.map X)).value.apply (before.apply point) :=
    congrArg (fun map => map.apply point) (source_agrees site f first next upper lower)
  exact (congrArg nextRead.apply (lowerCap_reads (low site f first next lower) point)).trans
    ((congrArg (fun map => map.apply (before.apply point)) commutes).trans
      ((congrArg upper.value.apply names.symm).trans
        (lowerCap_reads (high f first next upper) ((stageMap site f first next upper lower).value.apply point)).symm))

include commutes in
private theorem moves_agree :
    lifted (low site f first next lower) =
      (lifted (high f first next upper)).reindex (stageMap site f first next upper lower).value :=
  SignatureNativeCodeLinePathUniformity.reindex_model (line (high f first next upper)) next
    (lowerCap (high f first next upper)) (lowerCap_over (high f first next upper))
    (line (low site f first next lower)) (stageMap site f first next upper lower).value (site.map Y)
    (whole_agrees site f first next upper lower)
    (lowerCap (low site f first next lower)) (lowerCap_over (low site f first next lower))
    (cap_agrees site f first next upper lower commutes)

include commutes in
/-- Reindexing a whole universe mapping path along an evaluated arity
    map with compatible endpoint arrows retains its exact chosen Kan model. -/
theorem apex_reindex :
    (apex (high f first next upper)).family.reindex (apexSite site f) =
      (apex (low site f first next lower)).family :=
  sigma_compare (apexSite site f)
    (sourceFamily (high f first next upper)) (lifted (high f first next upper))
    (sourceFamily (low site f first next lower)) (lifted (low site f first next lower))
    (family_agrees site f first next upper lower) (moves_agree site f first next upper lower commutes)

private abbrev topProjection :=
  (apex (high f first next upper)).family.family.realizedMap (apexSite site f)
    (congrArg Fibrant.family (apex_reindex site f first next upper lower commutes))

private abbrev lowerProjection :=
  compare (line (high f first next upper)) (line (low site f first next lower))
    (stageMap site f first next upper lower).value (site.map Y) (whole_agrees site f first next upper lower)
    next (lowerCap (high f first next upper)) (lowerCap (low site f first next lower))
    (lowerCap_over (high f first next upper)) (lowerCap_over (low site f first next lower))
    (cap_agrees site f first next upper lower commutes)

private abbrev highNested :=
  ((sourceFamily (high f first next upper)).family.sigmaNested (lifted (high f first next upper)).family).value

private abbrev lowNested :=
  ((sourceFamily (low site f first next lower)).family.sigmaNested (lifted (low site f first next lower)).family).value

private theorem nested_reads :
    (topProjection site f first next upper lower commutes).value.thenMap (highNested f first next upper) =
      (lowNested site f first next lower).thenMap (lowerProjection site f first next upper lower commutes).value := by
  have selected := realized_eq (lifted (high f first next upper)).family (stageMap site f first next upper lower).value
    (congrArg Fibrant.family (moves_agree site f first next upper lower commutes).symm)
    (lowerProjection site f first next upper lower commutes)
    (compare_reindex_maps (line (high f first next upper)) (line (low site f first next lower))
      (stageMap site f first next upper lower).value (site.map Y) (whole_agrees site f first next upper lower)
      next (lowerCap (high f first next upper)) (lowerCap (low site f first next lower))
      (lowerCap_over (high f first next upper)) (lowerCap_over (low site f first next lower))
      (cap_agrees site f first next upper lower commutes))
  exact (sigma_reads (apexSite site f)
      (sourceFamily (high f first next upper)) (lifted (high f first next upper))
      (sourceFamily (low site f first next lower)) (lifted (low site f first next lower))
      (family_agrees site f first next upper lower) (moves_agree site f first next upper lower commutes)).trans
    (congrArg (fun map => (lowNested site f first next lower).thenMap map.value) selected)

theorem apex_reindex_trajectory :
    (topProjection site f first next upper lower commutes).value.thenMap (trajectory (high f first next upper)) =
      (trajectory (low site f first next lower)).thenMap (applyPaths (next.family.reindexFamilyMap (site.map Y)).value) :=
  (congrArg (fun map => map.thenMap
    (SignatureNativeMovingLowerPaths.trajectory (line (high f first next upper)) next (lowerCap (high f first next upper))))
    (nested_reads site f first next upper lower commutes)).trans
      (congrArg (lowNested site f first next lower).thenMap
        (compare_trajectory (line (high f first next upper)) (line (low site f first next lower))
          (stageMap site f first next upper lower).value (site.map Y) (whole_agrees site f first next upper lower)
          next (lowerCap (high f first next upper)) (lowerCap (low site f first next lower))
          (lowerCap_over (high f first next upper)) (lowerCap_over (low site f first next lower))
          (cap_agrees site f first next upper lower commutes)))

theorem apex_reindex_left :
    (topProjection site f first next upper lower commutes).value.thenMap (left (high f first next upper)).value.value =
      ((left (low site f first next lower)).value.value).thenMap (first.family.reindexFamilyMap (site.map X)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let layer := (lowNested site f first next lower).apply point
  let comparison := lowerProjection site f first next upper lower commutes
  have names := congrArg (fun map => map.apply point) (nested_reads site f first next upper lower commutes)
  exact (congrArg (fun value => (readSource (high f first next upper)).apply value.1) names).trans
    ((congrArg (readSource (high f first next upper)).apply (comparison.over layer)).trans
      (congrArg (fun map => map.apply layer.1) (source_agrees site f first next upper lower)))

end Canonical


section Selected

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (site : Morphism A D) {X Y : C.Obj} (f : C.Hom X Y)
  (first : Fibrant.{u+1,u} (D.space X)) (next : Fibrant.{u+1,u} (D.space Y))
  (upper : FamilyMap first.family.projection next.family.projection (D.change f))
  (firstEnd : Fibrant.{u+1,u} (A.space X)) (nextEnd : Fibrant.{u+1,u} (A.space Y))
  (firstEq : first.reindex (site.map X) = firstEnd) (nextEq : next.reindex (site.map Y) = nextEnd)
  (lower : FamilyMap firstEnd.family.projection nextEnd.family.projection (A.change f))

theorem apex_reindex_selected
    (commutes : lower.value.thenMap (next.family.realizedMap (site.map Y) (congrArg Fibrant.family nextEq)).value =
      (first.family.realizedMap (site.map X) (congrArg Fibrant.family firstEq)).value.thenMap upper.value) :
    (apex (high f first next upper)).family.reindex (site.map (P f).apex) =
      (apex (⟨f, lower⟩ : Arrow (⟨X, firstEnd⟩ : SignatureNativePrefixUniverseModels.Model A) ⟨Y, nextEnd⟩)).family := by
  cases firstEq
  cases nextEq
  exact apex_reindex site f first next upper lower commutes

private abbrev chosenLow : Arrow (⟨X, firstEnd⟩ : SignatureNativePrefixUniverseModels.Model A) ⟨Y, nextEnd⟩ :=
  ⟨f, lower⟩

variable (apexEq : (apex (high f first next upper)).family.reindex (site.map (P f).apex) =
  (apex (chosenLow f firstEnd nextEnd lower)).family)

private abbrev chosenProjection :=
  (apex (high f first next upper)).family.family.realizedMap (site.map (P f).apex) (congrArg Fibrant.family apexEq)

structure SelectedReads where
  whole : (chosenProjection site f first next upper firstEnd nextEnd lower apexEq).value.thenMap
      (trajectory (high f first next upper)) =
    (trajectory (chosenLow f firstEnd nextEnd lower)).thenMap
      (applyPaths (next.family.realizedMap (site.map Y) (congrArg Fibrant.family nextEq)).value)
  source : (chosenProjection site f first next upper firstEnd nextEnd lower apexEq).value.thenMap
      (left (high f first next upper)).value.value =
    (left (chosenLow f firstEnd nextEnd lower)).value.value.thenMap
      (first.family.realizedMap (site.map X) (congrArg Fibrant.family firstEq)).value

theorem selected_reads
    (commutes : lower.value.thenMap (next.family.realizedMap (site.map Y) (congrArg Fibrant.family nextEq)).value =
      (first.family.realizedMap (site.map X) (congrArg Fibrant.family firstEq)).value.thenMap upper.value) :
    SelectedReads site f first next upper firstEnd nextEnd firstEq nextEq lower apexEq := by
  cases firstEq
  cases nextEq
  exact ⟨apex_reindex_trajectory site f first next upper lower commutes, apex_reindex_left site f first next upper lower commutes⟩

end Selected

section Signed

open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixCylinders (signed)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y : Model ends} (f : SignatureNativePrefixCodeLineModels.Arrow X Y)

private theorem include_realized {A D : Context.{u}} (whole : Fibrant.{u+1,u} D) (clock : Map A D)
    (face : Fibrant.{u+1,u} A) (good : whole.reindex clock = face) :
    cast (congrArg (fun face => FamilyMap face.family.projection whole.family.projection clock) good)
        (whole.family.reindexFamilyMap clock) =
      whole.family.realizedMap clock (congrArg Fibrant.family good) := by
  cases good
  rfl

theorem includeEnd_eq (value : Model ends) (side : Bool) :
    value.includeEnd side =
      value.family.family.realizedMap ((signed S side).map value.old) (congrArg Fibrant.family (value.atEnd side)) :=
  include_realized value.family _ _ (value.atEnd side)

/-- The old arrow's actual signed endpoint map. -/
def endpointArrow (side : Bool) : Arrow ((ends side).asModel X.old) ((ends side).asModel Y.old) :=
  ⟨f.native.old, (ends side).change f.native.old⟩

private theorem signed_commutes (side : Bool) :
    ((ends side).change f.native.old).value.thenMap
      (Y.family.family.realizedMap ((signed S side).map Y.old) (congrArg Fibrant.family (Y.atEnd side))).value =
    (X.family.family.realizedMap ((signed S side).map X.old) (congrArg Fibrant.family (X.atEnd side))).value.thenMap
      f.native.value.value := by
  rw [← includeEnd_eq X side, ← includeEnd_eq Y side]
  exact (f.atEnd side).symm

/-- The whole line path restricts to the chosen mapping-path family
    of its actual signed endpoint arrow. -/
theorem apex_at_signed (side : Bool) :
    (apex f.native).family.reindex ((signed S side).map (P f.native.old).apex) =
      (apex (endpointArrow f side)).family :=
  apex_reindex_selected (signed S side) f.native.old X.family Y.family f.native.value
    ((ends side).family X.old) ((ends side).family Y.old) (X.atEnd side) (Y.atEnd side)
    ((ends side).change f.native.old) (signed_commutes f side)

/-- The actual signed inclusion into the full chosen mapping path. -/
def endpointProjection (side : Bool) :
    FamilyMap (apex (endpointArrow f side)).projection (apex f.native).projection
      ((signed S side).map (P f.native.old).apex) :=
  (apex f.native).family.family.realizedMap ((signed S side).map (P f.native.old).apex)
    (congrArg Fibrant.family (apex_at_signed f side))

private theorem actual_reads (side : Bool) :
    SelectedReads (signed S side) f.native.old X.family Y.family f.native.value
      ((ends side).family X.old) ((ends side).family Y.old) (X.atEnd side) (Y.atEnd side)
      ((ends side).change f.native.old) (apex_at_signed f side) :=
  selected_reads (signed S side) f.native.old X.family Y.family f.native.value
    ((ends side).family X.old) ((ends side).family Y.old) (X.atEnd side) (Y.atEnd side)
    ((ends side).change f.native.old) (apex_at_signed f side) (signed_commutes f side)

theorem signed_trajectory (side : Bool) :
    (endpointProjection f side).value.thenMap (trajectory f.native) =
      (trajectory (endpointArrow f side)).thenMap (applyPaths (Y.includeEnd side).value) := by
  rw [includeEnd_eq Y side]
  exact (actual_reads f side).whole

theorem signed_left (side : Bool) :
    (endpointProjection f side).value.thenMap (left f.native).value.value =
      (left (endpointArrow f side)).value.value.thenMap (X.includeEnd side).value := by
  rw [includeEnd_eq X side]
  exact (actual_reads f side).source

end Signed


section Pair

open SignatureNativePrefixCodeLineModels (Model pairArity secondArity pairEndpoints)
open SignatureNativePrefixCodeLineLimits (Prescribed installed SignedArrow)
open SignatureNativePrefixUniversePaths (right graph trajectory_upper trajectory_graph)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (S : Shape P) {X Y : Model (pairEndpoints S)} (f : SignatureNativePrefixCodeLineModels.Arrow X Y)

/-- The two prescribed endpoint models are literally the signed
    restrictions of the chosen whole-cylinder mapping path. -/
theorem pair_atEnd : Prescribed (pairEndpoints S) (apex f.native) := by
  intro side
  refine (apex_at_signed f side).trans ?_
  cases side <;> rfl

abbrev pair_apex := installed (pair_atEnd S f)

/-- The actual trajectory of either of the two earlier signed universes. -/
def pair_line (side : Bool) :
    Map ((pairEndpoints S side).family (apex f.native).old).family.total
      (paths ((pairEndpoints S side).family Y.old).family.total) := by
  cases side
  · exact trajectory (endpointArrow f false)
  · exact trajectory (endpointArrow f true)

theorem pair_lower : SignedArrow (pair_apex S f) X (left f.native) := by
  intro side
  rw [includeEnd_eq (pair_apex S f) side]
  cases side
  · exact signed_left f false
  · exact signed_left f true

theorem pair_whole (side : Bool) :
    (((pair_apex S f).includeEnd side).value).thenMap (trajectory f.native) =
      (pair_line S f side).thenMap (applyPaths (Y.includeEnd side).value) := by
  rw [includeEnd_eq (pair_apex S f) side]
  cases side
  · exact signed_trajectory f false
  · exact signed_trajectory f true

theorem pair_upper_read (side : Bool) :
    (pair_line S f side).thenMap (endpoint ((pairEndpoints S side).family Y.old).family.total true) =
      ((pairEndpoints S side).change (right f.native).old).value := by
  cases side
  · exact trajectory_upper (endpointArrow f false)
  · exact trajectory_upper (endpointArrow f true)

theorem pair_graph_read (side : Bool) :
    ((pairEndpoints S side).change (graph f.native).old).value.thenMap (pair_line S f side) =
      ((pairEndpoints S side).change f.native.old).value.thenMap
        (constant ((pairEndpoints S side).family Y.old).family.total) := by
  cases side
  · exact trajectory_graph (endpointArrow f false)
  · exact trajectory_graph (endpointArrow f true)

end Pair

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPath
