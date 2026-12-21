import CubicalSignatureNativePrefixTestArities
import CubicalSignatureNativePrefixArityMonomorphisms
import CubicalSignatureNativeArityMotionTables

namespace NatCubical.Glue.Sections.SignatureNativePrefixSliceTestHomotopies

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTestArities (Tests DisplayFibration)
open SignatureNativeArityMotionTables (Tables parameter mapTables mapTables_id mapTables_comp
  motionTables motion_parameter motion_endpoint)
open SignatureNativePrefixArityMonomorphisms
open SignatureNativeGuardedCellFilling (support pullFace)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths endpoint constant)

universe u

noncomputable section

variable {A B Q : Context.{u}}

abbrev overMap {A B Q : Context.{u}} (first : Map A Q) (next : Map B Q) :=
  {map : Map A B // map.thenMap next = first}

/-- A genuine cubical homotopy inverse in the fixed presheaf slice.
    Both homotopies retain the entire stationary base coordinate. -/
structure Inverse (first : Map A Q) (next : Map B Q) (move : overMap first next) where
  back : overMap next first
  source : RelativeMapHomotopy first first
  target : RelativeMapHomotopy next next
  source_lower : (source.atEnd false).value = move.val.thenMap back.val
  source_upper : (source.atEnd true).value = Map.identityMap A
  target_lower : (target.atEnd false).value = back.val.thenMap move.val
  target_upper : (target.atEnd true).value = Map.identityMap B

/-- These are cylinder invariance, saturation and Whitehead for the
    ambient test model and its fixed slices. No table or guard law is
    included in these hypotheses. -/
structure Laws (test : Tests.{u}) where
  identity : ∀ (S : Context.{u}), test.weak (Map.identityMap S)
  sameCylinder : ∀ {S T K : Context.{u}} {p : Map S K} {q : Map T K} (hom : RelativeMapHomotopy p q),
    test.weak (hom.atEnd false).value ↔ test.weak (hom.atEnd true).value
  inverseWeak : ∀ {S T : Context.{u}} (f : Map S T) (g : Map T S),
    test.weak (f.thenMap g) → test.weak (g.thenMap f) → test.weak f
  sliceWhitehead : ∀ {S T K : Context.{u}} (p : Map S K) (q : Map T K) (f : overMap p q),
    test.relative p → test.relative q → test.weak f.val → Nonempty (Inverse p q f)

theorem inverse_weak {test : Tests.{u}} (laws : Laws test)
    {first : Map A Q} {next : Map B Q} {move : overMap first next} (inverse : Inverse first next move) :
    test.weak move.val := by
  have source := (laws.sameCylinder inverse.source).mpr (inverse.source_upper.symm ▸ laws.identity A)
  have target := (laws.sameCylinder inverse.target).mpr (inverse.target_upper.symm ▸ laws.identity B)
  exact laws.inverseWeak move.val inverse.back.val (inverse.source_lower ▸ source) (inverse.target_lower ▸ target)

section Homotopy

variable {first : Map A Q} {next : Map B Q} (hom : RelativeMapHomotopy first next)

private def whole : Map A (paths B) := ⟨hom.line, hom.natural⟩

private theorem whole_over : (whole hom).thenMap (applyPaths next) = first.thenMap (constant Q) :=
  Map.equal_of_apply_eq hom.lineAt

private theorem end_over (side : Bool) : (hom.atEnd side).value.thenMap next = first :=
  Map.equal_of_apply_eq (hom.atEnd side).over

variable {K : Context.{u}} (q : Map Q K)

/-- The actual dependent table motion is a relative cylinder homotopy
    over the fixed outer parameter, for arbitrary generalized slots. -/
def tableHomotopy : RelativeMapHomotopy (parameter (a := first) q) (parameter (a := next) q) where
  line := (motionTables q (whole hom) (whole_over hom)).apply
  lineAt := fun point => congrArg (fun value => value.apply point)
    (motion_parameter q (whole hom) (whole_over hom))
  natural := (motionTables q (whole hom) (whole_over hom)).natural

theorem tableHomotopy_end (side : Bool) :
    ((tableHomotopy hom q).atEnd side).value = mapTables q (hom.atEnd side).value (end_over hom side) :=
  motion_endpoint q (hom.atEnd side).value (end_over hom side) (whole hom) (whole_over hom) side rfl

section Base

variable {T : Context.{u}} (change : Map T Q)

def pullMap (move : overMap first next) : Map (first.pullback change) (next.pullback change) where
  apply point := ⟨(point.val.1, move.val.apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) move.property).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl (move.val.natural point.val.2 sub))

/-- The complete relative homotopy reindexes along any fixed slice base,
    without choosing a new path in either source or target. -/
def pullHomotopy : RelativeMapHomotopy (first.pullbackProjection change) (next.pullbackProjection change) where
  line point := ⟨(T.restrict point.val.1 CubeSub.weaken, hom.line point.val.2),
    (hom.lineAt point.val.2).trans
      ((congrArg (fun k => Q.restrict k CubeSub.weaken) point.property).trans
        (change.natural point.val.1 CubeSub.weaken))⟩
  lineAt _ := rfl
  natural point sub := Subtype.ext (Prod.ext (restrict_weaken_lift T point.val.1 sub) (hom.natural point.val.2 sub))

theorem pullHomotopy_end (side : Bool) :
    ((pullHomotopy hom change).atEnd side).value = pullMap change ⟨(hom.atEnd side).value, end_over hom side⟩ :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (restrict_weaken_close T point.val.1 side) rfl)

end Base

section Guard

variable (face : CofibrantParameterFace Cofibrations.original Q)

private abbrev faceA := support (pullFace face first)
private abbrev faceB := support (pullFace face next)

def guardMap (move : overMap first next) :
    Map (faceA (first := first) face).context (faceB (next := next) face).context :=
  FaceChange.restrict _ _ move.val (fun point stays =>
    (congrArg (fun site => face.Holds site)
      (congrArg (fun map : Map A Q => map.apply point) move.property)).mpr stays)

/-- A stationary-profile line between guarded maps is already a line in
    the original written guard. This keeps its actual signed equations. -/
def guardHomotopy :
    RelativeMapHomotopy ((FaceChange.forget (faceA (first := first) face)).thenMap first)
      ((FaceChange.forget (faceB (next := next) face)).thenMap next) where
  line point := ⟨hom.line point.val, by
    change face.Holds (next.apply (hom.line point.val))
    exact (congrArg (fun site => face.Holds site) (hom.lineAt point.val)).mpr
      (face.stable point.property CubeSub.weaken)⟩
  lineAt point := hom.lineAt point.val
  natural point sub := Subtype.ext (hom.natural point.val sub)

theorem guardHomotopy_end (side : Bool) :
    ((guardHomotopy hom face).atEnd side).value = guardMap face ⟨(hom.atEnd side).value, end_over hom side⟩ :=
  rfl

end Guard
end Homotopy

section ForTests

variable {test : Tests.{u}} (laws : Laws test)
  {first : Map A Q} {next : Map B Q} (move : overMap first next)
  (firstFib : test.relative first) (nextFib : test.relative next) (weak : test.weak move.val)

include laws firstFib nextFib weak in
private theorem chosen : Nonempty (Inverse first next move) :=
  laws.sliceWhitehead first next move firstFib nextFib weak

variable {K : Context.{u}} (q : Map Q K)

include laws firstFib nextFib weak in
/-- Dependent tabulation preserves a test weak equivalence between
    fibrant objects of its actual fixed slice. The profile map itself
    need not be a relative fibration. -/
theorem table_weak : test.weak (mapTables q move.val move.property) := by
  obtain ⟨inverse⟩ := chosen laws move firstFib nextFib weak
  let seen : overMap (parameter (a := first) q) (parameter (a := next) q) :=
    ⟨mapTables q move.val move.property, rfl⟩
  let back : overMap (parameter (a := next) q) (parameter (a := first) q) :=
    ⟨mapTables q inverse.back.val inverse.back.property, rfl⟩
  apply inverse_weak laws (move := seen)
  refine ⟨back, tableHomotopy inverse.source q, tableHomotopy inverse.target q, ?_, ?_, ?_, ?_⟩
  · exact (tableHomotopy_end inverse.source q false).trans
      ((SignatureNativeArityMotionTables.maps_equal q inverse.source_lower).trans
        (mapTables_comp q move.val move.property inverse.back.val inverse.back.property
          ((congrArg move.val.thenMap inverse.back.property).trans move.property)))
  · exact (tableHomotopy_end inverse.source q true).trans
      ((SignatureNativeArityMotionTables.maps_equal q inverse.source_upper).trans (mapTables_id q))
  · exact (tableHomotopy_end inverse.target q false).trans
      ((SignatureNativeArityMotionTables.maps_equal q inverse.target_lower).trans
        (mapTables_comp q inverse.back.val inverse.back.property move.val move.property
          ((congrArg inverse.back.val.thenMap move.property).trans inverse.back.property)))
  · exact (tableHomotopy_end inverse.target q true).trans
      ((SignatureNativeArityMotionTables.maps_equal q inverse.target_upper).trans (mapTables_id q))

variable {T : Context.{u}} (change : Map T Q)

include laws firstFib nextFib weak in
theorem pull_weak : test.weak (pullMap change move) := by
  obtain ⟨inverse⟩ := chosen laws move firstFib nextFib weak
  let seen : overMap (first.pullbackProjection change) (next.pullbackProjection change) := ⟨pullMap change move, rfl⟩
  let back : overMap (next.pullbackProjection change) (first.pullbackProjection change) := ⟨pullMap change inverse.back, rfl⟩
  apply inverse_weak laws (move := seen)
  refine ⟨back, pullHomotopy inverse.source change, pullHomotopy inverse.target change, ?_, ?_, ?_, ?_⟩
  · exact (pullHomotopy_end inverse.source change false).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) inverse.source_lower)))
  · exact (pullHomotopy_end inverse.source change true).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) inverse.source_upper)))
  · exact (pullHomotopy_end inverse.target change false).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) inverse.target_lower)))
  · exact (pullHomotopy_end inverse.target change true).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) inverse.target_upper)))

variable (face : CofibrantParameterFace Cofibrations.original Q)

include laws firstFib nextFib weak in
/-- The original face restriction is homotopical on the same fixed
    slice: each inverse and whole homotopy restricts to that face. -/
theorem guard_weak : test.weak (guardMap face move) := by
  obtain ⟨inverse⟩ := chosen laws move firstFib nextFib weak
  let p := (FaceChange.forget (faceA (first := first) face)).thenMap first
  let q := (FaceChange.forget (faceB (next := next) face)).thenMap next
  let seen : overMap p q := ⟨guardMap face move, congrArg (FaceChange.forget (faceA (first := first) face)).thenMap move.property⟩
  let back : overMap q p := ⟨guardMap face inverse.back, congrArg (FaceChange.forget (faceB (next := next) face)).thenMap inverse.back.property⟩
  apply inverse_weak laws (move := seen)
  refine ⟨back, guardHomotopy inverse.source face, guardHomotopy inverse.target face, ?_, ?_, ?_, ?_⟩
  · exact (guardHomotopy_end inverse.source face false).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) inverse.source_lower))
  · exact (guardHomotopy_end inverse.source face true).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) inverse.source_upper))
  · exact (guardHomotopy_end inverse.target face false).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) inverse.target_lower))
  · exact (guardHomotopy_end inverse.target face true).trans
      (Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) inverse.target_upper))

end ForTests
section Arity

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixTables (tabulate)
open SignatureNativePrefixRuleCompilation (guardShape)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {test : Tests.{u}} (laws : Laws test) {X Y : C.Obj} (f : C.Hom X Y)

include laws in
/-- Discharge the table case of the actual generated arity rules. -/
theorem shape_table_weak (q : Map Q K) (coordinate : Morphism S (external P Q))
    (relative : DisplayFibration test coordinate) (weak : test.weak (S.change f)) :
    test.weak ((tabulate q coordinate).change f) :=
  table_weak laws ⟨S.change f, (coordinate.natural f).symm⟩ (relative X) (relative Y) weak q

include laws in
/-- Discharge the guard case at its written original fixed profile. -/
theorem shape_guard_weak (coordinate : Morphism S (external P K))
    (face : CofibrantParameterFace Cofibrations.original K)
    (relative : DisplayFibration test coordinate) (weak : test.weak (S.change f)) :
    test.weak ((guardShape S coordinate face).change f) :=
  guard_weak laws ⟨S.change f, (coordinate.natural f).symm⟩ (relative X) (relative Y) weak face

end Arity
end
end NatCubical.Glue.Sections.SignatureNativePrefixSliceTestHomotopies
