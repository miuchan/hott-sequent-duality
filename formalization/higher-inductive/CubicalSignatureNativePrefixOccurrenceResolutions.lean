import CubicalSignatureNativePrefixResolutionDescent

namespace NatCubical.Glue.Sections.SignatureNativePrefixOccurrenceResolutions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixResolutionDescent (Guard Cover FaceShape Seen enter)
open SignatureNativePrefixSharedResolutions (Resolution combine projection projection_argument)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y k i

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  {Key : Type k} [BEq Key] [LawfulBEq Key]

/-- A table of validated origins and their interpreted resolutions. Each
    use of an origin addresses the same compiled resolution. -/
structure Table (S : Shape P) (Key : Type k) where
  uses : List Key
  resolve : ∀ key ∈ uses, Resolution S

namespace Table

variable (table : Table S Key)

abbrev keys := table.uses.eraseDups

def entries : List (Resolution S) :=
  table.keys.attach.map fun key => table.resolve key.val (List.mem_eraseDups.mp key.property)

private theorem key_exists {key : Key} (used : key ∈ table.uses) : table.keys.idxOf key < table.keys.length :=
  List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr used)

/-- The retained slot is computed from the origin in the deduplicated
    ordered table, independent of the face that requested the origin. -/
def slot {key : Key} (used : key ∈ table.uses) : Fin table.entries.length :=
  ⟨table.keys.idxOf key, by simpa only [entries, List.length_map, List.length_attach] using table.key_exists used⟩

theorem lookup {key : Key} (used : key ∈ table.uses) :
    table.entries.get (table.slot used) = table.resolve key used := by
  let d := table.keys.idxOf key
  let interpret := fun k : {k // k ∈ table.keys} => table.resolve k.val (List.mem_eraseDups.mp k.property)
  have onKeys : d < table.keys.length := table.key_exists used
  have onAttached : d < table.keys.attach.length := by simpa only [List.length_attach] using onKeys
  have onMap : d < (table.keys.attach.map interpret).length := by simpa only [List.length_map] using onAttached
  have named : table.keys[d] = key := List.getElem_idxOf onKeys
  have reads : (table.keys.attach.map interpret)[d]'onMap = interpret (table.keys.attach[d]'onAttached) :=
    List.getElem_map interpret
  have derived : table.keys.attach[d]'onAttached = ⟨key, List.mem_eraseDups.mpr used⟩ :=
    (List.getElem_attach onAttached).trans (Subtype.ext named)
  exact (List.get_eq_getElem (l := table.entries) (i := table.slot used)).trans (reads.trans (congrArg interpret derived))

private def move {T : Shape P} {before next : Resolution S} (same : before = next)
    (named : Morphism T before.arity) : Morphism T next.arity :=
  same ▸ named

private theorem move_over {T : Shape P} {before next : Resolution S} (same : before = next)
    (named : Morphism T before.arity) : (move same named).thenMap next.toArgument = named.thenMap before.toArgument := by
  cases same
  rfl

/-- Look up the whole resolved argument for one typed origin. -/
def select {key : Key} (used : key ∈ table.uses) :
    Morphism (combine table.entries).arity (table.resolve key used).arity :=
  move (table.lookup used) (projection table.entries (table.slot used))

theorem select_over {key : Key} (used : key ∈ table.uses) :
    (table.select used).thenMap (table.resolve key used).toArgument = (combine table.entries).toArgument :=
  (move_over (table.lookup used) (projection table.entries (table.slot used))).trans
    (projection_argument table.entries (table.slot used))

/-- The original occurrence list before repeated references are identified. -/
def expanded : List (Resolution S) := table.uses.attach.map fun key => table.resolve key.val key.property

def expandedKey (pos : Fin table.expanded.length) : {key // key ∈ table.uses} :=
  table.uses.attach.get ⟨pos.val, by simpa only [expanded, List.length_map] using pos.isLt⟩

omit [BEq Key] [LawfulBEq Key] in
theorem expanded_lookup (pos : Fin table.expanded.length) :
    table.expanded.get pos = table.resolve (table.expandedKey pos).val (table.expandedKey pos).property := by
  let interpret := fun k : {k // k ∈ table.uses} => table.resolve k.val k.property
  have atMap : pos.val < (table.uses.attach.map interpret).length := pos.isLt
  have atKeys : pos.val < table.uses.attach.length := by simpa only [List.length_map] using atMap
  have reads : (table.uses.attach.map interpret)[pos.val]'atMap = interpret (table.uses.attach[pos.val]'atKeys) :=
    List.getElem_map interpret
  exact (List.get_eq_getElem (l := table.expanded) (i := pos)).trans reads

private def expandedRead (pos : Fin table.expanded.length) :
    Morphism (combine table.entries).arity (table.expanded.get pos).arity :=
  move (table.expanded_lookup pos).symm (table.select (table.expandedKey pos).property)

private theorem expanded_over (pos : Fin table.expanded.length) :
    (table.expandedRead pos).thenMap (table.expanded.get pos).toArgument = (combine table.entries).toArgument :=
  (move_over (table.expanded_lookup pos).symm (table.select (table.expandedKey pos).property)).trans
    (table.select_over (table.expandedKey pos).property)

private abbrev duplicates := SignatureNativePrefixSharedResolutions.assemble (combine table.entries).toArgument
  table.expanded table.expandedRead table.expanded_over

/-- Replay a stored resolution at every original use. In particular this
    is an actual evaluated map over the common argument before localizing. -/
def duplicate : Morphism (combine table.entries).arity (combine table.expanded).arity := table.duplicates.value

theorem duplicate_over : table.duplicate.thenMap (combine table.expanded).toArgument = (combine table.entries).toArgument :=
  table.duplicates.argument

theorem duplicate_reads (pos : Fin table.expanded.length) :
    table.duplicate.thenMap (projection table.expanded pos) = table.expandedRead pos :=
  table.duplicates.reads pos

section FaceReads

variable {K : Context.{u}} {I : Type i} {full : Guard K} {faces : I → Guard K}
  (parameter : Morphism S (external P K)) (cover : Cover full faces)
  (assigned : Morphism (FaceShape parameter full) (combine table.entries).arity)
  {key : Key} (used : key ∈ table.uses)

/-- A face reads a whole stored resolution by restriction of the common
    assigned argument. It uses the same retained slot on every face. -/
def onFace (side : I) : Morphism (FaceShape parameter (faces side)) (table.resolve key used).arity :=
  (enter parameter cover side).thenMap (assigned.thenMap (table.select used))

theorem shared_corner (first next : I) (X : C.Obj) {d : Nat} (point : (S.space X).At d)
    (left : Seen parameter (faces first) X point) (right : Seen parameter (faces next) X point) :
    ((onFace table parameter cover assigned used first).map X).apply ⟨point, left⟩ =
      ((onFace table parameter cover assigned used next).map X).apply ⟨point, right⟩ := rfl

theorem shared_restriction (first next : I) (X : C.Obj) {d e : Nat} (point : (S.space X).At d)
    (sub : BoundSides.CubeSub d e) (left : Seen parameter (faces first) X point)
    (right : Seen parameter (faces next) X ((S.space X).restrict point sub)) :
    ((table.resolve key used).arity.space X).restrict
      (((onFace table parameter cover assigned used first).map X).apply ⟨point, left⟩) sub =
    ((onFace table parameter cover assigned used next).map X).apply
      ⟨(S.space X).restrict point sub, right⟩ :=
  ((onFace table parameter cover assigned used first).map X).natural ⟨point, left⟩ sub

end FaceReads

end Table

end
end NatCubical.Glue.Sections.SignatureNativePrefixOccurrenceResolutions
