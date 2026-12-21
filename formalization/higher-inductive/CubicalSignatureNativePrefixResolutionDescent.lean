import CubicalSignatureNativePrefixSharedResolutions
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolutionDescent

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion guard_path_active)
open SignatureNativePrefixBoundarySystems (empty)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y z

noncomputable section

abbrev Guard (K : Context.{u}) := CofibrantParameterFace Cofibrations.original K

/-- The original union guard is covered at every generalized external probe. -/
structure Cover {K : Context.{u}} {I : Type z} (full : Guard K) (faces : I → Guard K) : Prop where
  visible : ∀ {d} (point : K.At d), full.Holds point ↔ ∃ i, (faces i).Holds point

section Geometry

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S D : Shape P} (parameter : Morphism S (external P K))
  {I : Type z} {full : Guard K} {faces : I → Guard K}

abbrev FaceShape (face : Guard K) := guardShape S parameter face

abbrev Seen (face : Guard K) (X : C.Obj) {d : Nat} (point : (S.space X).At d) :=
  face.Holds ((parameter.map X).apply point)

variable (cover : Cover full faces)

/-- A covered pair keeps the original point; only the proof of its guard changes. -/
def enter (i : I) : Morphism (FaceShape parameter (faces i)) (FaceShape parameter full) where
  map X := ⟨fun point => ⟨point.val, (cover.visible ((parameter.map X).apply point.val)).mpr ⟨i, point.property⟩⟩,
    fun _ _ => Subtype.ext rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  preserves _ := Map.equal_of_apply_eq fun _ => Subtype.ext rfl

theorem enter_inclusion (i : I) :
    (enter parameter cover i).thenMap (guardInclusion S parameter full) =
      guardInclusion S parameter (faces i) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

variable (localMaps : ∀ i, Morphism (FaceShape parameter (faces i)) D)

/-- Actual overlap equality concerns the same generalized input, so
    no new filler can be chosen when a second guard becomes active. -/
def Overlap : Prop :=
  ∀ (first next : I) (X : C.Obj) {d : Nat} (point : (S.space X).At d)
    (onFirst : Seen parameter (faces first) X point) (onNext : Seen parameter (faces next) X point),
    ((localMaps first).map X).apply ⟨point, onFirst⟩ = ((localMaps next).map X).apply ⟨point, onNext⟩

private def chosen (X : C.Obj) {d : Nat} (point : ((FaceShape parameter full).space X).At d) : I :=
  Classical.choose ((cover.visible ((parameter.map X).apply point.val)).mp point.property)

private theorem chosen_here (X : C.Obj) {d : Nat} (point : ((FaceShape parameter full).space X).At d) :
    Seen parameter (faces (chosen parameter cover X point)) X point.val :=
  Classical.choose_spec ((cover.visible ((parameter.map X).apply point.val)).mp point.property)

private def value (X : C.Obj) {d : Nat} (point : ((FaceShape parameter full).space X).At d) :
    (D.space X).At d :=
  (((localMaps (chosen parameter cover X point))).map X).apply ⟨point.val, chosen_here parameter cover X point⟩

variable (overlap : Overlap parameter localMaps)

include overlap in
private theorem value_reads (i : I) (X : C.Obj) {d : Nat} (point : ((FaceShape parameter full).space X).At d)
    (there : Seen parameter (faces i) X point.val) :
    value parameter cover localMaps X point = ((localMaps i).map X).apply ⟨point.val, there⟩ :=
  overlap (chosen parameter cover X point) i X point.val (chosen_here parameter cover X point) there

/-- Glue the compatible local maps into any evaluated shape. When a
    restriction or motion enters another face, the original face still
    supplies a reading and the overlap law determines the same value. -/
def glue : Morphism (FaceShape parameter full) D where
  map X := ⟨value parameter cover localMaps X, fun point sub => by
    let i := chosen parameter cover X point
    let cell : ((FaceShape parameter (faces i)).space X).At _ := ⟨point.val, chosen_here parameter cover X point⟩
    let restricted := ((FaceShape parameter (faces i)).space X).restrict cell sub
    exact (((localMaps i).map X).natural cell sub).trans
      (value_reads parameter cover localMaps overlap i X (((FaceShape parameter full).space X).restrict point sub)
        restricted.property).symm⟩
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let i := chosen parameter cover X point
    let cell : ((FaceShape parameter (faces i)).space X).At d := ⟨point.val, chosen_here parameter cover X point⟩
    let moved := ((FaceShape parameter (faces i)).change f).apply cell
    exact (congrArg (fun map => map.apply cell) ((localMaps i).natural f)).trans
      (value_reads parameter cover localMaps overlap i Y (((FaceShape parameter full).change f).apply point)
        moved.property).symm
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let i := chosen parameter cover (P f).apex point
    let cell : ((FaceShape parameter (faces i)).space (P f).apex).At d :=
      ⟨point.val, chosen_here parameter cover (P f).apex point⟩
    exact (congrArg (fun map => map.apply cell) ((localMaps i).preserves f)).trans
      (value_reads parameter cover localMaps overlap i Y (((FaceShape parameter full).motion f).apply point)
        (guard_path_active S parameter (faces i) f cell)).symm

theorem glue_reads (i : I) :
    (enter parameter cover i).thenMap (glue parameter cover localMaps overlap) = localMaps i :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    value_reads parameter cover localMaps overlap i X ((enter parameter cover i).map X |>.apply point) point.property)

/-- The local restrictions jointly detect equality of evaluated maps. -/
theorem ext {first next : Morphism (FaceShape parameter full) D}
    (reads : ∀ i, (enter parameter cover i).thenMap first = (enter parameter cover i).thenMap next) :
    first = next := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let i := chosen parameter cover X point
  let source : ((FaceShape parameter (faces i)).space X).At d := ⟨point.val, chosen_here parameter cover X point⟩
  exact congrArg (fun (map : Morphism (FaceShape parameter (faces i)) D) => (map.map X).apply source) (reads i)

end Geometry

section Finite

variable {K : Context.{u}}

def union : List (Guard K) → Guard K
  | [] => empty K
  | first :: rest => first.union (union rest)

private theorem union_seen (faces : List (Guard K)) {d : Nat} (point : K.At d) :
    (union faces).Holds point ↔ ∃ i : Fin faces.length, (faces.get i).Holds point := by
  induction faces with
  | nil =>
    exact ⟨fun seen => (Extent.empty_elim seen).elim, fun ⟨i, _⟩ => i.elim0⟩
  | cons head rest induction =>
    change (head.Holds point ∨ (union rest).Holds point) ↔ _
    constructor
    · rintro (first | tail)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, first⟩
      · obtain ⟨i, active⟩ := induction.mp tail
        exact ⟨i.succ, active⟩
    · rintro ⟨i, active⟩
      exact Fin.cases (motive := fun i => ((head :: rest).get i).Holds point →
        head.Holds point ∨ (union rest).Holds point)
        .inl (fun j visible => .inr (induction.mpr ⟨j, visible⟩)) i active

theorem finite (faces : List (Guard K)) : Cover (union faces) faces.get :=
  ⟨union_seen faces⟩

open SignatureNativePrefixSignedClockSystems (ClockCube Clause face boundary face_holds boundary_holds)

theorem signed (n : Nat) : Cover (boundary n : Guard (ClockCube.{u} n))
    (fun clause : Clause n => face clause.1 clause.2) where
  visible point := by
    rw [boundary_holds]
    constructor
    · rintro ⟨axis, side, read⟩
      exact ⟨(axis, side), (face_holds axis side point).mpr read⟩
    · rintro ⟨⟨axis, side⟩, found⟩
      exact ⟨axis, side, (face_holds axis side point).mp found⟩

end Finite

section IndexedResolutions

open SignatureNativePrefixSharedResolutions (Resolution combine projection projection_argument)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism)
open SignatureNativePrefixFillerArities (whole)

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K))
  {I : Type z} {full : Guard K} {faces : I → Guard K} (cover : Cover full faces)
  (inputs : List (Resolution S))

/-- Face-local choices are indexed by their retained occurrence, and
    every one is a lift of the same original argument. -/
structure LocalAssignment (i : I) where
  component : ∀ pos : Fin inputs.length, Morphism (FaceShape parameter (faces i)) (inputs.get pos).arity
  over : ∀ pos, (component pos).thenMap (inputs.get pos).toArgument = guardInclusion S parameter (faces i)

variable (localData : ∀ i, LocalAssignment parameter inputs (faces := faces) i)

/-- Either prove equality of the retained choices directly, or derive
    it by observing the complete payload of the same retained occurrence. -/
abbrev ComponentAgreement :=
  ∀ pos : Fin inputs.length, Overlap parameter (fun i => (localData i).component pos)

structure Payload (resolved : Resolution S) where
  shape : Shape P
  read : Morphism resolved.arity shape
  determines : ∀ X {d} {first next : (resolved.arity.space X).At d},
    (resolved.toArgument.map X).apply first = (resolved.toArgument.map X).apply next →
    (read.map X).apply first = (read.map X).apply next →
    first = next

namespace Payload

variable {V Q : Shape P} (over : Morphism V Q)
  (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
  (kan : ∀ X, Kan Cofibrations.original (over.map X))

/-- For an actual filler, the original argument and the entire line
    determine the stored choice. Equality of the upper face alone need
    not suffice. -/
def ofFiller : Payload (Resolution.ofFiller over cap trace starts kan) where
  shape := pathShape V
  read := whole over cap trace starts
  determines := by
    intro X d first next sameArgument sameLine
    exact Subtype.ext (Prod.ext sameArgument sameLine)

end Payload

/-- Corner equations of the actual retained payload suffice, because both
    local choices at that corner already lift the same original argument. -/
theorem agreement_of_payload
    (payload : ∀ pos : Fin inputs.length, Payload (inputs.get pos))
    (same : ∀ pos : Fin inputs.length,
      Overlap parameter (fun i => ((localData i).component pos).thenMap (payload pos).read)) :
    ComponentAgreement parameter inputs localData := by
  intro pos first next X d point onFirst onNext
  let packet := payload pos
  apply packet.determines X
  · have firstOver := congrArg (fun (map : Morphism (FaceShape parameter (faces first)) S) =>
      (map.map X).apply ⟨point, onFirst⟩) ((localData first).over pos)
    have nextOver := congrArg (fun (map : Morphism (FaceShape parameter (faces next)) S) =>
      (map.map X).apply ⟨point, onNext⟩) ((localData next).over pos)
    exact firstOver.trans nextOver.symm
  · exact same pos first next X point onFirst onNext

variable (agree : ComponentAgreement parameter inputs localData)

private def globalComponents (pos : Fin inputs.length) :
    Morphism (FaceShape parameter full) (inputs.get pos).arity :=
  glue parameter cover (fun i => (localData i).component pos) (agree pos)

private theorem globalComponents_over (pos : Fin inputs.length) :
    (globalComponents parameter cover inputs localData agree pos).thenMap (inputs.get pos).toArgument =
      guardInclusion S parameter full := by
  apply ext parameter cover
  intro i
  exact (congrArg (fun map => map.thenMap (inputs.get pos).toArgument)
    (glue_reads parameter cover (fun i => (localData i).component pos) (agree pos) i)).trans
      (((localData i).over pos).trans (enter_inclusion parameter cover i).symm)

/-- A single natural lift on the complete guard, with its exact
    occurrence-by-occurrence local reads. -/
structure GlobalAssignment where
  value : Morphism (FaceShape parameter full) (combine inputs).arity
  original : value.thenMap (combine inputs).toArgument = guardInclusion S parameter full
  reads : ∀ i (pos : Fin inputs.length),
    ((enter parameter cover i).thenMap value).thenMap (projection inputs pos) = (localData i).component pos

def assemble : GlobalAssignment parameter cover inputs localData :=
  let constructed := SignatureNativePrefixSharedResolutions.assemble (guardInclusion S parameter full)
    inputs (globalComponents parameter cover inputs localData agree) (globalComponents_over parameter cover inputs localData agree)
  ⟨constructed.value, constructed.argument, fun i pos =>
    (congrArg (enter parameter cover i).thenMap (constructed.reads pos)).trans
      (glue_reads parameter cover (fun i => (localData i).component pos) (agree pos) i)⟩

theorem GlobalAssignment.unique (first next : GlobalAssignment parameter cover inputs localData) :
    first.value = next.value := by
  apply SignatureNativePrefixSharedResolutions.ext inputs (first.original.trans next.original.symm)
  intro pos
  apply ext parameter cover
  intro i
  exact (first.reads i pos).trans (next.reads i pos).symm

/-- On a given face the global assignment is the original assembled
    local assignment, so it also agrees before reading any particular payload. -/
theorem GlobalAssignment.reads_full (global : GlobalAssignment parameter cover inputs localData) (i : I) :
    (enter parameter cover i).thenMap global.value =
      (SignatureNativePrefixSharedResolutions.assemble (guardInclusion S parameter (faces i))
        inputs (localData i).component (localData i).over).value := by
  let localAssembly := SignatureNativePrefixSharedResolutions.assemble (guardInclusion S parameter (faces i))
    inputs (localData i).component (localData i).over
  exact SignatureNativePrefixSharedResolutions.ext inputs
    ((congrArg (enter parameter cover i).thenMap global.original).trans
      ((enter_inclusion parameter cover i).trans localAssembly.argument.symm))
    (fun pos => (global.reads i pos).trans (localAssembly.reads pos).symm)

/-- Two face-local reads of the same globally retained payload agree
    without rerunning its defining operation on either face. -/
theorem agreement_of_retained
    (payload : ∀ pos : Fin inputs.length, Payload (inputs.get pos))
    (stored : ∀ pos : Fin inputs.length, Morphism S (payload pos).shape)
    (reads : ∀ i pos, ((localData i).component pos).thenMap (payload pos).read =
      (guardInclusion S parameter (faces i)).thenMap (stored pos)) :
    ComponentAgreement parameter inputs localData := by
  apply agreement_of_payload parameter inputs localData payload
  intro pos first next X d point onFirst onNext
  have firstRead := congrArg (fun (map : Morphism (FaceShape parameter (faces first)) (payload pos).shape) =>
    (map.map X).apply ⟨point, onFirst⟩) (reads first pos)
  have nextRead := congrArg (fun (map : Morphism (FaceShape parameter (faces next)) (payload pos).shape) =>
    (map.map X).apply ⟨point, onNext⟩) (reads next pos)
  exact firstRead.trans nextRead.symm

/-- A restriction may enter a new face; it must read that face's local
    value of the original retained occurrence, not a new choice. -/
theorem GlobalAssignment.reads_after_restriction (global : GlobalAssignment parameter cover inputs localData)
    (first next : I) (pos : Fin inputs.length) (X : C.Obj)
    {d e : Nat} (point : (S.space X).At d) (sub : CubeSub d e)
    (before : Seen parameter (faces first) X point)
    (after : Seen parameter (faces next) X ((S.space X).restrict point sub)) :
    ((inputs.get pos).arity.space X).restrict (((localData first).component pos).map X |>.apply ⟨point, before⟩) sub =
      (((localData next).component pos).map X).apply ⟨(S.space X).restrict point sub, after⟩ := by
  let picked := ((enter parameter cover first).map X).apply ⟨point, before⟩
  let combined := (global.value.thenMap (projection inputs pos)).map X
  have firstRead : combined.apply picked = (((localData first).component pos).map X).apply ⟨point, before⟩ :=
    congrArg (fun (map : Morphism (FaceShape parameter (faces first)) (inputs.get pos).arity) =>
      (map.map X).apply ⟨point, before⟩) (global.reads first pos)
  have nextRead : combined.apply (((FaceShape parameter full).space X).restrict picked sub) =
      (((localData next).component pos).map X).apply ⟨(S.space X).restrict point sub, after⟩ :=
    congrArg (fun (map : Morphism (FaceShape parameter (faces next)) (inputs.get pos).arity) =>
      (map.map X).apply ⟨(S.space X).restrict point sub, after⟩) (global.reads next pos)
  exact (congrArg (fun v => ((inputs.get pos).arity.space X).restrict v sub) firstRead.symm).trans
    ((combined.natural picked sub).trans nextRead)

section ExtendAtModel

open SignatureNativeGuardedCellFilling (pullFace inclusion extend extend_over extend_on_face)

variable {parameter cover inputs localData}
variable (global : GlobalAssignment parameter cover inputs localData) (X : C.Obj)

private theorem agrees_at :
    (global.value.map X).thenMap ((combine inputs).toArgument.map X) =
      (inclusion (pullFace full (parameter.map X))).thenMap (Map.identityMap (S.space X)) :=
  congrArg (fun (map : Morphism (FaceShape parameter full) S) => map.map X) global.original

/-- At each fixed model, the chosen uniform lifts extend the assembled
    boundary to a total cubically natural choice of every retained filler. -/
def GlobalAssignment.extendAt : Map (S.space X) ((combine inputs).arity.space X) :=
  extend (pullFace full (parameter.map X)) ((combine inputs).uniform X) (Map.identityMap (S.space X))
    (global.value.map X) (agrees_at global X)

theorem GlobalAssignment.extendAt_argument :
    (global.extendAt X).thenMap ((combine inputs).toArgument.map X) = Map.identityMap (S.space X) :=
  extend_over _ _ _ _ _

theorem GlobalAssignment.extendAt_face :
    (inclusion (pullFace full (parameter.map X))).thenMap (global.extendAt X) = global.value.map X :=
  extend_on_face _ _ _ _ _

end ExtendAtModel

end IndexedResolutions

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolutionDescent
