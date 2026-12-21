import CubicalSignatureBrownMappingPathFibration
import CubicalSignatureGuardedRoofComposition
import CubicalIdentityFibreExtension

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathDenominators

open BoundSides (CubeSub)
open BrownDenominators
open BrownMappingPaths
open BrownMappingPathFibration (mappingDiagram rightDiagram)

universe m

section HomotopyFibres

variable {A B : Presheaf.{m}} (arrow : Map A B)

private abbrev point : Presheaf.{m} :=
  ⟨fun _ => PUnit, fun _ _ => PUnit.unit, fun _ => rfl, fun _ _ _ => rfl, fun {_ _} _ {_ _} _ => rfl⟩

private def toPoint (A : Presheaf.{m}) : Map A (point.{m}) :=
  ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩

private def asFamily : FamilyMap (toPoint A) (toPoint B) (Map.identityMap (point.{m})) :=
  ⟨arrow,fun _ => rfl⟩

/-- CCHM's full homotopy fibre of the actual carrier map. The base
of this ordinary homotopy fibre is the terminal presheaf. -/
def fibreData : Data.{m,m} point (Face.full point) :=
  Data.fullFibreData (asFamily arrow)

abbrev mappingCarrier := (endpoint B false).pullback arrow

def finish := ((endpoint B false).pullbackForget arrow).thenMap (endpoint B true)

private def reverse {d : Nat} (line : B.At (d+1)) : B.At (d+1) :=
  B.restrict line (reverseLineSub d)

private def fromPoint {d : Nat} {base : B.At d} (value : Data.FibrePoint (data := fibreData arrow) base) :
    (mappingCarrier arrow).At d :=
  ⟨(value.piece, reverse value.path),
    (restrict_reverseLine_close B value.path false).trans value.upper⟩

private theorem fromPoint_over {d : Nat} {base : B.At d} (value : Data.FibrePoint (data := fibreData arrow) base) :
    (finish arrow).apply (fromPoint arrow value) = base :=
  (restrict_reverseLine_close B value.path true).trans value.lower

private def toPointFibre {d : Nat} {base : B.At d} (value : (mappingCarrier arrow).At d)
    (known : (finish arrow).apply value = base) : Data.FibrePoint (data := fibreData arrow) base :=
  ⟨value.val.1, reverse value.val.2, rfl,
    (restrict_reverseLine_close B value.val.2 false).trans known,
    (restrict_reverseLine_close B value.val.2 true).trans value.property⟩

section Boundaries

variable {d : Nat} {extent : Extent d} (base : B.At d)
    (given : Partial (mappingCarrier arrow) extent)
    (liesOver : CubeLifting.OnCube (finish arrow) base given)

private def asFibreBoundary : Data.FibreBoundary (data := fibreData arrow) base extent where
  piece := CubeLifting.mapPartial ((endpoint B false).pullbackProjection arrow) given
  path := {
    value := fun move active => reverse (given.value move active).val.2
    natural := fun move next active after =>
      (restrict_reverseLine_lift B (given.value move active).val.2 next).trans
        (congrArg reverse (congrArg (fun v => v.val.2) (given.natural move next active after)))
    congruent := fun same active after =>
      congrArg reverse (congrArg (fun v => v.val.2) (given.congruent same active after)) }
  pathAt _ _ := rfl
  lower move active := (restrict_reverseLine_close B (given.value move active).val.2 false).trans (liesOver move active)
  upper move active := (restrict_reverseLine_close B (given.value move active).val.2 true).trans
    (given.value move active).property

private theorem asFibreBoundary_pull {e : Nat} (sub : CubeSub d e)
    (reindexed : CubeLifting.OnCube (finish arrow) (B.restrict base sub) (given.pull sub)) :
    HEq ((asFibreBoundary arrow base given liesOver).pull sub)
      (asFibreBoundary arrow (B.restrict base sub) (given.pull sub) reindexed) :=
  Data.FibreBoundary.heq_fields rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

variable (original : Data.FibreBoundary (data := fibreData arrow) base extent)

private def asPartial : Partial (mappingCarrier arrow) extent where
  value sub active := ⟨(original.piece.value sub active, reverse (original.path.value sub active)),
    (restrict_reverseLine_close B (original.path.value sub active) false).trans (original.upper sub active)⟩
  natural sub next active after := Subtype.ext (Prod.ext
    (original.piece.natural sub next active after)
    ((restrict_reverseLine_lift B (original.path.value sub active) next).trans
      (congrArg reverse (original.path.natural sub next active after))))
  congruent same active after := Subtype.ext (Prod.ext (original.piece.congruent same active after)
    (congrArg reverse (original.path.congruent same active after)))

private theorem asPartial_over : CubeLifting.OnCube (finish arrow) base (asPartial arrow base original) :=
  fun sub active => (restrict_reverseLine_close B (original.path.value sub active) true).trans (original.lower sub active)

private theorem asPartial_pull {e : Nat} (sub : CubeSub d e) :
    (asPartial arrow base original).pull sub = asPartial arrow (B.restrict base sub) (original.pull sub) :=
  eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)

end Boundaries

/-- A homotopy fibre extension for an arrow gives uniform lifts for
the right endpoint of its actual mapping path. The prescribed pieces
and complete prescribed paths are both retained. -/
def rightUniform {cof : Cofibrations}
    (extension : Data.FibreExtension (data := fibreData arrow) (cof := cof)) :
    UniformFillers (over := finish arrow) cof where
  lifts extent allowed base boundary liesOver := by
    let request := asFibreBoundary arrow base boundary liesOver
    let chosen := extension.extend base extent True.intro allowed request
    refine ⟨fromPoint arrow chosen, fromPoint_over arrow chosen, ?_⟩
    intro e move visible
    apply Subtype.ext
    apply Prod.ext
    · exact extension.pieceBoundary base extent True.intro allowed request move visible
    · exact (restrict_reverseLine_lift B chosen.path move).trans
        ((congrArg reverse (extension.pathBoundary base extent True.intro allowed request move visible)).trans
          (restrict_reverseLine_twice B (boundary.value move visible).val.2))
  natural allowed base boundary liesOver sub reindexed := by
    let request := asFibreBoundary arrow base boundary liesOver
    let chosen := extension.extend base _ True.intro allowed request
    let changed := asFibreBoundary arrow (B.restrict base sub) (boundary.pull sub) reindexed
    let next := extension.extend (B.restrict base sub) _ True.intro (cof.pull allowed sub) changed
    have same := asFibreBoundary_pull arrow base boundary liesOver sub reindexed
    apply Subtype.ext
    apply Prod.ext
    · exact (extension.pieceNatural base _ True.intro allowed request sub True.intro).trans
        (extension.piece_congr rfl rfl same True.intro True.intro _ _)
    · change B.restrict (reverse chosen.path) sub.lift = reverse next.path
      exact (restrict_reverseLine_lift B chosen.path sub).trans
        (congrArg reverse ((extension.pathNatural base _ True.intro allowed request sub True.intro).trans
          (extension.path_congr rfl rfl same True.intro True.intro _ _)))

section ReadExtension

variable {cof : Cofibrations} (uniform : UniformFillers (over := finish arrow) cof)
  {d : Nat} {extent : Extent d} (base : B.At d) (allowed : cof.allows extent)
  (original : Data.FibreBoundary (data := fibreData arrow) base extent)

private def chosenEndpoint : CubeLifting.Fill (finish arrow) base (asPartial arrow base original) :=
  uniform.lifts extent allowed base (asPartial arrow base original) (asPartial_over arrow base original)

private def extractPoint : Data.FibrePoint (data := fibreData arrow) base :=
  toPointFibre arrow (chosenEndpoint arrow uniform base allowed original).value
    (chosenEndpoint arrow uniform base allowed original).over

private theorem chosenEndpoint_congr {U V : Presheaf.{m}} {over : Map U V}
    (lift : UniformFillers (over := over) cof) {e : Nat} {guard : Extent e} {base : V.At e}
    {first next : Partial U guard} (same : first = next)
    (admissible : cof.allows guard) (left : CubeLifting.OnCube over base first)
    (right : CubeLifting.OnCube over base next) :
    (lift.lifts guard admissible base first left).value =
      (lift.lifts guard admissible base next right).value := by
  cases same
  rfl

private theorem chosenEndpoint_natural {e : Nat} (sub : CubeSub d e) :
    (mappingCarrier arrow).restrict (chosenEndpoint arrow uniform base allowed original).value sub =
      (chosenEndpoint arrow uniform (B.restrict base sub) (cof.pull allowed sub) (original.pull sub)).value := by
  let earlier := asPartial arrow base original
  let after := asPartial arrow (B.restrict base sub) (original.pull sub)
  have over : CubeLifting.OnCube (finish arrow) (B.restrict base sub) (earlier.pull sub) :=
    fun next visible => ((asPartial_over arrow base original) (sub.thenDo next) visible).trans
      (B.compose base sub next).symm
  have same : (uniform.lifts (extent.pull sub) (cof.pull allowed sub) (B.restrict base sub) (earlier.pull sub) over).value =
      (uniform.lifts (extent.pull sub) (cof.pull allowed sub) (B.restrict base sub) after
        (asPartial_over arrow (B.restrict base sub) (original.pull sub))).value := by
    exact chosenEndpoint_congr uniform (asPartial_pull arrow base original sub) _ _ _
  exact (uniform.natural allowed base earlier (asPartial_over arrow base original) sub over).trans same

/-- Conversely, reversing a cubical endpoint fill gives the full
natural extension of the original homotopy fibre. It retains the
actual prescribed paths alongside the actual prescribed pieces. -/
def readExtension : Data.FibreExtension (data := fibreData arrow) (cof := cof) where
  extend base _ _ allowed original := extractPoint arrow uniform base allowed original
  pieceBoundary base _ _ allowed original sub visible :=
    congrArg (fun point => point.val.1) ((chosenEndpoint arrow uniform base allowed original).agrees sub visible)
  pathBoundary base _ _ allowed original sub visible := by
    let chosen := chosenEndpoint arrow uniform base allowed original
    change B.restrict (reverse chosen.value.val.2) sub.lift = original.path.value sub visible
    have onSide := congrArg (fun point : (mappingCarrier arrow).At _ => point.val.2) (chosen.agrees sub visible)
    exact (restrict_reverseLine_lift B chosen.value.val.2 sub).trans
      ((congrArg reverse onSide).trans (restrict_reverseLine_twice B (original.path.value sub visible)))
  pieceNatural base _ _ allowed original sub _ :=
    congrArg (fun point => point.val.1) (chosenEndpoint_natural arrow uniform base allowed original sub)
  pathNatural base _ _ allowed original sub _ :=
    (restrict_reverseLine_lift B (chosenEndpoint arrow uniform base allowed original).value.val.2 sub).trans
      (congrArg reverse (congrArg (fun point => point.val.2)
        (chosenEndpoint_natural arrow uniform base allowed original sub)))

end ReadExtension

theorem rightUniform_iff_extension {cof : Cofibrations} :
    Nonempty (UniformFillers (over := finish arrow) cof) ↔
      Nonempty (Data.FibreExtension (data := fibreData arrow) (cof := cof)) :=
  ⟨fun ⟨uniform⟩ => ⟨readExtension arrow uniform⟩, fun ⟨ext⟩ => ⟨rightUniform arrow ext⟩⟩

/-- Coherent contraction of the genuine homotopy fibres plus uniform
relative Kan for that projection is an equivalent certificate. -/
theorem extension_iff_Kan_contraction :
    Nonempty (Data.FibreExtension (data := fibreData arrow) (cof := Cofibrations.original)) ↔
      Nonempty (Kan Cofibrations.original (finish arrow) × ContractedFibres (finish arrow)) :=
  (rightUniform_iff_extension arrow).symm.trans (uniformFillers_iff_contractedKan (over := finish arrow))

/-- Homotopies between ordinary carrier maps have the terminal base. -/
abbrev CarrierHomotopy (A B : Presheaf.{m}) := RelativeMapHomotopy (toPoint A) (toPoint B)

abbrev CarrierKan (A : Presheaf.{m}) := Kan Cofibrations.original (toPoint A)

variable {arrow} {next : Map A B}

/-- Uniform right-leg lifting is invariant under an actual cubical
carrier homotopy, provided the target admits CCHM composition. -/
theorem rightUniform_homotopy_iff (hom : CarrierHomotopy A B)
    (first : ∀ {d} (value : A.At d), (hom.atEnd false).value.apply value = arrow.apply value)
    (last : ∀ {d} (value : A.At d), (hom.atEnd true).value.apply value = next.apply value)
    (ambient : CarrierKan B) :
    Nonempty (UniformFillers (over := finish arrow) Cofibrations.original) ↔
      Nonempty (UniformFillers (over := finish next) Cofibrations.original) := by
  rw [rightUniform_iff_extension arrow, rightUniform_iff_extension next]
  constructor
  · rintro ⟨extension⟩
    exact ⟨hom.transfer (start := asFamily arrow) (finish := asFamily next) first last ambient extension⟩
  · rintro ⟨extension⟩
    exact ⟨hom.reverse.transfer (start := asFamily next) (finish := asFamily arrow)
      (fun value => (hom.reverse_end value false).trans (last value))
      (fun value => (hom.reverse_end value true).trans (first value))
      ambient extension⟩

section LiftedMaps

variable {cof : Cofibrations}

private def reversePaths (B : Presheaf.{m}) : Map (paths B) (paths B) where
  apply := reverse
  natural value sub := restrict_reverseLine_lift B value sub

/-- Interchanging the path ends preserves every chosen lifting
problem by cubical reversal. -/
def upperUniform (lower : UniformFillers (over := endpoint B false) cof) :
    UniformFillers (over := endpoint B true) cof :=
  UniformFillers.retract (over := endpoint B true) (larger := endpoint B false)
    ⟨reversePaths B, reversePaths B, Map.identityMap B, Map.identityMap B,
      fun value => restrict_reverseLine_close B value false,
      fun value => restrict_reverseLine_close B value true,
      restrict_reverseLine_twice B, fun _ => rfl⟩ lower

variable (arrow) in
private def swapPullback : Map (mappingCarrier arrow) (arrow.pullback (endpoint B false)) where
  apply value := ⟨(value.val.2,value.val.1),value.property.symm⟩
  natural _ _ := Subtype.ext rfl

variable (arrow) in
private def undoSwap : Map (arrow.pullback (endpoint B false)) (mappingCarrier arrow) where
  apply value := ⟨(value.val.2,value.val.1),value.property.symm⟩
  natural _ _ := Subtype.ext rfl

/-- When the original arrow already admits uniform lifts, the right
endpoint is the composite of two literal uniform pullback maps. -/
def rightUniformOfUniform (input : UniformFillers (over := arrow) cof)
    (lower : UniformFillers (over := endpoint B false) cof) :
    UniformFillers (over := finish arrow) cof := by
  let middle := (endpoint B false).pullbackForget arrow
  have first : UniformFillers (over := middle) cof :=
    UniformFillers.retract
      ⟨swapPullback arrow, undoSwap arrow, Map.identityMap _, Map.identityMap _,
        fun _ => rfl, fun _ => rfl, fun _ => Subtype.ext rfl, fun _ => rfl⟩
      (input.pullback (endpoint B false))
  exact first.compose (upperUniform lower)

private def lowerBase (A : Presheaf.{m}) : Map A ((endpoint (point.{m}) false).pullback (toPoint A)) where
  apply value := ⟨(value,PUnit.unit),rfl⟩
  natural _ _ := Subtype.ext rfl

def lowerUniformOfCarrierKan (ambient : CarrierKan A) :
    UniformFillers (over := endpoint A false) Cofibrations.original :=
  UniformFillers.retract (over := endpoint A false) (larger := relativeLower (toPoint A))
    ⟨Map.identityMap _, Map.identityMap _, lowerBase A,
      (endpoint (point.{m}) false).pullbackProjection (toPoint A),
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (relativeLowerUniform (toPoint A) ambient)

private def boxBoundary {d : Nat} (box : Box (toPoint A) d) : Partial (paths A) box.extent :=
  ⟨box.side.value, box.side.natural, box.side.congruent⟩

private def lowerFilling (uniform : UniformFillers (over := endpoint A false) Cofibrations.original)
    {d : Nat} (box : Box (toPoint A) d) (allowed : Cofibrations.original.allows box.extent) :
    CubeLifting.Fill (endpoint A false) box.cap (boxBoundary box) :=
  uniform.lifts box.extent allowed box.cap (boxBoundary box) box.lower

private theorem lowerFilling_natural (uniform : UniformFillers (over := endpoint A false) Cofibrations.original)
    {d e : Nat} (box : Box (toPoint A) d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) :
    A.restrict (lowerFilling uniform box allowed).value sub.lift =
      (lowerFilling uniform (box.pull sub) (Cofibrations.original.pull allowed sub)).value := by
  have same : (boxBoundary box).pull sub = boxBoundary (box.pull sub) :=
    eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)
  have shown : CubeLifting.OnCube (endpoint A false) (A.restrict box.cap sub) ((boxBoundary box).pull sub) :=
    fun move visible => (box.lower (sub.thenDo move) visible).trans (A.compose box.cap sub move).symm
  exact (uniform.natural allowed box.cap (boxBoundary box) box.lower sub shown).trans
    (chosenEndpoint_congr uniform same _ shown (box.pull sub).lower)

/-- Uniform filling of paths with a fixed initial value supplies
CCHM carrier composition by taking the filled line's upper end. -/
def carrierKanOfLowerUniform (uniform : UniformFillers (over := endpoint A false) Cofibrations.original) :
    CarrierKan A where
  compose box allowed := (endpoint A true).apply (lowerFilling uniform box allowed).value
  atUpper _ _ := rfl
  natural box allowed sub :=
    ((endpoint A true).natural (lowerFilling uniform box allowed).value sub).trans
      (congrArg (endpoint A true).apply (lowerFilling_natural uniform box allowed sub))
  full := by
    intro d box allowed visible
    let filling := lowerFilling uniform box allowed
    let value : A.At (d+1) := filling.value
    have side : A.restrict value CubeSub.identity.lift = box.side.value CubeSub.identity visible :=
      filling.agrees CubeSub.identity visible
    have identity := (congrArg (A.restrict value) (cube_lift_identity d)).trans (A.identity value)
    exact congrArg (fun line : A.At (d+1) => A.restrict line (CubeSub.close true)) (identity.symm.trans side)

private def reverseIntoIdentityPath : Map (paths A) (mappingCarrier (Map.identityMap A)) where
  apply line := ⟨((endpoint A false).apply (reverse line), reverse line),rfl⟩
  natural := by
    intro d e line sub
    let reversed : A.At (d+1) := reverse (B := A) (d := d) line
    have naturalReverse : A.restrict reversed sub.lift = reverse (B := A) (d := e) ((paths A).restrict line sub) :=
      restrict_reverseLine_lift A line sub
    exact Subtype.ext (Prod.ext
      (((endpoint A false).natural reversed sub).trans
        (congrArg (fun value : A.At (e+1) => A.restrict value (CubeSub.close false)) naturalReverse))
      naturalReverse)

private def reverseOutOfIdentityPath : Map (mappingCarrier (Map.identityMap A)) (paths A) where
  apply cube := reverse cube.val.2
  natural cube sub := restrict_reverseLine_lift A cube.val.2 sub

/-- For the identity arrow, even though it is strictly invertible,
uniform lifting on its mapping path detects exactly carrier fibrancy. -/
theorem identity_rightUniform_iff_carrierKan (A : Presheaf.{m}) :
    Nonempty (UniformFillers (over := finish (Map.identityMap A)) Cofibrations.original) ↔ Nonempty (CarrierKan A) := by
  constructor
  · rintro ⟨uniform⟩
    have lower : UniformFillers (over := endpoint A false) Cofibrations.original :=
      UniformFillers.retract (over := endpoint A false) (larger := finish (Map.identityMap A))
        ⟨reverseIntoIdentityPath, reverseOutOfIdentityPath, Map.identityMap A, Map.identityMap A,
          fun line => restrict_reverseLine_close A line true,
          fun cube => restrict_reverseLine_close A cube.val.2 false,
          restrict_reverseLine_twice A, fun _ => rfl⟩ uniform
    exact ⟨carrierKanOfLowerUniform lower⟩
  · rintro ⟨ambient⟩
    exact ⟨rightUniformOfUniform (UniformFillers.identity A Cofibrations.original) (lowerUniformOfCarrierKan ambient)⟩

end LiftedMaps

end HomotopyFibres

section StrictModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open ComponentRoofNerves (CoversRows)
open GuardedRoofComposition (Denominator)
open BrownWellFoundedMatching (RootedChart matchingCone)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

set_option hygiene false in
local notation "Faces" => Cofibrations.original

variable {source target : Models} (checked : CheckedPathRows covers target)
  (arrow : (ModelCat).Hom source target)

abbrev CarrierExtension (map : (ModelCat).Hom source target) (sort : J.Obj) :=
  Data.FibreExtension (data := fibreData (map.carrier.component sort)) (cof := Faces)

/-- The original arrow's natural fibre extensions give a uniform
right leg on the same paired-row model used by the strict factorization. -/
def strictRightUniform (extension : ∀ sort, CarrierExtension covers arrow sort) :
    UniformLeg (checked.value covers arrow).carrier Faces :=
  fun sort => rightUniform (arrow.carrier.component sort) (extension sort)

theorem strictRightUniform_iff_extension :
    Nonempty (UniformLeg (checked.value covers arrow).carrier Faces) ↔
      ∀ sort, Nonempty (CarrierExtension covers arrow sort) := by
  constructor
  · rintro ⟨uniform⟩ sort
    exact ⟨readExtension (arrow.carrier.component sort) (uniform sort)⟩
  · intro all
    exact ⟨strictRightUniform covers checked arrow (fun sort => Classical.choice (all sort))⟩

/-- Guarded denominator certification for the right leg has exactly
the fibre-extension and admitted-row coverage conditions. -/
theorem strictRightDenominator_iff :
    Denominator covers (checked.value covers arrow) ↔
      (∀ sort, Nonempty (CarrierExtension covers arrow sort)) ∧ CoversRows covers (checked.value covers arrow) :=
  ⟨fun witness => ⟨(strictRightUniform_iff_extension covers checked arrow).mp witness.uniform, witness.rows⟩,
    fun ⟨fibre,rows⟩ => ⟨(strictRightUniform_iff_extension covers checked arrow).mpr fibre,rows⟩⟩

theorem rightRows (coverage : CoversRows covers arrow) : CoversRows covers (checked.value covers arrow) :=
  Denominator.rows_right_factor covers (p := checked.sectionMap covers arrow)
    ((checked.section_value covers arrow).symm ▸ coverage)

theorem strictRightDenominator (extension : ∀ sort, CarrierExtension covers arrow sort)
    (coverage : CoversRows covers arrow) :
    Denominator covers (checked.value covers arrow) :=
  ⟨⟨strictRightUniform covers checked arrow extension⟩, rightRows covers checked arrow coverage⟩

theorem strictRightDenominatorOfSchedule (extension : ∀ sort, CarrierExtension covers arrow sort)
    (schedule : GuardedRowCoverage.Schedule covers (checked.value covers arrow)) :
    Denominator covers (checked.value covers arrow) :=
  let uniform := strictRightUniform covers checked arrow extension
  ⟨⟨uniform⟩, schedule.rowCoverage covers _ uniform⟩

theorem strictLeftDenominator
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node)) :
    Denominator covers (checked.project covers arrow) :=
  ⟨⟨checked.project_uniform covers arrow charts kan⟩,
    Denominator.rows_of_split covers (checked.sectionMap covers arrow) (checked.section_project covers arrow)⟩

/-- A guarded denominator stays a guarded denominator on the
literal right map of its checked mapping path. The lower endpoint
lifts are assembled from the target's actual matching charts. -/
theorem strictRightDenominatorOfDenominator
    (original : Denominator covers arrow)
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node)) :
    Denominator covers (checked.value covers arrow) := by
  obtain ⟨uniform⟩ := original.uniform
  let endpointLifts := endpointZeroUniform target.carrier charts kan
  exact ⟨⟨fun sort => rightUniformOfUniform (uniform sort) (endpointLifts sort)⟩,
    rightRows covers checked arrow original.rows⟩

section Inversion

universe u v

open RoofLocalization (Functor Inverse)

variable {E : SortCategory.{u,v}} (F : Functor (ModelCat) E)
  (inverts : ∀ {a b : Models} (map : (ModelCat).Hom a b), Denominator covers map → Inverse (F.map map))

/-- The actual mapping path gives an inverse in every target that
inverts guarded denominators when its right map is a denominator. -/
noncomputable def inverseInOfRightDenominator
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node))
    (rightCertified : Denominator covers (checked.value covers arrow)) : Inverse (F.map arrow) := by
  let left := F.map (checked.project covers arrow)
  let entry := F.map (checked.sectionMap covers arrow)
  let right := F.map (checked.value covers arrow)
  let leftInv : Inverse left := inverts _ (strictLeftDenominator covers checked arrow charts kan)
  let rightInv : Inverse right := inverts _ rightCertified
  have split : E.thenDo entry left = E.id (F.obj source) :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (checked.section_project covers arrow)).trans (F.map_id source))
  have factor : E.thenDo entry right = F.map arrow :=
    (F.map_comp _ _).symm.trans (congrArg F.map (checked.section_value covers arrow))
  have entryEq : entry = leftInv.inv := leftInv.cancel_right (split.trans leftInv.inv_forward.symm)
  have reverseSplit : E.thenDo left entry = E.id (F.obj (checked.mappingPath covers arrow)) :=
    (congrArg (E.thenDo left) entryEq).trans leftInv.forward_inv
  refine ⟨E.thenDo rightInv.inv left, ?_, ?_⟩
  · calc
      E.thenDo (F.map arrow) (E.thenDo rightInv.inv left) = E.thenDo entry (E.thenDo right (E.thenDo rightInv.inv left)) :=
        (congrArg (fun map => E.thenDo map (E.thenDo rightInv.inv left)) factor.symm).trans (E.assoc _ _ _)
      _ = E.thenDo entry (E.thenDo (E.thenDo right rightInv.inv) left) :=
        congrArg (E.thenDo entry) (E.assoc _ _ _).symm
      _ = E.thenDo entry left :=
        congrArg (E.thenDo entry) ((congrArg (fun map => E.thenDo map left) rightInv.forward_inv).trans (E.id_then _))
      _ = E.id (F.obj source) := split
  · calc
      E.thenDo (E.thenDo rightInv.inv left) (F.map arrow) =
          E.thenDo rightInv.inv (E.thenDo left (E.thenDo entry right)) :=
        (congrArg (E.thenDo (E.thenDo rightInv.inv left)) factor.symm).trans (E.assoc _ _ _)
      _ = E.thenDo rightInv.inv right :=
        congrArg (E.thenDo rightInv.inv) ((E.assoc _ _ _).symm.trans
          ((congrArg (fun map => E.thenDo map right) reverseSplit).trans (E.id_then _)))
      _ = E.id (F.obj target) := rightInv.inv_forward

noncomputable def inverseInOfFibreExtension
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node))
    (extension : ∀ sort, CarrierExtension covers arrow sort) (coverage : CoversRows covers arrow) :
    Inverse (F.map arrow) :=
  inverseInOfRightDenominator covers checked arrow F inverts charts kan
    (strictRightDenominator covers checked arrow extension coverage)

end Inversion

end StrictModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathDenominators
