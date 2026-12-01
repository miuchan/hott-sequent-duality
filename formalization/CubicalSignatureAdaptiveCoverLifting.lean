import CubicalSignatureAdaptiveCoverMapping
import CubicalPresheafPathBaseChange

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps

open BoundSides (CubeSub)
open RawPrefixRecovery.Models (Rows)
open DeclarativeRaw.Named (Names)

universe u v w x m

/-- A natural isomorphism in the category of the actual cubical test
    presheaves, expressed by mutually inverse maps of cubes. -/
structure Iso (A : Presheaf.{u}) (B : Presheaf.{v}) where
  forward : Map A B
  backward : Map B A
  backward_forward : ∀ {d} (value : A.At d), backward.apply (forward.apply value) = value
  forward_backward : ∀ {d} (value : B.At d), forward.apply (backward.apply value) = value

namespace Iso

variable {A : Presheaf.{u}} {B : Presheaf.{v}} (iso : Iso A B)

def symm : Iso B A :=
  ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward⟩

def over {P : Presheaf.{w}} (baseMap : Map A P) : Map B P :=
  iso.backward.thenMap baseMap

section KanTransport

variable {P : Presheaf.{w}} (baseMap : Map A P)

def forwardFamily : FamilyMap baseMap (iso.over baseMap) (Map.identityMap P) :=
  ⟨iso.forward, fun value => congrArg baseMap.apply (iso.backward_forward value)⟩

def backwardFamily : FamilyMap (iso.over baseMap) baseMap (Map.identityMap P) :=
  ⟨iso.backward, fun _ => rfl⟩

def forwardLift : (iso.forwardFamily baseMap).Lift where
  lift _ value _ := iso.backward.apply value
  lift_parameter _ _ named := named
  lift_value _ value _ := iso.forward_backward value
  ext := by
    intro d first next _ equal
    exact (iso.backward_forward first).symm.trans
      ((congrArg iso.backward.apply equal).trans (iso.backward_forward next))

def backwardLift : (iso.backwardFamily baseMap).Lift where
  lift _ value _ := iso.forward.apply value
  lift_parameter _ value named := (congrArg baseMap.apply (iso.backward_forward value)).trans named
  lift_value _ value _ := iso.backward_forward value
  ext := by
    intro d first next _ equal
    exact (iso.forward_backward first).symm.trans
      ((congrArg iso.forward.apply equal).trans (iso.forward_backward next))

theorem box_backward_forward {d : Nat} (box : Box baseMap d) :
    (iso.backwardFamily baseMap).mapBox ((iso.forwardFamily baseMap).mapBox box) = box := by
  apply Box.ext_components
    (left := (iso.backwardFamily baseMap).mapBox ((iso.forwardFamily baseMap).mapBox box)) (right := box)
    rfl rfl (iso.backward_forward box.cap)
  intro _ sub visible _
  exact iso.backward_forward (box.side.value sub visible)

theorem box_forward_backward {d : Nat} (box : Box (iso.over baseMap) d) :
    (iso.forwardFamily baseMap).mapBox ((iso.backwardFamily baseMap).mapBox box) = box := by
  apply Box.ext_components
    (left := (iso.forwardFamily baseMap).mapBox ((iso.backwardFamily baseMap).mapBox box)) (right := box)
    rfl rfl (iso.forward_backward box.cap)
  intro _ sub visible _
  exact iso.forward_backward (box.side.value sub visible)

variable {cof : Cofibrations}

def moveKan (original : Kan cof baseMap) : Kan cof (iso.over baseMap) :=
  (iso.backwardLift baseMap).liftKan original

def readKan (localKan : Kan cof (iso.over baseMap)) : Kan cof baseMap :=
  (iso.forwardLift baseMap).liftKan localKan

theorem move_preserves (original : Kan cof baseMap) :
    (iso.forwardFamily baseMap).Preserves original (iso.moveKan baseMap original) := by
  intro d box allowed
  change iso.forward.apply (original.compose box allowed) =
    iso.forward.apply (original.compose ((iso.backwardFamily baseMap).mapBox ((iso.forwardFamily baseMap).mapBox box)) allowed)
  exact congrArg iso.forward.apply (original.compose_equal (iso.box_backward_forward baseMap box) _ _).symm

theorem read_preserves (localKan : Kan cof (iso.over baseMap)) :
    (iso.backwardFamily baseMap).Preserves localKan (iso.readKan baseMap localKan) := by
  intro d box allowed
  change iso.backward.apply (localKan.compose box allowed) =
    iso.backward.apply (localKan.compose ((iso.forwardFamily baseMap).mapBox ((iso.backwardFamily baseMap).mapBox box)) allowed)
  exact congrArg iso.backward.apply (localKan.compose_equal (iso.box_forward_backward baseMap box) _ _).symm

theorem read_move (original : Kan cof baseMap) : iso.readKan baseMap (iso.moveKan baseMap original) = original :=
  ((iso.forwardLift baseMap).liftKan_unique (iso.moveKan baseMap original) original (iso.move_preserves baseMap original)).symm

theorem move_read (localKan : Kan cof (iso.over baseMap)) : iso.moveKan baseMap (iso.readKan baseMap localKan) = localKan :=
  ((iso.backwardLift baseMap).liftKan_unique (iso.readKan baseMap localKan) localKan (iso.read_preserves baseMap localKan)).symm

theorem kan_iff : Nonempty (Kan cof baseMap) ↔ Nonempty (Kan cof (iso.over baseMap)) :=
  ⟨fun ⟨original⟩ => ⟨iso.moveKan baseMap original⟩, fun ⟨localKan⟩ => ⟨iso.readKan baseMap localKan⟩⟩

/-- The chosen CCHM open-box fillers, and therefore their specified
    walls, are transported at the same actual relative parameter. -/
theorem fill_move (original : Kan Cofibrations.original baseMap) {d : Nat} (box : Box baseMap d)
    (allowed : Cofibrations.original.allows box.extent) :
    iso.forward.apply (original.cchmFilling.fill box allowed) =
      (iso.moveKan baseMap original).cchmFilling.fill ((iso.forwardFamily baseMap).mapBox box) allowed :=
  FamilyMap.Preserves.filling (iso.forwardFamily baseMap) (iso.move_preserves baseMap original) (fun _ => ⟨.literal 0 false, rfl⟩) box allowed

end KanTransport

section Lifting

variable {P : Presheaf.{w}} (baseMap : Map A P)
  {Part : Presheaf.{x}} {Whole : Presheaf.{m}} (includeFace : Map Part Whole)
  (boundary : Map Part A) (parameter : Map Whole P)

/-- A relative solution of a fixed lifting problem on a prescribed
    part, retaining both the boundary map and the parameter map. -/
structure Filler (over : Map A P) (boundary : Map Part A) where
  map : Map Whole A
  onBoundary : includeFace.thenMap map = boundary
  overBase : map.thenMap over = parameter

def moveFiller (filled : Filler includeFace parameter baseMap boundary) :
    Filler includeFace parameter (iso.over baseMap) (boundary.thenMap iso.forward) where
  map := filled.map.thenMap iso.forward
  onBoundary := Map.equal_of_apply_eq fun value =>
    congrArg iso.forward.apply (congrArg (fun map : Map Part A => map.apply value) filled.onBoundary)
  overBase := Map.equal_of_apply_eq fun value =>
    (congrArg baseMap.apply (iso.backward_forward (filled.map.apply value))).trans
      (congrArg (fun map : Map Whole P => map.apply value) filled.overBase)

def readFiller (filled : Filler includeFace parameter (iso.over baseMap) (boundary.thenMap iso.forward)) :
    Filler includeFace parameter baseMap boundary where
  map := filled.map.thenMap iso.backward
  onBoundary := Map.equal_of_apply_eq fun value =>
    (congrArg iso.backward.apply (congrArg (fun map : Map Part B => map.apply value) filled.onBoundary)).trans
      (iso.backward_forward (boundary.apply value))
  overBase := filled.overBase

private theorem Filler.ext {over : Map A P} {written : Map Part A}
    {first next : Filler includeFace parameter over written} (same : first.map = next.map) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem filler_read_move (filled : Filler includeFace parameter baseMap boundary) :
    iso.readFiller baseMap includeFace boundary parameter (iso.moveFiller baseMap includeFace boundary parameter filled) = filled := by
  apply Filler.ext
  exact Map.equal_of_apply_eq fun value => iso.backward_forward (filled.map.apply value)

theorem filler_move_read (filled : Filler includeFace parameter (iso.over baseMap) (boundary.thenMap iso.forward)) :
    iso.moveFiller baseMap includeFace boundary parameter (iso.readFiller baseMap includeFace boundary parameter filled) = filled := by
  apply Filler.ext
  exact Map.equal_of_apply_eq fun value => iso.forward_backward (filled.map.apply value)

/-- The same relative lifting problem has a solution on either side.
    In particular the part may be any cofibration subpresheaf. -/
theorem lifting_iff :
    Nonempty (Filler includeFace parameter baseMap boundary) ↔
      Nonempty (Filler includeFace parameter (iso.over baseMap) (boundary.thenMap iso.forward)) :=
  ⟨fun ⟨filled⟩ => ⟨iso.moveFiller baseMap includeFace boundary parameter filled⟩,
    fun ⟨filled⟩ => ⟨iso.readFiller baseMap includeFace boundary parameter filled⟩⟩

end Lifting

section Pullbacks

variable {P : Presheaf.{w}} {Test : Presheaf.{x}}
  (baseMap : Map A P) (change : Map Test P)

/-- Under any cubical parameter substitution, the exact cover
    comparison lifts to the actual pullback presheaves. -/
def baseChange : Iso (baseMap.pullback change) ((iso.over baseMap).pullback change) where
  forward :=
    ⟨fun entry => ⟨(entry.val.1, iso.forward.apply entry.val.2),
      ((iso.forwardFamily baseMap).over entry.val.2).trans entry.property⟩,
      fun entry sub => Subtype.ext (Prod.ext rfl (iso.forward.natural entry.val.2 sub))⟩
  backward :=
    ⟨fun entry => ⟨(entry.val.1, iso.backward.apply entry.val.2), entry.property⟩,
      fun entry sub => Subtype.ext (Prod.ext rfl (iso.backward.natural entry.val.2 sub))⟩
  backward_forward entry := Subtype.ext (Prod.ext rfl (iso.backward_forward entry.val.2))
  forward_backward entry := Subtype.ext (Prod.ext rfl (iso.forward_backward entry.val.2))

/-- Transport of the actual chosen compositions commutes with
    arbitrary changes of the cubical parameter presheaf. -/
theorem baseChange_moveKan {cof : Cofibrations} (original : Kan cof baseMap) :
    (iso.baseChange baseMap change).moveKan (baseMap.pullbackProjection change) (original.baseChange change) =
      (iso.moveKan baseMap original).baseChange change := by
  symm
  apply ((iso.baseChange baseMap change).backwardLift (baseMap.pullbackProjection change)).liftKan_unique
  intro d box allowed
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change iso.backward.apply ((iso.moveKan baseMap original).compose _ allowed) = original.compose _ allowed
    have exactBox :
        (iso.backwardFamily baseMap).mapBox (((iso.over baseMap).pullbackFamilyMap change).mapBox box) =
          (baseMap.pullbackFamilyMap change).mapBox
            (((iso.baseChange baseMap change).backwardFamily (baseMap.pullbackProjection change)).mapBox box) := by
      apply Box.ext_components (left := _) (right := _) rfl rfl rfl
      intros
      rfl
    exact (((iso.backwardLift baseMap).liftKan_preserves original)
      (((iso.over baseMap).pullbackFamilyMap change).mapBox box) allowed).trans (original.compose_equal exactBox _ _)

end Pullbacks

section Paths

private def ofLift {P : Presheaf.{w}} {a : Map A P} {b : Map B P}
    (map : FamilyMap a b (Map.identityMap P)) (lift : map.Lift) : Iso A B where
  forward := map.value
  backward :=
    { apply := fun value => lift.lift (b.apply value) value rfl
      natural value sub := by
        apply lift.ext
        · let current := lift.lift (b.apply value) value rfl
          let next := B.restrict value sub
          exact (a.natural current sub).symm.trans
            ((congrArg (fun base => P.restrict base sub) (lift.lift_parameter (b.apply value) value rfl)).trans
              ((b.natural value sub).trans (lift.lift_parameter (b.apply next) next rfl).symm))
        · let current := lift.lift (b.apply value) value rfl
          let next := B.restrict value sub
          exact (map.value.natural current sub).symm.trans
            ((congrArg (fun named => B.restrict named sub) (lift.lift_value (b.apply value) value rfl)).trans
              (lift.lift_value (b.apply next) next rfl).symm) }
  backward_forward value := by
    apply lift.ext
    · exact (lift.lift_parameter _ _ _).trans (map.over value)
    · exact lift.lift_value _ _ _
  forward_backward value := lift.lift_value _ _ _

variable {P : Presheaf.{w}} {Base : Presheaf.{x}} {baseMap : Map A P}
  (line : PathLine Base baseMap)

private def unchangedLine :
    line.LinePull (Map.identityMap Base) (Map.identityMap P) :=
  ⟨line.line, line.natural, fun _ => rfl⟩

/-- The whole and overlapping presentations use the same ambient
    line, with both endpoints transported by the actual cover map. -/
def moveLine : PathLine Base (iso.over baseMap) :=
  (unchangedLine line).path (iso.backwardFamily baseMap) (iso.backwardLift baseMap)

theorem moveLine_endpoint (side : Bool) {d : Nat} (base : Base.At d) :
    ((iso.moveLine line).endpoint side).apply base = iso.forward.apply ((line.endpoint side).apply base) :=
  rfl

/-- All relative path members, for any base and any pair of endpoint
    sections, assemble and restrict by inverse natural maps. -/
def pathIso : Iso line.displayed.total (iso.moveLine line).displayed.total :=
  (ofLift ((unchangedLine line).pathMap (iso.backwardFamily baseMap) (iso.backwardLift baseMap))
    ((unchangedLine line).pathLift (iso.backwardFamily baseMap) (iso.backwardLift baseMap))).symm

theorem pathIso_value {d : Nat} (member : line.displayed.total.At d) :
    ((iso.pathIso line).forward.apply member).2.value = iso.forward.apply member.2.value :=
  rfl

theorem path_moveKan (original : Kan Cofibrations.original baseMap) :
    (iso.moveLine line).kan (iso.moveKan baseMap original) =
      ((unchangedLine line).pathLift (iso.backwardFamily baseMap) (iso.backwardLift baseMap)).liftKan (line.kan original) :=
  (unchangedLine line).path_liftKan (iso.backwardFamily baseMap) (iso.backwardLift baseMap)
    ((iso.backwardLift baseMap).liftKan_preserves original)

end Paths

end Iso

namespace Components

variable {A : Presheaf.{u}} {B : Presheaf.{v}}

/-- The equivalence relation generated by paths with one distinguished
    cubical direction at a fixed exterior dimension. -/
inductive Connected (A : Presheaf.{u}) (d : Nat) : A.At d → A.At d → Prop
  | refl (value) : Connected A d value value
  | edge (line : A.At (d+1)) :
      Connected A d (A.restrict line (CubeSub.close false)) (A.restrict line (CubeSub.close true))
  | symm {a b} : Connected A d a b → Connected A d b a
  | trans {a b c} : Connected A d a b → Connected A d b c → Connected A d a c

theorem Connected.restrict {d e : Nat} {first next : A.At d} (same : Connected A d first next) (sub : CubeSub d e) :
    Connected A e (A.restrict first sub) (A.restrict next sub) := by
  induction same with
  | refl => exact .refl _
  | edge line =>
    rw [Box.end_restrict line sub false, Box.end_restrict line sub true]
    exact .edge _
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next

theorem Connected.map (map : Map A B) {d : Nat} {first next : A.At d} (same : Connected A d first next) :
    Connected B d (map.apply first) (map.apply next) := by
  induction same with
  | refl => exact .refl _
  | edge line =>
    rw [← map.natural line (CubeSub.close false), ← map.natural line (CubeSub.close true)]
    exact .edge _
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next

/-- Quotient by generated paths in every cube degree, with the
    available exterior substitutions. Degree zero is the path component set. -/
def presheaf (A : Presheaf.{u}) : Presheaf.{u} where
  At d := Quot (Connected A d)
  restrict value sub := Quot.lift (fun actual => Quot.mk _ (A.restrict actual sub))
    (fun _ _ related => Quot.sound (related.restrict sub)) value
  identity value := by
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (A.identity actual)
  compose value first next := by
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (A.compose actual first next)
  congruent := by
    intro _ _ value first next same
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (A.congruent actual same)

def ofMap (map : Map A B) : Map (presheaf A) (presheaf B) where
  apply value := Quot.lift (fun actual => Quot.mk _ (map.apply actual))
    (fun _ _ related => Quot.sound (related.map map)) value
  natural value sub := by
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (map.natural actual sub)

/-- Path component quotients of an actual cover comparison are
    naturally inverse in all exterior dimensions. -/
def ofIso (iso : Iso A B) : Iso (presheaf A) (presheaf B) where
  forward := ofMap iso.forward
  backward := ofMap iso.backward
  backward_forward value := by
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (iso.backward_forward actual)
  forward_backward value := by
    induction value using Quot.ind with
    | mk actual => exact congrArg (Quot.mk _) (iso.forward_backward actual)

end Components

section Covers

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {X Y : Diagram.{m,m,m} J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (seed : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y)

noncomputable def mappingIso : Iso (global seed target) (overlapPresheaf covers seed target) where
  forward := restriction covers seed target
  backward := reassembly covers seed target
  backward_forward := reassemble_restrict covers seed target
  forward_backward := restrict_reassemble covers seed target

variable {seed target} (projection : DiagramMap Y X) (projects : DemandInterpretation.Map target seed projection)

noncomputable def sectionIso :
    Iso (GlobalSectionFace projection projects).context (OverlapSectionFace covers projection projects).context where
  forward := restrictSection covers projection projects
  backward := reassembleSection covers projection projects
  backward_forward := reassemble_restrict_section covers projection projects
  forward_backward := restrict_reassemble_section covers projection projects

variable (seed target)

/-- The explicit mapping tests retain their path component quotients
    at every cube degree, with all exterior substitutions. -/
noncomputable def mappingComponents :
    Iso (Components.presheaf (global seed target)) (Components.presheaf (overlapPresheaf covers seed target)) :=
  Components.ofIso (mappingIso covers seed target)

variable {seed target}

noncomputable def sectionComponents :
    Iso (Components.presheaf (GlobalSectionFace projection projects).context)
      (Components.presheaf (OverlapSectionFace covers projection projects).context) :=
  Components.ofIso (sectionIso covers projection projects)

end Covers

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
