import CubicalParameterExpectedCubical
import CubicalDisplayedGlueBaseChangeCoherence
import CubicalFibrantIsoEquivalence
import CubicalFibreContractions

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub Dimension)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open ScheduledRussellProducts (Small)

/-- The equivalence is between the actual part and the actual base
restricted to the declared face. No global equivalence is required. -/
structure LexicalGlueType (context : Presheaf.{0}) where
  guard : DependentKan.Exterior context
  base : ExpectedType context
  part : ExpectedType guard.face.context
  equivalence : RelativeEquivalence part.type (base.type.reindex (forgetFace guard.face))

namespace LexicalGlueType

variable {context : Presheaf.{0}} (data : LexicalGlueType context)

def ofScoped (scope : Telescope context count) (guard : Dimension scope.dimensionCount)
    (base : ExpectedType context) (part : ExpectedType (scope.faceOfExpression guard).context)
    (equivalence : RelativeEquivalence part.type (base.type.reindex (forgetFace (scope.faceOfExpression guard)))) :
    LexicalGlueType context :=
  ⟨DependentKan.Exterior.scoped scope guard, base, part, equivalence⟩

private abbrev restrictedBase := data.base.type.reindex (forgetFace data.guard.face)
private abbrev localData := Data.fullFibreData data.equivalence.forward
private abbrev projectBase := (data.base.type.family.reindexFamilyMap (forgetFace data.guard.face)).value

def displayed : DisplayedGlueInput.{0} context where
  face := data.guard.face
  base := data.base.type
  part := data.part.type
  forward := data.equivalence.forward.value.thenMap data.projectBase
  over value := congrArg Subtype.val (data.equivalence.forward.over value)
  test := data.guard.test
  presented := data.guard.presented

private def onFace {d : Nat} (value : data.base.type.family.total.At d)
    (active : data.guard.face.holds value.1) : data.restrictedBase.family.total.At d :=
  ⟨⟨value.1, active⟩, value.2⟩

private theorem onFace_same {d : Nat} {before next : data.base.type.family.total.At d} (same : before = next)
    (atBefore : data.guard.face.holds before.1) (atNext : data.guard.face.holds next.1) :
    data.onFace before atBefore = data.onFace next atNext := by
  subst next
  rfl

private theorem onFace_restrict {d e : Nat} (value : data.base.type.family.total.At d) (sub : CubeSub d e)
    (active : data.guard.face.holds value.1) (after : data.guard.face.holds (data.base.type.family.total.restrict value sub).1) :
    data.restrictedBase.family.total.restrict (data.onFace value active) sub =
      data.onFace (data.base.type.family.total.restrict value sub) after := rfl

private theorem onFace_forward {d : Nat} (value : data.part.type.family.total.At d)
    (active : data.guard.face.holds (data.displayed.forward.apply value).1) :
    data.onFace (data.displayed.forward.apply value) active = data.equivalence.forward.value.apply value := rfl

section Boundary

variable {d : Nat} {base : data.base.type.family.total.At d} {extent : Extent d}
variable (active : data.guard.face.holds base.1)
variable (boundary : Data.FibreBoundary (data := data.displayed.glueData) base extent)

include active in
private theorem pathOnFace {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    data.guard.face.holds (boundary.path.value sub visible).1 := by
  have named : (boundary.path.value sub visible).1 = context.restrict base.1 (sub.thenDo CubeSub.weaken) :=
    boundary.pathAt sub visible
  rw [named]
  exact data.guard.face.stable active (sub.thenDo CubeSub.weaken)

/-- All prescribed paths are based at weakenings of active sites, so
the entire boundary belongs to the restricted family. -/
private def restrictBoundary : Data.FibreBoundary (data := data.localData) (data.onFace base active) extent where
  piece := boundary.piece
  path :=
    { value := fun sub visible => data.onFace (boundary.path.value sub visible) (data.pathOnFace active boundary sub visible)
      natural := fun sub next visible after =>
        let before := data.pathOnFace active boundary sub visible
        let moved := data.guard.face.stable before next.lift
        (data.onFace_restrict (boundary.path.value sub visible) next.lift before moved).trans
          (data.onFace_same (boundary.path.natural sub next visible after) moved
            (data.pathOnFace active boundary (sub.thenDo next) after))
      congruent := fun {_ sub next} same visible after => data.onFace_same (boundary.path.congruent same visible after)
        (data.pathOnFace active boundary sub visible) (data.pathOnFace active boundary next after) }
  pathAt sub visible := Subtype.ext (boundary.pathAt sub visible)
  lower sub visible :=
    let before := data.pathOnFace active boundary sub visible
    let moved := data.guard.face.stable before (CubeSub.close false)
    let atBase := data.guard.face.stable active sub
    (data.onFace_restrict (boundary.path.value sub visible) (CubeSub.close false) before moved).trans
      ((data.onFace_same (boundary.lower sub visible) moved atBase).trans
        (data.onFace_restrict base sub active atBase).symm)
  upper sub visible := by
    let before := data.pathOnFace active boundary sub visible
    let moved := data.guard.face.stable before (CubeSub.close true)
    let piece : data.part.type.family.total.At _ := boundary.piece.value sub visible
    have atForward : data.guard.face.holds (data.displayed.forward.apply piece).1 := by
      have site : (data.displayed.forward.apply piece).1 = piece.1.val := data.displayed.over piece
      rw [site]
      exact piece.1.property
    exact (data.onFace_restrict (boundary.path.value sub visible) (CubeSub.close true) before moved).trans
      ((data.onFace_same (boundary.upper sub visible) moved atForward).trans (data.onFace_forward piece atForward))

private theorem restrictBoundary_pull {e : Nat} (sub : CubeSub d e)
    (after : data.guard.face.holds (data.base.type.family.total.restrict base sub).1) :
    HEq ((data.restrictBoundary active boundary).pull sub) (data.restrictBoundary after (boundary.pull sub)) :=
  Data.FibreBoundary.heq_fields (data.onFace_restrict base sub active after) rfl (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

private abbrev chosen (allowed : Cofibrations.original.allows extent) :=
  data.equivalence.fibreExtension.extend (data.onFace base active) extent True.intro allowed
    (data.restrictBoundary active boundary)

private def projectPoint (allowed : Cofibrations.original.allows extent) :
    Data.FibrePoint (data := data.displayed.glueData) base where
  piece := (data.chosen active boundary allowed).piece
  path := data.projectBase.apply (data.chosen active boundary allowed).path
  pathAt := congrArg Subtype.val (data.chosen active boundary allowed).pathAt
  lower := (data.projectBase.natural _ _).trans
    (congrArg data.projectBase.apply (data.chosen active boundary allowed).lower)
  upper := (data.projectBase.natural _ _).trans
    (congrArg data.projectBase.apply (data.chosen active boundary allowed).upper)

end Boundary

/-- Run the equivalence's chosen extension in the actual face context.
Keep the chosen partial piece and project the whole chosen path. -/
def extension : Data.FibreExtension (data := data.displayed.glueData) (cof := Cofibrations.original) where
  extend _ _ active allowed boundary := data.projectPoint active boundary allowed
  pieceBoundary base extent active allowed boundary sub visible :=
    data.equivalence.fibreExtension.pieceBoundary (data.onFace base active) extent True.intro allowed
      (data.restrictBoundary active boundary) sub visible
  pathBoundary base extent active allowed boundary sub visible :=
    (data.projectBase.natural _ _).trans
      (congrArg data.projectBase.apply (data.equivalence.fibreExtension.pathBoundary
        (data.onFace base active) extent True.intro allowed (data.restrictBoundary active boundary) sub visible))
  pieceNatural base extent active allowed boundary sub after :=
    (data.equivalence.fibreExtension.pieceNatural (data.onFace base active) extent True.intro allowed
      (data.restrictBoundary active boundary) sub True.intro).trans
      (data.equivalence.fibreExtension.piece_congr (data.onFace_restrict base sub active after) rfl
        (data.restrictBoundary_pull active boundary sub after) True.intro True.intro _ _)
  pathNatural base extent active allowed boundary sub after :=
    (data.projectBase.natural _ _).trans (congrArg data.projectBase.apply
      ((data.equivalence.fibreExtension.pathNatural (data.onFace base active) extent True.intro allowed
        (data.restrictBoundary active boundary) sub True.intro).trans
        (data.equivalence.fibreExtension.path_congr (data.onFace_restrict base sub active after) rfl
          (data.restrictBoundary_pull active boundary sub after) True.intro True.intro _ _)))

def formation : DependentGlue.Formation context := ⟨data.displayed, data.base.form, data.part.form, data.extension⟩

def expected : ExpectedType context := ⟨data.formation.type, data.formation.tree⟩

theorem visible_expected : ExpectedType.visibleGlue data.expected = some (.formed data.formation) := rfl

theorem forward_exact {d : Nat} (value : data.part.type.family.total.At d) :
    data.formation.input.forward.apply value = data.projectBase.apply (data.equivalence.forward.value.apply value) := rfl

/-- Read the components of the formed result literally. -/
theorem components_exact :
    data.formation.input.face = data.guard.face ∧ data.formation.base = data.base.form ∧
      data.formation.part = data.part.form := ⟨rfl, rfl, rfl⟩

/-- Reassemble the formed type at an arbitrary mixed parameter map.
The existing Cartesian comparison pulls the entire chosen extension. -/
def pullFormation {old new : Presheaf.{0}} (formed : DependentGlue.Formation old) (change : Map new old) :
    DependentGlue.Formation new :=
  ⟨formed.input.reindex change, .pull formed.base change, .pull formed.part (formed.input.face.contextMap change),
    formed.input.reindexExtension change formed.extension⟩

def pullIso {old new : Presheaf.{0}} (formed : DependentGlue.Formation old) (change : Map new old) :
    FibrantIso (pullFormation formed change).type (formed.type.reindex change) :=
  formed.input.normalizedGlueReindexIso change formed.extension

theorem pull_type_identity {old : Presheaf.{0}} (formed : DependentGlue.Formation old) :
    (pullFormation formed (Map.identityMap old)).type = formed.type :=
  formed.input.normalizedGlueCode_reindex_identity formed.extension

theorem pull_type_compose {old middle new : Presheaf.{0}} (formed : DependentGlue.Formation old)
    (outer : Map middle old) (inner : Map new middle) :
    (pullFormation (pullFormation formed outer) inner).type = (pullFormation formed (inner.thenMap outer)).type :=
  formed.input.normalizedGlueCode_reindex_then outer inner formed.extension

/-- The pulled type uses the very face interpreted by the substituted
written guard, even if its new spelling depends on external parameters. -/
theorem pull_face_exact (scope : Telescope context count) {new : Presheaf.{0}} (target : Telescope new newCount)
    {change : Map new context} (substitution : Code new scope change) :
    (((WrittenFace.reflect scope data.guard).substitute target substitution).interpret.face) =
      (pullFormation data.formation change).input.face := by
  rw [WrittenFace.interpret_substitute, WrittenFace.interpret_reflect]
  rfl

end LexicalGlueType

namespace LexicalGlueFormationExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint intervalProduct)

private abbrev context := intervalProduct terminal
private abbrev scope := Telescope.dimension (.empty terminal)
private def negative : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ false
private abbrev face := scope.faceOfExpression negative
private abbrev base : ExpectedType context :=
  ⟨fibrantNat.reindex (forgetDimension terminal), .pull (.given fibrantNat) (forgetDimension terminal)⟩
private abbrev part : ExpectedType face.context :=
  ⟨base.type.reindex (forgetFace face), .pull base.form (forgetFace face)⟩
private def identity : LexicalGlueType context :=
  LexicalGlueType.ofScoped scope negative base part (FibrantIso.identity part.type).asRelativeEquivalence

private def baseTerm : Section base.type :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def partTerm : Section part.type := baseTerm.pull (forgetFace face)

private theorem agreement : DependentGlue.Compatible identity.displayed baseTerm partTerm := by
  apply (DependentGlue.compatible_iff _ _ _).mpr
  intro d site
  rfl

private def gluedTerm : Section identity.expected.type :=
  DependentGlue.introduce identity.displayed identity.extension baseTerm partTerm agreement

theorem proper_face_identity_unglues : DependentGlue.unglue identity.displayed gluedTerm = baseTerm :=
  section_eq_of_member (DependentGlue.unglue_beta identity.displayed identity.extension baseTerm partTerm agreement)

private def site (side : Bool) : context.At 0 := ((), intervalEndpoint side)

private def reverse : Map context context :=
  MixedSubstitution.pairDimension (forgetDimension terminal) (DependentPaths.scopedPosition scope negative)

private def reversed := LexicalGlueType.pullFormation identity.formation reverse

theorem signed_pull_switches_the_active_vertex :
    identity.displayed.test.exposed (site false) = true ∧ identity.displayed.test.exposed (site true) = false ∧
      reversed.input.test.exposed (site false) = false ∧ reversed.input.test.exposed (site true) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

#guard identity.displayed.test.exposed (site false) && !(identity.displayed.test.exposed (site true))
#guard reversed.input.test.exposed (site true) && !(reversed.input.test.exposed (site false))

private def readUnglue : Nat :=
  let value : base.type.family.total.At 0 := (DependentGlue.unglue identity.displayed gluedTerm).member.apply (site false)
  value.2

#guard readUnglue == 7

private def readFibreCentre : Nat :=
  let value := baseTerm.member.apply (site false)
  let point := identity.extension.centre value (show identity.displayed.face.holds (site false) from rfl)
  let member : part.type.family.total.At 0 := point.piece
  member.2

theorem identity_fibre_centre_keeps_the_label : readFibreCentre = 7 := rfl

#guard readFibreCentre == 7

end LexicalGlueFormationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
