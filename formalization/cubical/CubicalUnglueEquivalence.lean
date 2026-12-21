import CubicalPresheafFilling
import CubicalFibreContractions
import CubicalGlueFibreBaseChange
import CubicalIdentityFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {context : Presheaf.{u}} {face : Face context} (data : Data.{u,max u v} context face)

/-- The unglue map viewed as a forward map defined on the full context.
    The source and base already have the actual presheaf restrictions. -/
def unglueData : Data.{u,max u v} context (Face.full context) :=
  fullFibreData (⟨data.unglue, fun value => value.2.base_at⟩ :
    FamilyMap data.contextMap data.baseOver (Map.identityMap context))

private theorem open_congr {left right : data.glued.At e} (same : left = right)
    (first : face.holds left.1) (next : face.holds right.1) :
    (left.2.openAt first).val = (right.2.openAt next).val := by
  subst right
  rfl

private theorem open_natural (value : data.glued.At e) (old : face.holds value.1) (sub : CubeSub e f)
    (active : face.holds (context.restrict value.1 sub)) :
    data.Part.restrict (value.2.openAt old).val sub =
      ((data.glued.restrict value sub).2.openAt active).val :=
  (value.2.natural CubeSub.identity sub _ active).trans (value.2.openAt_restrict sub active).symm

variable {base : data.Base.At d} {extent : Extent d}
variable (boundary : FibreBoundary (data := data.unglueData) base extent)
variable (opened : face.holds (data.baseOver.apply base))

include opened in
private theorem given_open (sub : CubeSub d e) (visible : extent.holds sub) :
    face.holds (boundary.piece.value sub visible).1 := by
  have coordinate : (boundary.piece.value sub visible).1 = context.restrict (data.baseOver.apply base) sub :=
    boundary.pieceAt sub visible
  exact coordinate.symm ▸ face.stable opened sub

/-- In an exposed context the original Glue boundary projects to an
    ordinary relative fibre boundary for its forward map. -/
def openBoundary : FibreBoundary (data := data) base extent where
  piece :=
    { value := fun sub active => ((boundary.piece.value sub active).2.openAt (data.given_open boundary opened sub active)).val
      natural := fun sub next active after =>
        (data.open_natural (boundary.piece.value sub active) (data.given_open boundary opened sub active) next
          (face.stable (data.given_open boundary opened sub active) next)).trans
          (data.open_congr (boundary.piece.natural sub next active after) _
            (data.given_open boundary opened (sub.thenDo next) after))
      congruent := fun same first after =>
        data.open_congr (boundary.piece.congruent same first after) _ _ }
  path := boundary.path
  pathAt := boundary.pathAt
  lower := boundary.lower
  upper sub active := (boundary.upper sub active).trans
    (congrArg Value.base (data.fromPart_openAt (boundary.piece.value sub active).2
      (data.given_open boundary opened sub active))).symm

theorem openBoundary_pull (sub : CubeSub d e) (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    (data.openBoundary boundary opened).pull sub = data.openBoundary (boundary.pull sub) after := by
  apply eq_of_heq
  apply FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intros
    rfl

namespace Unglue

variable {data} {base : data.Base.At d} {extent : Extent d}
variable (boundary : FibreBoundary (data := data.unglueData) base extent)
variable {cof : Cofibrations} (extension : FibreExtension (data := data) (cof := cof))
variable (allowed : cof.allows extent)

abbrev inner := Extent.atParameter face (data.baseOver.apply base)

private theorem at_face (sub : CubeSub d e) (active : (inner (data := data) (base := base)).holds sub) :
    face.holds (data.baseOver.apply (data.Base.restrict base sub)) :=
  (data.baseOver.natural base sub) ▸ active

theorem inner_pull {e : Nat} (sub : CubeSub d e) :
    inner (data := data) (base := data.Base.restrict base sub) = (inner (data := data) (base := base)).pull sub :=
  (congrArg (Extent.atParameter face) (data.baseOver.natural base sub).symm).trans
    (Extent.at_restrict face (data.baseOver.apply base) sub)

def localExtension (sub : CubeSub d e) (active : (inner (data := data) (base := base)).holds sub) :
    FibrePoint (data := data) (data.Base.restrict base sub) :=
  extension.extend _ _ (at_face sub active) (cof.pull allowed sub)
    (data.openBoundary (boundary.pull sub) (at_face sub active))

private theorem openBoundary_heq {b nextBase : data.Base.At e} {phi nextExtent : Extent e}
    {first : FibreBoundary (data := data.unglueData) b phi}
    {next : FibreBoundary (data := data.unglueData) nextBase nextExtent}
    (bases : b = nextBase) (exts : phi = nextExtent) (same : HEq first next)
    (firstOpen : face.holds (data.baseOver.apply b)) (nextOpen : face.holds (data.baseOver.apply nextBase)) :
    HEq (data.openBoundary first firstOpen) (data.openBoundary next nextOpen) := by
  subst nextBase nextExtent
  cases same
  rfl

theorem localExtension_piece_pull (sub : CubeSub d e) (further : CubeSub e f)
    (active : (inner (data := data) (base := base)).holds sub)
    (moved : (inner (data := data) (base := base)).holds (sub.thenDo further)) :
    data.Part.restrict (localExtension boundary extension allowed sub active).piece further =
      (localExtension boundary extension allowed (sub.thenDo further) moved).piece := by
  let upper := at_face (data := data) sub active
  let opened := data.openBoundary (boundary.pull sub) upper
  let furtherOpen := face.stable upper further
  have atFurther : face.holds (data.baseOver.apply (data.Base.restrict (data.Base.restrict base sub) further)) :=
    data.baseOver.natural (data.Base.restrict base sub) further ▸ furtherOpen
  have extents : (extent.pull sub).pull further = extent.pull (sub.thenDo further) :=
    extent.pull_compose_extent sub further
  have matchBoundary : HEq (opened.pull further) (data.openBoundary (boundary.pull (sub.thenDo further)) (at_face _ moved)) :=
    (heq_of_eq (data.openBoundary_pull (boundary.pull sub) upper further atFurther)).trans
      (openBoundary_heq (data.Base.compose base sub further) extents (boundary.pull_compose_heq sub further)
        atFurther (at_face _ moved))
  exact (extension.pieceNatural _ _ upper (cof.pull allowed sub) opened further atFurther).trans
    (extension.piece_congr (data.Base.compose base sub further) extents matchBoundary atFurther
      (at_face _ moved) _ _)

theorem localExtension_path_pull (sub : CubeSub d e) (further : CubeSub e f)
    (active : (inner (data := data) (base := base)).holds sub)
    (moved : (inner (data := data) (base := base)).holds (sub.thenDo further)) :
    data.Base.restrict (localExtension boundary extension allowed sub active).path further.lift =
      (localExtension boundary extension allowed (sub.thenDo further) moved).path := by
  let upper := at_face (data := data) sub active
  let opened := data.openBoundary (boundary.pull sub) upper
  let furtherOpen := face.stable upper further
  have atFurther : face.holds (data.baseOver.apply (data.Base.restrict (data.Base.restrict base sub) further)) :=
    data.baseOver.natural (data.Base.restrict base sub) further ▸ furtherOpen
  have extents : (extent.pull sub).pull further = extent.pull (sub.thenDo further) :=
    extent.pull_compose_extent sub further
  have matchBoundary : HEq (opened.pull further) (data.openBoundary (boundary.pull (sub.thenDo further)) (at_face _ moved)) :=
    (heq_of_eq (data.openBoundary_pull (boundary.pull sub) upper further atFurther)).trans
      (openBoundary_heq (data.Base.compose base sub further) extents (boundary.pull_compose_heq sub further)
        atFurther (at_face _ moved))
  exact (extension.pathNatural _ _ upper (cof.pull allowed sub) opened further atFurther).trans
    (extension.path_congr (data.Base.compose base sub further) extents matchBoundary atFurther
      (at_face _ moved) _ _)

private theorem pull_boundary_congr {first next : CubeSub d e} (same : CubeEquivalent first next) :
    HEq (boundary.pull first) (boundary.pull next) := by
  have matchExtent : extent.pull first = extent.pull next :=
    Extent.ext_holds fun further => extent.congruent (same.after further)
  apply FibreBoundary.heq_fields (left := boundary.pull first) (right := boundary.pull next)
    (data.Base.congruent base same) matchExtent
  · intro f further before after
    exact boundary.piece.congruent (same.after further) before after
  · intro f further before after
    exact boundary.path.congruent (same.after further) before after

private theorem local_inputs_congr {first next : CubeSub d e} (same : CubeEquivalent first next)
    (active : (inner (data := data) (base := base)).holds first)
    (after : (inner (data := data) (base := base)).holds next) :
    HEq (data.openBoundary (boundary.pull first) (at_face first active))
      (data.openBoundary (boundary.pull next) (at_face next after)) :=
  openBoundary_heq (data.Base.congruent base same)
    (Extent.ext_holds fun further => extent.congruent (same.after further))
    (pull_boundary_congr boundary same) (at_face first active) (at_face next after)

def partialPiece : Partial data.Part (inner (data := data) (base := base)) where
  value sub active := (localExtension boundary extension allowed sub active).piece
  natural := localExtension_piece_pull boundary extension allowed
  congruent := by
    intro e first next same active after
    exact extension.piece_congr (data.Base.congruent base same)
      (Extent.ext_holds fun further => extent.congruent (same.after further))
      (local_inputs_congr boundary same active after) (at_face first active) (at_face next after)
      (cof.pull allowed first) (cof.pull allowed next)

def partialPath : Wall data.Base (inner (data := data) (base := base)) where
  value sub active := (localExtension boundary extension allowed sub active).path
  natural := localExtension_path_pull boundary extension allowed
  congruent := by
    intro e first next same active after
    exact extension.path_congr (data.Base.congruent base same)
      (Extent.ext_holds fun further => extent.congruent (same.after further))
      (local_inputs_congr boundary same active after) (at_face first active) (at_face next after)
      (cof.pull allowed first) (cof.pull allowed next)

private theorem identity_allowed (sub : CubeSub d e) (active : extent.holds sub) :
    (extent.pull sub).holds CubeSub.identity := by
  change extent.holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity]
  exact active

private theorem cubeEquality_equiv {first next : CubeSub d e} (same : first = next) :
    CubeEquivalent first next :=
  fun coordinate valuation => congrArg (fun sub : CubeSub d e => (sub coordinate).erase.eval valuation) same

private theorem piece_exposed (sub : CubeSub d e) (opened : (inner (data := data) (base := base)).holds sub)
    (visible : extent.holds sub) : face.holds (boundary.piece.value sub visible).1 := by
  have position : (boundary.piece.value sub visible).1 = context.restrict (data.baseOver.apply base) sub :=
    boundary.pieceAt sub visible
  exact position.symm ▸ opened

theorem partialPiece_on_given (sub : CubeSub d e) (opened : (inner (data := data) (base := base)).holds sub)
    (visible : extent.holds sub) :
    (partialPiece boundary extension allowed).value sub opened =
      ((boundary.piece.value sub visible).2.openAt (piece_exposed boundary sub opened visible)).val := by
  let localBoundary := data.openBoundary (boundary.pull sub) (at_face sub opened)
  let visibleHere := identity_allowed sub visible
  have exactPiece := extension.pieceBoundary _ _ (at_face sub opened) (cof.pull allowed sub) localBoundary
    CubeSub.identity visibleHere
  rw [data.Part.identity] at exactPiece
  exact exactPiece.trans (data.open_congr
    (boundary.piece.congruent (cubeEquality_equiv (cube_right_identity sub)) visibleHere visible)
    (data.given_open (boundary.pull sub) (at_face sub opened) CubeSub.identity visibleHere)
    (piece_exposed boundary sub opened visible))

theorem partialPath_on_given (sub : CubeSub d e) (opened : (inner (data := data) (base := base)).holds sub)
    (visible : extent.holds sub) :
    (partialPath boundary extension allowed).value sub opened = boundary.path.value sub visible := by
  let localBoundary := data.openBoundary (boundary.pull sub) (at_face sub opened)
  let visibleHere := identity_allowed sub visible
  have chosen := extension.pathBoundary _ _ (at_face sub opened) (cof.pull allowed sub) localBoundary
    CubeSub.identity visibleHere
  rw [cube_lift_identity, data.Base.identity] at chosen
  exact chosen.trans (boundary.path.value_congr (cube_right_identity sub) visibleHere visible)

private theorem localBoundary_pull_again (sub : CubeSub d e) (further : CubeSub e f)
    (before : (inner (data := data) (base := base)).holds (sub.thenDo further))
    (after : (inner (data := data) (base := data.Base.restrict base sub)).holds further) :
    HEq (data.openBoundary (boundary.pull (sub.thenDo further)) (at_face _ before))
      (data.openBoundary ((boundary.pull sub).pull further) (at_face _ after)) :=
  openBoundary_heq (data.Base.compose base sub further).symm (extent.pull_compose_extent sub further).symm
    (boundary.pull_compose_heq sub further).symm (at_face _ before) (at_face _ after)

theorem partialPiece_pull (sub : CubeSub d e) (further : CubeSub e f)
    (before : (inner (data := data) (base := base)).holds (sub.thenDo further))
    (after : (inner (data := data) (base := data.Base.restrict base sub)).holds further) :
    (partialPiece boundary extension allowed).value (sub.thenDo further) before =
      (partialPiece (boundary.pull sub) extension (cof.pull allowed sub)).value further after :=
  extension.piece_congr (data.Base.compose base sub further).symm (extent.pull_compose_extent sub further).symm
    (localBoundary_pull_again boundary sub further before after) (at_face _ before) (at_face _ after)
    (cof.pull allowed (sub.thenDo further)) (cof.pull (cof.pull allowed sub) further)

theorem partialPath_pull (sub : CubeSub d e) (further : CubeSub e f)
    (before : (inner (data := data) (base := base)).holds (sub.thenDo further))
    (after : (inner (data := data) (base := data.Base.restrict base sub)).holds further) :
    (partialPath boundary extension allowed).value (sub.thenDo further) before =
      (partialPath (boundary.pull sub) extension (cof.pull allowed sub)).value further after :=
  extension.path_congr (data.Base.compose base sub further).symm (extent.pull_compose_extent sub further).symm
    (localBoundary_pull_again boundary sub further before after) (at_face _ before) (at_face _ after)
    (cof.pull allowed (sub.thenDo further)) (cof.pull (cof.pull allowed sub) further)

variable (test : face.Test)

def innerDecidable (sub : CubeSub d e) : Decidable ((inner (data := data) (base := base)).holds sub) :=
  decidable_of_iff (test.exposed (context.restrict (data.baseOver.apply base) sub) = true) (test.exposed_iff _)

def wall : Wall data.Base ((inner (data := data) (base := base)).union extent) :=
  @Wall.union _ _ _ _ (partialPath boundary extension allowed) boundary.path
    (fun {_} sub => innerDecidable (base := base) test sub) (partialPath_on_given boundary extension allowed)

theorem wall_inner (sub : CubeSub d e) (active : (inner (data := data) (base := base)).holds sub) :
    (wall boundary extension allowed test).value sub (.inl active) = (partialPath boundary extension allowed).value sub active := by
  letI {e} (further : CubeSub d e) := innerDecidable (base := base) test further
  exact Wall.union_left _ _ (partialPath_on_given boundary extension allowed) sub active

theorem wall_given (sub : CubeSub d e) (active : extent.holds sub) :
    (wall boundary extension allowed test).value sub (.inr active) = boundary.path.value sub active := by
  letI {e} (further : CubeSub d e) := innerDecidable (base := base) test further
  exact Wall.union_right _ _ (partialPath_on_given boundary extension allowed) sub active

theorem extension_path_at (sub : CubeSub d e) (active : (inner (data := data) (base := base)).holds sub) :
    data.baseOver.apply ((partialPath boundary extension allowed).value sub active) =
      context.restrict (data.baseOver.apply base) (sub.thenDo CubeSub.weaken) := by
  exact ((localExtension boundary extension allowed sub active).pathAt).trans
    ((congrArg (fun parameter => context.restrict parameter CubeSub.weaken) (data.baseOver.natural base sub).symm).trans
      (context.compose (data.baseOver.apply base) sub CubeSub.weaken))

/-- The two actual lines agree on the intersection and form a box
    in the constant base family with the original target as cap. -/
def fillBox : Box data.baseOver d where
  parameter := context.restrict (data.baseOver.apply base) CubeSub.weaken
  extent := (inner (data := data) (base := base)).union extent
  cap := base
  side := wall boundary extension allowed test
  capAt := (restrict_weaken_close context (data.baseOver.apply base) false).symm
  sideAt sub active := by
    rw [context.compose, weaken_lift]
    rcases active with exposed | given
    · exact (congrArg data.baseOver.apply (wall_inner boundary extension allowed test sub exposed)).trans
        (extension_path_at boundary extension allowed sub exposed)
    · exact (congrArg data.baseOver.apply (wall_given boundary extension allowed test sub given)).trans
        (boundary.pathAt sub given)
  lower sub active := by
    rcases active with exposed | given
    · exact (congrArg (fun value => data.Base.restrict value (CubeSub.close false))
        (wall_inner boundary extension allowed test sub exposed)).trans
        (localExtension boundary extension allowed sub exposed).lower
    · exact (congrArg (fun value => data.Base.restrict value (CubeSub.close false))
        (wall_given boundary extension allowed test sub given)).trans (boundary.lower sub given)

theorem fillBox_pull (sub : CubeSub d e) :
    (fillBox boundary extension allowed test).pull sub = fillBox (boundary.pull sub) extension (cof.pull allowed sub) test := by
  apply Box.ext_components
  · change context.restrict (context.restrict (data.baseOver.apply base) CubeSub.weaken) sub.lift =
      context.restrict (data.baseOver.apply (data.Base.restrict base sub)) CubeSub.weaken
    exact (restrict_weaken_lift context (data.baseOver.apply base) sub).trans
      (congrArg (fun value => context.restrict value CubeSub.weaken) (data.baseOver.natural base sub))
  · apply Extent.ext_holds
    intro f further
    change (inner (data := data) (base := base)).holds (sub.thenDo further) ∨ extent.holds (sub.thenDo further) ↔
      (inner (data := data) (base := data.Base.restrict base sub)).holds further ∨ (extent.pull sub).holds further
    rw [inner_pull]
  · rfl
  · intro f further before after
    change (wall boundary extension allowed test).value (sub.thenDo further) before =
      (wall (boundary.pull sub) extension (cof.pull allowed sub) test).value further after
    rcases before with exposed | given
    · have moved : (inner (data := data) (base := data.Base.restrict base sub)).holds further := by
        rw [inner_pull]
        exact exposed
      exact (wall_inner boundary extension allowed test (sub.thenDo further) exposed).trans
        ((partialPath_pull boundary extension allowed sub further exposed moved).trans
          (wall_inner (boundary.pull sub) extension (cof.pull allowed sub) test further moved).symm)
    · exact (wall_given boundary extension allowed test (sub.thenDo further) given).trans
        (wall_given (boundary.pull sub) extension (cof.pull allowed sub) test further given).symm

variable (baseKan : Kan cof data.baseOver)
variable (innerAllowed : cof.allows (inner (data := data) (base := base)))

def baseResult : data.Base.At d :=
  baseKan.compose (fillBox boundary extension allowed test) (cof.union innerAllowed allowed)

theorem baseResult_at :
    data.baseOver.apply (baseResult boundary extension allowed test baseKan innerAllowed) = data.baseOver.apply base :=
  (baseKan.atUpper _ _).trans (restrict_weaken_close context (data.baseOver.apply base) true)

theorem baseResult_inner (sub : CubeSub d e) (active : (inner (data := data) (base := base)).holds sub) :
    data.Base.restrict (baseResult boundary extension allowed test baseKan innerAllowed) sub =
      data.forward.apply ((partialPiece boundary extension allowed).value sub active) :=
  (baseKan.onSide (fillBox boundary extension allowed test) (cof.union innerAllowed allowed) sub (.inl active)).trans
    ((congrArg (fun value => data.Base.restrict value (CubeSub.close true))
      (wall_inner boundary extension allowed test sub active)).trans
      (localExtension boundary extension allowed sub active).upper)

theorem baseResult_given (sub : CubeSub d e) (active : extent.holds sub) :
    data.Base.restrict (baseResult boundary extension allowed test baseKan innerAllowed) sub =
      (boundary.piece.value sub active).2.base :=
  (baseKan.onSide (fillBox boundary extension allowed test) (cof.union innerAllowed allowed) sub (.inr active)).trans
    ((congrArg (fun value => data.Base.restrict value (CubeSub.close true))
      (wall_given boundary extension allowed test sub active)).trans (boundary.upper sub active))

def resultValue : data.Value (data.baseOver.apply base) where
  base := baseResult boundary extension allowed test baseKan innerAllowed
  base_at := baseResult_at boundary extension allowed test baseKan innerAllowed
  pieces := (partialPiece boundary extension allowed).value
  natural := (partialPiece boundary extension allowed).natural
  congruent := (partialPiece boundary extension allowed).congruent
  agrees sub active := (baseResult_inner boundary extension allowed test baseKan innerAllowed sub active).symm

theorem resultValue_given (sub : CubeSub d e) (visible : extent.holds sub) :
    data.glued.restrict (⟨data.baseOver.apply base, resultValue boundary extension allowed test baseKan innerAllowed⟩) sub =
      boundary.piece.value sub visible := by
  have site : context.restrict (data.baseOver.apply base) sub = (boundary.piece.value sub visible).1 :=
    (boundary.pieceAt sub visible).symm
  apply Sigma.ext site
  apply Value.heq_components site
  · exact baseResult_given boundary extension allowed test baseKan innerAllowed sub visible
  · intro f next before after
    let target := boundary.piece.value sub visible
    let shown := extent.stable visible next
    have moved : (inner (data := data) (base := base)).holds (sub.thenDo next) := by
      change face.holds (context.restrict (data.baseOver.apply base) (sub.thenDo next))
      exact context.compose (data.baseOver.apply base) sub next ▸ before
    have exactValue := boundary.piece.natural sub next visible shown
    exact (partialPiece_on_given boundary extension allowed (sub.thenDo next) moved shown).trans
      ((data.open_congr exactValue after (piece_exposed boundary (sub.thenDo next) moved shown)).symm.trans
        (target.2.openAt_restrict next after))

theorem resultValue_pull (sub : CubeSub d e)
    (nextAllowed : cof.allows (inner (data := data) (base := data.Base.restrict base sub))) :
    data.glued.restrict ⟨data.baseOver.apply base, resultValue boundary extension allowed test baseKan innerAllowed⟩ sub =
      ⟨data.baseOver.apply (data.Base.restrict base sub),
        resultValue (boundary.pull sub) extension (cof.pull allowed sub) test baseKan nextAllowed⟩ := by
  have site := data.baseOver.natural base sub
  apply Sigma.ext site
  apply Value.heq_components site
  · exact (baseKan.natural (fillBox boundary extension allowed test) (cof.union innerAllowed allowed) sub).trans
      (baseKan.compose_equal (fillBox_pull boundary extension allowed test sub) _ (cof.union nextAllowed (cof.pull allowed sub)))
  · intro f further first after
    exact partialPiece_pull boundary extension allowed sub further _ after

variable (filling : Filling baseKan)

def result : FibrePoint (data := data.unglueData) base where
  piece := ⟨data.baseOver.apply base, resultValue boundary extension allowed test baseKan innerAllowed⟩
  path := filling.fill (fillBox boundary extension allowed test) (cof.union innerAllowed allowed)
  pathAt := filling.atParameter _ _
  lower := filling.lower _ _
  upper := filling.upper _ _

theorem result_path_given (sub : CubeSub d e) (visible : extent.holds sub) :
    data.Base.restrict (result boundary extension allowed test baseKan innerAllowed filling).path sub.lift =
      boundary.path.value sub visible :=
  (filling.onSide (fillBox boundary extension allowed test) (cof.union innerAllowed allowed) sub (.inr visible)).trans
    (wall_given boundary extension allowed test sub visible)

theorem result_path_pull (sub : CubeSub d e)
    (nextAllowed : cof.allows (inner (data := data) (base := data.Base.restrict base sub))) :
    data.Base.restrict (result boundary extension allowed test baseKan innerAllowed filling).path sub.lift =
      (result (boundary.pull sub) extension (cof.pull allowed sub) test baseKan nextAllowed filling).path :=
  (filling.natural (fillBox boundary extension allowed test) (cof.union innerAllowed allowed) sub).trans
    (filling.fill_equal (fillBox_pull boundary extension allowed test sub) _ (cof.union nextAllowed (cof.pull allowed sub)))

end Unglue

variable (test : face.Test) (baseKan : Kan Cofibrations.original data.baseOver)
variable (originalFace : ∀ {d} (parameter : context.At d), Cofibrations.original.allows (Extent.atParameter face parameter))
variable (extension : FibreExtension (data := data) (cof := Cofibrations.original))

private def extendUnglue (base : data.Base.At d) (extent : Extent d)
    (allowed : Cofibrations.original.allows extent) (boundary : FibreBoundary (data := data.unglueData) base extent) :
    FibrePoint (data := data.unglueData) base :=
  Unglue.result boundary extension allowed test baseKan (originalFace (data.baseOver.apply base)) baseKan.cchmFilling

/-- CCHM Theorem 9 in the relative extension formulation. The chosen
    extension keeps the actual given Glue values and the whole given paths. -/
def unglueFibreExtension : FibreExtension (data := data.unglueData) (cof := Cofibrations.original) where
  extend base extent _ allowed boundary := data.extendUnglue test baseKan originalFace extension base extent allowed boundary
  pieceBoundary := by
    intro d e base extent _ allowed boundary sub visible
    exact Unglue.resultValue_given (data := data) (base := base) boundary extension allowed test baseKan
      (originalFace (data.baseOver.apply base)) sub visible
  pathBoundary := by
    intro d e base extent _ allowed boundary sub visible
    exact Unglue.result_path_given (data := data) (base := base) boundary extension allowed test baseKan
      (originalFace (data.baseOver.apply base)) baseKan.cchmFilling sub visible
  pieceNatural := by
    intro d e base extent _ allowed boundary sub _
    exact Unglue.resultValue_pull (data := data) (base := base) boundary extension allowed test baseKan
      (originalFace (data.baseOver.apply base)) sub (originalFace (data.baseOver.apply (data.Base.restrict base sub)))
  pathNatural := by
    intro d e base extent _ allowed boundary sub _
    exact Unglue.result_path_pull (data := data) (base := base) boundary extension allowed test baseKan
      (originalFace (data.baseOver.apply base)) baseKan.cchmFilling sub
      (originalFace (data.baseOver.apply (data.Base.restrict base sub)))

private def exposeUnglueBase : Map data.Base data.unglueData.exposedBase :=
  ⟨fun base => ⟨base, True.intro⟩, fun _ _ => rfl⟩

/-- A natural inverse up to the two actual cubical homotopies, obtained
    from the contraction of each fibre of unglue. -/
def unglueInverse : Map data.Base data.glued :=
  (data.exposeUnglueBase).thenMap (data.unglueFibreExtension test baseKan originalFace extension).inverseOnFace

theorem unglueInverse_at (base : data.Base.At d) :
    ((data.unglueInverse test baseKan originalFace extension).apply base).1 = data.baseOver.apply base :=
  ((data.unglueFibreExtension test baseKan originalFace extension).centre base True.intro).pieceAt

def unglueBasePath (base : data.Base.At d) : data.Base.At (d+1) :=
  (data.unglueFibreExtension test baseKan originalFace extension).rightPath ⟨base, True.intro⟩

theorem unglueBasePath_at (base : data.Base.At d) :
    data.baseOver.apply (data.unglueBasePath test baseKan originalFace extension base) =
      context.restrict (data.baseOver.apply base) CubeSub.weaken :=
  ((data.unglueFibreExtension test baseKan originalFace extension).centre base True.intro).pathAt

theorem unglueBasePath_end (base : data.Base.At d) (side : Bool) :
    data.Base.restrict (data.unglueBasePath test baseKan originalFace extension base) (CubeSub.close side) =
      if side then data.unglue.apply ((data.unglueInverse test baseKan originalFace extension).apply base) else base :=
  (data.unglueFibreExtension test baseKan originalFace extension).rightPath_end ⟨base, True.intro⟩ side

theorem unglueBasePath_natural (base : data.Base.At d) (sub : CubeSub d e) :
    data.Base.restrict (data.unglueBasePath test baseKan originalFace extension base) sub.lift =
      data.unglueBasePath test baseKan originalFace extension (data.Base.restrict base sub) :=
  (data.unglueFibreExtension test baseKan originalFace extension).rightPath_natural ⟨base, True.intro⟩ sub

def unglueMemberPath (value : data.glued.At d) : data.glued.At (d+1) :=
  (data.unglueFibreExtension test baseKan originalFace extension).leftPath value

theorem unglueMemberPath_at (value : data.glued.At d) :
    (data.unglueMemberPath test baseKan originalFace extension value).1 = context.restrict value.1 CubeSub.weaken := by
  let chosen := data.unglueFibreExtension test baseKan originalFace extension
  let base := data.unglue.apply value
  exact ((chosen.contract base True.intro (FibreExtension.reflexivePoint (data := data.unglueData) value)).pieceAt).trans
    ((data.baseOver.natural base CubeSub.weaken).symm.trans
      (congrArg (fun point => context.restrict point CubeSub.weaken) value.2.base_at))

theorem unglueMemberPath_end (value : data.glued.At d) (side : Bool) :
    data.glued.restrict (data.unglueMemberPath test baseKan originalFace extension value) (CubeSub.close side) =
      if side then value else (data.unglueInverse test baseKan originalFace extension).apply (data.unglue.apply value) :=
  (data.unglueFibreExtension test baseKan originalFace extension).leftPath_end value side

theorem unglueMemberPath_natural (value : data.glued.At d) (sub : CubeSub d e) :
    data.glued.restrict (data.unglueMemberPath test baseKan originalFace extension value) sub.lift =
      data.unglueMemberPath test baseKan originalFace extension (data.glued.restrict value sub) :=
  (data.unglueFibreExtension test baseKan originalFace extension).leftPath_natural value sub

end Data

end NatCubical.Glue.Sections
