import SyntacticCwFHammockRoofEndpointComma
import SyntacticCwFHoTTJudgmentalIdentitySectionHammocks

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open FibrantSlice (Object)
open SyntacticCwF.Hammock.RoofEndpointComma
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

variable {Γ : TelescopeContext}

private abbrev D := Judgmental.category
local infixr:70 " ≫ " => Judgmental.comp
local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

/-- The two ordered written endpoint variables over their actual
    common base context. -/
noncomputable def endpointObject (A : TypeAt Γ) : Object Γ :=
  ⟨endpoints A, classOf (leftEndpoint A) ≫ classOf (project A),
    ⟨(Classical.choice (writtenDisplay (endpointType A)).displayed).compose
      (Classical.choice (writtenDisplay A).displayed)⟩⟩

/-- The whole written path scope, with the same original base retained. -/
noncomputable def wholePathObject (A : TypeAt Γ) : Object Γ :=
  ⟨pathContext A, classOf (project (pathType A)) ≫ (endpointObject A).projection,
    ⟨(Classical.choice (writtenDisplay (pathType A)).displayed).compose
      (Classical.choice (endpointObject A).displayed)⟩⟩

noncomputable def writtenEnds (A : TypeAt Γ) : FibrantSlice.Arrow (wholePathObject A) (endpointObject A) :=
  ⟨classOf (project (pathType A)), rfl⟩

theorem writtenEnds_display (A : TypeAt Γ) : FibrantSlice.Display (writtenEnds A) :=
  (writtenDisplay (pathType A)).displayed

noncomputable def endpointLeft (A : TypeAt Γ) : FibrantSlice.Arrow (endpointObject A) (writtenDisplay A) :=
  ⟨classOf (leftEndpoint A), rfl⟩

noncomputable def endpointRight (A : TypeAt Γ) : FibrantSlice.Arrow (endpointObject A) (writtenDisplay A) :=
  ⟨classOf (rightEndpoint A), (congrArg classOf (endpoints_commute A)).symm⟩

/-- The graph boundary names the literal original endpoint tuple. -/
noncomputable def writtenBoundary (A : Family Γ) (a b : Member A) :
    FibrantSlice.Arrow (FibrantSlice.terminal Γ) (endpointObject (familyRepresentative A)) := by
  let type := familyRepresentative A
  let point := classOf (endpointTuple A a b)
  let left := classOf (leftEndpoint type)
  let projectType := classOf (project type)
  have lower : point ≫ left = classOf (endpoint A a).val := congrArg classOf (endpointTuple_source A a b)
  have outer : classOf (endpoint A a).val ≫ projectType = D.id Γ := congrArg classOf (endpoint A a).property
  exact ⟨point, (D.assoc point left projectType).symm.trans
    ((congrArg (· ≫ projectType) lower).trans outer)⟩

/-- The original written endpoint pullback, inside the actual slice.
    Its apex is exactly the displayed identity declaration, and its
    right leg reads the original whole path. -/
noncomputable def writtenEndpointPullback (A : Family Γ) (a b : Member A) :
    Pullback (D := FibrantSlice.category Γ) (writtenBoundary A a b) (writtenEnds (familyRepresentative A)) := by
  let p := fixedEndpointSquare A a b
  let P := fixedEndpointObject A a b
  let left := FibrantSlice.toTerminal P
  let type := familyRepresentative A
  let joint := classOf (project (pathType type))
  let point := classOf (endpointTuple A a b)
  let proj := (endpointObject type).projection
  have over : p.right ≫ (wholePathObject type).projection = P.projection := by
    calc
      _ = (p.right ≫ joint) ≫ proj := (D.assoc p.right joint proj).symm
      _ = (p.left ≫ point) ≫ proj := congrArg (· ≫ proj) p.square.symm
      _ = p.left ≫ point ≫ proj := D.assoc p.left point proj
      _ = p.left ≫ D.id Γ := congrArg (p.left ≫ ·) (writtenBoundary A a b).over
      _ = _ := D.then_id p.left
  let right : FibrantSlice.Arrow P (wholePathObject type) := ⟨p.right, over⟩
  let agrees {R : Object Γ} (first : FibrantSlice.Arrow R (FibrantSlice.terminal Γ))
      (next : FibrantSlice.Arrow R (wholePathObject type))
      (same : first ≫ₛ writtenBoundary A a b = next ≫ₛ writtenEnds type) :
      first.value ≫ point = next.value ≫ joint :=
    congrArg FibrantSlice.Arrow.value same
  let lift {R : Object Γ} (first : FibrantSlice.Arrow R (FibrantSlice.terminal Γ))
      (next : FibrantSlice.Arrow R (wholePathObject type))
      (same : first ≫ₛ writtenBoundary A a b = next ≫ₛ writtenEnds type) : FibrantSlice.Arrow R P :=
    ⟨p.lift first.value next.value (agrees first next same),
      (p.lift_left _ _ (agrees first next same)).trans ((D.then_id first.value).symm.trans first.over)⟩
  exact
    { apex := P
      left := left
      right := right
      square := FibrantSlice.Arrow.ext p.square
      lift := lift
      lift_left := fun first next same => FibrantSlice.Arrow.ext (p.lift_left _ _ (agrees first next same))
      lift_right := fun first next same => FibrantSlice.Arrow.ext (p.lift_right _ _ (agrees first next same))
      unique := fun first next same found leftRead rightRead => FibrantSlice.Arrow.ext
        (p.unique first.value next.value (agrees first next same) found.value
          (congrArg FibrantSlice.Arrow.value leftRead) (congrArg FibrantSlice.Arrow.value rightRead)) }

theorem writtenEndpointPullback_whole (A : Family Γ) (a b : Member A) :
    (writtenEndpointPullback A a b).right.value = (fixedEndpointSquare A a b).right := rfl

/-- Both original endpoints of the whole path read at the same
    original left section projection, with exact quotient substitutions. -/
theorem writtenEndpointPullback_ends (A : Family Γ) (a b : Member A) :
    let p := writtenEndpointPullback A a b
    (p.right ≫ₛ writtenEnds (familyRepresentative A) ≫ₛ endpointLeft (familyRepresentative A)).value =
      p.left.value ≫ classOf (endpoint A a).val ∧
    (p.right ≫ₛ writtenEnds (familyRepresentative A) ≫ₛ endpointRight (familyRepresentative A)).value =
      p.left.value ≫ classOf (endpoint A b).val :=
  fixedEndpointSquare_ends A a b

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ
private abbrev mark {X Y : Object Γ} (f : FibrantSlice.Arrow X Y) : Prop := FibrantSlice.Marked f

private theorem identityMark (Γ : TelescopeContext) :
    mark ((FibrantSlice.category Γ).id (base Γ)) := FibrantSlice.marked_identity (base Γ)

private theorem terminalUnique {R : Object Γ} (first next : FibrantSlice.Arrow R (base Γ)) : first = next :=
  (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique next).symm

/-- The actual section roofs of the written identity display map
    to the literal over-comma at the graph of the two written endpoints. -/
noncomputable def identityToEndpointComma (A : Family Γ) (a b : Member A) :=
  sectionsToComma (C := FibrantSlice.category Γ) mark (base Γ) (writtenBoundary A a b) (identityMark Γ)
    (writtenEndpointPullback A a b) terminalUnique

/-- A strict nerve isomorphism, including every original refinement
    in the homotopy-fibre candidate. -/
noncomputable def identityEndpointNerveIso (A : Family Γ) (a b : Member A) :
    Inverse (E := Simplicial.category) (Simplicial.nerveMap (identityToEndpointComma A a b)) :=
  sectionNerveIso (C := FibrantSlice.category Γ) mark (base Γ) (writtenBoundary A a b) (identityMark Γ)
    (writtenEndpointPullback A a b) terminalUnique

/-- The canonical comparison to the fixed graph boundary is a
    natural transformation of actual roof functors, with the whole
    path before evaluation of the two endpoints. -/
noncomputable def identityEndpointHomotopy (A : Family Γ) (a b : Member A) :=
  Nerve.transformationHomotopy (sectionsToBoundary (C := FibrantSlice.category Γ) mark (base Γ)
    (writtenEnds (familyRepresentative A)) (writtenBoundary A a b) (identityMark Γ)
    (writtenEndpointPullback A a b) terminalUnique)

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
