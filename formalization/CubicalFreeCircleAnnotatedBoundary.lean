import CubicalFreeChosenCircleAtoms
import CubicalAnnotatedJudgementCheck

namespace NatCubical.Glue.Sections.FreeCircleAnnotatedBoundary

open BoundSides (CubeSub Dimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr systemTyped_atom)
open FreeCircleInterpretation (forget terminal)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open FreeChosenCircle (Cube space)
open FreeChosenCirclePoints (code normal emptyBox emptyAllowed pulled_empty)

/-- Atomic codes denote genuine cubes of the free chosen circle.
The equality and restriction laws therefore also apply on a face chart. -/
abbrev circleLanguage : Language where
  family := space
  Code := CircleAtom
  denote := FreeChosenCircleAtoms.atom
  rename atom sub := atom.reindex sub
  rename_denote atom sub :=
    (FreeChosenCircle.embed_substitute (.atom atom) (systemTyped_atom atom) sub).symm
  equal := FreeChosenCircleAtoms.atomCheck
  equal_iff left right := (FreeChosenCircleAtoms.equality_iff left right).symm
  derivation atom := .given (family := space) (FreeChosenCircleAtoms.atom atom)

abbrev baseLanguage : Language where
  family := terminal.{0}
  Code _ := Unit
  denote _ := PUnit.unit
  rename _ _ := ()
  rename_denote _ _ := rfl
  equal _ _ := true
  equal_iff _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  derivation {d} _ := .given (family := terminal.{0}) (d := d) PUnit.unit

abbrev circleOver : CodedMap circleLanguage baseLanguage where
  map := forget.{0,0} space
  encode _ := ()
  sound _ := rfl

abbrev WrittenBox (d : Nat) := RawBox circleLanguage baseLanguage d

/-- Checking finds exactly the boxes with the actual lower and
whole-line overlap equalities, even on non-vertex probes. -/
theorem valid_iff (raw : WrittenBox d) :
    raw.check circleOver = true ↔ RawBox.Valid circleOver raw :=
  raw.check_iff circleOver

noncomputable def derive (raw : WrittenBox d) :
    Option ((value : Cube d) × JudgementCompiler.Value space value) :=
  raw.checkAndDerive circleOver FreeChosenCircle.kan

theorem derive_accepted (raw : WrittenBox d) :
    (derive raw).isSome = true ↔ RawBox.Valid circleOver raw :=
  raw.checkAndDerive_accepted circleOver FreeChosenCircle.kan

theorem compiled_natural {raw : WrittenBox d} (accepted : raw.check circleOver = true)
    (sub : CubeSub d e) :
    space.restrict ((raw.certify circleOver accepted).compose FreeChosenCircle.kan).compile.canonical.val sub =
      (((raw.reindex sub).certify circleOver (RawBox.check_reindex accepted sub)).compose
        FreeChosenCircle.kan).compile.canonical.val :=
  (raw.certify circleOver accepted).compose_natural sub _ FreeChosenCircle.kan

/-- Empty composition at the generic closed point increments the
complete semantic code. The theorem applies to any semantic cap. -/
theorem empty_code (cap : Cube 0) :
    code (FreeChosenCircle.kan.compose (emptyBox space cap) (emptyAllowed _ _)) = code cap + 1 := by
  let counting := FreeChosenCirclePoints.Counting.algebra
  have same : FreeChosenCircle.imageBox counting (emptyBox space cap) =
      emptyBox counting.space (FreeChosenCirclePoints.depthValue counting (code cap)) := by
    apply Box.ext_components
    · rfl
    · rfl
    · exact FreeChosenCirclePoints.observe_code counting cap
    · intro e sub first _
      exact Bool.noConfusion first
  have observed : FreeChosenCirclePoints.depthValue counting
      (code (FreeChosenCircle.kan.compose (emptyBox space cap) (emptyAllowed _ _))) =
      FreeChosenCirclePoints.depthValue counting (code cap + 1) :=
    (FreeChosenCirclePoints.observe_code counting _).symm.trans
      ((FreeChosenCircle.observe_compose counting _ _).trans (counting.kan.compose_equal same _ _))
  have atPoint := congrFun observed Fin.elim0
  exact (FreeChosenCirclePoints.Counting.depthValue_exact _).symm.trans
    (atPoint.trans (FreeChosenCirclePoints.Counting.depthValue_exact _))

/-- The closed observation of any native box is its upper side on an
active probe, and one further empty composition on its cap otherwise. -/
theorem code_compose_on {box : Box (forget.{0,0} space) d}
    (allowed : Cofibrations.original.allows box.extent) (probe : CubeSub d 0)
    (active : box.extent.holds probe) :
    code (space.restrict (FreeChosenCircle.kan.compose box allowed) probe) =
      code (space.restrict (box.side.value probe active) (CubeSub.close true)) :=
  congrArg code (FreeChosenCircle.kan.onSide box allowed probe active)

theorem code_compose_off {box : Box (forget.{0,0} space) d}
    (allowed : Cofibrations.original.allows box.extent) (probe : CubeSub d 0)
    (inactive : ¬ box.extent.holds probe) :
    code (space.restrict (FreeChosenCircle.kan.compose box allowed) probe) =
      code (space.restrict box.cap probe) + 1 :=
  (congrArg code ((FreeChosenCircle.kan.natural box allowed probe).trans
    (FreeChosenCircle.kan.compose_equal (pulled_empty box probe inactive) _ _))).trans
      (empty_code (space.restrict box.cap probe))

private theorem atom_closed (atom : CircleAtom d) (probe : CubeSub d 0) :
    code (space.restrict (FreeChosenCircleAtoms.atom atom) probe) = 0 := by
  change code (FreeChosenCircle.substitute
    (Quotient.mk _ ⟨.seed (.atom atom) _, .seed (.atom atom) _⟩ : Cube d) probe) = 0
  rw [FreeChosenCirclePoints.closed_probe_code, FreeChosenCirclePoints.depthAt,
    Expr.reindex, Expr.closedDepth]

private def hasSide (raw : WrittenBox d) (probe : CubeSub d 0) : Bool :=
  raw.rows.any fun row => (GeneratedGuard.face row.guard).check probe

private theorem hasSide_iff {raw : WrittenBox d} (checked : RawBox.Checked circleOver raw)
    (probe : CubeSub d 0) : hasSide raw probe = true ↔ checked.box.extent.holds probe := by
  rw [hasSide, List.any_eq_true, checked.extent_exact]
  exact exists_congr fun row => and_congr_right fun _ => GeneratedGuard.check_iff _ _

/-- Read back the closed result from a finite written boundary without
choosing a representative of any semantic wall or composition. -/
def closedReadback (raw : WrittenBox d) (probe : CubeSub d 0) : Option Nat :=
  if raw.check circleOver then some (if hasSide raw probe then 0 else 1) else none

theorem closedReadback_exact {raw : WrittenBox d} (accepted : raw.check circleOver = true)
    (probe : CubeSub d 0) :
    closedReadback raw probe = some (code (space.restrict
      (FreeChosenCircle.kan.compose (raw.certify circleOver accepted).box
        (raw.certify circleOver accepted).allowed) probe)) := by
  let checked := raw.certify circleOver accepted
  unfold closedReadback
  rw [ite_eq_left accepted]
  by_cases side : hasSide raw probe = true
  · rw [ite_eq_left side]
    let active := (hasSide_iff checked probe).mp side
    obtain ⟨row, member, onRow⟩ := (checked.extent_exact probe).mp active
    have value := code_compose_on checked.allowed probe active
    rw [checked.row_exact probe active row member onRow] at value
    change _ = code (space.restrict (space.restrict (FreeChosenCircleAtoms.atom row.line)
      probe.lift) (CubeSub.close true)) at value
    exact congrArg some
      (value.trans ((congrArg code (space.compose _ _ _)).trans (atom_closed _ _))).symm
  · rw [ite_eq_right side]
    have inactive := fun active => side ((hasSide_iff checked probe).mpr active)
    have value := code_compose_off checked.allowed probe inactive
    rw [checked.cap_exact] at value
    exact congrArg some (value.trans (congrArg (· + 1) (atom_closed _ _))).symm

theorem closedReadback_normal {raw : WrittenBox d} (probe : CubeSub d 0) (n : Nat)
    (read : closedReadback raw probe = some n) :
    ∃ accepted : raw.check circleOver = true,
      space.restrict (FreeChosenCircle.kan.compose (raw.certify circleOver accepted).box
        (raw.certify circleOver accepted).allowed) probe = normal n := by
  have accepted : raw.check circleOver = true := by
    by_cases accepted : raw.check circleOver = true
    · exact accepted
    · simp [closedReadback, accepted] at read
  refine ⟨accepted, (FreeChosenCirclePoints.code_eq_iff _ _).mp ?_⟩
  rw [FreeChosenCirclePoints.code_normal]
  exact Option.some.inj ((closedReadback_exact accepted probe).symm.trans read)

namespace Examples

private def guarded : WrittenBox 1 :=
  ⟨(), .base, [⟨.literal 0 true, .loop (.literal 0 true)⟩]⟩

private def wrongCap : WrittenBox 1 :=
  ⟨(), .base, [⟨.top, .loop (.literal 1 true)⟩]⟩

#guard closedReadback guarded (CubeSub.close true) == some 0
#guard closedReadback guarded (CubeSub.close false) == some 1
#guard (closedReadback wrongCap (CubeSub.close true)).isNone

end Examples

end NatCubical.Glue.Sections.FreeCircleAnnotatedBoundary
