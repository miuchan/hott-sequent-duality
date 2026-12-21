import CubicalRussellStrictComposition
import CubicalRussellFibrePull

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub Dimension)

namespace CompositionInput

variable (input : CompositionInput.{u} d)

theorem rawComparison_preserves {e : Nat} (sub : CubeSub d e) :
    (input.rawComparison sub).Preserves ((input.pull sub).strictGlueRawKan (input.pull sub).fibreExtension)
      (input.strictGlueRawKan input.fibreExtension) := by
  intro n box allowed
  let comparison := input.rawDataComparison sub
  let pulled := input.pull sub
  exact comparison.cchmGlueKan_preserves pulled.cap.kan input.cap.kan pulled.upperType.kan input.upperType.kan
    (input.cap.reindex_preserves (cubeMap sub)) (input.upperRestriction_preserves sub)
    (pulled.extent.faceTest pulled.test) (input.extent.faceTest input.test)
    (pulled.extent.original_presentation pulled.allowed) (input.extent.original_presentation input.allowed)
    pulled.fibreExtension input.fibreExtension (input.fibreExtension_preserves sub) box allowed

/-- Exact equality of whole output codes under arbitrary signed
    substitution, including when the exterior remains proper. -/
theorem strictComposeCode_pull {e : Nat} (sub : CubeSub d e) :
    russellUniverse.restrict input.strictComposeCode sub = (input.pull sub).strictComposeCode :=
  input.strictComposeCode_pull_of_preserves sub (input.rawComparison_preserves sub)

end CompositionInput

def terminalContext : Presheaf.{0} where
  At _ := Unit
  restrict _ _ := ()
  identity value := by cases value; rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def universeProjection : Map russellUniverse.{u} terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

def compositionInputWithTest (box : Box universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent)
    (test : ∀ {e} (sub : CubeSub d e), Decidable (box.extent.holds sub)) : CompositionInput.{u} d where
  cap := box.cap
  extent := box.extent
  allowed := allowed
  test := test
  side := box.side
  lower sub active := box.lower sub active

noncomputable def compositionInput (box : Box universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent) : CompositionInput.{u} d :=
  compositionInputWithTest box allowed (fun sub => Classical.propDecidable (box.extent.holds sub))

theorem compositionInputWithTest_eq (box : Box universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent)
    (test : ∀ {e} (sub : CubeSub d e), Decidable (box.extent.holds sub)) :
    compositionInputWithTest box allowed test = compositionInput box allowed := by
  apply CompositionInput.equal_components
    (first := compositionInputWithTest box allowed test) (next := compositionInput box allowed) rfl rfl
  intros
  rfl

/-- An explicitly presented original face makes all subsequent box tests executable. -/
def presentationTest (box : Box universeProjection.{u} d) (guard : Dimension d)
    (presented : box.extent = Extent.formula guard) (sub : CubeSub d e) : Decidable (box.extent.holds sub) :=
  decidable_of_iff ((guard.subst sub).erase.holds [] = true) <|
    (Extent.formula_holds guard sub).symm.trans (by rw [presented])

theorem compositionInput_pull (box : Box universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent) (sub : CubeSub d e) :
    (compositionInput box allowed).pull sub = compositionInput (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  apply CompositionInput.equal_components
    (first := (compositionInput box allowed).pull sub)
    (next := compositionInput (box.pull sub) (Cofibrations.original.pull allowed sub)) rfl rfl
  intros
  rfl

/-- The Russell code presheaf is itself fibrant. The terminal
    presentation supplies a uniform Kan operation on arbitrary actual
    universe boxes. Only the choice of original-face test is classical. -/
noncomputable def universeKan : Kan Cofibrations.original universeProjection.{u} where
  compose box allowed := (compositionInput box allowed).strictComposeCode
  atUpper _ _ := Unit.ext _ _
  natural box allowed sub :=
    ((compositionInput box allowed).strictComposeCode_pull sub).trans
      (congrArg CompositionInput.strictComposeCode (compositionInput_pull box allowed sub))
  full box allowed active :=
    (russellUniverse.identity (compositionInput box allowed).strictComposeCode).symm.trans
      ((compositionInput box allowed).strictComposeCode_onSide CubeSub.identity active)

def universeDisplay : Displayed.{0,u+1} terminalContext where
  fibre {d} _ := RussellCode.{u} d
  restrict value sub := russellUniverse.restrict value sub
  identity value := heq_of_eq (russellUniverse.identity value)
  compose value first next := heq_of_eq (russellUniverse.compose value first next)
  congruent := by
    intro d e _ value first next same
    exact heq_of_eq (russellUniverse.congruent value same)

/-- The universe of small types is a fibrant type at the next size. -/
noncomputable def fibrantUniverse : Fibrant.{0,u+1} terminalContext where
  family := universeDisplay
  kan := universeKan.transfer
    ⟨fun value => value.2, fun _ _ => rfl⟩
    ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩
    (fun _ => Unit.ext _ _) (fun _ => rfl) (fun _ => Sigma.ext (Unit.ext _ _) HEq.rfl)

end NatCubical.Glue.Sections.Russell
