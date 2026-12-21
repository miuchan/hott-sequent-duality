import CubicalSignatureNativeRelativeKanBoxAlgebras

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanBoxArity (boxes line)
open SignatureNativeRelativeKanBoxAlgebras (Choices kan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

variable {A B : Context.{u}} (change : Map A B) (X : Object B)

def pullback : Object A := ⟨X.project.pullback change, X.project.pullbackProjection change⟩

variable {X} {Y : Object B} (move : Move X Y)

def pullbackMove : Move (pullback change X) (pullback change Y) where
  val := ⟨fun point => ⟨(point.val.1, move.val.apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) move.property).trans point.property⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (move.val.natural point.val.2 sub))⟩
  property := rfl

theorem pullbackMove_id (X : Object B) : pullbackMove change (Move.id X) = Move.id (pullback change X) :=
  Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem pullbackMove_comp {Z : Object B} (next : Move Y Z) :
    pullbackMove change (move.thenDo next) = (pullbackMove change move).thenDo (pullbackMove change next) :=
  Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

variable (X) in
/-- Read the actual parameter, cap and wall of a pulled-back box by
forgetting the chosen lift of its parameter line. -/
def oldBox : Map (boxes (pullback change X)) (boxes X) where
  apply point := ⟨(X.project.pullbackFamilyMap change).mapBox point.val, point.property⟩
  natural point sub := Subtype.ext ((X.project.pullbackFamilyMap change).mapBox_pull point.val sub)

variable (X) in
theorem oldBox_map : (SignatureNativeRelativeKanBoxArity.map (pullbackMove change move)).thenMap (oldBox change Y) =
    (oldBox change X).thenMap (SignatureNativeRelativeKanBoxArity.map move) :=
  Map.equal_of_apply_eq fun _ => Subtype.ext (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl))

variable (chosen : Choices X)

private theorem named_over {d : Nat} (box : (boxes (pullback change X)).At d) :
    X.project.apply (chosen.fill.apply ((oldBox change X).apply box)) = change.apply box.val.parameter :=
  congrArg (fun map => map.apply ((oldBox change X).apply box)) chosen.over

/-- Pull back the whole chosen line, retaining the new parameter rather
than choosing a second filler for the same original box. -/
def choices : Choices (pullback change X) where
  fill := ⟨fun box => ⟨(box.val.parameter, chosen.fill.apply ((oldBox change X).apply box)), named_over change chosen box⟩,
    fun box sub => Subtype.ext (Prod.ext rfl
      ((chosen.fill.natural ((oldBox change X).apply box) sub).trans
        (congrArg chosen.fill.apply ((oldBox change X).natural box sub))))⟩
  over := Map.equal_of_apply_eq fun _ => rfl
  lower box := Subtype.ext (Prod.ext box.val.capAt.symm (chosen.lower ((oldBox change X).apply box)))
  side box sub active := Subtype.ext (Prod.ext (box.val.sideAt sub active).symm
    (chosen.side ((oldBox change X).apply box) sub active))

theorem choices_read {d : Nat} (box : (boxes (pullback change X)).At d) :
    (X.project.pullbackForget change).apply ((choices change chosen).fill.apply box) =
      chosen.fill.apply ((oldBox change X).apply box) := rfl

/-- The upper-face composition is exactly the ordinary CCHM operation
    reindexed along the original base change. -/
theorem kan_compose {d : Nat} (box : Box (pullback change X).project d)
    (allowed : Cofibrations.original.allows box.extent) :
    (kan (choices change chosen)).compose box allowed =
      ((kan chosen).baseChange change).compose box allowed := rfl

variable {next : Choices Y}

/-- Every strict old map of chosen whole fillers still reads the same
    whole fillers after base change, including all original sides. -/
theorem preserves_fillers
    (keeps : ∀ {d : Nat} (box : (boxes X).At d), move.val.apply (chosen.fill.apply box) =
      next.fill.apply ((SignatureNativeRelativeKanBoxArity.map move).apply box))
    {d : Nat} (box : (boxes (pullback change X)).At d) :
    (pullbackMove change move).val.apply ((choices change chosen).fill.apply box) =
      (choices change next).fill.apply ((SignatureNativeRelativeKanBoxArity.map (pullbackMove change move)).apply box) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  exact (keeps ((oldBox change X).apply box)).trans
    (congrArg next.fill.apply (congrArg (fun map => map.apply box) (oldBox_map change X move)).symm)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxBaseChange
