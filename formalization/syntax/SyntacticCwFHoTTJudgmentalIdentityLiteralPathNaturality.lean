import SyntacticCwFHoTTJudgmentalEndpointDiagonalBaseChange
import SyntacticCwFHoTTJudgmentalEndpointFibreForwardBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)

noncomputable section

private theorem inverseSquare {C : SortCategory} {A B A' B' : C.Obj}
    {top : C.Hom A B} {bottom : C.Hom A' B'} {left : C.Hom A A'} {right : C.Hom B B'}
    (topInverse : Inverse top) (bottomInverse : Inverse bottom)
    (square : C.thenDo top right = C.thenDo left bottom) :
    C.thenDo topInverse.inv left = C.thenDo right bottomInverse.inv := by
  apply Inverse.cancel_left topInverse
  apply Inverse.cancel_right bottomInverse
  let cancelTop := (C.assoc top topInverse.inv left).symm.trans
    ((congrArg (fun m => C.thenDo m left) topInverse.forward_inv).trans (C.id_then left))
  let cancelBottom := (C.assoc right bottomInverse.inv bottom).trans
    ((congrArg (C.thenDo right) bottomInverse.inv_forward).trans (C.then_id right))
  exact ((congrArg (fun m => C.thenDo m bottom) cancelTop).trans square.symm).trans
    ((C.assoc top (C.thenDo right bottomInverse.inv) bottom).trans (congrArg (C.thenDo top) cancelBottom)).symm

private abbrev K := SignatureSimplicialKanHomotopyCategory.category
private abbrev read := nativeRealization.functor
local infixr:70 " ≫ᵣ " => K.thenDo

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev new := pullFamily A u
private abbrev newA := pullMember u a
private abbrev newB := pullMember u b

/-- The inverse of the endpoint leg followed by the diagonal leg
    uses the original common Kan fibre of the reflexivity composite. -/
def endpointToSectionDiagonal (B : Family Γ) (x y : Member B) :=
  (compareEndpointFibreInverse B x y).inv ≫ᵣ read.map (compareDiagonalFibre B x y)

/-- The actual endpoint-to-diagonal comparison commutes with the
    named substitutions of both section spaces. -/
theorem endpointToSectionDiagonal_reindex :
    endpointToSectionDiagonal A a b ≫ᵣ read.map (reindexSectionDiagonalFibre A u a b) =
      read.map (reindexEndpointHammockFibre u A a b) ≫ᵣ endpointToSectionDiagonal (new u A) (newA u A a) (newB u A b) := by
  let oldBack := compareEndpointFibreInverse A a b
  let newBack := compareEndpointFibreInverse (new u A) (newA u A a) (newB u A b)
  let originalDiagonal := read.map (compareDiagonalFibre A a b)
  let pulledDiagonal := read.map (compareDiagonalFibre (new u A) (newA u A a) (newB u A b))
  let diagonalMove := read.map (reindexSectionDiagonalFibre A u a b)
  let endMove := read.map (reindexEndpointHammockFibre u A a b)
  let commonMove := read.map (reindexEndpointDiagonalCommon u A a b)
  have e : read.map (compareEndpointFibre A a b) ≫ᵣ endMove =
      commonMove ≫ᵣ read.map (compareEndpointFibre (new u A) (newA u A a) (newB u A b)) :=
    (read.map_comp _ _).symm.trans ((compareEndpointFibre_reindex u A a b).trans (read.map_comp _ _))
  have d : originalDiagonal ≫ᵣ diagonalMove = commonMove ≫ᵣ pulledDiagonal :=
    (read.map_comp _ _).symm.trans ((compareDiagonalFibre_reindex u A a b).trans (read.map_comp _ _))
  calc
    (oldBack.inv ≫ᵣ originalDiagonal) ≫ᵣ diagonalMove = oldBack.inv ≫ᵣ originalDiagonal ≫ᵣ diagonalMove :=
      K.assoc _ _ _
    _ = oldBack.inv ≫ᵣ commonMove ≫ᵣ pulledDiagonal := congrArg (K.thenDo oldBack.inv) d
    _ = (oldBack.inv ≫ᵣ commonMove) ≫ᵣ pulledDiagonal := (K.assoc _ _ _).symm
    _ = (endMove ≫ᵣ newBack.inv) ≫ᵣ pulledDiagonal := congrArg (· |> fun m => m ≫ᵣ pulledDiagonal)
      (inverseSquare oldBack newBack e)
    _ = _ := K.assoc _ _ _

/-- The paper's actual comparison from the named hammock fibre to
    literal paths commutes with arbitrary judgmental reindexing. -/
theorem endpointToLiteralSectionPaths_reindex :
    endpointToLiteralSectionPaths A a b ≫ᵣ read.map (reindexLiteralSectionPaths A u a b) =
      read.map (reindexEndpointHammockFibre u A a b) ≫ᵣ
        endpointToLiteralSectionPaths (new u A) (newA u A a) (newB u A b) := by
  let diagonal := endpointToSectionDiagonal A a b
  let newDiagonal := endpointToSectionDiagonal (new u A) (newA u A a) (newB u A b)
  let path := diagonalToLiteralSectionPaths A a b
  let newPath := diagonalToLiteralSectionPaths (new u A) (newA u A a) (newB u A b)
  let pathMove := read.map (reindexLiteralSectionPaths A u a b)
  let diagonalMove := read.map (reindexSectionDiagonalFibre A u a b)
  let endMove := read.map (reindexEndpointHammockFibre u A a b)
  calc
    (diagonal ≫ᵣ path) ≫ᵣ pathMove = diagonal ≫ᵣ path ≫ᵣ pathMove := K.assoc _ _ _
    _ = diagonal ≫ᵣ diagonalMove ≫ᵣ newPath := congrArg (K.thenDo diagonal) (diagonalToLiteralSectionPaths_reindex A u a b)
    _ = (diagonal ≫ᵣ diagonalMove) ≫ᵣ newPath := (K.assoc _ _ _).symm
    _ = (endMove ≫ᵣ newDiagonal) ≫ᵣ newPath :=
      congrArg (· |> fun m => m ≫ᵣ newPath) (endpointToSectionDiagonal_reindex u A a b)
    _ = _ := K.assoc _ _ _

/-- The entire comparison from the actual written identity roofs to
    literal simplicial paths is natural under arbitrary judgmental
    substitution in the native Kan homotopy category. The source
    reindexing keeps the original proof leg. The target reindexing
    acts on the entire path at the two substituted written points. -/
theorem identityToLiteralSectionPaths_reindex :
    identityToLiteralSectionPaths A a b ≫ᵣ read.map (reindexLiteralSectionPaths A u a b) =
      read.map (reindexFixedEndpointRoofNerve u A a b) ≫ᵣ
        identityToLiteralSectionPaths (new u A) (newA u A a) (newB u A b) := by
  let identity := read.map (identityResolvedHammockFibre A a b)
  let newIdentity := read.map (identityResolvedHammockFibre (new u A) (newA u A a) (newB u A b))
  let path := endpointToLiteralSectionPaths A a b
  let newPath := endpointToLiteralSectionPaths (new u A) (newA u A a) (newB u A b)
  let roofMove := read.map (reindexFixedEndpointRoofNerve u A a b)
  let endMove := read.map (reindexEndpointHammockFibre u A a b)
  let pathMove := read.map (reindexLiteralSectionPaths A u a b)
  have lifts : identity ≫ᵣ endMove = roofMove ≫ᵣ newIdentity :=
    (read.map_comp _ _).symm.trans
      ((identityResolvedHammockFibre_natural u A a b).trans (read.map_comp _ _))
  calc
    (identity ≫ᵣ path) ≫ᵣ pathMove = identity ≫ᵣ path ≫ᵣ pathMove := K.assoc _ _ _
    _ = identity ≫ᵣ endMove ≫ᵣ newPath := congrArg (K.thenDo identity) (endpointToLiteralSectionPaths_reindex u A a b)
    _ = (identity ≫ᵣ endMove) ≫ᵣ newPath := (K.assoc _ _ _).symm
    _ = (roofMove ≫ᵣ newIdentity) ≫ᵣ newPath := congrArg (· |> fun m => m ≫ᵣ newPath) lifts
    _ = _ := K.assoc _ _ _

/-- At each successor of the actual finite boundary tower, record the
    inverse of the original literal-path presentation and the
    commuting square at the two judgmentally substituted members. -/
def Boundary.LiteralPathCompatibility (u : Arrow Δ Γ) :
    {n : Nat} → {B : Family Γ} → Boundary Γ n B → Prop
  | _, _, .base _ => True
  | _, _, .next (A := B) earlier x y =>
    earlier.LiteralPathCompatibility u ∧
      Nonempty (Inverse (E := K) (identityToLiteralSectionPaths B x y)) ∧
      (identityToLiteralSectionPaths B x y ≫ᵣ read.map (reindexLiteralSectionPaths B u x y) =
        read.map (reindexFixedEndpointRoofNerve u B x y) ≫ᵣ
          identityToLiteralSectionPaths (pullFamily B u) (pullMember u x) (pullMember u y))

/-- The same substitution acts at every level by the literal rule of
    `Boundary.pull`. The induction retains each earlier presentation,
    then applies the naturality square to the newly written pair. -/
theorem Boundary.literalPathCompatibility (u : Arrow Δ Γ) {n : Nat} {B : Family Γ} (tower : Boundary Γ n B) :
    tower.LiteralPathCompatibility u := by
  induction tower with
  | base A => exact True.intro
  | next earlier x y known =>
    exact ⟨known, ⟨identityToLiteralSectionPathsInverse _ x y⟩, identityToLiteralSectionPaths_reindex u _ x y⟩

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
