import SyntacticCwFHammockSuccessorRealization
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C D : SortCategory.{u,u}} (F : Functor C D)
variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)
variable (covers : ∀ {A B} (f : C.Hom A B), V f → W (F.map f)) (X Y : C.Obj)

/-- The original functor on roofs keeps the two commuting triangles. -/
def mapRoof : Functor (Cocycle.category V X Y) (Cocycle.category W (F.obj X) (F.obj Y)) where
  obj roof := ⟨F.obj roof.apex, F.map roof.left, F.map roof.right, covers roof.left roof.cover⟩
  map {_ next} f :=
    ⟨F.map f.value, (F.map_comp f.value next.left).symm.trans (congrArg F.map f.left),
     (F.map_comp f.value next.right).symm.trans (congrArg F.map f.right)⟩
  map_id roof := Cocycle.Refinement.ext W (F.map_id roof.apex)
  map_comp f g := Cocycle.Refinement.ext W (F.map_comp f.value g.value)

variable (M : Marking C) (N : Marking D)
variable (keeps : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f))
variable (refineSource : ∀ {a b : Cocycle V X Y}, (f : Cocycle.Refinement V a b) → M.weak f.value)
variable (refineTarget : ∀ {a b : Cocycle W (F.obj X) (F.obj Y)}, (f : Cocycle.Refinement W a b) → N.weak f.value)
variable (markSource : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
variable (markTarget : ∀ {A B} (f : D.Hom A B), W f → N.weak f)

private theorem markedHom_heq {n : Nat} {A B A' B' : Column N n} (sources : A = A') (targets : B = B')
    {f : Edge (Column.marking N n) .backward B A} {g : Edge (Column.marking N n) .backward B' A'}
    (same : HEq f.val g.val) : HEq f g := by
  cases sources
  cases targets
  exact heq_of_eq (Subtype.ext (eq_of_heq same))

private theorem cons_heq {A B E A' B' E' : D.Obj} {direction : Direction}
    (source : A = A') (middle : B = B') (target : E = E')
    {left : Edge N direction A B} {right : Edge N direction A' B'} {tail : Word N B E} {rest : Word N B' E'}
    (heads : HEq left right) (tails : HEq tail rest) :
    HEq (Word.cons direction left tail) (Word.cons direction right rest) := by
  cases source
  cases middle
  cases target
  cases eq_of_heq heads
  cases eq_of_heq tails
  rfl

private theorem nil_heq {A B : D.Obj} (same : A = B) :
    HEq (Word.nil (M := N) A) (Word.nil (M := N) B) := by
  cases same
  rfl

/-- Before reduction the marked functor maps the original two legs and
    apex column. The constant-column comparisons only reidentify the
    exterior endpoints. -/
theorem mappedRoofWord {n : Nat} (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    LengthFiltration.mappedWord M N F keeps X Y (word M V refineSource markSource s) =
      word N W refineTarget markTarget (s.comp (mapRoof F V W covers X Y)) := by
  let Cₙ := Column.mapFunctor N F keeps n
  let target := s.comp (mapRoof F V W covers X Y)
  have leftEnd := Column.map_constant N F keeps n X
  have rightEnd := Column.map_constant N F keeps n Y
  have apex : Cₙ.obj (apexColumn M V refineSource s) = apexColumn N W refineTarget target := rfl
  let left := leftLeg M V refineSource s
  let right := rightLeg M V refineSource s
  let leftNew := leftLeg N W refineTarget target
  let rightNew := rightLeg N W refineTarget target
  have backward : HEq
      (⟨Cₙ.map left, Column.map_marked N F keeps (leftLeg_marked M V refineSource markSource s)⟩ :
        Edge (Column.marking N n) .backward (Cₙ.obj (Column.constant M n X)) (Cₙ.obj (apexColumn M V refineSource s)))
      (⟨leftNew, leftLeg_marked N W refineTarget markTarget target⟩ :
        Edge (Column.marking N n) .backward (Column.constant N n (F.obj X)) (apexColumn N W refineTarget target)) :=
    markedHom_heq N apex leftEnd (Column.hom_heq apex leftEnd (fun _ => HEq.rfl))
  have forward : HEq (Cₙ.map right) rightNew := Column.hom_heq apex rightEnd (fun _ => HEq.rfl)
  have nil := nil_heq (Column.marking N n) rightEnd
  have raw := cons_heq (Column.marking N n) (direction := .backward) leftEnd apex rightEnd backward
    (cons_heq (Column.marking N n) (direction := .forward) apex rightEnd rightEnd forward nil)
  exact eq_of_heq ((LengthFiltration.mappedWord_heq M N F keeps X Y _).trans raw)

/-- The original quotient comparison of roofs with hammocks commutes
    strictly with any marked functor preserving the denominators. -/
theorem toHammock_natural :
    (toHammock M V refineSource markSource).thenMap (mapMappingSpace N F keeps X Y) =
      (Simplicial.nerveMap (mapRoof F V W covers X Y)).thenMap (toHammock N W refineTarget markTarget) :=
  Simplicial.Map.ext fun simplex =>
    (LengthFiltration.mapped_reduce M N F keeps X Y _).trans
      (congrArg Word.reduce (mappedRoofWord F V W covers X Y M N keeps refineSource refineTarget markSource markTarget simplex))

end SyntacticCwF.Hammock.RoofWords
