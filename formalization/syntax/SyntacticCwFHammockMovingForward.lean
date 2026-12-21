import SyntacticCwFHammockRepresentableDegrees
import CubicalSignatureSimplicialBarChange
import CubicalSignatureMarkedOnlyNerves

namespace SyntacticCwF.Hammock.MovingForward

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping (transformation_ext)
open NatCubical.Glue.Sections.SignatureSimplicialRepresentableBar (Simplex diagram)
open NatCubical.Glue.Sections.SignatureSimplicialBarChange (names reindex)
open NatCubical.Glue.Sections.SignatureMarkedOnlyNerves
open RepresentableDegrees (nameLast nameLast_reads readLast_names)

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (M : Marking C) (P : Functor J C)
local infixr:70 " ≫ " => C.thenDo

/-- Append an arbitrary original forward arrow to the last
    represented object of a moving prefix. -/
structure Forward where
  earlier : J.Obj
  target : C.Obj
  forward : C.Hom (P.obj earlier) target

/-- The old prefix arrow and the original marked target arrow form a
    literal square with the moving forward arrow. -/
structure Move (a b : Forward P) where
  earlier : J.Hom a.earlier b.earlier
  target : C.Hom a.target b.target
  marked : M.weak target
  square : a.forward ≫ target = P.map earlier ≫ b.forward

private theorem Move.ext {a b : Forward P} {f g : Move M P a b}
    (earlier : f.earlier = g.earlier) (target : f.target = g.target) : f = g := by
  cases f
  cases g
  cases earlier
  cases target
  rfl

/-- The forward extension of an arbitrary prefix index. Neither the
    horizontal forward arrow nor its source is restricted by a new mark. -/
def category : SortCategory.{u,u} where
  Obj := Forward P
  Hom := Move M P
  id a := ⟨J.id a.earlier, C.id a.target, M.identity a.target,
    (C.then_id _).trans ((C.id_then _).symm.trans (congrArg (· ≫ a.forward) (P.map_id _).symm))⟩
  thenDo {_a _b c} f g :=
    ⟨J.thenDo f.earlier g.earlier, f.target ≫ g.target, M.compose f.marked g.marked,
      (C.assoc _ _ _).symm.trans ((congrArg (· ≫ g.target) f.square).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (P.map f.earlier)) g.square).trans
          ((C.assoc _ _ _).symm.trans (congrArg (· ≫ c.forward) (P.map_comp f.earlier g.earlier).symm)))))⟩
  id_then f := Move.ext M P (J.id_then f.earlier) (C.id_then f.target)
  then_id f := Move.ext M P (J.then_id f.earlier) (C.then_id f.target)
  assoc f g h := Move.ext M P (J.assoc f.earlier g.earlier h.earlier) (C.assoc f.target g.target h.target)

def forget : Functor (category M P) J := ⟨Forward.earlier, Move.earlier, fun _ => rfl, fun _ _ => rfl⟩

def domains : Functor (category M P) C := ⟨Forward.target, Move.target, fun _ => rfl, fun _ _ => rfl⟩

theorem domains_marked {a b : (category M P).Obj} (f : (category M P).Hom a b) : M.weak ((domains M P).map f) := f.marked


/-- The new representing domains land in the original marked-only
    category, retaining the same target arrows and their marks. -/
def markedDomains : Functor (category M P) (NatCubical.Glue.Sections.SignatureMarkedOnlyNerves.category M) where
  obj := Forward.target
  map f := ⟨f.target, f.marked⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev retained := (forget M P).comp P

/-- The actual forward column from the old named domain to the new
    named domain. Its naturality reads the original strict square. -/
def front : Transformation (retained M P) (domains M P) := ⟨Forward.forward, fun f => f.square.symm⟩

abbrev prefixBar := diagram P
abbrev forwardBar := diagram (domains M P)

/-- Fuse the new forward arrow with the represented target arrow,
    retaining every object and arrow of the earlier index chain. -/
def fuse : Transformation (forwardBar M P) (prefixBar P) :=
  compose (names (front M P)) (reindex (forget M P) P)

/-- The original represented bar operation uses exactly the last
    forward arrow and the original appended arrow. -/
theorem fuse_reads {Y : C.Obj} {n : Nat} (s : Simplex (domains M P) Y n) :
    ((fuse M P).component Y).apply s =
      ⟨s.1.comp (forget M P), C.thenDo (s.1.obj (Fin.last n)).forward s.2⟩ := rfl

variable (preserves : ∀ {a b} (f : J.Hom a b), M.weak (P.map f))

/-- The literal identity-forward column, carrying the same marked
    arrows as the original represented prefix. -/
def identityFront : Functor J (category M P) where
  obj a := ⟨a, P.obj a, C.id _⟩
  map f := ⟨f, P.map f, preserves f, (C.id_then _).trans (C.then_id _).symm⟩
  map_id i := Move.ext M P rfl (P.map_id i)
  map_comp f g := Move.ext M P rfl (P.map_comp f g)

def includeIdentity : Transformation (prefixBar P) (forwardBar M P) :=
  reindex (identityFront M P preserves) (domains M P)

/-- Inserting and then fusing the literal identity is strictly the
    original map of represented bars. -/
theorem fuse_identity : compose (includeIdentity M P preserves) (fuse M P) =
    ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun _ => Simplicial.Map.ext fun x => Sigma.ext rfl (heq_of_eq (C.id_then x.2))

section Columns

variable {n : Nat} (chain : Nerve.Simplex (category M P) n)

/-- Read the last represented columns with the exact original mark
    on both sets of vertical arrows. -/
def sourceColumn : Column M n := ⟨chain.comp (retained M P), fun f => preserves ((forget M P).map (chain.map f))⟩
def targetColumn : Column M n := ⟨chain.comp (domains M P), fun f => (chain.map f).marked⟩

def arrowColumn : Column.Hom (sourceColumn M P preserves chain) (targetColumn M P chain) :=
  ⟨fun i => (chain.obj i).forward, fun f => (chain.map f).square.symm⟩

/-- The end of the moving forward column followed by any actual
    terminal arrow is the exact represented arrow of `fuse`. -/
theorem nameLast_fused {Y : C.Obj} (f : C.Hom ((targetColumn M P chain).diagram.obj (Fin.last n)) Y) :
    Column.thenDo (arrowColumn M P preserves chain) (nameLast M f) =
      nameLast M (A := sourceColumn M P preserves chain) (C.thenDo (chain.obj (Fin.last n)).forward f) := by
  let right := nameLast M (A := targetColumn M P chain) f
  exact (readLast_names M (Column.thenDo (arrowColumn M P preserves chain) right)).symm.trans
    (congrArg (nameLast M) (congrArg (C.thenDo (chain.obj (Fin.last n)).forward)
      (nameLast_reads M (A := targetColumn M P chain) f)))

/-- In the original reduced word this bar map is precisely one
    literal forward fusion, after any finite original prefix. -/
theorem reduce_fuse {X Y : C.Obj} (preceding : Word (Column.marking M n) (Column.constant M n X) (sourceColumn M P preserves chain))
    (f : C.Hom ((targetColumn M P chain).diagram.obj (Fin.last n)) Y) :
    Word.reduce (preceding.append (.cons .forward (arrowColumn M P preserves chain)
      (.cons .forward (nameLast M f) (Word.nil (M := Column.marking M n) (Column.constant M n Y))))) =
    Word.reduce (preceding.append (.cons .forward (nameLast M (A := sourceColumn M P preserves chain)
      (C.thenDo (chain.obj (Fin.last n)).forward f)) (Word.nil (M := Column.marking M n) (Column.constant M n Y)))) := by
  let last := Word.nil (M := Column.marking M n) (Column.constant M n Y)
  let right := nameLast M (A := targetColumn M P chain) f
  exact (Word.reduce_eq_of_steps (.single (Word.Step.append_left preceding
    (.fuse (M := Column.marking M n) (direction := .forward) (arrowColumn M P preserves chain) right last)))).trans
    (congrArg (fun h => Word.reduce (preceding.append (Word.cons .forward h last))) (nameLast_fused M P preserves chain f))

end Columns
end
end SyntacticCwF.Hammock.MovingForward
