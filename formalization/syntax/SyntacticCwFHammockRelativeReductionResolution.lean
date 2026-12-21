import SyntacticCwFHammockReductionResolution
import CubicalSignatureSimplicialBoundaryProduct

namespace SyntacticCwF.Hammock.RelativeReductionResolution

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj) (Q : Subobject (mappingSpace M X Y))

private abbrev All := ReductionResolution.category M X Y

/-- Only the normal word is required to lie in the prescribed
    boundary. Every original raw representative and finite
    reduction path to that word is retained. -/
def category (n : Nat) : SortCategory.{u,u} where
  Obj := { w : (All M X Y n).Obj // Q.holds (Word.reduce w) }
  Hom a b := (All M X Y n).Hom a.val b.val
  id a := (All M X Y n).id a.val
  thenDo := (All M X Y n).thenDo
  id_then _ := (All M X Y n).id_then _
  then_id _ := (All M X Y n).then_id _
  assoc _ _ _ := (All M X Y n).assoc _ _ _

private theorem thin {n : Nat} {a b : (category M X Y Q n).Obj} (x y : (category M X Y Q n).Hom a b) :
    x = y := by
  change (_ : ULift.{u} (PLift (Word.Steps a.val b.val))) = _
  exact Subsingleton.elim _ _

private theorem moveHEq {n : Nat} {a b a' b' : (category M X Y Q n).Obj}
    (first : a = a') (next : b = b')
    (left : (category M X Y Q n).Hom a b) (right : (category M X Y Q n).Hom a' b') :
    HEq left right := by
  cases first
  cases next
  exact heq_of_eq (thin M X Y Q left right)

def restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Functor (category M X Y Q n) (category M X Y Q m) where
  obj word := ⟨(ReductionResolution.restrict M X Y shape).obj word.val,
    restrict_word M shape word.val ▸ Q.restrict shape _ word.property⟩
  map f := (ReductionResolution.restrict M X Y shape).map f
  map_id _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _
  map_comp _ _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _

theorem restrict_identity (n : Nat) :
    restrict M X Y Q (Nerve.OrdinalMap.identity n) = Nerve.identity (category M X Y Q n) :=
  Functor.ext_pointwise (fun x => Subtype.ext ((rawMappingSpace M X Y).ident x.val))
    (fun {_ _} _ => moveHEq M X Y Q (Subtype.ext ((rawMappingSpace M X Y).ident _))
      (Subtype.ext ((rawMappingSpace M X Y).ident _)) _ _)

theorem restrict_comp {l m n : Nat} (first : Nerve.OrdinalMap l m) (next : Nerve.OrdinalMap m n) :
    (restrict M X Y Q next).comp (restrict M X Y Q first) = restrict M X Y Q (first.comp next) :=
  Functor.ext_pointwise (fun x => Subtype.ext ((rawMappingSpace M X Y).comp first next x.val))
    (fun {_ _} _ => moveHEq M X Y Q (Subtype.ext ((rawMappingSpace M X Y).comp first next _))
      (Subtype.ext ((rawMappingSpace M X Y).comp first next _)) _ _)

def resolution : Bisimplicial.{u} where
  row n := Simplicial.nerve (category M X Y Q n)
  restrict shape := Simplicial.nerveMap (restrict M X Y Q shape)
  ident n := by rw [restrict_identity]; rfl
  comp first next := by
    change Simplicial.nerveMap ((restrict M X Y Q next).comp (restrict M X Y Q first)) =
      Simplicial.nerveMap (restrict M X Y Q (first.comp next))
    exact congrArg Simplicial.nerveMap (restrict_comp M X Y Q first next)

private theorem reduced_chain {n d : Nat} (word : Nerve.Simplex (category M X Y Q n) d) (i : Fin (d+1)) :
    Word.reduce (word.obj 0).val = Word.reduce (word.obj i).val :=
  Word.reduce_eq_of_steps (word.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal d).Hom 0 i)).down.down

def rowProjection (n : Nat) :
    Simplicial.Map ((resolution M X Y Q).row n) (Simplicial.constant (Q.domain.grade n)) where
  apply word := ⟨Word.reduce (word.obj 0).val, (word.obj 0).property⟩
  natural shape word := Subtype.ext (reduced_chain M X Y Q word (shape.value 0)).symm

private def pick {n : Nat} (w : Q.domain.grade n) : (category M X Y Q n).Obj :=
  ⟨w.val.val, (Word.reduce_reduced w.val).symm ▸ w.property⟩

def rowSection (n : Nat) :
    Simplicial.Map (Simplicial.constant (Q.domain.grade n)) ((resolution M X Y Q).row n) where
  apply {_} w := constant _ _ (pick M X Y Q w)
  natural _ _ := rfl

private def endofunctor (n : Nat) : Functor (category M X Y Q n) (category M X Y Q n) where
  obj word := pick M X Y Q ⟨Word.reduce word.val, word.property⟩
  map f := ⟨⟨(congrArg Subtype.val (Word.reduce_eq_of_steps f.down.down)) ▸ .refl _⟩⟩
  map_id _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _
  map_comp _ _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _

private def contract (n : Nat) :
    Transformation (Nerve.identity (category M X Y Q n)) (endofunctor M X Y Q n) where
  component x := ⟨⟨Word.toReduced x.val⟩⟩
  natural _ := thin M X Y Q _ _

theorem section_projection (n : Nat) :
    (rowSection M X Y Q n).thenMap (rowProjection M X Y Q n) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun w => Subtype.ext (Word.reduce_reduced w.val)

private theorem projection_section (n : Nat) :
    (rowProjection M X Y Q n).thenMap (rowSection M X Y Q n) =
      Simplicial.nerveMap (endofunctor M X Y Q n) := by
  apply Simplicial.Map.ext
  intro d simplex
  have here (i : Fin (d+1)) :
      (((rowProjection M X Y Q n).thenMap (rowSection M X Y Q n)).apply simplex).obj i =
        ((Simplicial.nerveMap (endofunctor M X Y Q n)).apply simplex).obj i :=
    Subtype.ext (congrArg (fun (w : Grade M n X Y) => w.val) (reduced_chain M X Y Q simplex i))
  exact Functor.ext_pointwise here (fun {_ _} _ => moveHEq M X Y Q (here _) (here _) _ _)

def realizedRow {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (n : Nat) :
    Inverse (eval.functor.map (rowProjection M X Y Q n)) := by
  let r := eval.functor
  let down := rowProjection M X Y Q n
  let up := rowSection M X Y Q n
  exact ⟨r.map up, (r.map_comp down up).symm.trans
    ((congrArg r.map (projection_section M X Y Q n)).trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (contract M X Y Q n)))).symm.trans
        (eval.nerveFunctor.map_id _))),
    (r.map_comp up down).symm.trans ((congrArg r.map (section_projection M X Y Q n)).trans (r.map_id _))⟩

def projection : Bisimplicial.Map (resolution M X Y Q) (Bisimplicial.outer Q.domain) where
  row := rowProjection M X Y Q
  natural shape := Simplicial.Map.ext fun s => Subtype.ext (restrict_word M shape (s.obj 0).val).symm

/-- Reduction resolves every specified simplicial boundary,
    including a boundary defined by original marks in a wider
    hammock. No choice of a simplicial section of raw normalization
    is required. -/
def realizedDiagonal :
    Inverse (nativeRealization.functor.map (projection M X Y Q).diagonal) :=
  nativeRealization.rows (projection M X Y Q) (realizedRow M X Y Q nativeRealization)

private def forgetRow (n : Nat) : Functor (category M X Y Q n) (All M X Y n) where
  obj := Subtype.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Include exactly the reduction ladders whose normal lies in the
    prescribed boundary. -/
def forget : Bisimplicial.Map (resolution M X Y Q) (ReductionResolution.resolution M X Y) where
  row n := Simplicial.nerveMap (forgetRow M X Y Q n)
  natural _ := rfl

abbrev seen := (ReductionResolution.projection M X Y).diagonal

def boundary : Subobject (ReductionResolution.resolution M X Y).diagonal where
  holds x := Q.holds ((seen M X Y).apply x)
  restrict shape x fits := ((seen M X Y).natural shape x).symm ▸ Q.restrict shape _ fits

theorem inclusionProjection :
    (projection M X Y Q).diagonal.thenMap Q.include_ = (forget M X Y Q).diagonal.thenMap (seen M X Y) := rfl

/-- The scoped resolution is the literal inverse image of the chosen
    boundary under the diagonal reduced-word projection. -/
def toBoundary : Simplicial.Map (resolution M X Y Q).diagonal (boundary M X Y Q).domain where
  apply x := ⟨(forget M X Y Q).diagonal.apply x, ((projection M X Y Q).diagonal.apply x).property⟩
  natural shape x := Subtype.ext ((forget M X Y Q).diagonal.natural shape x)

private def read {n : Nat} (x : (boundary M X Y Q).domain.grade n) :
    (resolution M X Y Q).diagonal.grade n where
  obj i := ⟨x.val.obj i,
    (Word.reduce_eq_of_steps (x.val.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal n).Hom 0 i)).down.down) ▸ x.property⟩
  map f := x.val.map f
  map_id _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _
  map_comp _ _ := by change (_ : ULift (PLift (Word.Steps _ _))) = _; exact Subsingleton.elim _ _

private theorem forget_injective {n : Nat} :
    Function.Injective ((forget M X Y Q).diagonal.apply (n := n)) := by
  intro a b same
  have obj (i : Fin (n+1)) : a.obj i = b.obj i :=
    Subtype.ext (congrArg (fun x : Nerve.Simplex (All M X Y n) n => x.obj i) same)
  exact Functor.ext_pointwise obj (fun {_ _} _ => moveHEq M X Y Q (obj _) (obj _) _ _)

private theorem read_reads {n : Nat} (x : (boundary M X Y Q).domain.grade n) :
    (toBoundary M X Y Q).apply (read M X Y Q x) = x := rfl

/-- The two-way chart is strictly simplicial, so relative boundary
    restrictions can be performed in the actual reduction-path
    resolution without changing their precise inverse images. -/
def boundaryInverse : Inverse (E := Simplicial.category) (toBoundary M X Y Q) := by
  let out : Simplicial.Map (boundary M X Y Q).domain (resolution M X Y Q).diagonal := {
    apply := read M X Y Q
    natural shape x := by
      apply forget_injective M X Y Q
      exact (congrArg Subtype.val (read_reads M X Y Q ((boundary M X Y Q).domain.restrict shape x))).trans
        ((congrArg ((ReductionResolution.resolution M X Y).diagonal.restrict shape)
          (congrArg Subtype.val (read_reads M X Y Q x)).symm).trans
          ((forget M X Y Q).diagonal.natural shape (read M X Y Q x)).symm)
  }
  exact ⟨out, Simplicial.Map.ext fun x =>
    forget_injective M X Y Q (congrArg Subtype.val (read_reads M X Y Q ((toBoundary M X Y Q).apply x))),
    Simplicial.Map.ext (read_reads M X Y Q)⟩

end
end SyntacticCwF.Hammock.RelativeReductionResolution
