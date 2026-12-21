import SyntacticCwFHammockRepresentableDegrees
import SyntacticCwFHammockFaithfulMapping
import CubicalSignatureSimplicialOrdinalFactorization

namespace SyntacticCwF.Hammock.GeneratorIndex

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialOrdinals (chooseSection chooseSection_comp)
open RepresentableDegrees (Generator domain Names read write read_write write_restrict restrictedGenerator nameLast readLast_names)
open Word.FinalForward (forwardEdge before lastSign)
open GuardedCarrierReflection (mapInverse)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

theorem restrict_id {n : Nat} (g : Generator M X n) :
    restrictedGenerator M X (Nerve.OrdinalMap.identity n) g = ⟨g, C.id (domain M X g)⟩ :=
  (congrArg (read M X) (restriction_identity M _)).trans (read_write M X _)

/-- The first coordinate restricts the indexing simplex. The second
    records the exact composite on the represented domains. -/
theorem restrict_comp {l m n : Nat} (a : Nerve.OrdinalMap l m) (b : Nerve.OrdinalMap m n) (g : Generator M X n) :
    restrictedGenerator M X (a.comp b) g =
      ⟨(restrictedGenerator M X a (restrictedGenerator M X b g).1).1,
        C.thenDo (restrictedGenerator M X a (restrictedGenerator M X b g).1).2 (restrictedGenerator M X b g).2⟩ := by
  let name := write M X ⟨g, C.id (domain M X g)⟩
  let next := restrictedGenerator M X b g
  have restored : write M X next = (restriction M b).map name := RepresentableDegrees.write_read M X _
  exact (congrArg (read M X) (restriction_comp M a b name).symm).trans
    ((congrArg (fun w => read M X ((restriction M a).map w)) restored.symm).trans
      ((congrArg (read M X) (write_restrict M X a next.1 next.2)).trans (read_write M X _)))

/-- The generator simplicial set of the original hammock diagram.
    Its domain labels retain the strict right-leg change for every
    simplex operator. -/
def shapes : Simplicial.{u} where
  grade := Generator M X
  restrict a g := (restrictedGenerator M X a g).1
  ident g := congrArg Sigma.fst (restrict_id M X g)
  comp a b g := (congrArg Sigma.fst (restrict_comp M X a b g)).symm

/-- A simplex of the generator simplicial set and its degree. -/
structure Index where
  rank : Nat
  shape : Generator M X rank

private abbrev Refinement (a b : Index M X) :=
  {s : Nerve.OrdinalMap a.rank b.rank // (restrictedGenerator M X s b.shape).1 = a.shape}

private theorem comp_property {a b c : Index M X} (f : Refinement M X a b) (g : Refinement M X b c) :
    (restrictedGenerator M X (f.val.comp g.val) c.shape).1 = a.shape :=
  (congrArg Sigma.fst (restrict_comp M X f.val g.val c.shape)).trans
    ((congrArg (fun x => (restrictedGenerator M X f.val x).1) g.property).trans f.property)

/-- The actual simplex category of the generator diagram. -/
def category : SortCategory.{u,u} where
  Obj := Index M X
  Hom a b := ULift.{u} (Refinement M X a b)
  id a := ⟨⟨Nerve.OrdinalMap.identity a.rank, congrArg Sigma.fst (restrict_id M X a.shape)⟩⟩
  thenDo f g := ⟨⟨f.down.val.comp g.down.val, comp_property M X f.down g.down⟩⟩
  id_then _ := congrArg ULift.up (Subtype.ext rfl)
  then_id _ := congrArg ULift.up (Subtype.ext rfl)
  assoc _ _ _ := congrArg ULift.up (Subtype.ext rfl)

/-- Cast the source of an arrow along equality of the actual indexing
    generators, without changing the represented target. -/
def domainArrow {n : Nat} {a b : Generator M X n} (identifies : a = b) {Y : C.Obj}
    (f : C.Hom (domain M X a) Y) : C.Hom (domain M X b) Y := identifies ▸ f

private theorem domain_id {n : Nat} {g : Generator M X n}
    {data : Names M X (domain M X g) n} (same : data = ⟨g, C.id (domain M X g)⟩) :
    domainArrow M X (congrArg Sigma.fst same) data.2 = C.id (domain M X g) := by
  cases same
  rfl

private theorem domain_comp {l m n : Nat} {a : Generator M X l} {b : Generator M X m} {c : Generator M X n}
    (f : Nerve.OrdinalMap l m) (g : Nerve.OrdinalMap m n)
    (first : (restrictedGenerator M X f b).1 = a) (next : (restrictedGenerator M X g c).1 = b) :
    domainArrow M X (comp_property M X (a := ⟨l,a⟩) (b := ⟨m,b⟩) (c := ⟨n,c⟩) ⟨f,first⟩ ⟨g,next⟩)
        (restrictedGenerator M X (f.comp g) c).2 =
      C.thenDo (domainArrow M X first (restrictedGenerator M X f b).2)
        (domainArrow M X next (restrictedGenerator M X g c).2) := by
  subst a b
  let last := restrictedGenerator M X (f.comp g) c
  let middle := restrictedGenerator M X g c
  let here := restrictedGenerator M X f middle.1
  have equation := restrict_comp M X f g c
  change domainArrow M X (congrArg Sigma.fst equation) last.2 = C.thenDo here.2 middle.2
  generalize (C.thenDo here.2 middle.2) = arrow at equation ⊢
  have read {S T : Names M X (domain M X c) l} (eq : S = T) :
      domainArrow M X (congrArg Sigma.fst eq) S.2 = T.2 := by cases eq; rfl
  exact read equation

/-- The actual original object represented by a generator. The
    last-row change along each simplex operator is strictly functorial. -/
def domains : Functor (category M X) C where
  obj a := domain M X a.shape
  map f := domainArrow M X f.down.property (restrictedGenerator M X f.down.val _).2
  map_id a := domain_id M X (restrict_id M X a.shape)
  map_comp f g := domain_comp M X f.down.val g.down.val f.down.property g.down.property

def arrow {a b : (category M X).Obj} (index : Nerve.OrdinalMap a.rank b.rank)
    (reads : (restrictedGenerator M X index b.shape).1 = a.shape) : (category M X).Hom a b :=
  ⟨⟨index, reads⟩⟩

theorem arrow_ext {a b : (category M X).Obj} {f g : (category M X).Hom a b} (same : f.down.val = g.down.val) : f = g :=
  congrArg ULift.up (Subtype.ext same)

section Degeneracy

variable {m n : Nat} (a : Nerve.OrdinalMap m n) (onto : Function.Surjective a.value)

private abbrev selectRows := Column.restrictFunctor M a
private abbrev keepRows {A B : Column M n} (f : Column.Hom A B) (mark : (Column.marking M n).weak f) :=
  Column.restrict_marked a mark

private theorem splitRows : (selectRows M a).comp (Column.restrictFunctor M (chooseSection a onto)) =
    Nerve.identity (Column.category M n) :=
  (Column.restrictFunctor_comp M (chooseSection a onto) a).trans
    ((congrArg (Column.restrictFunctor M) (chooseSection_comp a onto)).trans (Column.restrictFunctor_id M n))

include onto in
private theorem selectObjects : Function.Injective (selectRows M a).obj := fun x y same => by
  have both := congrArg (Column.restrictFunctor M (chooseSection a onto)).obj same
  change ((selectRows M a).comp (Column.restrictFunctor M (chooseSection a onto))).obj x =
    ((selectRows M a).comp (Column.restrictFunctor M (chooseSection a onto))).obj y at both
  rw [splitRows M a onto] at both
  exact both

include onto in
private theorem selectMaps {x y : Column M n} : Function.Injective (@(selectRows M a).map x y) := by
  intro f g same
  apply Column.hom_ext
  intro i
  obtain ⟨j, reads⟩ := onto i
  rw [← reads]
  exact congrArg (fun (h : Column.Hom ((selectRows M a).obj x) ((selectRows M a).obj y)) => h.component j) same

private theorem lastSign_map : {A B : Column M n} → (w : Word (Column.marking M n) A B) →
    lastSign (w.map (Column.marking M m) (selectRows M a) (keepRows M a)) = lastSign w
  | _, _, .nil _ => rfl
  | _, _, .cons d _ tail => congrArg (fun l : Option Direction => l.orElse (fun _ => some d)) (lastSign_map tail)

private def repeated (g : Generator M X n) : Generator M X m :=
  ⟨(selectRows M a).obj (Word.FinalForward.tip g),
    ⟨⟨(before g).map (Column.marking M m) (selectRows M a) (keepRows M a),
      Word.reduced_map _ _ _ (selectObjects M a onto) (fun {_ _} => selectMaps M a onto) g.2.val.property⟩,
      fun ends => g.2.property ((lastSign_map M a (before g)).symm.trans ends)⟩⟩

private theorem repeat_names {Y : C.Obj} (g : Generator M X n) (f : C.Hom (domain M X g) Y) :
    read M X ((restriction M a).map (write M X ⟨g, f⟩)) =
      ⟨repeated M X a onto g, ((selectRows M a).map (nameLast M f)).component (Fin.last m)⟩ := by
  let g' := repeated M X a onto g
  let old := nameLast M f
  let new := (selectRows M a).map old
  have reduced : (restriction M a).map (write M X ⟨g, f⟩) = write M X ⟨g', new.component (Fin.last m)⟩ :=
    (restrict_word M a ((before g).append (forwardEdge old))).trans
      ((congrArg Word.reduce (Word.map_append (Column.marking M m) (selectRows M a) (keepRows M a) (before g) (forwardEdge old))).trans
        (congrArg (fun x => Word.reduce ((before g').append (forwardEdge x))) (readLast_names M new).symm))
  exact (congrArg (read M X) reduced).trans (read_write M X _)

include onto in
private theorem atLast : a.value (Fin.last m) = Fin.last n := by
  obtain ⟨i, reads⟩ := onto (Fin.last n)
  exact Fin.le_antisymm (Fin.le_last _) (reads ▸ a.mono (Fin.le_last i))

private def indexIso {i j : Fin (n+1)} (same : i = j) (f : (Nerve.ordinal n).Hom i j) :
    Inverse (E := Nerve.ordinal n) f := by
  cases same
  exact ⟨(Nerve.ordinal n).id i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private def repeatedInverse (g : Generator M X n) :
    Inverse (((selectRows M a).map (nameLast M (C.id (domain M X g)))).component (Fin.last m)) := by
  let line := (Word.FinalForward.tip g).diagram
  let i := a.value (Fin.last m)
  let rest : (Nerve.ordinal n).Hom i (Fin.last n) := ⟨Nat.le_of_lt_succ i.isLt⟩
  let inverse := mapInverse line (indexIso (atLast a onto) rest)
  change Inverse (C.thenDo (line.map rest) (C.id (domain M X g)))
  exact (C.then_id _).symm ▸ inverse

private def tailInverse (g : Generator M X n) : Inverse (restrictedGenerator M X a g).2 :=
  have equation := repeat_names M X a onto g (C.id (domain M X g))
  Eq.mp (congrArg (fun (p : Names M X (domain M X g) m) => Inverse p.2) equation.symm)
    (repeatedInverse M X a onto g)

/-- Every surjective ordinal map only repeats rows. It changes the
    represented original object by an actual strict isomorphism. -/
def degeneracyInverse {first last : Index M X} (step : (category M X).Hom first last)
    (surjects : Function.Surjective step.down.val.value) : Inverse ((domains M X).map step) := by
  let old := restrictedGenerator M X step.down.val last.shape
  have known : Inverse old.2 := tailInverse M X step.down.val surjects last.shape
  have transport {g h : Generator M X first.rank} (eq : g = h) {Z : C.Obj}
      {f : C.Hom (domain M X g) Z} (i : Inverse f) : Inverse (domainArrow M X eq f) := by cases eq; exact i
  exact transport step.down.property known

end Degeneracy

end
end SyntacticCwF.Hammock.GeneratorIndex
