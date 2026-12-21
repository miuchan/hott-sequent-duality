import SyntacticCwFHammockLengthRealization
import CubicalSignatureSimplicialPushoutRealization

namespace SyntacticCwF.Hammock.LengthFiltration

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting (Pushout)
open NatCubical.Glue.Sections.SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open NatCubical.Glue.Sections.SignatureSimplicialPushoutRealization (MonicLeft preservesPushout)

universe u v w

noncomputable section

variable {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D) (F : Functor C D)
  (keeps : ∀ {X Y} (arrow : C.Hom X Y), M.weak arrow → N.weak (F.map arrow)) (X Y : C.Obj)

private def retag {I : Type u} (R : I → I → Type u) {a b a' b' : I} (source : a = a') (target : b = b')
    (word : R a b) : R a' b' := by
  cases source
  cases target
  exact word

private theorem retag_heq {I : Type u} (R : I → I → Type u) {a b a' b' : I} (source : a = a') (target : b = b')
    (word : R a b) : HEq (retag R source target word) word := by
  cases source
  cases target
  rfl

/-- Apply the marked functor to the literal word and restore its two constant ends. -/
def mappedWord {n : Nat} (word : Raw M X Y n) : Raw N (F.obj X) (F.obj Y) n :=
  retag (Word (Column.marking N n)) (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y)
    (word.map (Column.marking N n) (Column.mapFunctor N F keeps n) (fun _ good => Column.map_marked N F keeps good))

/-- The endpoint transport does not change the mapped raw word. -/
theorem mappedWord_heq {n : Nat} (word : Raw M X Y n) :
    HEq (mappedWord M N F keeps X Y word)
      (word.map (Column.marking N n) (Column.mapFunctor N F keeps n) (fun _ good => Column.map_marked N F keeps good)) :=
  retag_heq (Word (Column.marking N n)) (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) _

private theorem retag_reads {n : Nat} {a b a' b' : Column N n} (source : a = a') (target : b = b')
    (word : Word (Column.marking N n) a b) :
    let moved := retag (Word (Column.marking N n)) source target word
    moved.length = word.length ∧ (moved.Alternating ↔ word.Alternating) ∧ (moved.HasUnit ↔ word.HasUnit) := by
  cases source
  cases target
  exact ⟨rfl, Iff.rfl, Iff.rfl⟩

private theorem mappedWord_length {n : Nat} (word : Raw M X Y n) : (mappedWord M N F keeps X Y word).length = word.length :=
  (retag_reads N (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) _).1.trans
    (Word.length_map (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ good => Column.map_marked N F keeps good) word)

private theorem mappedWord_alternating {n : Nat} {word : Raw M X Y n} (alternates : word.Alternating) :
    (mappedWord M N F keeps X Y word).Alternating :=
  (retag_reads N (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) _).2.1.mpr
    ((Word.alternating_map (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ good => Column.map_marked N F keeps good) word).mpr alternates)

private theorem mappedWord_unit {n : Nat} {word : Raw M X Y n} (alternate : word.Alternating) (unit : word.HasUnit) :
    (mappedWord M N F keeps X Y word).HasUnit := by
  obtain ⟨next, reduces⟩ := (Word.alternating_reducible word alternate).mpr unit
  apply (retag_reads N (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) _).2.2.mpr
  exact (Word.alternating_reducible _ ((Word.alternating_map _ _ _ word).mpr alternate)).mp
    ⟨_, Word.Step.map (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ good => Column.map_marked N F keeps good) reduces⟩

private theorem restrict_retag {m n : Nat} {a b a' b' : Column N n} (source : a = a') (target : b = b')
    (shape : Nerve.OrdinalMap m n) (word : Word (Column.marking N n) a b) :
    HEq ((retag (Word (Column.marking N n)) source target word).map (Column.marking N m)
      (Column.restrictFunctor N shape) (fun _ good => Column.restrict_marked shape good))
      (word.map (Column.marking N m) (Column.restrictFunctor N shape) (fun _ good => Column.restrict_marked shape good)) := by
  cases source
  cases target
  rfl

/-- Mapping original words commutes with every ordinal restriction. -/
theorem mappedWord_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (word : Raw M X Y n) :
    mappedWord M N F keeps X Y (word.map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ weak => Column.restrict_marked shape weak)) =
    (mappedWord M N F keeps X Y word).map (Column.marking N m) (Column.restrictFunctor N shape)
      (fun _ weak => Column.restrict_marked shape weak) := by
  have before := Word.map_comp (Column.marking M m) (Column.marking N m) (Column.restrictFunctor M shape)
    (Column.mapFunctor N F keeps m) (fun _ weak => Column.restrict_marked shape weak)
    (fun _ weak => Column.map_marked N F keeps weak) word
  have after := Word.map_comp (Column.marking N n) (Column.marking N m) (Column.mapFunctor N F keeps n)
    (Column.restrictFunctor N shape) (fun _ weak => Column.map_marked N F keeps weak)
    (fun _ weak => Column.restrict_marked shape weak) word
  exact eq_of_heq ((retag_heq (Word (Column.marking N m)) (Column.map_constant N F keeps m X)
    (Column.map_constant N F keeps m Y) _).trans ((heq_of_eq (before.trans after.symm)).trans
      (restrict_retag N (Column.map_constant N F keeps n X) (Column.map_constant N F keeps n Y) shape _).symm))

private def wordsMap (k : Nat) : Simplicial.Map (wordsOfLength M X Y k) (wordsOfLength N (F.obj X) (F.obj Y) k) where
  apply word := ⟨mappedWord M N F keeps X Y word.val, (mappedWord_length M N F keeps X Y word.val).trans word.property⟩
  natural shape word := Subtype.ext (mappedWord_natural M N F keeps X Y shape word.val)

private def alternatingMap (k : Nat) : Simplicial.Map (alternatingChart M X Y k).domain
    (alternatingChart N (F.obj X) (F.obj Y) k).domain where
  apply chart := ⟨(wordsMap M N F keeps X Y k).apply chart.val, mappedWord_alternating M N F keeps X Y chart.property⟩
  natural shape chart := Subtype.ext ((wordsMap M N F keeps X Y k).natural shape chart.val)

private def boundaryMap (k : Nat) : Simplicial.Map (alternatingBoundary M X Y k).domain
    (alternatingBoundary N (F.obj X) (F.obj Y) k).domain where
  apply point := ⟨(alternatingMap M N F keeps X Y k).apply point.val,
    mappedWord_unit M N F keeps X Y point.val.property point.property⟩
  natural shape point := Subtype.ext ((alternatingMap M N F keeps X Y k).natural shape point.val)

/-- The actual unreduced alternating charts carry the literal mapped word. -/
def cellsMap (k : Nat) : Simplicial.Map (chartFamily M X Y k).cells (chartFamily N (F.obj X) (F.obj Y) k).cells :=
  Simplicial.sumMap (fun _ => alternatingMap M N F keeps X Y (k+1))

/-- The actual original boundary uses literal identity columns, preserved by a marked functor. -/
def boundariesMap (k : Nat) : Simplicial.Map (chartFamily M X Y k).boundaries
    (chartFamily N (F.obj X) (F.obj Y) k).boundaries :=
  Simplicial.sumMap (fun _ => boundaryMap M N F keeps X Y (k+1))

private theorem reduce_retag {n : Nat} {a b a' b' : Column N n} (source : a = a') (target : b = b')
    (word : Word (Column.marking N n) a b) :
    Word.reduce (retag (Word (Column.marking N n)) source target word) =
      retag (Word.Reduced (M := Column.marking N n)) source target (Word.reduce word) := by
  cases source
  cases target
  rfl

/-- Reducing the mapped chart agrees with the actual simplicial hammock map. -/
theorem mapped_reduce {n : Nat} (word : Raw M X Y n) :
    (mapMappingSpace N F keeps X Y).apply (Word.reduce word) = Word.reduce (mappedWord M N F keeps X Y word) := by
  let source := Column.map_constant N F keeps n X
  let target := Column.map_constant N F keeps n Y
  let representation := Word.Reduced (M := Column.marking N n)
  have reduces := Word.reduce_map (Column.marking N n) (Column.mapFunctor N F keeps n)
    (fun _ good => Column.map_marked N F keeps good) word
  exact (congrArg (retag representation source target) reduces).trans (reduce_retag N source target _).symm

/-- The actual word-length successor is a pushout whose left attaching leg
    is the degreewise inclusion of original identity-column boundaries. -/
def stageSpan (M : Marking C) (X Y : C.Obj) (k : Nat) : Span.{u} where
  centre := (chartFamily M X Y k).boundaries
  left := (chartFamily M X Y k).cells
  right := bounded M X Y k
  toLeft := (chartFamily M X Y k).boundaryInclusion
  toRight := (chartFamily M X Y k).attachingMap

def stageCocone (M : Marking C) (X Y : C.Obj) (k : Nat) : Cocone (stageSpan M X Y k) (bounded M X Y (k+1)) :=
  ⟨reduceChart M X Y k, (lengths M X Y).step k, (successorPushout M X Y k).square.symm⟩

def stagePushout (M : Marking C) (X Y : C.Obj) (k : Nat) :
    Pushout (stageSpan M X Y k).toLeft (stageSpan M X Y k).toRight (stageCocone M X Y k).left (stageCocone M X Y k).right :=
  let old := successorPushout M X Y k
  { square := old.square.symm
    glue first next reads := old.glue next first reads.symm
    readsLeft first next reads := old.readsRight next first reads.symm
    readsRight first next reads := old.readsLeft next first reads.symm
    unique first next left right := old.unique first next right left }

theorem stageMonic (M : Marking C) (X Y : C.Obj) (k : Nat) : MonicLeft (stageSpan M X Y k) := by
  intro n a b same
  rcases a with ⟨id, a⟩
  rcases b with ⟨next, b⟩
  cases id
  cases next
  have reads := congrArg Sigma.snd same
  exact congrArg (Sigma.mk PUnit.unit) (Subtype.ext reads)

/-- Mapping the chart, its boundary, and the already built length stage
    is a strict map of the two actual attachment spans. -/
def stageSpanMap (k : Nat) : SpanMap (stageSpan M X Y k) (stageSpan N (F.obj X) (F.obj Y) k) where
  centre := boundariesMap M N F keeps X Y k
  left := cellsMap M N F keeps X Y k
  right := boundedMap M N F keeps X Y k
  readsLeft := Simplicial.Map.ext fun _ => rfl
  readsRight := Simplicial.Map.ext fun point => Subtype.ext (mapped_reduce M N F keeps X Y point.2.val.val.val)

/-- The strict comparison with the actual successor map has both original legs. -/
theorem successor_cocone_left (k : Nat) : (stageCocone M X Y k).left.thenMap (boundedMap M N F keeps X Y (k+1)) =
      (stageSpanMap M N F keeps X Y k).left.thenMap (stageCocone N (F.obj X) (F.obj Y) k).left :=
  Simplicial.Map.ext fun point => Subtype.ext (mapped_reduce M N F keeps X Y point.2.val.val)

theorem successor_cocone_right (k : Nat) : (stageCocone M X Y k).right.thenMap (boundedMap M N F keeps X Y (k+1)) =
      (stageSpanMap M N F keeps X Y k).right.thenMap (stageCocone N (F.obj X) (F.obj Y) k).right :=
  Simplicial.Map.ext fun _ => rfl

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

/-- Realized comparisons on the actual chart and boundary, together with
    the prior comparison, give inversion of the actual successor map. -/
def successorInverse (k : Nat) (prior : Inverse (eval.functor.map (boundedMap M N F keeps X Y k)))
    (chart : Inverse (eval.functor.map (cellsMap M N F keeps X Y k)))
    (boundary : Inverse (eval.functor.map (boundariesMap M N F keeps X Y k))) :
    Inverse (eval.functor.map (boundedMap M N F keeps X Y (k+1))) :=
  preservesPushout eval (stageSpanMap M N F keeps X Y k) (stageCocone M X Y k) (stageCocone N (F.obj X) (F.obj Y) k)
    (stagePushout M X Y k) (stagePushout N (F.obj X) (F.obj Y) k) (stageMonic M X Y k) (stageMonic N (F.obj X) (F.obj Y) k)
    boundary chart prior (boundedMap M N F keeps X Y (k+1))
    (successor_cocone_left M N F keeps X Y k) (successor_cocone_right M N F keeps X Y k)

/-- It suffices to prove inversion on the zero stage and on each actual
    alternating chart and its identity-column boundary. -/
def realizedInverseOfCharts (zero : Inverse (eval.functor.map (boundedMap M N F keeps X Y 0)))
    (charts : ∀ k, Inverse (eval.functor.map (cellsMap M N F keeps X Y k)))
    (boundaries : ∀ k, Inverse (eval.functor.map (boundariesMap M N F keeps X Y k))) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps X Y)) :=
  realizedMappingSpaceInverse M N F keeps X Y eval
    (Nat.rec zero (fun k prior => successorInverse M N F keeps X Y eval k prior (charts k) (boundaries k)))

/-- For a comparison that reflects equality of the endpoints, only the
    nonempty alternating charts and their boundaries need inversion. -/
def realizedInverseOfChartsOfReflectsEquality (reflect : F.obj X = F.obj Y → X = Y)
    (charts : ∀ k, Inverse (eval.functor.map (cellsMap M N F keeps X Y k)))
    (boundaries : ∀ k, Inverse (eval.functor.map (boundariesMap M N F keeps X Y k))) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps X Y)) :=
  let zero := boundedZeroInverse M N F keeps X Y reflect
  realizedInverseOfCharts M N F keeps X Y eval
    (eval.strictInverse _ zero.inv zero.forward_inv zero.inv_forward) charts boundaries

end
end SyntacticCwF.Hammock.LengthFiltration
