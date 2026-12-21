import SyntacticCwFHammockInverseTriangles
import CubicalSignatureSimplicialRealization

namespace SyntacticCwF.Hammock.FiniteSwitchDiagrams

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)

universe u
noncomputable section

abbrev less {k : Nat} (direction : Direction) (first next : Fin (k+1)) : Prop :=
  match direction with
  | .forward => first ≤ next
  | .backward => next ≤ first

/-- A placement gives one row of a finite signed zigzag in a marked
    ordinal chain. Its first and last vertices are fixed. -/
structure Placement (signs : List Direction) {k : Nat} (start finish : Fin (k+1)) where
  position : Fin (signs.length+1) → Fin (k+1)
  first : position 0 = start
  last : position (Fin.last signs.length) = finish
  fits : ∀ i : Fin signs.length, less signs[i] (position i.castSucc) (position i.succ)

variable (signs : List Direction) {k : Nat} (start finish : Fin (k+1))

/-- A comparison changes each internal vertex by the original
    forward vertical order arrow, with the exterior vertices fixed. -/
def category : SortCategory.{0,0} where
  Obj := Placement signs start finish
  Hom x y := PLift (∀ i, x.position i ≤ y.position i)
  id _ := ⟨fun _ => Nat.le_refl _⟩
  thenDo first next := ⟨fun i => Nat.le_trans (first.down i) (next.down i)⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem hasLeast {pred : Nat → Prop} (inhabited : ∃ n, pred n) :
    ∃ n, pred n ∧ ∀ m, pred m → n ≤ m := by
  obtain ⟨n, good⟩ := inhabited
  induction n using Nat.strongRecOn with
  | ind n earlier =>
    by_cases smaller : ∃ m, m < n ∧ pred m
    · obtain ⟨m, lt, original⟩ := smaller
      exact earlier m lt original
    · exact ⟨n, good, fun m chosen => Nat.le_of_not_gt (fun wrong => smaller ⟨m, wrong, chosen⟩)⟩

variable (witness : Placement signs start finish)

private abbrev attainable (i : Fin (signs.length+1)) (n : Nat) :=
  ∃ place : Placement signs start finish, (place.position i).val = n

private noncomputable def minValue (i : Fin (signs.length+1)) : Nat :=
  Classical.choose (hasLeast (pred := attainable signs start finish i) ⟨(witness.position i).val, witness, rfl⟩)

private theorem minValue_spec (i : Fin (signs.length+1)) :
    attainable signs start finish i (minValue signs start finish witness i) ∧
      ∀ n, attainable signs start finish i n → minValue signs start finish witness i ≤ n :=
  Classical.choose_spec (hasLeast (pred := attainable signs start finish i) ⟨(witness.position i).val, witness, rfl⟩)

private theorem minValue_bound (i : Fin (signs.length+1)) :
    minValue signs start finish witness i < k+1 := by
  obtain ⟨found, reads⟩ := (minValue_spec signs start finish witness i).1
  exact reads ▸ (found.position i).isLt

private theorem minValue_monotone {i j : Fin (signs.length+1)}
    (ordered : ∀ place : Placement signs start finish, place.position i ≤ place.position j) :
    minValue signs start finish witness i ≤ minValue signs start finish witness j := by
  obtain ⟨picked, reads⟩ := (minValue_spec signs start finish witness j).1
  exact Nat.le_trans ((minValue_spec signs start finish witness i).2 (picked.position i).val ⟨picked, rfl⟩)
    (reads ▸ ordered picked)

/-- Feasible placements have a least placement. The individual
    minimal coordinates are jointly compatible with every signed
    edge, even if their witnesses were chosen separately. -/
def least : Placement signs start finish where
  position i := ⟨minValue signs start finish witness i, minValue_bound signs start finish witness i⟩
  first := by
    apply Fin.ext
    obtain ⟨place, reads⟩ := (minValue_spec signs start finish witness 0).1
    exact reads.symm.trans (congrArg Fin.val place.first)
  last := by
    apply Fin.ext
    obtain ⟨place, reads⟩ := (minValue_spec signs start finish witness (Fin.last signs.length)).1
    exact reads.symm.trans (congrArg Fin.val place.last)
  fits i := by
    cases type : signs[i]
    · exact minValue_monotone signs start finish witness (fun place => by simpa [type, less] using place.fits i)
    · exact minValue_monotone signs start finish witness (fun place => by simpa [type, less] using place.fits i)

theorem least_le (place : Placement signs start finish) (i : Fin (signs.length+1)) :
    (least signs start finish witness).position i ≤ place.position i :=
  (minValue_spec signs start finish witness i).2 (place.position i).val ⟨place, rfl⟩

private def leastToAll :
    RoofLocalization.Transformation (constant (category signs start finish) (category signs start finish)
      (least signs start finish witness)) (Nerve.identity (category signs start finish)) where
  component place := ⟨least_le signs start finish witness place⟩
  natural _ := by change (_ : PLift _) = _; exact Subsingleton.elim _ _

/-- The parameter space of all compatible switch schedules contracts,
    with the precise common exterior positions retained. -/
def contraction : Contraction (category signs start finish) :=
  ⟨least signs start finish witness,
    .reverse (.step (Nerve.transformationHomotopy (leastToAll signs start finish witness)))⟩

section Rendering

variable {C : SortCategory.{u,u}} {M : Marking C} (chain : Column M k)
variable {n : Nat}

private def between (a b : Nerve.OrdinalMap n k) (before : ∀ i, a.value i ≤ b.value i) :
    Column.Hom (chain.restrict a) (chain.restrict b) where
  component i := chain.diagram.map ⟨before i⟩
  natural _ := ((chain.diagram.map_comp _ _).symm.trans
    (congrArg chain.diagram.map (Subsingleton.elim _ _))).trans (chain.diagram.map_comp _ _)

private def edge (d : Direction) (a b : Nerve.OrdinalMap n k)
    (before : ∀ i, less d (a.value i) (b.value i)) :
    Edge (Column.marking M n) d (chain.restrict a) (chain.restrict b) :=
  match d with
  | .forward => between chain a b before
  | .backward => ⟨between chain b a before, fun i => chain.marked ⟨before i⟩⟩

private def clocks {n : Nat} (s : Nerve.Simplex (category signs start finish) n)
    (i : Fin (signs.length+1)) : Nerve.OrdinalMap n k :=
  ⟨fun j => (s.obj j).position i, fun reads => (s.map ⟨reads⟩).down i⟩

private def paint {n : Nat} : (dirs : List Direction) →
    (times : Fin (dirs.length+1) → Nerve.OrdinalMap n k) →
    (∀ (i : Fin dirs.length) (t : Fin (n+1)), less dirs[i] ((times i.castSucc).value t) ((times i.succ).value t)) →
    Word (Column.marking M n) (chain.restrict (times 0)) (chain.restrict (times (Fin.last dirs.length)))
  | [], times, _ => by
    change Word (Column.marking M n) (chain.restrict (times (0 : Fin 1))) (chain.restrict (times (0 : Fin 1)))
    exact @Word.nil (Column.category M n) (Column.marking M n) (chain.restrict (times (0 : Fin 1)))
  | dir :: rest, times, good =>
    .cons dir (edge chain dir (times 0) (times (Fin.succ 0)) (good 0))
      (paint rest (fun i => times i.succ) (fun i t => good i.succ t))

private theorem edge_restrict {m n : Nat} (d : Direction) (a b : Nerve.OrdinalMap n k)
    (good : ∀ i, less d (a.value i) (b.value i)) (res : Nerve.OrdinalMap m n) :
    Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M res)
      (fun _ marked => Column.restrict_marked res marked) (edge chain d a b good) =
      edge chain d (res.comp a) (res.comp b) (fun i => good (res.value i)) := by
  cases d <;> rfl

private theorem paint_restrict {m n : Nat} (dirs : List Direction)
    (times : Fin (dirs.length+1) → Nerve.OrdinalMap n k)
    (fits : ∀ (i : Fin dirs.length) (t : Fin (n+1)), less dirs[i] ((times i.castSucc).value t) ((times i.succ).value t))
    (res : Nerve.OrdinalMap m n) :
    (paint chain dirs times fits).map (Column.marking M m) (Column.restrictFunctor M res)
      (fun _ marked => Column.restrict_marked res marked) =
      paint chain dirs (fun i => res.comp (times i)) (fun i t => fits i (res.value t)) := by
  induction dirs with
  | nil => rfl
  | cons dir rest ih =>
    simp only [paint, Word.map]
    exact (congrArg (fun e => Word.cons dir e _) (edge_restrict chain dir _ _ (fits 0) res)).trans
      (congrArg (Word.cons dir (edge chain dir _ _ _)) (ih (fun i => times i.succ) (fun i t => fits i.succ t)))

private def ordConstant (n : Nat) (x : Fin (k+1)) : Nerve.OrdinalMap n k :=
  ⟨fun _ => x, fun _ => Nat.le_refl _⟩

private theorem ordExt {a b : Nat} {f g : Nerve.OrdinalMap a b} (reads : ∀ i, f.value i = g.value i) :
    f = g := by
  cases f with
  | mk fv fm =>
    cases g with
    | mk gv gm =>
      have same : fv = gv := funext reads
      cases same
      rfl

private theorem readConstant (n : Nat) (x : Fin (k+1)) :
    chain.restrict (ordConstant n x) = Column.constant M n (chain.diagram.obj x) := by
  apply Column.ext
  refine RoofLocalization.Functor.ext_pointwise (fun _ => rfl) ?_
  intro _ _ _
  exact heq_of_eq (chain.diagram.map_id x)

private theorem readStart (s : Nerve.Simplex (category signs start finish) n) :
    chain.restrict (clocks signs start finish s 0) = Column.constant M n (chain.diagram.obj start) :=
  (congrArg chain.restrict (ordExt (fun i => (s.obj i).first))).trans (readConstant chain n start)

private theorem readFinish (s : Nerve.Simplex (category signs start finish) n) :
    chain.restrict (clocks signs start finish s (Fin.last signs.length)) = Column.constant M n (chain.diagram.obj finish) :=
  (congrArg chain.restrict (ordExt (fun i => (s.obj i).last))).trans (readConstant chain n finish)

private def retag {a b a' b' : Column M n} (source : a = a') (target : b = b')
    (w : Word (Column.marking M n) a b) : Word (Column.marking M n) a' b' :=
  source ▸ target ▸ w

private theorem retag_restrict {m n : Nat} {a b a' b' : Column M n} (source : a = a') (target : b = b')
    (w : Word (Column.marking M n) a b) (shape : Nerve.OrdinalMap m n) :
    (retag source target w).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked) =
    retag (congrArg (fun x => x.restrict shape) source) (congrArg (fun x => x.restrict shape) target)
      (w.map (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked)) := by
  cases source
  cases target
  rfl

/-- Render every feasible chain of placements into the original
    signed word, with no change to its marking or intermediate
    objects. Only its exterior columns are reidentified. -/
def word (s : Nerve.Simplex (category signs start finish) n) :
    Word (Column.marking M n) (Column.constant M n (chain.diagram.obj start))
      (Column.constant M n (chain.diagram.obj finish)) :=
  retag (readStart signs start finish chain s) (readFinish signs start finish chain s)
    (paint chain signs (clocks signs start finish s) (fun i t => (s.obj t).fits i))

theorem word_restrict {m n : Nat} (s : Nerve.Simplex (category signs start finish) n)
    (shape : Nerve.OrdinalMap m n) :
    (word signs start finish chain s).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked) =
    word signs start finish chain (Nerve.restrict s shape) := by
  unfold word
  rw [retag_restrict]
  exact congrArg (retag _ _) (paint_restrict chain signs (clocks signs start finish s)
    (fun i t => (s.obj t).fits i) shape)

/-- The raised nerve places a finite discrete schedule in the same
    universe as the actual marked hammock. -/
def schedules : Simplicial.{u} where
  grade n := ULift.{u} (Nerve.Simplex (category signs start finish) n)
  restrict shape x := ⟨Nerve.restrict x.down shape⟩
  ident _ := rfl
  comp _ _ _ := rfl

/-- Every feasible finite switch schedule realizes directly in the
    original reduced hammock, in every degree and compatibly with
    all restrictions. -/
def render : Simplicial.Map (schedules signs start finish)
    (mappingSpace M (chain.diagram.obj start) (chain.diagram.obj finish)) where
  apply s := Word.reduce (word signs start finish chain s.down)
  natural shape s := (congrArg Word.reduce (word_restrict signs start finish chain s.down shape)).symm.trans
    (restrict_word M shape (word signs start finish chain s.down)).symm

/-- The globally least compatible placement is a literal constant
    switch schedule. -/
def constantSchedule : Simplicial.Map (schedules.{u} signs start finish)
    (schedules.{u} signs start finish) where
  apply {_} _ := ⟨constant _ _ (least signs start finish witness)⟩
  natural _ _ := rfl

/-- The realization of a whole finite family of compatible placements
    is homotopic to its least-placement word inside the original
    reduced hammock. The comparison time is the actual additional
    marked row, and all faces and degeneracies commute. -/
def renderContraction : Simplicial.Homotopy
    ((constantSchedule signs start finish witness).thenMap (render signs start finish chain))
    (render signs start finish chain) where
  value s time := (render signs start finish chain).apply
    ⟨(Nerve.transformationHomotopy (leastToAll signs start finish witness)).value s.down time⟩
  zero s := congrArg (fun x => (render signs start finish chain).apply ⟨x⟩)
    ((Nerve.transformationHomotopy (leastToAll signs start finish witness)).atZero s.down)
  one s := congrArg (fun x => (render signs start finish chain).apply ⟨x⟩)
    ((Nerve.transformationHomotopy (leastToAll signs start finish witness)).atOne s.down)
  natural shape s time :=
    (congrArg (fun x => (render signs start finish chain).apply ⟨x⟩)
      ((Nerve.transformationHomotopy (leastToAll signs start finish witness)).natural s.down time shape)).trans
        ((render signs start finish chain).natural shape _)

end Rendering
end
end SyntacticCwF.Hammock.FiniteSwitchDiagrams
