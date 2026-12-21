import SyntacticCwFHoTTSequentJudgmentalContexts
import SyntacticCwFHoTTClassificationNerve
import CubicalSignatureSimplicialRealization

namespace SyntacticCwF.HoTTSequent.JudgmentalContexts.ClassificationDiagram

open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (Arrow Weak)
open HoTTComprehension.Judgmental.ClassificationDiagram (grid gridMap ordinal OrdinalMap)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Bisimplicial)

private abbrev Actual (m n : Nat) := HoTTComprehension.Judgmental.ClassificationDiagram.Simplex m n
private abbrev contextCategory := HoTTComprehension.Judgmental.category

variable {m n m' n' m'' n'' : Nat}

/-- The actual grids of a lexical or sequent judgmental tuple
    presentation, with weak vertical arrows tested by written readback. -/
structure Simplex (P : TuplePresentation) (m n : Nat) where
  diagram : Functor (grid m n) P.category
  marks : ∀ (column : (ordinal m).Obj) {a b : (ordinal n).Obj} (vertical : (ordinal n).Hom a b),
    Weak (P.read (diagram.map (a := (column, a)) (b := (column, b)) ⟨(ordinal m).id column, vertical⟩))

namespace Simplex

variable {P Q : TuplePresentation}

theorem ext {first next : Simplex P m n} (same : first.diagram = next.diagram) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- Each actual restriction before readback uses the same operator
    on the original tuple grid. -/
def restrict (s : Simplex P m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) : Simplex P m' n' :=
  ⟨(gridMap h v).comp s.diagram, fun column {_ _} arrow => s.marks (h.val column) (v.toFunctor.map arrow)⟩

def read (s : Simplex P m n) : Actual m n :=
  ⟨s.diagram.comp P.readFunctor, s.marks⟩

theorem read_restrict (s : Simplex P m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) :
    (s.restrict h v).read = (s.read).restrict h v :=
  HoTTComprehension.Judgmental.ClassificationDiagram.Simplex.ext rfl

private noncomputable def writeFunctor (P : TuplePresentation) : Functor contextCategory P.category where
  obj := id
  map := P.write
  map_id X := P.read_injective ((P.read_write (contextCategory.id X)).trans (P.read_id X).symm)
  map_comp first next := P.read_injective (by
    change P.read (P.write (HoTTComprehension.Judgmental.comp first next)) =
      P.read (P.composeMap (P.write first) (P.write next))
    rw [P.read_write, P.read_compose, P.read_write, P.read_write])

/-- Write every judgmental arrow in the chosen tuple presentation.
    The weak test is the original judgmental test after exact readback. -/
noncomputable def write (P : TuplePresentation) (s : Actual m n) : Simplex P m n where
  diagram := s.diagram.comp (writeFunctor P)
  marks column {a b} arrow := by
    let x := s.diagram.map (a := (column, a)) (b := (column, b)) ((ordinal m).id column, arrow)
    change Weak (P.read (P.write x))
    exact (P.read_write x).symm ▸ s.marks column arrow

theorem write_restrict (P : TuplePresentation) (s : Actual m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) :
    write P (s.restrict h v) = (write P s).restrict h v :=
  ext rfl

theorem write_read (s : Simplex P m n) : write P s.read = s := by
  apply ext
  refine Functor.ext_pointwise (first := (write P s.read).diagram) (next := s.diagram) (fun _ => rfl) ?_
  intro _ _ arrow
  exact heq_of_eq (P.write_read (s.diagram.map arrow))

theorem read_write (P : TuplePresentation) (s : Actual m n) : (write P s).read = s := by
  apply HoTTComprehension.Judgmental.ClassificationDiagram.Simplex.ext
  refine Functor.ext_pointwise (first := (write P s).read.diagram) (next := s.diagram) (fun _ => rfl) ?_
  intro _ _ arrow
  exact heq_of_eq (P.read_write (s.diagram.map arrow))

theorem read_injective {s t : Simplex P m n} (same : s.read = t.read) : s = t :=
  s.write_read.symm.trans ((congrArg (write P) same).trans t.write_read)

theorem restrict_identity (s : Simplex P m n) :
    s.restrict (OrdinalMap.identity m) (OrdinalMap.identity n) = s :=
  read_injective ((read_restrict s _ _).trans s.read.restrict_identity)

theorem restrict_comp (s : Simplex P m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n)
    (a : OrdinalMap m'' m') (b : OrdinalMap n'' n') :
    (s.restrict h v).restrict a b = s.restrict (a.compose h) (b.compose v) := by
  apply read_injective
  exact (read_restrict (s.restrict h v) a b).trans
    ((congrArg (fun t : Actual m' n' => t.restrict a b) (read_restrict s h v)).trans
      ((s.read.restrict_comp h v a b).trans (read_restrict s (a.compose h) (b.compose v)).symm))

/-- Apply the original translation to all grid arrows, keeping their
    tessellated object contexts and their actual weak readbacks. -/
def translate (translation : ∀ {A B map}, P.Derives A B map → Q.Derives A B map)
    (s : Simplex P m n) : Simplex Q m n where
  diagram := s.diagram.comp (P.translateFunctor Q translation)
  marks column {a b} arrow := by
    let x := s.diagram.map (a := (column, a)) (b := (column, b)) ((ordinal m).id column, arrow)
    change Weak (Q.read (P.translateMap Q translation x))
    exact (P.translateMap_reads Q translation x).symm ▸ s.marks column arrow

theorem translate_restrict (translation : ∀ {A B map}, P.Derives A B map → Q.Derives A B map)
    (s : Simplex P m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) :
    translate translation (s.restrict h v) = (translate translation s).restrict h v :=
  ext rfl

theorem translate_read (translation : ∀ {A B map}, P.Derives A B map → Q.Derives A B map)
    (s : Simplex P m n) : (translate translation s).read = s.read := by
  apply HoTTComprehension.Judgmental.ClassificationDiagram.Simplex.ext
  refine Functor.ext_pointwise (first := (translate translation s).read.diagram) (next := s.read.diagram) (fun _ => rfl) ?_
  intro _ _ arrow
  exact heq_of_eq (P.translateMap_reads Q translation (s.diagram.map arrow))

def compile (s : Simplex termPresentation m n) : Simplex sequentPresentation m n :=
  translate TermTuple.compile s

def reverse (s : Simplex sequentPresentation m n) : Simplex termPresentation m n :=
  translate SubstitutionProof.toTermTuple s

theorem compile_restrict (s : Simplex termPresentation m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) :
    (s.restrict h v).compile = s.compile.restrict h v :=
  ext rfl

theorem reverse_restrict (s : Simplex sequentPresentation m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n) :
    (s.restrict h v).reverse = s.reverse.restrict h v :=
  ext rfl

theorem compile_read (s : Simplex termPresentation m n) : s.compile.read = s.read := by
  unfold compile
  exact translate_read (P := termPresentation) (Q := sequentPresentation) (fun tree => tree.compile) s

theorem reverse_read (s : Simplex sequentPresentation m n) : s.reverse.read = s.read := by
  unfold reverse
  exact translate_read (P := sequentPresentation) (Q := termPresentation) (fun tree => tree.toTermTuple) s

theorem compile_reverse (s : Simplex termPresentation m n) : s.compile.reverse = s :=
  read_injective ((reverse_read s.compile).trans (compile_read s))

theorem reverse_compile (s : Simplex sequentPresentation m n) : s.reverse.compile = s :=
  read_injective ((compile_read s.reverse).trans (reverse_read s))

end Simplex

/-- Package the two strict ordinal actions in the repository's
    bisimplicial objects, with the outer degree horizontal. -/
private structure Grids where
  grade : Nat → Nat → Type
  restrict : ∀ {m n m' n'}, OrdinalMap m' m → OrdinalMap n' n → grade m n → grade m' n'
  ident : ∀ {m n} (s : grade m n), restrict (OrdinalMap.identity m) (OrdinalMap.identity n) s = s
  comp : ∀ {m n m' n' m'' n''} (s : grade m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n)
    (a : OrdinalMap m'' m') (b : OrdinalMap n'' n'),
    restrict a b (restrict h v s) = restrict (a.compose h) (b.compose v) s

private def asOrdinal {m n : Nat} (a : Nerve.OrdinalMap m n) : OrdinalMap m n := ⟨a.value, a.mono⟩

private def bisimplicial (G : Grids) : Bisimplicial where
  row m :=
    { grade := G.grade m
      restrict := fun a s => G.restrict (OrdinalMap.identity m) (asOrdinal a) s
      ident := G.ident
      comp := fun a b s => G.comp s (OrdinalMap.identity m) (asOrdinal b) (OrdinalMap.identity m) (asOrdinal a) }
  restrict a :=
    { apply := fun s => G.restrict (asOrdinal a) (OrdinalMap.identity _) s
      natural := fun b s =>
        (G.comp s (OrdinalMap.identity _) (asOrdinal b) (asOrdinal a) (OrdinalMap.identity _)).trans
          (G.comp s (asOrdinal a) (OrdinalMap.identity _) (OrdinalMap.identity _) (asOrdinal b)).symm }
  ident _ := Simplicial.Map.ext G.ident
  comp a b := Simplicial.Map.ext fun s =>
    G.comp s (asOrdinal b) (OrdinalMap.identity _) (asOrdinal a) (OrdinalMap.identity _)

private def usingGridMap {G H : Grids}
    (send : ∀ {m n}, G.grade m n → H.grade m n)
    (natural : ∀ {m n m' n'} (s : G.grade m n) (h : OrdinalMap m' m) (v : OrdinalMap n' n),
      send (G.restrict h v s) = H.restrict h v (send s)) : Bisimplicial.Map (bisimplicial G) (bisimplicial H) where
  row m := ⟨send, fun a s => natural s (OrdinalMap.identity m) (asOrdinal a)⟩
  natural a := Simplicial.Map.ext fun s => natural s (asOrdinal a) (OrdinalMap.identity _)

private def syntaxGrids (P : TuplePresentation) : Grids :=
  ⟨Simplex P, fun h v s => s.restrict h v, Simplex.restrict_identity, Simplex.restrict_comp⟩

private def actualGrids : Grids :=
  ⟨Actual, fun h v s => s.restrict h v,
    HoTTComprehension.Judgmental.ClassificationDiagram.Simplex.restrict_identity,
    HoTTComprehension.Judgmental.ClassificationDiagram.Simplex.restrict_comp⟩

/-- The strict bisimplicial classification diagram of the chosen
    lexical or sequent tuple presentation. -/
def presented (P : TuplePresentation) : Bisimplicial := bisimplicial (syntaxGrids P)

/-- The existing actual judgmental classification diagram, with the
    same rows and restrictions packaged as a bisimplicial object. -/
def actual : Bisimplicial := bisimplicial actualGrids

def compile : Bisimplicial.Map (presented termPresentation) (presented sequentPresentation) :=
  usingGridMap Simplex.compile Simplex.compile_restrict

def reverse : Bisimplicial.Map (presented sequentPresentation) (presented termPresentation) :=
  usingGridMap Simplex.reverse Simplex.reverse_restrict

/-- Read every grid arrow into the actual judgmental context category. -/
def read (P : TuplePresentation) : Bisimplicial.Map (presented P) actual :=
  usingGridMap Simplex.read Simplex.read_restrict

noncomputable def write (P : TuplePresentation) : Bisimplicial.Map actual (presented P) :=
  usingGridMap (Simplex.write P) (Simplex.write_restrict P)

theorem compile_reverse_row (m : Nat) :
    (compile.row m).thenMap (reverse.row m) = Simplicial.Map.identity ((presented termPresentation).row m) :=
  Simplicial.Map.ext Simplex.compile_reverse

theorem reverse_compile_row (m : Nat) :
    (reverse.row m).thenMap (compile.row m) = Simplicial.Map.identity ((presented sequentPresentation).row m) :=
  Simplicial.Map.ext Simplex.reverse_compile

theorem read_write_row (P : TuplePresentation) (m : Nat) :
    ((read P).row m).thenMap ((write P).row m) = Simplicial.Map.identity ((presented P).row m) :=
  Simplicial.Map.ext Simplex.write_read

theorem write_read_row (P : TuplePresentation) (m : Nat) :
    ((write P).row m).thenMap ((read P).row m) = Simplicial.Map.identity (actual.row m) :=
  Simplicial.Map.ext (Simplex.read_write P)

/-- The strict comparison also gives inverse simplicial maps on the
    diagonal, with every face and degeneracy inherited above. -/
theorem compile_reverse_diagonal :
    compile.diagonal.thenMap reverse.diagonal = Simplicial.Map.identity (presented termPresentation).diagonal :=
  Simplicial.Map.ext Simplex.compile_reverse

theorem reverse_compile_diagonal :
    reverse.diagonal.thenMap compile.diagonal = Simplicial.Map.identity (presented sequentPresentation).diagonal :=
  Simplicial.Map.ext Simplex.reverse_compile

end SyntacticCwF.HoTTSequent.JudgmentalContexts.ClassificationDiagram
