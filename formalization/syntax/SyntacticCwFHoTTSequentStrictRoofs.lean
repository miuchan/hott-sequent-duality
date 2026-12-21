import SyntacticCwFHoTTSequentJudgmentalContexts
import SyntacticCwFHoTTJudgmentalSectionRoofs
import CubicalSignatureGraphRoofPostcomparison

namespace SyntacticCwF.HoTTSequent.JudgmentalContexts.StrictRoofs

open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (Arrow RoofDenominator strictRoofCategory)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison (render)

private abbrev actualCategory := HoTTComprehension.Judgmental.category

/-- Both syntactic presentations mark exactly the actual acyclic
    displayed substitutions via their written judgmental readback. -/
def mark (P : TuplePresentation) {A B : TelescopeContext} (arrow : P.Map A B) : Prop :=
  RoofDenominator (P.read arrow)

abbrev Roof (P : TuplePresentation) (X Y : TelescopeContext) :=
  Cocycle (D := P.category) (mark P) X Y

def category (P : TuplePresentation) (X Y : TelescopeContext) : SortCategory :=
  Cocycle.category (D := P.category) (mark P) X Y

variable (X Y : TelescopeContext)

private theorem compile_mark {A B : TelescopeContext} (f : termPresentation.Map A B) (marked : mark termPresentation f) :
    mark sequentPresentation (JudgmentalContexts.compile.map f) := by
  change RoofDenominator (sequentPresentation.read (termPresentation.translateMap sequentPresentation TermTuple.compile f))
  exact (termPresentation.translateMap_reads sequentPresentation TermTuple.compile f).symm ▸ marked

private theorem reverse_mark {A B : TelescopeContext} (f : sequentPresentation.Map A B) (marked : mark sequentPresentation f) :
    mark termPresentation (JudgmentalContexts.reverse.map f) := by
  change RoofDenominator (termPresentation.read (sequentPresentation.translateMap termPresentation SubstitutionProof.toTermTuple f))
  exact (sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple f).symm ▸ marked

/-- Compile and reverse each whole roof using the actual strict
    context functors. Both endpoints and the apex are literal. -/
def compile : Functor (category termPresentation X Y) (category sequentPresentation X Y) :=
  render JudgmentalContexts.compile (mark termPresentation) (mark sequentPresentation) compile_mark X Y

def reverse : Functor (category sequentPresentation X Y) (category termPresentation X Y) :=
  render JudgmentalContexts.reverse (mark sequentPresentation) (mark termPresentation) reverse_mark X Y

/-- Read all original arrows of a syntactic roof as actual quotiented
    context substitutions. -/
def read (P : TuplePresentation) : Functor (category P X Y) (strictRoofCategory X Y) :=
  render P.readFunctor (mark P) RoofDenominator (fun _ marked => marked) X Y

private noncomputable def writeFunctor (P : TuplePresentation) : Functor actualCategory P.category where
  obj := id
  map := P.write
  map_id A := P.read_injective ((P.read_write (actualCategory.id A)).trans (P.read_id A).symm)
  map_comp first next := P.read_injective (by
    change P.read (P.write (HoTTComprehension.Judgmental.comp first next)) =
      P.read (P.composeMap (P.write first) (P.write next))
    rw [P.read_write, P.read_compose, P.read_write, P.read_write])

private theorem write_mark (P : TuplePresentation) {A B : TelescopeContext} (f : Arrow A B)
    (marked : RoofDenominator f) : mark P (P.write f) := by
  change RoofDenominator (P.read (P.write f))
  exact (P.read_write f).symm ▸ marked

/-- An actual strict roof can be written in either original
    presentation, keeping the same marked substitution on readback. -/
noncomputable def write (P : TuplePresentation) : Functor (strictRoofCategory X Y) (category P X Y) :=
  render (writeFunctor P) RoofDenominator (mark P) (write_mark P) X Y

private theorem render_identity {C : SortCategory} (W : ∀ {A B}, C.Hom A B → Prop)
    (F : Functor C C) (same : F = Nerve.identity C)
    (keeps : ∀ {A B} (f : C.Hom A B), W f → W (F.map f)) (A B : C.Obj) :
    HEq (render F W W keeps A B) (Nerve.identity (Cocycle.category W A B)) := by
  subst F
  rfl

private theorem render_roundtrip {C D : SortCategory} {F : Functor C D} {G : Functor D C}
    (W : ∀ {A B}, C.Hom A B → Prop) (V : ∀ {A B}, D.Hom A B → Prop)
    (f : ∀ {A B} (a : C.Hom A B), W a → V (F.map a))
    (g : ∀ {A B} (a : D.Hom A B), V a → W (G.map a))
    (same : F.comp G = Nerve.identity C) (A B : C.Obj) :
    HEq ((render F W V f A B).comp (render G V W g (F.obj A) (F.obj B)))
      (Nerve.identity (Cocycle.category W A B)) :=
  render_identity W (F.comp G) same (fun a covered => g (F.map a) (f a covered)) A B

theorem compile_reverse : (compile X Y).comp (reverse X Y) = Nerve.identity (category termPresentation X Y) :=
  eq_of_heq (@render_roundtrip termPresentation.category sequentPresentation.category
    JudgmentalContexts.compile JudgmentalContexts.reverse (@mark termPresentation) (@mark sequentPresentation)
    @compile_mark @reverse_mark JudgmentalContexts.compile_reverse X Y)

theorem reverse_compile : (reverse X Y).comp (compile X Y) = Nerve.identity (category sequentPresentation X Y) :=
  eq_of_heq (@render_roundtrip sequentPresentation.category termPresentation.category
    JudgmentalContexts.reverse JudgmentalContexts.compile (@mark sequentPresentation) (@mark termPresentation)
    @reverse_mark @compile_mark JudgmentalContexts.reverse_compile X Y)

private theorem raw_read_write (P : TuplePresentation) : P.readFunctor.comp (writeFunctor P) = Nerve.identity P.category :=
  Functor.ext_pointwise (first := P.readFunctor.comp (writeFunctor P)) (next := Nerve.identity P.category)
    (fun _ => rfl) (fun f => heq_of_eq (P.write_read f))

private theorem raw_write_read (P : TuplePresentation) : (writeFunctor P).comp P.readFunctor = Nerve.identity actualCategory :=
  Functor.ext_pointwise (first := (writeFunctor P).comp P.readFunctor) (next := Nerve.identity actualCategory)
    (fun _ => rfl) (fun f => heq_of_eq (P.read_write f))

theorem read_write (P : TuplePresentation) : (read X Y P).comp (write X Y P) = Nerve.identity (category P X Y) :=
  eq_of_heq (@render_roundtrip P.category actualCategory P.readFunctor (writeFunctor P) (@mark P) (@RoofDenominator)
    (fun {_ _} _ h => h) (@write_mark P) (raw_read_write P) X Y)

theorem write_read (P : TuplePresentation) : (write X Y P).comp (read X Y P) = Nerve.identity (strictRoofCategory X Y) :=
  eq_of_heq (@render_roundtrip actualCategory P.category (writeFunctor P) P.readFunctor (@RoofDenominator) (@mark P)
    (@write_mark P) (fun {_ _} _ h => h) (raw_write_read P) X Y)

/-- The decoded original two legs and apex of a compiled roof are
    exactly those of its lexical source. -/
theorem compile_reads (roof : Roof termPresentation X Y) :
    ((read X Y sequentPresentation).obj ((compile X Y).obj roof)).apex = roof.apex ∧
    ((read X Y sequentPresentation).obj ((compile X Y).obj roof)).left = termPresentation.read roof.left ∧
    ((read X Y sequentPresentation).obj ((compile X Y).obj roof)).right = termPresentation.read roof.right :=
  ⟨rfl, termPresentation.translateMap_reads sequentPresentation TermTuple.compile roof.left,
    termPresentation.translateMap_reads sequentPresentation TermTuple.compile roof.right⟩

theorem compile_refinement_reads {first next : Roof termPresentation X Y}
    (f : (category termPresentation X Y).Hom first next) :
    ((read X Y sequentPresentation).map ((compile X Y).map f)).value = termPresentation.read f.value :=
  termPresentation.translateMap_reads sequentPresentation TermTuple.compile f.value

theorem reverse_reads (roof : Roof sequentPresentation X Y) :
    ((read X Y termPresentation).obj ((reverse X Y).obj roof)).apex = roof.apex ∧
    ((read X Y termPresentation).obj ((reverse X Y).obj roof)).left = sequentPresentation.read roof.left ∧
    ((read X Y termPresentation).obj ((reverse X Y).obj roof)).right = sequentPresentation.read roof.right :=
  ⟨rfl, sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple roof.left,
    sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple roof.right⟩

theorem reverse_refinement_reads {first next : Roof sequentPresentation X Y}
    (f : (category sequentPresentation X Y).Hom first next) :
    ((read X Y termPresentation).map ((reverse X Y).map f)).value = sequentPresentation.read f.value :=
  sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple f.value

/-- All nerve degrees retain their original simplex, with every
    ordinal restriction commuting with the induced comparison maps. -/
theorem compile_reverse_simplex {n : Nat} (s : Nerve.Simplex (category termPresentation X Y) n) :
    Nerve.map (reverse X Y) (Nerve.map (compile X Y) s) = s :=
  congrArg (fun f => Nerve.map f s) (compile_reverse X Y)

theorem reverse_compile_simplex {n : Nat} (s : Nerve.Simplex (category sequentPresentation X Y) n) :
    Nerve.map (compile X Y) (Nerve.map (reverse X Y) s) = s :=
  congrArg (fun f => Nerve.map f s) (reverse_compile X Y)

theorem compile_simplex_restrict {m n : Nat} (s : Nerve.Simplex (category termPresentation X Y) n)
    (shape : Nerve.OrdinalMap m n) :
    Nerve.map (compile X Y) (Nerve.restrict s shape) = Nerve.restrict (Nerve.map (compile X Y) s) shape :=
  Nerve.map_restrict (compile X Y) s shape

theorem reverse_simplex_restrict {m n : Nat} (s : Nerve.Simplex (category sequentPresentation X Y) n)
    (shape : Nerve.OrdinalMap m n) :
    Nerve.map (reverse X Y) (Nerve.restrict s shape) = Nerve.restrict (Nerve.map (reverse X Y) s) shape :=
  Nerve.map_restrict (reverse X Y) s shape

theorem read_write_simplex (P : TuplePresentation) {n : Nat} (s : Nerve.Simplex (category P X Y) n) :
    Nerve.map (write X Y P) (Nerve.map (read X Y P) s) = s :=
  congrArg (fun f => Nerve.map f s) (read_write X Y P)

theorem write_read_simplex (P : TuplePresentation) {n : Nat} (s : Nerve.Simplex (strictRoofCategory X Y) n) :
    Nerve.map (read X Y P) (Nerve.map (write X Y P) s) = s :=
  congrArg (fun f => Nerve.map f s) (write_read X Y P)

end SyntacticCwF.HoTTSequent.JudgmentalContexts.StrictRoofs
