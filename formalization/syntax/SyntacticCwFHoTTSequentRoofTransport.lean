import SyntacticCwFHoTTSequentHammockEquivalence
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.HoTTSequent.JudgmentalHammock

open SyntacticCwF.Hammock
open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (Arrow)
open HoTTComprehension.Judgmental.HammockRoofWords (contextualMarking weakToHammock)
open JudgmentalContexts (TuplePresentation termPresentation sequentPresentation)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (mapInverse)

universe v w

noncomputable section

private def writeFunctor (S : TuplePresentation) : Functor HoTTComprehension.Judgmental.category S.category where
  obj := id
  map := S.write
  map_id _ := S.read_injective ((S.read_write _).trans (S.readFunctor.map_id _).symm)
  map_comp {X Y Z} f g := S.read_injective (by
    change S.read (S.write (HoTTComprehension.Judgmental.comp f g)) = S.read (S.composeMap (S.write f) (S.write g))
    rw [S.read_compose, S.read_write, S.read_write, S.read_write])

private theorem read_writeFunctor (S : TuplePresentation) :
    S.readFunctor.comp (writeFunctor S) = Nerve.identity S.category :=
  Functor.ext_pointwise (fun _ => rfl) (fun f => heq_of_eq (S.write_read f))

private theorem write_readFunctor (S : TuplePresentation) :
    (writeFunctor S).comp S.readFunctor = Nerve.identity HoTTComprehension.Judgmental.category :=
  Functor.ext_pointwise (fun _ => rfl) (fun f => heq_of_eq (S.read_write f))

private abbrev marks (S : TuplePresentation) := contextualMarking.pullback S.readFunctor

def readMappingSpace (S : TuplePresentation) (X Y : TelescopeContext) :
    Simplicial.Map (mappingSpace (marks S) X Y) (mappingSpace contextualMarking X Y) :=
  mapMappingSpace contextualMarking S.readFunctor (fun _ weak => weak) X Y

/-- Reading either written presentation preserves the exact hammock
    in every degree, with a strict inverse. -/
def readMappingInverse (S : TuplePresentation) (X Y : TelescopeContext) :
    Inverse (E := Simplicial.category) (readMappingSpace S X Y) :=
  inverseMappingSpace contextualMarking S.readFunctor (fun _ weak => weak) (writeFunctor S)
    (fun f weak => by
      change contextualMarking.weak (S.read (S.write f))
      exact (S.read_write f).symm ▸ weak) (read_writeFunctor S) (write_readFunctor S) X Y

private theorem compile_read :
    JudgmentalContexts.compile.comp sequentPresentation.readFunctor = termPresentation.readFunctor :=
  Functor.ext_pointwise (fun _ => rfl) (fun f =>
    heq_of_eq (termPresentation.translateMap_reads sequentPresentation HoTTSequent.TermTuple.compile f))

private theorem map_of_equal {C D : SortCategory.{0,0}} {F G : Functor C D} (source : Marking C) (target : Marking D)
    (h : F = G) (keepF : ∀ {X Y} (f : C.Hom X Y), source.weak f → target.weak (F.map f))
    (keepG : ∀ {X Y} (f : C.Hom X Y), source.weak f → target.weak (G.map f)) (X Y : C.Obj) :
    HEq (mapMappingSpace target F keepF X Y) (mapMappingSpace target G keepG X Y) := by
  cases h
  rfl

theorem compile_readMappingSpace (X Y : TelescopeContext) :
    (compileMappingSpace X Y).thenMap (readMappingSpace sequentPresentation X Y) =
      readMappingSpace termPresentation X Y := by
  have join := mapMappingSpace_comp sequentMarking JudgmentalContexts.compile compile_marked contextualMarking
    sequentPresentation.readFunctor (fun _ weak => weak) X Y
  exact join.trans (eq_of_heq (map_of_equal termMarking contextualMarking compile_read
    (fun f weak => compile_marked f weak) (fun _ weak => weak) X Y))

/-- Use the original roof map and the strict readback inverse to identify
    representatives in either written hammock. -/
def roofInPresentation (S : TuplePresentation) (X Y : TelescopeContext) :=
  (weakToHammock X Y).thenMap (readMappingInverse S X Y).inv

theorem roofInPresentation_reads (S : TuplePresentation) (X Y : TelescopeContext) :
    (roofInPresentation S X Y).thenMap (readMappingSpace S X Y) = weakToHammock X Y :=
  congrArg (weakToHammock X Y).thenMap (readMappingInverse S X Y).inv_forward

theorem roofInPresentation_compile (X Y : TelescopeContext) :
    (roofInPresentation termPresentation X Y).thenMap (compileMappingSpace X Y) =
      roofInPresentation sequentPresentation X Y := by
  apply Inverse.cancel_right (E := Simplicial.category) (readMappingInverse sequentPresentation X Y)
  exact (congrArg (roofInPresentation termPresentation X Y).thenMap (compile_readMappingSpace X Y)).trans
    ((roofInPresentation_reads termPresentation X Y).trans (roofInPresentation_reads sequentPresentation X Y).symm)

def roofInPresentationInverse {T : SortCategory.{v,w}} (eval : Realization.{0,v,w} T)
    (S : TuplePresentation) (X Y : TelescopeContext) (roof : Inverse (eval.functor.map (weakToHammock X Y))) :
    Inverse (eval.functor.map (roofInPresentation S X Y)) :=
  let read := readMappingInverse S X Y
  eval.composed roof (mapInverse eval.functor ⟨readMappingSpace S X Y, read.inv_forward, read.forward_inv⟩)

end
end SyntacticCwF.HoTTSequent.JudgmentalHammock
