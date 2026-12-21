import CubicalSignatureNativeRelativeKanCompletionBaseChange
import CubicalSignatureNativeRelativeKanBoxSmallness
import CubicalSignatureNativeRelativeKanSmallness
import CubicalFreeCircleInterpretation

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBaseChangeObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxSmallness (Fibre largeBase vertex unitSeed completed_not_small)
open SignatureNativeRelativeKanBoxBaseChange (pullback)
open SignatureNativeRelativeKanCompletion (free)
open SignatureNativeRelativeKanCompletionBaseChange (comparison)
open SignatureNativeRelativeKanSmallness (Small SmallAt completed_small)

universe u

noncomputable section

abbrev terminal : Context.{u} := FreeCircleInterpretation.terminal.{u+1}

private abbrev uniqueProbe (d : Nat) : CubeSub 0 d := Fin.elim0

/-- The constant map at the actual vertex whose completed fibre
    contains all the freely added cells above its original base lines. -/
def atVertex : Map terminal.{u} largeBase.{u} where
  apply {d} _ := largeBase.restrict vertex (uniqueProbe d)
  natural {d e} _ sub :=
    (largeBase.compose vertex (uniqueProbe d) sub).trans
      (congrArg (largeBase.restrict vertex) (show (uniqueProbe d).thenDo sub = uniqueProbe e from funext (fun x => Fin.elim0 x)))

theorem atVertex_zero : atVertex.{u}.apply (d := 0) PUnit.unit = vertex.{u} := by
  change largeBase.restrict vertex (uniqueProbe 0) = vertex
  have same : uniqueProbe 0 = CubeSub.identity := funext (fun x => Fin.elim0 x)
  rw [same, (largeBase.{u}).identity]

private theorem terminal_small : Small.{u} terminal.{u} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, fun point => ⟨PUnit.unit, Subsingleton.elim _ point⟩⟩⟩

abbrev seed := unitSeed largeBase.{u}
abbrev pulled := pullback atVertex.{u} seed.{u}

private theorem pulled_small : Small.{u} pulled.{u}.total := by
  intro d
  let root : pulled.{u}.total.At d :=
    ⟨(PUnit.unit, ⟨atVertex.apply PUnit.unit, PUnit.unit⟩), rfl⟩
  refine ⟨⟨PUnit.{u+1}, fun _ => root, fun point => ⟨PUnit.unit, ?_⟩⟩⟩
  rcases point with ⟨⟨base, old, prop⟩, reads⟩
  cases base
  cases prop
  change old = atVertex.apply PUnit.unit at reads
  cases reads
  rfl

abbrev source := (free pulled.{u}).carrier
abbrev target := pullback atVertex.{u} (free seed.{u}).carrier

private def includeFibre (point : Fibre (free seed.{u}).carrier vertex.{u}) : target.{u}.total.At 0 :=
  ⟨(PUnit.unit, point.val), point.property.trans (atVertex_zero.{u}).symm⟩

private theorem includeFibre_injective : Function.Injective (includeFibre.{u}) :=
  fun _ _ same => Subtype.ext (congrArg (fun point : target.{u}.total.At 0 => point.val.2) same)

/-- Even after pulling back to the selected vertex, the original
    completed fibre excludes a lower-universe presentation. -/
theorem target_not_small_zero : ¬ SmallAt.{u,u+1} (target.{u}.total.At 0) := by
  intro targetSmall
  obtain ⟨P⟩ := SmallAt.of_injective includeFibre.{u} includeFibre_injective targetSmall
  exact completed_not_small P.names P.name (fun one next same =>
    (P.reads_name one).symm.trans ((congrArg P.read same).trans (P.reads_name next)))

/-- The actual comparison from completion after pullback to pullback
    after completion fails surjectivity already on vertices. -/
theorem comparison_not_surjective_zero :
    ¬ Function.Surjective (@(comparison atVertex.{u} seed.{u}).val.apply 0) := by
  intro onto
  have sourceSmall : SmallAt.{u,u+1} (source.{u}.total.At 0) :=
    completed_small pulled.{u} terminal_small pulled_small 0
  exact target_not_small_zero (SmallAt.of_surjective _ onto sourceSmall)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBaseChangeObstruction
