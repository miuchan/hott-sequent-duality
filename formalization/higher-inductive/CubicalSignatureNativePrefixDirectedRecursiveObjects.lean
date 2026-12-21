import CubicalSignatureNativePrefixDirectedSlice
import CubicalSignatureNativePrefixRecursiveCellUniversality

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDirectedSlice (Chain Over SliceCocone)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching (DirectedStages)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}}

/-- A directed system in the actual fixed raw slice. -/
structure Diagram (A : Context.{u}) (I : DirectedStages.{u}) where
  objects : I.Stage → Object A
  move : ∀ {a b}, I.reaches a b → Move (objects a) (objects b)
  move_id : ∀ a, move (I.refl a) = Move.id (objects a)
  move_comp : ∀ {a b c} (old : I.reaches a b) (next : I.reaches b c),
    (move old).thenDo (move next) = move (I.trans old next)

namespace Diagram

variable (system : Diagram A I)

def chain : Chain.{u,u+1} I where
  stage a := (system.objects a).total
  advance step := (system.move step).val
  identity {a _} value := congrArg (fun map => map.val.apply value) (system.move_id a)
  compose first next value := congrArg (fun map => map.val.apply value) (system.move_comp first next)

def over : Over system.chain A where
  project n := (system.objects n).project
  compatible move := (system.move move).property

def colimit : Object A := ⟨system.chain.colimit, system.over.projection⟩

def leg (a : I.Stage) : Move (system.objects a) system.colimit :=
  ⟨system.chain.inclusion a, system.over.inclusion_projection a⟩

theorem leg_commutes {a b : I.Stage} (step : I.reaches a b) :
    (system.move step).thenDo (system.leg b) = system.leg a :=
  Subtype.ext (system.chain.inclusion_advance step)

def map (F : Endofunctor A) : Diagram A I where
  objects a := F.obj (system.objects a)
  move step := F.map (system.move step)
  move_id a := (congrArg (fun move => F.map move) (system.move_id a)).trans (F.map_id (system.objects a))
  move_comp first next := (F.map_comp (system.move first) (system.move next)).symm.trans
    (congrArg (fun move => F.map move) (system.move_comp first next))

variable {system}

structure Cone (system : Diagram A I) (target : Object A) where
  leg : ∀ a, Move (system.objects a) target
  law : ∀ {a b} (step : I.reaches a b), (system.move step).thenDo (leg b) = leg a

namespace Cone

variable {target : Object A} (cone : Cone system target)

private def actual : SliceCocone system.over target.project (Map.identityMap A) where
  cocone := ⟨fun a => (cone.leg a).val, fun step => congrArg Subtype.val (cone.law step)⟩
  projects a := (cone.leg a).property

def factor : Move system.colimit target :=
  ⟨cone.actual.factor.value, Map.equal_of_apply_eq cone.actual.factor.over⟩

theorem reads (a : I.Stage) : (system.leg a).val.thenMap cone.factor.val = (cone.leg a).val :=
  cone.actual.factor_inclusion a

theorem factor_ext {first next : Move system.colimit target}
    (same : ∀ a, (system.leg a).val.thenMap first.val = (system.leg a).val.thenMap next.val) : first = next :=
  Subtype.ext (system.chain.ext same)

def map (F : Endofunctor A) : Cone (system.map F) (F.obj target) where
  leg a := F.map (cone.leg a)
  law step := (F.map_comp (system.move step) (cone.leg _)).symm.trans
    (congrArg (fun move => F.map move) (cone.law step))

theorem factor_mono (mono : ∀ a, Mono (cone.leg a).val) : Mono cone.factor.val := by
  intro d one other same
  obtain ⟨a, first, rfl⟩ := system.chain.represented one
  obtain ⟨b, next, rfl⟩ := system.chain.represented other
  obtain ⟨c, before, after⟩ := I.upper a b
  have occurs : (cone.leg a).val.apply first = (cone.leg b).val.apply next :=
    (congrArg (fun map => map.apply first) (cone.reads a)).symm.trans
      (same.trans (congrArg (fun map => map.apply next) (cone.reads b)))
  have firstEq := congrArg (fun map => map.val.apply first) (cone.law before)
  have nextEq := congrArg (fun map => map.val.apply next) (cone.law after)
  exact (system.chain.inclusion_equal_iff first next).2
    ⟨c, before, after, mono c d (firstEq.trans (occurs.trans nextEq.symm))⟩

/-- The colimit comparison can be certified by actual common-stage
    representatives and equality on the chosen directed diagram. -/
structure Pointwise (cone : Cone system target) : Prop where
  represented : ∀ {d} (point : target.total.At d), ∃ a, ∃ openValue : (system.objects a).total.At d,
    (cone.leg a).val.apply openValue = point
  equalized : ∀ {a b d} (first : (system.objects a).total.At d) (next : (system.objects b).total.At d),
    (cone.leg a).val.apply first = (cone.leg b).val.apply next →
      ∃ c, ∃ firstLeg : I.reaches a c, ∃ nextLeg : I.reaches b c,
        (system.move firstLeg).val.apply first = (system.move nextLeg).val.apply next

variable {cone} (data : cone.Pointwise)

include data in
private theorem onto {d : Nat} (targetValue : target.total.At d) :
    ∃ value : system.colimit.total.At d, cone.factor.val.apply value = targetValue := by
  obtain ⟨a, earlier, reads⟩ := data.represented targetValue
  exact ⟨(system.leg a).val.apply earlier, (congrArg (fun map => map.apply earlier) (cone.reads a)).trans reads⟩

include data in
private theorem injective : Mono cone.factor.val := by
  intro d one other same
  obtain ⟨a, first, rfl⟩ := system.chain.represented one
  obtain ⟨b, next, rfl⟩ := system.chain.represented other
  exact (system.chain.inclusion_equal_iff first next).2 (data.equalized first next
    ((congrArg (fun map => map.apply first) (cone.reads a)).symm.trans
      (same.trans (congrArg (fun map => map.apply next) (cone.reads b)))))

def comparisonIso : Iso system.colimit.total target.total where
  forward := cone.factor.val
  backward := ⟨fun point => Classical.choose (onto data point), fun point sub => by
    apply injective data
    exact ((cone.factor.val.natural (Classical.choose (onto data point)) sub).symm.trans
      (congrArg (fun value => target.total.restrict value sub) (Classical.choose_spec (onto data point)))).trans
        (Classical.choose_spec (onto data (target.total.restrict point sub))).symm⟩
  backward_forward point := injective data _ (Classical.choose_spec (onto data (cone.factor.val.apply point)))
  forward_backward point := Classical.choose_spec (onto data point)

end Cone

def cocone (system : Diagram A I) : Cone system system.colimit :=
  ⟨system.leg, system.leg_commutes⟩

end Diagram

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed
