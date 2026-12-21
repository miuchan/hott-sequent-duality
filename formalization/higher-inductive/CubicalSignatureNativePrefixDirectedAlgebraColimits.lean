import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed.AlgebraColimit

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)
open PrincipalMatching (DirectedStages OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}}

private def identityStage {theory : Signature A} (algebra : Algebra theory) : Stage theory where
  before := algebra.carrier
  after := algebra.carrier
  inclusion := Move.id algebra.carrier
  preserves := fun _ _ _ same => same
  operation := algebra.operation
  boundary_eq := algebra.agrees

/-- A directed diagram of actual raw algebras, with monic maps
    preserving their complete operations. -/
structure System (theory : Signature A) (I : DirectedStages.{u}) where
  stages : I.Stage → Algebra theory
  advance : ∀ {a b}, I.reaches a b → Move (stages a).carrier (stages b).carrier
  monic : ∀ {a b} (step : I.reaches a b), Mono (advance step).val
  preserves : ∀ {a b} (step : I.reaches a b), Preserves theory (stages a) (stages b) (advance step)
  identity : ∀ a, advance (I.refl a) = Move.id (stages a).carrier
  compose : ∀ {a b c} (first : I.reaches a b) (next : I.reaches b c),
    (advance first).thenDo (advance next) = advance (I.trans first next)

variable {theory : Signature A} {I : DirectedStages.{u}}

namespace System

variable (system : System theory I)

def history : History theory I where
  stages a := identityStage (system.stages a)
  advance step := ⟨system.advance step, system.advance step, system.monic step, system.monic step, rfl,
    system.preserves step⟩
  advance_id a := StageArrow.ext (congrArg Subtype.val (system.identity a)) (congrArg Subtype.val (system.identity a))
  advance_comp first next :=
    StageArrow.ext (congrArg Subtype.val (system.compose first next)) (congrArg Subtype.val (system.compose first next))

/-- At a possibly discontinuous limit, keep all original partial
    operations on their actual domains and attach to the new arity. -/
abbrev baseStage := system.history.attach

variable {O : OrdinalShape.{u}} {bottom : O.Index}

abbrev relative := Ordinal.FromStage.history (O := O) theory system.baseStage bottom

variable (least : ∀ a, O.atOrBefore bottom a)
  (complete : (system.relative (O := O) (bottom := bottom)).Complete)

private abbrev placed := Ordinal.FromStage.Relative.baseMap least complete

def leg (a : I.Stage) : Move (system.stages a).carrier complete.algebra.carrier :=
  (system.history.includeStage a).before.thenDo (placed system least complete).before

theorem leg_commutes {a b : I.Stage} (step : I.reaches a b) :
    (system.advance step).thenDo (system.leg least complete b) = system.leg least complete a :=
  congrArg (fun map => map.before.thenDo (placed system least complete).before)
    (system.history.include_commutes step)

theorem leg_after (a : I.Stage) :
    (system.history.includeStage a).after.thenDo (placed system least complete).after =
      system.leg least complete a := by
  let link := system.history.includeStage a
  let base := placed system least complete
  exact Subtype.ext ((congrArg (fun map => map.thenMap base.after.val) link.seedSquare).trans
    (congrArg link.before.val.thenMap base.onSeed))

theorem leg_preserves (a : I.Stage) : Preserves theory (system.stages a) complete.algebra (system.leg least complete a) := by
  let link := system.history.includeStage a
  let base := placed system least complete
  exact (congrArg (system.stages a).operation.val.thenMap (congrArg Subtype.val (system.leg_after least complete a))).symm.trans
    ((congrArg (fun map => map.thenMap base.after.val) link.operationSquare).trans
      ((congrArg (theory.input.map link.before).val.thenMap base.onOperations).trans
        (congrArg (fun map => map.thenMap complete.algebra.operation.val)
          (theory.input.map_comp_val link.before base.before)).symm))

theorem leg_monic (a : I.Stage) : Mono (system.leg least complete a).val :=
  fun d _ _ same => (system.history.includeStage a).monoBefore d
    ((Ordinal.FromStage.Relative.baseMap_monic least complete).1 d same)

theorem leg_weak {weak : WeakClass.{u}} (laws : WeakLaws weak)
    (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak)
    (weakSteps : ∀ {a b} (step : I.reaches a b), weak (system.advance step).val) (a : I.Stage) :
    weak (system.leg least complete a).val := by
  have tested : WeakStages weak system.history :=
    ⟨fun a => laws.identity (system.stages a).carrier.total, fun step => weakSteps step, fun step => weakSteps step⟩
  exact laws.compose _ _ (include_before_weak laws system.history tested a)
    ((Ordinal.FromStage.Relative.baseMap_weak least complete laws stable
      (attach_weak laws system.history tested stable)).1)

end System

/-- A cocone of actual algebra maps on the original diagram. -/
structure Cocone (system : System theory I) (target : Algebra theory) where
  maps : ∀ a, Move (system.stages a).carrier target.carrier
  preserves : ∀ a, Preserves theory (system.stages a) target (maps a)
  compatible : ∀ {a b} (step : I.reaches a b), (system.advance step).thenDo (maps b) = maps a

namespace Cocone

variable {system : System theory I} {target : Algebra theory} (cone : Cocone system target)

def stageCone : system.history.TargetCone target where
  stages a := ⟨cone.maps a, cone.maps a, rfl, cone.preserves a⟩
  compatible step := cone.compatible step

abbrev anchor : StageMap theory system.baseStage target := cone.stageCone.extend

variable {O : OrdinalShape.{u}} {bottom : O.Index} (least : ∀ a, O.atOrBefore bottom a)
  (complete : (system.relative (O := O) (bottom := bottom)).Complete)

/-- The target cocone first extends across the literal intermediate
    attachment and then through the actual relative completion. -/
def factor : Move complete.algebra.carrier target.carrier :=
  Ordinal.FromStage.Relative.extend least complete cone.anchor

theorem factor_preserves : Preserves theory complete.algebra target (cone.factor least complete) :=
  Ordinal.FromStage.Relative.extend_preserves least complete cone.anchor

theorem factor_reads (a : I.Stage) : (system.leg least complete a).thenDo (cone.factor least complete) = cone.maps a :=
  Subtype.ext
    ((congrArg (system.history.includeStage a).before.val.thenMap
      (Ordinal.FromStage.Relative.extend_before least complete cone.anchor)).trans
        (History.TargetCone.before_reads system.history cone.stageCone a))

/-- Strict cocone agreements on the original algebra diagram determine
    the entire map on both the new attachment and its relative completion. -/
theorem factor_unique (candidate : Move complete.algebra.carrier target.carrier)
    (preserved : Preserves theory complete.algebra target candidate)
    (agrees : ∀ a, (system.leg least complete a).thenDo candidate = cone.maps a) :
    candidate = cone.factor least complete := by
  let base := Ordinal.FromStage.Relative.baseMap least complete
  have before : base.before.thenDo candidate = cone.anchor.before := by
    apply Subtype.ext
    apply system.history.after.chain.ext
    intro a
    exact (congrArg Subtype.val (agrees a)).trans (History.TargetCone.before_reads system.history cone.stageCone a).symm
  apply Ordinal.FromStage.Relative.extend_unique least complete cone.anchor candidate preserved
  apply system.history.attach_ext
  · exact (congrArg (fun map => map.thenMap candidate.val) base.onSeed).trans
      ((congrArg Subtype.val before).trans cone.anchor.onSeed.symm)
  · exact (congrArg (fun map => map.thenMap candidate.val) base.onOperations).trans
      ((congrArg (theory.input.map base.before).val.thenMap preserved).trans
        (((congrArg (fun map => map.thenMap target.operation.val)
          (theory.input.map_comp_val base.before candidate)).symm.trans
            (congrArg (fun map => (target.evaluate map).val) before)).trans cone.anchor.onOperations.symm))

theorem ext {first next : Cocone system target} (same : ∀ a, first.maps a = next.maps a) : first = next := by
  cases first
  cases next
  cases funext same
  rfl

def read (map : Move complete.algebra.carrier target.carrier)
    (preserves : Preserves theory complete.algebra target map) : Cocone system target where
  maps a := (system.leg least complete a).thenDo map
  preserves a := Preserves.thenDo (system.leg_preserves least complete a) preserves
  compatible step := congrArg (fun part => part.thenDo map) (system.leg_commutes least complete step)

theorem read_factor : read least complete (cone.factor least complete) (cone.factor_preserves least complete) = cone :=
  ext (cone.factor_reads least complete)

theorem factor_read (map : Move complete.algebra.carrier target.carrier)
    (preserves : Preserves theory complete.algebra target map) :
    (read least complete map preserves).factor least complete = map :=
  ((read least complete map preserves).factor_unique least complete map preserves (fun _ => rfl)).symm

end Cocone

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Directed.AlgebraColimit
