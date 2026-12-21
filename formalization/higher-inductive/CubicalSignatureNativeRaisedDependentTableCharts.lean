import CubicalSignatureNativeRaisedStructuralGuards

namespace NatCubical.Glue.Sections.SignatureNativeRaisedDependentTableCharts

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart)
open SignatureNativeRaisedStructuralGuards (ParameterMatch)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (table)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativeArityMotionTables (Tables)
open DependentProduct (Section)

universe u

noncomputable section

section Observation

variable {A Q K : Context.{u}} {F : Endofunctor A} (q : Map Q K) (slots : Parameter F Q) {X : Object A}

private theorem readsTable {d e : Nat} {left right : (Tables q (snd A Q)).At d} (same : left = right)
    (sub : CubeSub d e) (slot : Q.At e)
    (leftAt : q.apply slot = K.restrict left.1 sub) (rightAt : q.apply slot = K.restrict right.1 sub) :
    left.2.apply sub slot leftAt = right.2.apply sub slot rightAt := by
  cases same
  rfl

private theorem reads_index {d e : Nat} (point : ((table q F slots).obj X).total.At d)
    (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict point.val.2.1 sub)
    (expected : q.apply slot = K.restrict point.val.1.2 sub) :
    (F.obj X).project.apply (point.val.2.2.apply sub slot named) = A.restrict point.val.1.1 sub :=
  congrArg Prod.fst (readsTable q point.property sub slot named expected)

end Observation

variable {A Q K : Context.{u}} {F : Endofunctor A} {G : Endofunctor (raised A)}
  (body : Chart F G) (q : Map Q K) (old : Parameter F Q) (new : Parameter G (raised Q))
  (agreement : ParameterMatch body old new)

include agreement in
private theorem slots_up (X : Object A) {d : Nat} (point : (F.obj X).total.At d) :
    (new.map (raiseObject X)).apply ((body.name X).val.apply ⟨point⟩) = ULift.up ((old.map X).apply point) :=
  congrArg (fun m => m.apply ⟨point⟩) (agreement X)

include agreement in
private theorem slots_down (X : Object A) {d : Nat} (point : (G.obj (raiseObject X)).total.At d) :
    (old.map X).apply (((body.read X).val.apply point).down) = ((new.map (raiseObject X)).apply point).down :=
  congrArg ULift.down ((slots_up body old new agreement X ((body.read X).val.apply point).down).symm.trans
    (congrArg (new.map (raiseObject X)).apply (body.read_name_at X point)))

variable (X : Object A)

private def raiseSection {d : Nat} {base : K.At d} (entries : Section q (old.map X) base) :
    Section (raisedMap q) (new.map (raiseObject X)) (ULift.up base) where
  apply sub slot fits :=
    (body.name X).val.apply ⟨entries.apply sub slot.down (congrArg ULift.down fits)⟩
  atArgument sub slot fits :=
    (slots_up body old new agreement X (entries.apply sub slot.down (congrArg ULift.down fits))).trans
      (congrArg ULift.up (entries.atArgument sub slot.down (congrArg ULift.down fits)))
  natural sub slot fits next later := ((body.name X).val.natural ⟨entries.apply sub slot.down (congrArg ULift.down fits)⟩ next).trans
    (congrArg (fun value => (body.name X).val.apply ⟨value⟩)
      (entries.natural sub slot.down (congrArg ULift.down fits) next (congrArg ULift.down later)))
  congruent same slot fits later := congrArg (fun value => (body.name X).val.apply ⟨value⟩)
    (entries.congruent same slot.down (congrArg ULift.down fits) (congrArg ULift.down later))

private def readSection {d : Nat} {base : (raised K).At d}
    (entries : Section (raisedMap q) (new.map (raiseObject X)) base) : Section q (old.map X) base.down where
  apply sub slot fits := ((body.read X).val.apply (entries.apply sub ⟨slot⟩ (congrArg ULift.up fits))).down
  atArgument sub slot fits :=
    (slots_down body old new agreement X (entries.apply sub ⟨slot⟩ (congrArg ULift.up fits))).trans
      (congrArg ULift.down (entries.atArgument sub ⟨slot⟩ (congrArg ULift.up fits)))
  natural sub slot fits next later :=
    (congrArg ULift.down ((body.read X).val.natural (entries.apply sub ⟨slot⟩ (congrArg ULift.up fits)) next)).trans
      (congrArg (fun value => ((body.read X).val.apply value).down)
        (entries.natural sub ⟨slot⟩ (congrArg ULift.up fits) next (congrArg ULift.up later)))
  congruent same slot fits later := congrArg (fun value => ((body.read X).val.apply value).down)
    (entries.congruent same ⟨slot⟩ (congrArg ULift.up fits) (congrArg ULift.up later))

private def nameAt {d : Nat} (point : ((table q F old).obj X).total.At d) :
    ((table (raisedMap q) G new).obj (raiseObject X)).total.At d := by
  refine ⟨((⟨point.val.1.1⟩, ⟨point.val.1.2⟩), ⟨⟨point.val.2.1⟩, raiseSection body q old new agreement X point.val.2.2⟩), ?_⟩
  have base := congrArg ULift.up (congrArg Sigma.fst point.property)
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub slot fits expected
  let picked := point.val.2.2.apply sub slot.down (congrArg ULift.down fits)
  refine Prod.ext ?_ ((raiseSection body q old new agreement X point.val.2.2).atArgument sub slot fits)
  exact (congrArg (fun m => m.apply ⟨picked⟩) (body.name X).property).trans
    (congrArg ULift.up (reads_index q old point sub slot.down (congrArg ULift.down fits) (congrArg ULift.down expected)))

private def readAt {d : Nat} (point : ((table (raisedMap q) G new).obj (raiseObject X)).total.At d) :
    ((table q F old).obj X).total.At d := by
  refine ⟨((point.val.1.1.down, point.val.1.2.down), ⟨point.val.2.1.down, readSection body q old new agreement X point.val.2.2⟩), ?_⟩
  have base := congrArg ULift.down (congrArg Sigma.fst point.property)
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub slot fits expected
  let picked := point.val.2.2.apply sub ⟨slot⟩ (congrArg ULift.up fits)
  refine Prod.ext ?_ ((readSection body q old new agreement X point.val.2.2).atArgument sub slot fits)
  exact congrArg ULift.down ((congrArg (fun m => m.apply picked) (body.read X).property).trans
    (reads_index (raisedMap q) new point sub ⟨slot⟩ (congrArg ULift.up fits) (congrArg ULift.up expected)))

/-- The complete recursive table of an arbitrary promoted body retains
every original generalized slot and value. Only the checked extension
of the body's semantic slot map is needed. -/
def tableChart : Chart (table q F old) (table (raisedMap q) G new) where
  name X := ⟨⟨fun point => nameAt body q old new agreement X point.down, fun _ _ =>
    Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))))⟩, rfl⟩
  read X := ⟨⟨fun point => ⟨readAt body q old new agreement X point⟩, fun _ _ =>
    congrArg ULift.up (Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl)))))⟩, rfl⟩
  name_read X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg ULift.up (Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext fun sub slot fits =>
      congrArg ULift.down (body.name_read_at X ⟨point.down.val.2.2.apply sub slot fits⟩)))))))
  read_name X := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext fun sub slot fits =>
      body.read_name_at X (point.val.2.2.apply sub slot fits))))))
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Section.ext fun sub slot fits =>
      body.natural_at move ⟨point.down.val.2.2.apply sub slot.down (congrArg ULift.down fits)⟩)))))

end
end NatCubical.Glue.Sections.SignatureNativeRaisedDependentTableCharts
