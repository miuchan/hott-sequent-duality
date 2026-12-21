import CubicalSignatureNativeRawArityDirectedContinuity
import CubicalSignatureNativePrefixTableContinuity

namespace NatCubical.Glue.Sections.SignatureNativeRawTableDirectedContinuity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixRawArityMonos (table tableParameter expectedTable)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeRawArityDirectedContinuity (Preserves common_representatives common_equalizer guard_preserves)
open SignatureNativePrefixTableContinuity (Probe Relation FibreBounds)
open SignatureNativeArityMotionTables (Tables mapTables)
open PrincipalMatching (DirectedStages)

universe u

noncomputable section

variable {A Q K : Context.{u}} {I : DirectedStages.{u}}
  (q : Map Q K) (body : Endofunctor A) (slots : Parameter body Q)
  {system : Diagram A I} {target : Object A} (cone : system.Cone target)

private abbrev tables (X : Object A) := Tables q (slots.map X)
private abbrev values (X : Object A) {d : Nat} (k : K.At d) :=
  ∀ probe : Probe q k, (body.obj X).total.At probe.degree

private abbrev read {X : Object A} {d : Nat} (family : (tables q body slots X).At d)
    (probe : Probe q family.1) := family.2.apply probe.sub probe.slot probe.over

private theorem reads_equal {X : Object A} {d e : Nat} {left right : (tables q body slots X).At d}
    (same : left = right) (sub : CubeSub d e) (slot : Q.At e)
    (onLeft : q.apply slot = K.restrict left.1 sub) (onRight : q.apply slot = K.restrict right.1 sub) :
    left.2.apply sub slot onLeft = right.2.apply sub slot onRight := by
  subst right
  rfl

private theorem read_equation {d : Nat} (family : (tables q body slots target).At d) (equation : Relation q family.1) :
    equation.first (read q body slots family) = equation.next (read q body slots family) := by
  cases equation with
  | restrict probe next => exact family.2.natural probe.sub probe.slot probe.over next _
  | congruent probe next same => exact family.2.congruent same probe.slot probe.over _

private def observe (X : Object A) : Map (tables q body slots X) (Tables q (snd A Q)) :=
  mapTables q ⟨fun point => ((body.obj X).project.apply point, (slots.map X).apply point),
    fun point sub => Prod.ext ((body.obj X).project.natural point sub) ((slots.map X).natural point sub)⟩ rfl

private def nameTable {d : Nat} (k : K.At d) (a : I.Stage) (named : values q body (system.objects a) k)
    (inSlot : ∀ probe, (slots.map (system.objects a)).apply (named probe) = probe.slot)
    (equations : ∀ equation : Relation q k, equation.first named = equation.next named) :
    (tables q body slots (system.objects a)).At d :=
  ⟨k, {
    apply sub slot over := named ⟨_, sub, slot, over⟩
    atArgument sub slot over := inSlot ⟨_, sub, slot, over⟩
    natural sub slot over next _ := equations (.restrict ⟨_, sub, slot, over⟩ next)
    congruent same slot over _ := equations (.congruent ⟨_, _, slot, over⟩ _ same) }⟩

private theorem in_slot {d : Nat} (family : (tables q body slots target).At d) (a : I.Stage)
    (named : values q body (system.objects a) family.1)
    (replays : ∀ probe, ((cone.map body).leg a).val.apply (named probe) = read q body slots family probe)
    (probe : Probe q family.1) :
    (slots.map (system.objects a)).apply (named probe) = probe.slot :=
  (congrArg (fun map => map.apply (named probe)) (slots.natural (cone.leg a))).symm.trans
    ((congrArg (slots.map target).apply (replays probe)).trans
      (family.2.atArgument probe.sub probe.slot probe.over))

private theorem equations_at_tip {d : Nat} (family : (tables q body slots target).At d) (a : I.Stage)
    (named : values q body (system.objects a) family.1)
    (replays : ∀ probe, ((cone.map body).leg a).val.apply (named probe) = read q body slots family probe)
    (equation : Relation q family.1) :
    ((cone.map body).leg a).val.apply (equation.first named) =
      ((cone.map body).leg a).val.apply (equation.next named) :=
  ((equation.first_map ((cone.map body).leg a).val named).trans
    (congrArg equation.first (funext replays))).trans
      ((read_equation q body slots family equation).trans (replays equation.target).symm)

private theorem observation_replays {d : Nat} (family : (tables q body slots target).At d) (a : I.Stage)
    (named : values q body (system.objects a) family.1)
    (replays : ∀ probe, ((cone.map body).leg a).val.apply (named probe) = read q body slots family probe)
    (equations : ∀ equation : Relation q family.1, equation.first named = equation.next named) :
    (observe q body slots (system.objects a)).apply
      (nameTable q body slots family.1 a named (in_slot q body slots cone family a named replays) equations) =
      (observe q body slots target).apply family := by
  refine Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext ?_))
  intro e sub slot over
  let probe : Probe q family.1 := ⟨e, sub, slot, over⟩
  let prior := named probe
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun map => map.apply prior) ((cone.map body).leg a).property).symm.trans
      (congrArg (body.obj target).project.apply (replays probe))
  · exact (congrArg (fun map => map.apply prior) (slots.natural (cone.leg a))).symm.trans
      (congrArg (slots.map target).apply (replays probe))

variable (bounded : FibreBounds q I) (resolved : (cone.map body).Pointwise)

include bounded resolved in
private theorem table_represented {d : Nat} (point : ((table q body slots).obj target).total.At d) :
    ∃ a, ∃ prior : ((table q body slots).obj (system.objects a)).total.At d,
      ((cone.map (table q body slots)).leg a).val.apply prior = point := by
  let family := point.val.2
  obtain ⟨a, named, replays⟩ := common_representatives cone (fun _ : Probe q family.1 => body) Probe.degree
    (bounded.probes family.1) (fun _ => resolved) (read q body slots family)
  obtain ⟨b, later, _, equations⟩ := common_equalizer cone (fun _ : Relation q family.1 => body) Relation.degree
    (bounded.relations family.1) (fun _ => resolved) (fun eq => eq.first named) (fun eq => eq.next named)
    (equations_at_tip q body slots cone family a named replays)
  let moved := ((system.map body).move later).val
  let repaired : values q body (system.objects b) family.1 := fun p => moved.apply (named p)
  have repairedReads (probe : Probe q family.1) :
      ((cone.map body).leg b).val.apply (repaired probe) = read q body slots family probe :=
    (congrArg (fun move => move.val.apply (named probe)) ((cone.map body).law later)).trans (replays probe)
  have repairedEquations (eq : Relation q family.1) : eq.first repaired = eq.next repaired :=
    (eq.first_map moved named).symm.trans (equations eq)
  let priorFamily := nameTable q body slots family.1 b repaired
    (in_slot q body slots cone family b repaired repairedReads) repairedEquations
  have priorFits : (observe q body slots (system.objects b)).apply priorFamily = (expectedTable q).apply point.val.1 :=
    (observation_replays q body slots cone family b repaired repairedReads repairedEquations).trans point.property
  refine ⟨b, ⟨(point.val.1, priorFamily), priorFits⟩, Subtype.ext (Prod.ext rfl ?_)⟩
  exact Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun sub slot fits =>
    repairedReads ⟨_, sub, slot, fits⟩))

include bounded resolved in
private theorem table_equalized {a b : I.Stage} {d : Nat}
    (first : ((table q body slots).obj (system.objects a)).total.At d)
    (next : ((table q body slots).obj (system.objects b)).total.At d)
    (same : ((cone.map (table q body slots)).leg a).val.apply first =
      ((cone.map (table q body slots)).leg b).val.apply next) :
    ∃ c, ∃ ac : I.reaches a c, ∃ bc : I.reaches b c,
      ((system.map (table q body slots)).move ac).val.apply first =
        ((system.map (table q body slots)).move bc).val.apply next := by
  have index := congrArg (fun point => point.val.1) same
  have both := congrArg (fun point => point.val.2) same
  rcases first with ⟨⟨oldProfile, ⟨oldParameter, oldValues⟩⟩, oldFits⟩
  rcases next with ⟨⟨newProfile, ⟨newParameter, newValues⟩⟩, newFits⟩
  have parameters : oldParameter = newParameter := congrArg Sigma.fst both
  subst newParameter
  have sameValue (probe : Probe q oldParameter) :
      ((cone.map body).leg a).val.apply (oldValues.apply probe.sub probe.slot probe.over) =
        ((cone.map body).leg b).val.apply (newValues.apply probe.sub probe.slot probe.over) :=
    reads_equal q body slots both probe.sub probe.slot probe.over probe.over
  obtain ⟨c, ac, bc, agree⟩ := common_equalizer cone (fun _ : Probe q oldParameter => body) Probe.degree
    (bounded.probes oldParameter) (fun _ => resolved)
    (fun probe => oldValues.apply probe.sub probe.slot probe.over)
    (fun probe => newValues.apply probe.sub probe.slot probe.over) sameValue
  exact ⟨c, ac, bc, Subtype.ext (Prod.ext index
    (Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun sub slot fits => agree ⟨_, sub, slot, fits⟩))))⟩

/-- All probes and coherence equations of the actual fixed fibre move
    to common stages. The lifted table keeps both the original result
    index and the original slot without injective diagram maps. -/
theorem table_preserves (bounded : FibreBounds q I) (bodyPreserves : Preserves I body) :
    Preserves I (table q body slots) :=
  fun cone reading => ⟨table_represented q body slots cone bounded (bodyPreserves cone reading),
    fun a b same => table_equalized q body slots cone bounded (bodyPreserves cone reading) a b same⟩

/-- The original signed guard on the fixed external parameter is
    preserved by the same representative and equalizer bounds. -/
theorem table_guard_preserves (face : CofibrantParameterFace Cofibrations.original K)
    (bounded : FibreBounds q I) (bodyPreserves : Preserves I body) :
    Preserves I (guard (table q body slots) (tableParameter q body slots) face) :=
  guard_preserves (tableParameter q body slots) face (table_preserves q body slots bounded bodyPreserves)

end
end NatCubical.Glue.Sections.SignatureNativeRawTableDirectedContinuity
