import CubicalSignatureNativePrefixRecursiveCellTower

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellAcyclic

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap Domain includeOld inclusion inclusion_old inclusion_mono)
open SignatureNativePrefixRecursiveCellTower (Stage Object Move Signature Algebra)

universe u

noncomputable section

/-- A pushout of actual presheaf maps includes both names and the unique
    universal extension. The same rule applies with its legs swapped. -/
structure IsPushout {K D S Q : Context.{u}} (first : Map K D) (second : Map K S)
    (right : Map D Q) (bottom : Map S Q) : Prop where
  square : second.thenMap bottom = first.thenMap right
  factors : ∀ {T : Context.{u}} (onSeed : Map S T) (onCell : Map D T),
    second.thenMap onSeed = first.thenMap onCell →
    ∃ whole : Map Q T, bottom.thenMap whole = onSeed ∧ right.thenMap whole = onCell
  ext : ∀ {T : Context.{u}} {one next : Map Q T},
    bottom.thenMap one = bottom.thenMap next → right.thenMap one = right.thenMap next → one = next

namespace IsPushout

variable {K D S Q : Context.{u}} {first : Map K D} {second : Map K S} {right : Map D Q} {bottom : Map S Q}

theorem swap (chosen : IsPushout first second right bottom) : IsPushout second first bottom right where
  square := chosen.square.symm
  factors onCell onSeed agreed := by
    obtain ⟨whole, atSeed, atCell⟩ := chosen.factors onSeed onCell agreed.symm
    exact ⟨whole, atCell, atSeed⟩
  ext atCell atSeed := chosen.ext atSeed atCell

theorem literal (first : Map K D) (second : Map K S) :
    IsPushout first second (cell first second) (seed first second) where
  square := glue first second
  factors a b same := ⟨descend first second a b same, rfl, rfl⟩
  ext := SignatureNativePrefixCellAttachment.ext first second

theorem bottom_mono (chosen : IsPushout first second right bottom) (monic : Mono first) : Mono bottom := by
  obtain ⟨intoLiteral, reads, _⟩ := chosen.factors (seed first second) (cell first second) (glue first second)
  intro d original next same
  apply SignatureNativePrefixCellAttachment.seed_mono first second monic d
  exact (congrArg (fun map => map.apply original) reads).symm.trans
    ((congrArg intoLiteral.apply same).trans (congrArg (fun map => map.apply next) reads))

end IsPushout

abbrev WeakClass := ∀ {S D : Context.{u}}, Map S D → Prop

/-- The two model-category implications used in one actual successor.
    Cofibrations in the ambient presheaf test model are degreewise monos. -/
structure Laws (weak : WeakClass.{u}) where
  cancelLeft : ∀ {A B C : Context.{u}} (first : Map A B) (next : Map B C),
    weak first → weak (first.thenMap next) → weak next
  pushout : ∀ {K D S Q : Context.{u}} {first : Map K D} {second : Map K S} {right : Map D Q} {bottom : Map S Q},
    IsPushout first second right bottom → Mono first → weak first → weak bottom

section AttachingUnion

variable {weak : WeakClass.{u}} (laws : Laws weak)
  {I G H A : Context.{u}} (face : Map G A) (old : Map H A)
  (onFace : Map I G) (onOld : Map I H) (same : onFace.thenMap face = onOld.thenMap old)

include laws in
/-- The old input leg is the pushout of the old guard change. Cancel
    it from the full input change to obtain the attaching union's weak map. -/
theorem attaching_weak (monoGuardChange : Mono onFace) (guardWeak : weak onFace) (inputWeak : weak old) :
    weak (inclusion face old onFace onOld same) :=
  laws.cancelLeft (includeOld onFace onOld) (inclusion face old onFace onOld same)
    (laws.pushout ((IsPushout.literal onOld onFace).swap) monoGuardChange guardWeak)
    ((inclusion_old face old onFace onOld same).symm ▸ inputWeak)

end AttachingUnion

section ActualSuccessor

variable {A : Context.{u}} {theory : Signature A} {weak : WeakClass.{u}} (laws : Laws weak)

/-- A monic input change forces its original guard change to be monic.
    This uses the actual naturality square and the source guard inclusion. -/
theorem guardChange_mono {X Y : Object A} (f : Move X Y) (mono : Mono f.val) : Mono (theory.guard.map f).val := by
  intro d first next agrees
  have compared := congrArg (theory.includeGuard Y).val.apply agrees
  have square := theory.guard_natural f
  have firstRead := congrArg (fun map => map.apply first) square
  have nextRead := congrArg (fun map => map.apply next) square
  exact theory.guard_mono X d (theory.input_mono f mono d (firstRead.symm.trans (compared.trans nextRead)))

private abbrev attach (stage : Stage theory) :=
  inclusion (theory.includeGuard stage.after).val (theory.input.map stage.inclusion).val
    (theory.guard.map stage.inclusion).val (theory.includeGuard stage.before).val (theory.guard_natural stage.inclusion)

private def assign (stage : Stage theory) : Map
    (Domain (theory.guard.map stage.inclusion).val (theory.includeGuard stage.before).val) stage.after.total :=
  SignatureNativePrefixRecursiveCellStep.assigned (theory.guard.map stage.inclusion).val
    (theory.includeGuard stage.before).val (theory.boundary stage.after).val stage.operation.val
    ((theory.boundary_natural stage.inclusion).trans stage.boundary_eq.symm)

include laws in
/-- The actual next carrier is obtained by a test trivial cofibration
    whenever the two functors preserve the monic weak incoming map. -/
theorem advance_acyclic (stage : Stage theory)
    (inputWeak : weak (theory.input.map stage.inclusion).val)
    (guardWeak : weak (theory.guard.map stage.inclusion).val) :
    Mono stage.advance.inclusion.val ∧ weak stage.advance.inclusion.val := by
  refine ⟨stage.advance.preserves, ?_⟩
  change weak (seed (attach stage) (assign stage))
  exact laws.pushout (IsPushout.literal (attach stage) (assign stage))
    (inclusion_mono _ _ _ _ _ (theory.guard_mono stage.after)
      (theory.input_mono stage.inclusion stage.preserves) (theory.overlap stage.inclusion stage.preserves))
    (attaching_weak laws _ _ _ _ _ (guardChange_mono stage.inclusion stage.preserves) guardWeak inputWeak)

/-- Only stability on the test trivial cofibrations of the predicate is
    used. The chosen predecessor operation plays no extra homotopical role. -/
structure Preserves (theory : Signature A) (weak : WeakClass.{u}) : Prop where
  input : ∀ {X Y : Object A} (f : Move X Y), Mono f.val → weak f.val → weak (theory.input.map f).val
  guard : ∀ {X Y : Object A} (f : Move X Y), Mono f.val → weak f.val → weak (theory.guard.map f).val

include laws in
theorem advance_preserves (stable : Preserves theory weak) (stage : Stage theory) (previous : weak stage.inclusion.val) :
    Mono stage.advance.inclusion.val ∧ weak stage.advance.inclusion.val :=
  advance_acyclic laws stage (stable.input stage.inclusion stage.preserves previous)
    (stable.guard stage.inclusion stage.preserves previous)

/-- Begin under an existing raw algebra. At its first relative stage
    the old operation is exactly its original operation into the new seed. -/
def underAlgebra (old : Algebra theory) {seed : Object A} (extension : Move old.carrier seed)
    (mono : Mono extension.val) : Stage theory where
  before := old.carrier
  after := seed
  inclusion := extension
  preserves := mono
  operation := old.operation.thenDo extension
  boundary_eq := congrArg (fun map => map.thenMap extension.val) old.agrees

include laws in
theorem underAlgebra_advance_acyclic (stable : Preserves theory weak) (old : Algebra theory)
    {seed : Object A} (extension : Move old.carrier seed) (mono : Mono extension.val) (previous : weak extension.val) :
    let next := (underAlgebra old extension mono).advance
    Mono next.inclusion.val ∧ weak next.inclusion.val :=
  advance_preserves laws stable (underAlgebra old extension mono) previous

end ActualSuccessor
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellAcyclic
