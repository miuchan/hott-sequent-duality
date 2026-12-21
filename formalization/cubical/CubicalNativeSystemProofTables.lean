import CubicalNativeCheckedSystemJudgements
import CubicalNativeLiteralCutFusion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeSystemProofTables

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open CheckedTermSystems (face intersection inclusion selectOn)

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n}
  {type : Small c} {form : Derivation c type} {guards : Fin width → WrittenFace scope}

def cutOn {branch common : Face c} {member : Section (type.reindex (forgetFace branch))}
    (proof : NativeJudgement true (.face scope branch) member)
    (contained : ∀ {d} {point : c.At d}, common.holds point → branch.holds point) :
    NativeCutProof (.face scope common) :=
  let map := inclusion common branch contained
  ⟨_, member.pull map, .substitute rfl (MixedSubstitution.Code.factor (.face scope branch) map) proof⟩

/-- A system's rows may be arbitrary native proofs, including
previously assembled systems and terms using them. Overlap data
are conversions between the actual two structural cut proofs. -/
structure Table (scope : Telescope c n) (form : Derivation c type) (guards : Fin width → WrittenFace scope) where
  members : ∀ i, Section (type.reindex (forgetFace (face guards i)))
  proofs : ∀ i, NativeJudgement true (.face scope (face guards i)) (members i)
  reads : ∀ i, (proofs i).formation = .pull form (forgetFace (face guards i))
  covers : ∀ {d} (point : c.At d), ∃ i, (face guards i).holds point
  overlap : ∀ i j, NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
    (s := .face scope (intersection (face guards i) (face guards j)))
    (cutOn (proofs i) fun active => active.1) (cutOn (proofs j) fun active => active.2)

variable (table : Table scope form guards)

def intoTotal (i : Fin width) : Map (face guards i).context type.family.total :=
  (table.members i).member.thenMap (type.family.reindexFamilyMap (forgetFace (face guards i))).value

private theorem onto_base (i : Fin width) (point : (face guards i).context.At d) :
    type.family.projection.apply ((intoTotal table i).apply point) = point.val :=
  ((type.family.reindexFamilyMap (forgetFace (face guards i))).over ((table.members i).member.apply point)).trans
    (congrArg (forgetFace (face guards i)).apply ((table.members i).indexed point))

private theorem cut_projects {branch common : Face c} (member : Section (type.reindex (forgetFace branch)))
    (contained : ∀ {d} {point : c.At d}, common.holds point → branch.holds point) (point : common.context.At d) :
    (type.family.reindexFamilyMap (forgetFace common)).value.apply
        ((member.pull (inclusion common branch contained)).member.apply point) =
      (type.family.reindexFamilyMap (forgetFace branch)).value.apply
        (member.member.apply ((inclusion common branch contained).apply point)) :=
  congrArg (type.family.reindexFamilyMap (forgetFace branch)).value.apply
    (Section.recover_value (Comparison.canonical _ _) (member.along (inclusion common branch contained)) point)

private theorem value_heq {K : Presheaf.{0}} {left right : InferredMember K}
    (same : left = right) (point : K.At d) : HEq (left.member.member.apply point) (right.member.member.apply point) := by
  cases same
  rfl

theorem cut_agrees {left right common : Face c}
    {first : Section (type.reindex (forgetFace left))} {next : Section (type.reindex (forgetFace right))}
    (prior : NativeJudgement true (.face scope left) first) (later : NativeJudgement true (.face scope right) next)
    (inLeft : ∀ {d} {point : c.At d}, common.holds point → left.holds point)
    (inRight : ∀ {d} {point : c.At d}, common.holds point → right.holds point)
    (equation : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (cutOn prior inLeft) (cutOn later inRight)) (point : common.context.At d) :
    (type.family.reindexFamilyMap (forgetFace left)).value.apply
        (first.member.apply ((inclusion common left inLeft).apply point)) =
      (type.family.reindexFamilyMap (forgetFace right)).value.apply
        (next.member.apply ((inclusion common right inRight).apply point)) := by
  have reads := NativeCutProof.symmetricCutSpecialization_iff_unital.mp equation
  have same := value_heq reads point
  exact (cut_projects first inLeft point).symm.trans
    ((congrArg (type.family.reindexFamilyMap (forgetFace common)).value.apply (eq_of_heq same)).trans
      (cut_projects next inRight point))

theorem overlap_value (i j : Fin width) (point : c.At d)
    (first : (face guards i).holds point) (next : (face guards j).holds point) :
    (intoTotal table i).apply ⟨point, first⟩ = (intoTotal table j).apply ⟨point, next⟩ := by
  exact cut_agrees (table.proofs i) (table.proofs j) _ _ (table.overlap i j) ⟨point, first, next⟩

private def select (point : c.At d) := selectOn guards point (table.covers point)

private def value (point : c.At d) : type.family.total.At d :=
  let row := select table point
  (intoTotal table row.val).apply ⟨point, row.property⟩

def assemble : Section type where
  member :=
    { apply := value table
      natural := fun point sub => by
        let i := select table point
        let j := select table (c.restrict point sub)
        exact ((intoTotal table i.val).natural ⟨point, i.property⟩ sub).trans
          (overlap_value table i.val j.val _ ((face guards i.val).stable i.property sub) j.property) }
  indexed point := onto_base table (select table point).val ⟨point, (select table point).property⟩

theorem branch_read (i : Fin width) (point : (face guards i).context.At d) :
    (assemble table).member.apply point.val = (intoTotal table i).apply point :=
  overlap_value table (select table point.val).val i point.val (select table point.val).property point.property

theorem branch_restriction (i : Fin width) :
    (assemble table).pull (forgetFace (face guards i)) = table.members i :=
  (section_eq_of_member (Section.recover_unique (Comparison.canonical type (forgetFace (face guards i)))
    ((assemble table).along (forgetFace (face guards i))) (table.members i) (fun point => (branch_read table i point).symm))).symm

def compiled : NativeCutProof scope :=
  ⟨_, assemble table, .supplied form (assemble table)⟩

def restricted (i : Fin width) : NativeCutProof (.face scope (face guards i)) :=
  (compiled table).underSubstitution _
    (MixedSubstitution.Code.factor scope (forgetFace (face guards i)))

def branchProof (i : Fin width) : NativeCutProof (.face scope (face guards i)) :=
  ⟨_, table.members i, table.proofs i⟩

/-- The full-branch equation is a genuine native conversion between
the original structural cut on the assembly and the retained row. -/
theorem full_branch (i : Fin width) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (restricted table i) (branchProof table i) := by
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  apply congrArg InferredMember.unital
  change InferredMember.mk _ ((assemble table).pull (forgetFace (face guards i)))
    (.pull form (forgetFace (face guards i))) = InferredMember.mk _ (table.members i) (table.proofs i).formation
  rw [branch_restriction table i, table.reads i]

/-- Congruence for independently presented system tables. The
supplied comparisons are conversion derivations of the actual
mixed cuts, including when the two written covers differ. -/
theorem cross_cover {otherWidth : Nat} {other : Fin otherWidth → WrittenFace scope}
    (next : Table scope form other)
    (overlap : ∀ i j,
      NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
        (s := .face scope (intersection (face guards i) (face other j)))
        (cutOn (table.proofs i) fun active => active.1) (cutOn (next.proofs j) fun active => active.2)) :
    assemble table = assemble next := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  let i := select table point
  let j := select next point
  exact cut_agrees (table.proofs i.val) (next.proofs j.val) _ _ (overlap i.val j.val) ⟨point, i.property, j.property⟩

variable {host : Host} {decls : VariableDeclarations scope}

/-- The original written system is admitted without changing its
rows or proof-bearing intersection cuts. -/
def ofWritten (system : CheckedTermSystems.System host scope decls form guards) : Table scope form guards where
  members i := (system.rows i).checked.member
  proofs i := (system.rows i).checked.term.read.allowCuts
  reads i := by
    rw [← (system.rows i).checked.term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
    exact (system.rows i).checked.formation
  covers point := system.cover point
  overlap i j := system.overlaps i j

theorem ofWritten_reads (system : CheckedTermSystems.System host scope decls form guards) :
    assemble (ofWritten system) = CheckedTermSystems.assemble system :=
  CheckedTermSystems.unique system _ (fun i _ point => branch_read (ofWritten system) i point)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeSystemProofTables
