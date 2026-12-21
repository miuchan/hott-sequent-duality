import CubicalNativeCanonicalObservation
import CubicalLexicalSubstitutionGeometry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open DependentKan (Exterior)
open MixedSubstitution (Code liftFace)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {type : Small c} {width : Nat}

/-- The common face is the literal intersection of the two original
face tests, at every cube of the dependent context. -/
def intersection (left right : Face c) : Face c where
  holds point := left.holds point ∧ right.holds point
  stable holds sub := ⟨left.stable holds.1 sub, right.stable holds.2 sub⟩

def inclusion (common face : Face c) (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    Map common.context face.context where
  apply value := ⟨value.val, contained value.property⟩
  natural _ _ := Subtype.ext rfl

theorem inclusion_base (common face : Face c)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    (inclusion common face contained).thenMap (forgetFace face) = forgetFace common :=
  Map.equal_of_apply_eq (fun _ => rfl)

/-- The same inclusion is an original mixed cut with the identity
term and dimension lists. The face component is the actual witness
of containment of the indicated truth loci. -/
def inclusionContext (decls : VariableDeclarations scope) (common face : Face c)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    Lexical.SubstitutionContext where
  source := .face scope face
  target := .face scope common
  written := LexicalSubstitution.identity
  geometry := LexicalSubstitution.Geometry.ofMap (inclusion common face contained) fun index => by
    refine (Map.equal_of_apply_eq (fun _ => rfl)).trans ?_
    exact (LexicalSubstitution.position_literal (.face scope common) index).symm
  sourceDecls := decls.faceExtension face
  targetDecls := decls.faceExtension common

/-- Original checked syntax and its actual selected member are
retained at the prescribed restriction of the whole formation. -/
structure Branch (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (form : Derivation c type) (face : Face c) where
  written : CutSource (.face scope face) (decls.faceExtension face)
  checked : SurfaceAt (.face scope face) (.pull form (forgetFace face))
  derives : Derives host written (.ofDecorated checked.term)

variable {form : Derivation c type}

private abbrev Branch.member {face : Face c} (row : Branch host scope decls form face) := row.checked.member

/-- A native checked cut into a subface, realized by the literal
telescope factor of the geometric inclusion. -/
def Branch.cutInto {face common : Face c} (branch : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    NativeCutProof (.face scope common) :=
  let change := inclusion common face contained
  ⟨_, branch.member.pull change, .substitute rfl (Code.factor (.face scope face) change)
    branch.checked.term.read.allowCuts⟩

def Branch.lexicalCut {face common : Face c} (branch : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    CutSource (.face scope common) (decls.faceExtension common) :=
  .cut (inclusionContext decls common face contained) branch.written

private def Branch.cutReading {face common : Face c} (branch : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    SurfaceReading (.face scope common) :=
  (SurfaceReading.ofDecorated branch.checked.term).pull (.face scope common) (inclusion common face contained)

theorem Branch.checkCut {face common : Face c} (branch : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    Derives host (branch.lexicalCut contained) (branch.cutReading contained) :=
  .cut branch.derives

private theorem Branch.cutReading_exact {face common : Face c} (branch : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) :
    (branch.cutReading contained).inferredMember = (branch.cutInto contained).inferredMember :=
  let change := inclusion common face contained
  let read := SurfaceReading.ofDecorated branch.checked.term
  (read.pull_reading (.face scope common) change).trans
    (congrArg (fun r => r.onPullback change) (NativeCutProof.ofReading_inferred_exact read).symm)

/-- A derivation of original contextual conversion of the actual
written restrictions certifies equality of the native overlap cuts. -/
theorem Branch.written_overlap {left right common : Face c}
    (first : Branch host scope decls form left) (next : Branch host scope decls form right)
    (prior : ∀ {d} {site : c.At d}, common.holds site → left.holds site)
    (later : ∀ {d} {site : c.At d}, common.holds site → right.holds site)
    (checked : ContextualEquality host (first.lexicalCut prior) (next.lexicalCut later)) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (first.cutInto prior) (next.cutInto later) := by
  have same := checked.observe_eq
  rw [← observe_exact, ← observe_exact, (first.checkCut prior).accepts, (next.checkCut later).accepts] at same
  have members := (first.cutReading_exact prior).symm.trans ((Option.some.inj same).trans (next.cutReading_exact later))
  exact NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital members)

def Branch.intoTotal {face : Face c} (row : Branch host scope decls form face) :
    Map face.context type.family.total :=
  row.member.member.thenMap (type.family.reindexFamilyMap (forgetFace face)).value

theorem Branch.intoTotal_base {face : Face c} (row : Branch host scope decls form face)
    (point : face.context.At d) :
    type.family.projection.apply (row.intoTotal.apply point) = point.val :=
  ((type.family.reindexFamilyMap (forgetFace face)).over (row.member.member.apply point)).trans
    (congrArg (forgetFace face).apply (row.member.indexed point))

private theorem Branch.intoTotal_cut {face common : Face c} (row : Branch host scope decls form face)
    (contained : ∀ {d} {site : c.At d}, common.holds site → face.holds site) (point : common.context.At d) :
    (type.family.reindexFamilyMap (forgetFace common)).value.apply
        ((row.member.pull (inclusion common face contained)).member.apply point) =
      row.intoTotal.apply ((inclusion common face contained).apply point) := by
  let outer := type.family.reindexFamilyMap (forgetFace face)
  have actual := Section.recover_value (Comparison.canonical (type.reindex (forgetFace face))
    (inclusion common face contained)) (row.member.along (inclusion common face contained)) point
  exact congrArg outer.value.apply actual

variable (guards : Fin width → WrittenFace scope)

abbrev face (i : Fin width) := (guards i).interpret.face

/-- Compatibility is a genuine native conversion derivation between
the two checked cuts on every intersection. -/
structure System (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
    (form : Derivation c type) (guards : Fin width → WrittenFace scope) where
  rows : ∀ i, Branch host scope decls form (face guards i)
  cover : ∀ {d} (point : c.At d), ∃ i, (face guards i).holds point
  overlaps : ∀ i j, NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
    (s := .face scope (intersection (face guards i) (face guards j)))
    ((rows i).cutInto fun active => active.1) ((rows j).cutInto fun active => active.2)

/-- Compile typed locality when each comparison is given in the
independent contextual equality judgment on its written cuts. -/
def System.ofWritten
    (rows : ∀ i, Branch host scope decls form (face guards i))
    (cover : ∀ {d} (point : c.At d), ∃ i, (face guards i).holds point)
    (overlaps : ∀ i j,
      ContextualEquality host (scope := .face scope (intersection (face guards i) (face guards j)))
        ((rows i).lexicalCut fun active => active.1) ((rows j).lexicalCut fun active => active.2)) :
    System host scope decls form guards where
  rows := rows
  cover point := cover point
  overlaps i j := Branch.written_overlap (rows i) (rows j) _ _ (overlaps i j)

variable {guards} (system : System host scope decls form guards)

private theorem equalValueAt {K : Presheaf.{0}} {first next : InferredMember K}
    (same : first = next) (point : K.At d) : HEq (first.member.member.apply point) (next.member.member.apply point) := by
  cases same
  rfl

theorem Branch.cut_agrees {left right common : Face c}
    (first : Branch host scope decls form left) (next : Branch host scope decls form right)
    (prior : ∀ {d} {site : c.At d}, common.holds site → left.holds site)
    (later : ∀ {d} {site : c.At d}, common.holds site → right.holds site)
    (same : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (first.cutInto prior) (next.cutInto later)) (point : common.context.At d) :
    first.intoTotal.apply ((inclusion common left prior).apply point) =
      next.intoTotal.apply ((inclusion common right later).apply point) := by
  have value := equalValueAt (NativeCutProof.symmetricCutSpecialization_iff_unital.mp same) point
  exact (first.intoTotal_cut prior point).symm.trans
    ((congrArg (type.family.reindexFamilyMap (forgetFace common)).value.apply (eq_of_heq value)).trans
      (next.intoTotal_cut later point))

/-- The whole original members agree at every point in the actual
intersection. This follows from the native conversion derivation;
no interpreted equality of the assembled walls is supplied. -/
theorem overlap_read (i j : Fin width) {d : Nat} (point : c.At d)
    (first : (face guards i).holds point) (next : (face guards j).holds point) :
    (system.rows i).intoTotal.apply ⟨point, first⟩ = (system.rows j).intoTotal.apply ⟨point, next⟩ := by
  exact Branch.cut_agrees (system.rows i) (system.rows j) _ _ (system.overlaps i j) ⟨point, first, next⟩

private def firstTrue : {size : Nat} → (test : Fin size → Bool) →
    (∃ i, test i = true) → {i : Fin size // test i = true}
  | 0, _, covered =>
    False.elim (by obtain ⟨i, _⟩ := covered; exact i.elim0)
  | size+1, test, covered =>
    if active : test 0 = true then ⟨0, active⟩
    else
      let tail := firstTrue (fun i : Fin size => test i.succ) (by
        obtain ⟨i, found⟩ := covered
        exact Fin.cases (motive := fun j => test j = true → ∃ k : Fin size, test k.succ = true)
          (fun here => False.elim (active here)) (fun j here => ⟨j, here⟩) i found)
      ⟨tail.val.succ, tail.property⟩

/-- Read the first written guard accepted by the original geometry
test. A cover supplies only the proof that the finite search succeeds. -/
def selectOn (guards : Fin width → WrittenFace scope) (point : c.At d)
    (covered : ∃ i, (face guards i).holds point) : {i : Fin width // (face guards i).holds point} :=
  let visible (i : Fin width) := (guards i).interpret.test.exposed point
  let selected := firstTrue visible (by
    obtain ⟨index, active⟩ := covered
    exact ⟨index, ((guards index).interpret.test.exposed_iff point).mpr active⟩)
  ⟨selected.val, ((guards selected.val).interpret.test.exposed_iff point).mp selected.property⟩

def select (point : c.At d) : {i : Fin width // (face guards i).holds point} :=
  selectOn guards point (system.cover point)

private def selectedValue (point : c.At d) : type.family.total.At d :=
  let chosen := select system point
  (system.rows chosen.val).intoTotal.apply ⟨point, chosen.property⟩

/-- The complete dependent section, natural on arbitrary cube
restrictions even when they change which written guard is first. -/
def assemble : Section type where
  member :=
    { apply := selectedValue system
      natural := fun point sub => by
        let old := select system point
        let next := select system (c.restrict point sub)
        exact ((system.rows old.val).intoTotal.natural ⟨point, old.property⟩ sub).trans
          (overlap_read system old.val next.val _ ((face guards old.val).stable old.property sub) next.property) }
  indexed point := (system.rows (select system point).val).intoTotal_base ⟨point, (select system point).property⟩

/-- The term-system computation holds on every full original branch,
including one which the search did not select. -/
theorem branch_read (i : Fin width) (point : (face guards i).context.At d) :
    (assemble system).member.apply point.val = (system.rows i).intoTotal.apply point :=
  overlap_read system (select system point.val).val i _ (select system point.val).property point.property

theorem branch_restriction (i : Fin width) :
    (assemble system).pull (forgetFace (face guards i)) = (system.rows i).member := by
  apply section_eq_of_member
  exact (Section.recover_unique (Comparison.canonical type (forgetFace (face guards i)))
    ((assemble system).along (forgetFace (face guards i))) (system.rows i).member
    (fun point => (branch_read system i point).symm)).symm

theorem unique (candidate : Section type)
    (reads : ∀ i {d} (point : (face guards i).context.At d),
      candidate.member.apply point.val = (system.rows i).intoTotal.apply point) :
    candidate = assemble system := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  exact reads (select system point).val ⟨point, (select system point).property⟩

/-- Emit the assembled member at its actual original formation.
All written branch derivations and conversions remain in the source
system certificate. No open composition or cut is used by assembly. -/
def proof : NativeJudgement false scope (assemble system) :=
  .supplied form (assemble system)

def reading : SurfaceReading scope :=
  .ofDecorated (proof system).quoteDecorated

theorem reading_exact :
    (reading system).inferredMember = ⟨type, assemble system, form⟩ := by
  unfold reading
  change InferredMember.mk type (assemble system) (proof system).quoteDecorated.read.formation = _
  rw [NativeJudgement.quoteDecorated_read]
  rfl

variable {otherWidth : Nat} {other : Fin otherWidth → WrittenFace scope}

/-- Two independent written covers of the same formed boundary
have identical native output from the actual typed conversions
on their mixed original intersections. -/
theorem cross_cover (next : System host scope decls form other)
    (overlaps : ∀ i j, NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (s := .face scope (intersection (face guards i) (face other j)))
      ((system.rows i).cutInto fun active => active.1) ((next.rows j).cutInto fun active => active.2)) :
    assemble system = assemble next := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  let i := select system point
  let j := select next point
  exact Branch.cut_agrees (system.rows i.val) (next.rows j.val) _ _
    (overlaps i.val j.val) ⟨point, i.property, j.property⟩

theorem cross_cover_reading (next : System host scope decls form other)
    (overlaps : ∀ i j,
      ContextualEquality host (scope := .face scope (intersection (face guards i) (face other j)))
        ((system.rows i).lexicalCut fun active => active.1) ((next.rows j).lexicalCut fun active => active.2)) :
    (reading system).inferredMember = (reading next).inferredMember :=
  (reading_exact system).trans ((congrArg (fun member => InferredMember.mk type member form)
    (cross_cover system next (fun i j => Branch.written_overlap _ _ _ _ (overlaps i j)))).trans
    (reading_exact next).symm)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedTermSystems
