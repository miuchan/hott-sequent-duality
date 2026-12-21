import CubicalNativeNeutralNatSpines
import CubicalLexicalDirectPrincipalBoundary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)

set_option maxHeartbeats 2300000

namespace NaturalOrigin

/-- The same Nat observation is read through the actual comparison of
    a rebuilt formation, including collapsed successive pulls. -/
theorem rebuild_project {old new : Presheaf.{0}} {A : Small old} {form : Derivation old A}
    (origin : NaturalOrigin form) (change : Map new old) :
    (origin.rebuild change).project.map.value =
      (form.rebuild change).comparison.map.value.thenMap origin.project.map.value := by
  induction origin generalizing new with
  | atom parameter =>
    change (NaturalOrigin.atom (change.thenMap parameter)).project.map.value =
      (Comparison.factor parameter change (Comparison.canonical PresheafNat.fibrantNat (change.thenMap parameter))).map.value.thenMap
        (NaturalOrigin.atom parameter).project.map.value
    rw [project_atom, project_atom]
    apply Map.equal_of_apply_eq
    intro d value
    exact ((PresheafNat.fibrantNat.family.reindexLift parameter).lift_value _ _
      ((Comparison.canonical PresheafNat.fibrantNat (change.thenMap parameter)).map.over value)).symm
  | @pull previousBase intermediate type previousForm previous along ih =>
    change (previous.rebuild (change.thenMap along)).project.map.value =
      (Comparison.factor along change (previousForm.rebuild (change.thenMap along)).comparison).map.value.thenMap
        (previous.pull along).project.map.value
    rw [ih, project_pull]
    apply Map.equal_of_apply_eq
    intro d value
    exact congrArg previous.project.map.value.apply
      ((type.family.reindexLift along).lift_value _ _
        ((previousForm.rebuild (change.thenMap along)).comparison.map.over value)).symm

end NaturalOrigin

namespace NatUnglue

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

abbrev glueScope (scope : Telescope c n) (formed : DependentGlue.Formation c) := scope.term formed.type

abbrev glueDecls (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c) :=
  decls.termExtension formed.tree

def written (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c) :
    CutSource (glueScope scope formed) (glueDecls decls formed) :=
  .unglue (.variable 0)

private abbrev drop (formed : DependentGlue.Formation c) : Map formed.type.family.total c :=
  (Map.identityMap _).thenMap formed.type.family.projection

private abbrev rebuiltBase (formed : DependentGlue.Formation c) := formed.base.rebuild (drop formed)

private abbrev rebuiltPart (formed : DependentGlue.Formation c) :=
  formed.part.rebuild (formed.input.face.contextMap (drop formed))

private def rebuilt (formed : DependentGlue.Formation c) : DependentGlue.Formation formed.type.family.total :=
  ⟨Comparison.glueInput formed.input (drop formed) (rebuiltBase formed).comparison (rebuiltPart formed).comparison,
    (rebuiltBase formed).tree, (rebuiltPart formed).tree,
    Comparison.glueExtension formed.input (drop formed) (rebuiltBase formed).comparison
      (rebuiltPart formed).comparison formed.extension⟩

private abbrev operand (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c) :=
  (glueDecls decls formed).readVariable 0

private def result (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c) :
    SurfaceReading (glueScope scope formed) :=
  .ofDecorated (.unglue (rebuilt formed) (operand decls formed).expose.term)

/-- The ordinary native eliminator reads the declared Glue variable,
    then obtains its Nat result from the actual rebuilt base formation. -/
def checked (host : Host) (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) : CheckedNeutral host (glueDecls decls formed) :=
  ⟨written decls formed, .unglue (.variable 0), result decls formed,
    .unglue (.variable (glueDecls decls formed) 0) rfl, origin.rebuild (drop formed)⟩

theorem accepted (host : Host) (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) :
    CutSource.eliminate host (written decls formed) = some (checked host decls formed origin).reading :=
  (checked host decls formed origin).reads

private theorem read_operand (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
    (point : formed.type.family.total.At d) :
    (formed.tree.rebuild (drop formed)).comparison.map.value.apply
      ((operand decls formed).expose.member.member.apply point) = point := by
  let old := operand decls formed
  let project := (formed.type.family.reindexFamilyMap formed.type.family.projection).value
  let rebuilt := formed.tree.rebuild (drop formed)
  let toOld := Comparison.factor formed.type.family.projection (Map.identityMap _) rebuilt.comparison
  let value := old.expose.member.member.apply point
  have forward : project.apply (toOld.map.value.apply value) = rebuilt.comparison.map.value.apply value :=
    (formed.type.family.reindexLift formed.type.family.projection).lift_value _ _ (rebuilt.comparison.map.over value)
  have recovered : toOld.map.value.apply value = old.member.member.apply point := by
    change toOld.map.value.apply (old.expose.member.member.apply point) = _
    rw [old.expose_member]
    exact Section.recover_value toOld (old.member.along (Map.identityMap _)) point
  have lookup : project.apply (old.member.member.apply point) = point := by
    change project.apply (((glueDecls decls formed).readVariable 0).member.member.apply point) = point
    rw [(glueDecls decls formed).readVariable_member]
    rfl
  exact forward.symm.trans ((congrArg project.apply recovered).trans lookup)

private theorem read_result (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
    (point : formed.type.family.total.At d) :
    (rebuiltBase formed).comparison.map.value.apply ((result decls formed).member.member.apply point) =
      formed.input.glueData.unglue.apply (formed.input.normalizedGlueEncode.apply point) := by
  let value := (operand decls formed).expose.member.member.apply point
  let raw := Comparison.glueRawComparison formed.input (drop formed) (rebuiltBase formed).comparison
    (rebuiltPart formed).comparison
  let forwarded := raw.familyMap.value.apply ((rebuilt formed).input.normalizedGlueEncode.apply value)
  have shown : formed.input.normalizedGlueDecode.apply forwarded = point := read_operand decls formed point
  exact congrArg formed.input.glueData.unglue.apply
    ((formed.input.normalizedGlueEncode_decode forwarded).symm.trans
      (congrArg formed.input.normalizedGlueEncode.apply shown))

/-- At every rank the written elimination reads the original unglue
    projection, through the chosen normalized Glue representation. -/
theorem number (host : Host) (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) (point : formed.type.family.total.At d) :
    ((checked host decls formed origin).slots 0).number point =
      (origin.project.map.value.apply (formed.input.glueData.unglue.apply
        (formed.input.normalizedGlueEncode.apply point))).2 := by
  let input := result decls formed
  let value := input.member.member.apply point
  let atNat := origin.rebuild (drop formed)
  refine (asRead_number input atNat point).trans ?_
  have base := congrArg (fun (map : Map (rebuiltBase formed).value.family.total PresheafNat.fibrantNat.family.total) =>
    (map.apply value).2) (origin.rebuild_project (drop formed))
  exact base.trans (congrArg (fun x => (origin.project.map.value.apply x).2) (read_result decls formed point))

private def baseOrigin (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) (base : SurfaceAt scope formed.base) :
    NaturalOrigin (SurfaceReading.ofDecorated base.term).formation :=
  Eq.rec (motive := fun form _ => NaturalOrigin form) origin base.formation.symm

def baseRead (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) (base : SurfaceAt scope formed.base) : Read scope :=
  asRead (.ofDecorated base.term) (baseOrigin formed origin base)

theorem baseRead_number (formed : DependentGlue.Formation c)
    (origin : NaturalOrigin formed.base) (base : SurfaceAt scope formed.base) (point : c.At d) :
    (baseRead formed origin base).number point =
      (origin.project.map.value.apply (base.member.member.apply point)).2 :=
  (asRead_number (.ofDecorated base.term) (baseOrigin formed origin base) point).trans
    (congrArg (fun (map : Map formed.input.base.family.total PresheafNat.fibrantNat.family.total) =>
      (map.apply (base.member.member.apply point)).2)
      (NaturalOrigin.transport_project base.formation.symm origin))

variable (host : Host) (decls : VariableDeclarations scope) (formed : DependentGlue.Formation c)
  (origin : NaturalOrigin formed.base) (base : SurfaceAt scope formed.base)
  (part : SurfaceAt (.face scope formed.input.face) formed.part)
  (fit : DependentGlue.Compatible formed.input base.member part.member)

private abbrev introduction := ExpectedType.introduceGlue formed base part fit

/-- The entire mixed cut retains the original checked Glue introduction
    as the ordinary argument of the unannotated elimination. -/
def cutRead : Read scope :=
  let term := checked host decls formed origin
  let change := (introduction formed base part fit).member.member
  asRead (term.reading.pull scope change) (pullOrigin term.reading term.isNat scope change)

/-- The hereditary/native read of that cut gives precisely the
    declared Nat base section. The face may be any original face. -/
theorem cutRead_exact :
    (cutRead host decls formed origin base part fit).canonicalProof.inferredMember =
      (baseRead formed origin base).canonicalProof.inferredMember := by
  let term := checked host decls formed origin
  let arg := introduction formed base part fit
  let cut := MixedSubstitution.Code.factor (glueScope scope formed) arg.member.member
  refine (asRead_pull_exact term.reading term.isNat scope cut).trans ?_
  apply Read.same_observation
  intro d site
  refine (Read.pull_number scope cut (term.slots 0) site).trans ?_
  refine (number host decls formed origin (arg.member.member.apply site)).trans ?_
  have beta := congrArg (fun (map : Map c formed.input.base.family.total) => map.apply site)
    (DependentGlue.unglue_beta formed.input formed.extension base.member part.member fit)
  exact (congrArg (fun value => (origin.project.map.value.apply value).2) beta).trans
    (baseRead_number formed origin base site).symm

/-- A checked written Glue term is the actual ordinary argument of the
    mixed cut. Both its lexical judgment and the unannotated elimination
    are checked in their original source grammars. -/
theorem written_glue_cut (lhs rhs : LexicalTerm n scope.dimensionCount)
    (baseAt : Lexical.Checks host.lexical scope decls lhs ⟨⟨_, formed.base⟩, none⟩ base)
    (partAt : Lexical.Checks host.lexical (.face scope formed.input.face)
      (decls.faceExtension formed.input.face) rhs ⟨⟨_, formed.part⟩, none⟩ part)
    {boundary : DependentGlue.BoundaryCheck formed.input}
    (offered : host.lexical.glueBoundary formed.input = some boundary) :
    let value := introduction formed base part fit
    let ctx := SubstitutionContext.singleTerm decls formed.tree (.glue lhs rhs) value.member
    let term := checked host decls formed origin
    Lexical.Checks host.lexical scope decls (.glue lhs rhs) ⟨⟨formed.type, formed.tree⟩, none⟩ value ∧
      CutSource.eliminate host (.cut ctx term.written) = some (term.reading.pull scope ctx.geometry.map) ∧
      (asRead (term.reading.pull scope ctx.geometry.map)
        (pullOrigin term.reading term.isNat scope ctx.geometry.map)).canonicalProof.inferredMember =
        (baseRead formed origin base).canonicalProof.inferredMember := by
  intro value ctx term
  have checkedIntro : Lexical.Checks host.lexical scope decls (.glue lhs rhs) ⟨⟨formed.type, formed.tree⟩, none⟩ value := by
    change Lexical.Checks host.lexical scope decls (.glue lhs rhs) ⟨⟨formed.type, formed.tree⟩, none⟩
      (ExpectedType.introduceGlue formed base part fit)
    exact Lexical.Checks.glue (goal := ⟨⟨formed.type, formed.tree⟩, none⟩) (site := .direct)
      rfl baseAt partAt offered fit
  exact ⟨checkedIntro, term.cut_reads (ctx := ctx), cutRead_exact host decls formed origin base part fit⟩

/-- An arbitrary further mixed substitution preserves the exact β
    readback, including substitutions of interval coordinates. -/
theorem cutRead_reindexed {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    {change : Map new c} (cut : MixedSubstitution.Code new scope change) :
    ((cutRead host decls formed origin base part fit).pull target cut).canonicalProof.inferredMember =
      ((baseRead formed origin base).pull target cut).canonicalProof.inferredMember := by
  have same := cutRead_exact host decls formed origin base part fit
  rw [Read.canonicalProof_reads, Read.canonicalProof_reads] at same
  have equalValues := eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1
  apply Read.same_observation
  intro d site
  rw [Read.pull_number, Read.pull_number]
  exact congrArg (fun (term : Section (natural c)) => (term.member.apply (change.apply site)).2) equalValues

/-- The normalized operand also triggers the original dependent Nat
    recursor with the same result as its checked Glue base. -/
theorem cut_eliminates {motive : Small (natural c).family.total} {form : Derivation _ motive}
    {methods : Methods motive} (branches : Branches host decls form methods) :
    (branches.apply (cutRead host decls formed origin base part fit)).inferredMember =
      (branches.apply (baseRead formed origin base)).inferredMember :=
  branches.apply_congr_observation _ _ (cutRead_exact host decls formed origin base part fit)

end NatUnglue
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped
