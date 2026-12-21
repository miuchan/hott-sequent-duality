import CubicalLexicalDirectContextualEquality

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)

/-- The absence of explicit cuts in the written source. The
embedded lexical expressions have no explicit cut constructor. -/
def SourceCutFree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .cut _ _ => False
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => True
  | _, _, _, _, .ascribeBuilt _ body | _, _, _, _, .ascribeBuiltCode _ body
  | _, _, _, _, .first body | _, _, _, _, .second body | _, _, _, _, .unglue body
  | _, _, _, _, .pathApply body _ => body.SourceCutFree
  | _, _, _, _, .lambda _ body => body.SourceCutFree
  | _, _, _, _, .pathAbstract body => body.SourceCutFree
  | _, _, _, _, .apply lhs rhs | _, _, _, _, .pair _ _ lhs rhs => lhs.SourceCutFree ∧ rhs.SourceCutFree
  | _, _, _, _, .pathAt _ low high body => low.SourceCutFree ∧ high.SourceCutFree ∧ body.SourceCutFree
  | _, _, _, _, .glue _ base part => base.SourceCutFree ∧ part.SourceCutFree
  | _, _, _, _, .compose _ cap _ walls => cap.SourceCutFree ∧ ∀ i, (walls i).SourceCutFree

namespace SourceCutObstruction

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral {context : Presheaf.{0}} (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natAt context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private def host : Host where
  lexical :=
    { conversions := ⟨fun _ _ => none⟩
      typeName _ _ := none
      termName scope _ := some (numeral scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private theorem noFormation {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {kind : Kind} {written : Expr kind count scope.dimensionCount}
    {read : kind.Result context} (accepted : Forms host scope decls written read) : False := by
  induction accepted with
  | typeName found => cases found
  | codeName found => cases found
  | pi _ _ ih _ => exact ih
  | sigma _ _ ih _ => exact ih
  | path _ _ _ ih => exact ih
  | observe _ offered => cases offered
  | quote _ ih => exact ih
  | decode _ ih => exact ih
  | glue _ _ _ _ ih _ => exact ih

private theorem intervalProduct_ne_terminal (context : Presheaf.{0}) : intervalProduct context ≠ terminal := by
  intro equal
  have single : Subsingleton ((intervalProduct context).At 0) := by
    rw [equal]
    change Subsingleton PUnit
    infer_instance
  let site : (intervalProduct context).At 0 := cast (congrArg (fun ctx : Presheaf.{0} => ctx.At 0) equal.symm) ()
  have endpoints : intervalEndpoint (e := 0) false = intervalEndpoint true :=
    congrArg Prod.snd (single.elim
      ((site.1, intervalEndpoint false) : (intervalProduct context).At 0)
      ((site.1, intervalEndpoint true) : (intervalProduct context).At 0))
  let vertex : (representable 1).At 0 → Bool :=
    Quot.lift (fun substitution => (substitution 0).erase.eval (fun _ => false))
      (fun _ _ agreement => agreement 0 _)
  exact Bool.noConfusion (congrArg vertex endpoints)

/-- Track only heads reachable at zero ordinary variables. Product
children remain opaque to this reader since the registry does not
permit any application. An exposed Path keeps its original line
context, including after a canonical rebuild. -/
private def HeadAllowed : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Prop
  | _, _, .given _ | _, _, .pi _ _ => True
  | _, _, .sigma _ _ | _, _, .universeTerm _ | _, _, .glue _ _ _ => False
  | _, _, @Derivation.path lineContext _ _ family _ => lineContext ≠ terminal ∧ HeadAllowed family
  | _, _, .pull family _ => HeadAllowed family

private def InitialPullAllowed : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Prop
  | _, _, @Derivation.pull origin _ _ _ _ => origin ≠ terminal
  | _, _, _ => True

private theorem allowed_rebuild {context target : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) (allowed : HeadAllowed form) (change : Map target context) :
    HeadAllowed (form.rebuild change).tree := by
  induction form generalizing target with
  | given _ => exact True.intro
  | pi _ _ _ _ => exact True.intro
  | sigma _ _ _ _ => exact (False.elim allowed)
  | universeTerm _ => exact (False.elim allowed)
  | glue _ _ _ _ _ => exact (False.elim allowed)
  | path _ _ ih => exact ⟨allowed.1, ih allowed.2 (Map.identityMap _)⟩
  | pull _ outer ih => exact ih allowed (change.thenMap outer)

private theorem noSumHead {context : Presheaf.{0}} {scope : Telescope context count}
    (read : SurfaceReading scope) (allowed : HeadAllowed read.formation)
    {head : SurfaceReading.SumHead scope} (picked : read.sumHead = some head) : False := by
  obtain direct | exposed := read.sumHead_exact picked
  · have contrary := congrArg (fun seen : InferredMember context => HeadAllowed seen.formation) direct
    exact contrary.mpr allowed
  · have contrary := congrArg (fun seen : InferredMember context => HeadAllowed seen.formation) exposed
    exact contrary.mpr (allowed_rebuild read.formation allowed (Map.identityMap _))

private theorem noGlueRead {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type) (allowed : HeadAllowed form) :
    Typed.readGlueHead scope form member = none := by
  cases form <;> first | rfl | exact False.elim allowed

private theorem noUnglue {context : Presheaf.{0}} {scope : Telescope context count}
    (read : SurfaceReading scope) (allowed : HeadAllowed read.formation)
    {target : SurfaceReading scope} (accepted : read.unglue = some target) : False := by
  have observed := Observation.unglue_exact read
  rw [accepted] at observed
  change some target.inferredMember = ((read.inferredMember.restore scope).unglueValue).map Typed.inferredMember at observed
  simp only [Typed.unglueValue, InferredMember.restore, Typed.given, Judgement.formation, SurfaceReading.inferredMember,
    noGlueRead scope read.formation read.member allowed] at observed
  rw [noGlueRead scope _ _ (allowed_rebuild read.formation allowed (Map.identityMap context))] at observed
  cases observed

private theorem pathHead_allowed {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type) (allowed : HeadAllowed form)
    (position : Dimension scope.dimensionCount) {result : Typed scope}
    (found : Typed.readPathHead scope position form member = some result) :
    HeadAllowed result.inferredMember.formation ∧ InitialPullAllowed result.inferredMember.formation := by
  cases form with
  | path family declared =>
    cases Option.some.inj found
    exact ⟨allowed.2, allowed.1⟩
  | _ => cases found

private theorem typedPath_allowed {context : Presheaf.{0}} {scope : Telescope context count}
    (read : Typed scope) (allowed : HeadAllowed read.inferredMember.formation) (position : Dimension scope.dimensionCount)
    {result : Typed scope} (found : read.pathApply position = some result) :
    HeadAllowed result.inferredMember.formation ∧ InitialPullAllowed result.inferredMember.formation := by
  unfold Typed.pathApply at found
  dsimp only at found
  split at found
  · rename_i direct accepted
    exact pathHead_allowed scope _ _ allowed position (accepted.trans found)
  · exact pathHead_allowed scope _ _
      (allowed_rebuild read.inferredMember.formation allowed (Map.identityMap context)) position found

private theorem pathApply_allowed {context : Presheaf.{0}} {scope : Telescope context count}
    (read : SurfaceReading scope) (allowed : HeadAllowed read.formation) (position : Dimension scope.dimensionCount)
    {result : SurfaceReading scope} (found : read.pathApplyScoped position = some result) :
    HeadAllowed result.formation ∧ InitialPullAllowed result.formation := by
  have observed := Observation.pathApply_exact read position
  rw [found] at observed
  change some result.inferredMember = ((read.inferredMember.restore scope).pathApply position).map Typed.inferredMember at observed
  obtain ⟨raw, accepted, same⟩ := Option.map_eq_some_iff.mp observed.symm
  have invariant := typedPath_allowed (read.inferredMember.restore scope) allowed position accepted
  exact (congrArg (fun read : InferredMember context =>
    HeadAllowed read.formation ∧ InitialPullAllowed read.formation) same).mp invariant

private theorem acceptedCutFree_allowed {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {read : SurfaceReading scope}
    (accepted : Derives host written read) :
    written.SourceCutFree → count = 0 → HeadAllowed read.formation ∧ InitialPullAllowed read.formation := by
  induction accepted with
  | ascribe formed _ => exact (noFormation formed).elim
  | ascribeCode formed _ => exact (noFormation formed).elim
  | ascribeBuilt formed _ _ _ => exact (noFormation formed).elim
  | ascribeBuiltCode formed _ _ _ => exact (noFormation formed).elim
  | name selected =>
    intro _ _
    have exactRead := Option.some.inj selected
    cases exactRead
    exact ⟨True.intro, True.intro⟩
  | «variable» _ index =>
    intro _ empty
    exact (Nat.not_lt_zero index.val (empty ▸ index.isLt)).elim
  | cut _ _ =>
    intro impossible _
    exact impossible.elim
  | lambda _ _ => exact fun _ _ => ⟨True.intro, True.intro⟩
  | apply _ _ _ checked _ _ => cases checked
  | pair _ checked _ _ _ _ => cases checked
  | first _ selected ih =>
    intro cutFree empty
    obtain ⟨head, picked, _⟩ := (SurfaceReading.first_exact _ _).mp selected
    exact (noSumHead _ (ih cutFree empty).1 picked).elim
  | second _ selected ih =>
    intro cutFree empty
    obtain ⟨head, picked, _⟩ := (SurfaceReading.second_exact _ _).mp selected
    exact (noSumHead _ (ih cutFree empty).1 picked).elim
  | pathAbstract _ ih =>
    intro cutFree empty
    exact ⟨⟨intervalProduct_ne_terminal _, (ih cutFree empty).1⟩, True.intro⟩
  | pathAt formed _ _ _ _ _ _ _ => exact (noFormation formed).elim
  | pathApply _ selected ih =>
    intro cutFree empty
    exact pathApply_allowed _ (ih cutFree empty).1 _ selected
  | glue _ _ boundary _ _ =>
    have denied := boundary.baseChecked
    cases denied
  | unglue _ selected ih =>
    intro cutFree empty
    exact (noUnglue _ (ih cutFree empty).1 selected).elim
  | compose formed _ _ _ _ _ => exact (noFormation formed).elim

private abbrev root := Telescope.empty terminal
private abbrev lineScope := Telescope.dimension root
private abbrev declarations := VariableDeclarations.default root
private abbrev lineDeclarations := declarations.dimensionExtension

private def forgetWritten : LexicalSubstitution 0 root.dimensionCount 0 lineScope.dimensionCount :=
  ⟨Fin.elim0, Fin.elim0⟩

private def forgetGeometry : LexicalSubstitution.Geometry root lineScope forgetWritten :=
  .ofMap (forgetDimension terminal) fun index => index.elim0

private def forgetCut : SubstitutionContext :=
  ⟨root, lineScope, forgetWritten, forgetGeometry, declarations, lineDeclarations⟩

private def bareCut : CutSource lineScope lineDeclarations := .cut forgetCut (.name 7)

private def literalCutReading : InferredMember (intervalProduct terminal) :=
  ⟨_, (numeral root).member.pull (forgetDimension terminal),
    .pull (numeral root).formation (forgetDimension terminal)⟩

private theorem no_cutFreeCompiler_read (written : CutSource lineScope lineDeclarations)
    (cutFree : written.SourceCutFree) (receiver : Conversions)
    (found : (compile host written).bind (ParameterSurface.infer receiver) = some literalCutReading) : False := by
  rw [observe_compiled, ← observe_exact] at found
  obtain ⟨read, actual, agrees⟩ := Option.map_eq_some_iff.mp found
  have allowed := (acceptedCutFree_allowed (eliminate_reflects host written read actual) cutFree rfl).2
  have impossible : InitialPullAllowed literalCutReading.formation :=
    (congrArg (fun reading : InferredMember (intervalProduct terminal) => InitialPullAllowed reading.formation) agrees).mp allowed
  exact impossible rfl

/-- The actual compiler returns a cut-free decorated certificate for
this written bare cut, with its literal pullback formation. No
cut-free written source in the same host and target scope has that
complete reading. -/
theorem fixedHost_bareCut :
    ∃ emitted : ParameterSurface lineScope,
      compile host bareCut = some emitted ∧ emitted.CutFreeSyntax ∧
      (∀ receiver, emitted.infer receiver = some literalCutReading) ∧
      ∀ (written : CutSource lineScope lineDeclarations), written.SourceCutFree →
        ∀ receiver, (compile host written).bind (ParameterSurface.infer receiver) ≠ some literalCutReading := by
  have accepted : Derives host (CutSource.name (decls := declarations) 7) (numeral root) := .name rfl
  obtain ⟨emitted, compiled, cutFree, reads, _⟩ := compile_cut_exact (ctx := forgetCut) accepted
  exact ⟨emitted, compiled, cutFree, reads, fun written free receiver => no_cutFreeCompiler_read written free receiver⟩

/-- In an actual fixed host, exact compilation of an accepted source
term can require leaving the cut-free written grammar. In particular
this is an obstruction to exact source readback, independent of any
choice of directed reduction rules or compiler receiving registry. -/
theorem exists_no_cutFreeSourceReading :
    ∃ (host : Host) (decls : VariableDeclarations lineScope) (source : CutSource lineScope decls)
      (emitted : ParameterSurface lineScope),
      compile host source = some emitted ∧ emitted.CutFreeSyntax ∧
      (∀ receiver, (emitted.infer receiver).isSome = true) ∧
      ∀ (written : CutSource lineScope decls), written.SourceCutFree →
        ∀ receiver, (compile host written).bind (ParameterSurface.infer receiver) ≠ emitted.infer receiver := by
  obtain ⟨emitted, compiled, cutFree, reads, noWritten⟩ := fixedHost_bareCut
  refine ⟨host, lineDeclarations, bareCut, emitted, compiled, cutFree, ?_, ?_⟩
  · intro receiver
    rw [reads receiver]
    rfl
  · intro written free receiver
    rw [reads receiver]
    exact noWritten written free receiver

end SourceCutObstruction

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
