import CubicalNativeUnifiedCoveringKan

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKan.BaseChange

open BoundSides (Dimension)
open ExtendedHeadDecision (KanHead)
open Lexical (SubstitutionContext)
open NativeCutProof (LiteralNativeUnitalCut)
open NestedKanFull (Chain)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1200000

variable {ctx : SubstitutionContext} {width : Nat} {host : Host} {recognizer : Recognizer}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  {final : Presheaf.{0}} {k : Nat} (target : Telescope final k) (decls : VariableDeclarations target)
  {written : LexicalSubstitution ctx.m ctx.target.dimensionCount k target.dimensionCount}
  (geometry : LexicalSubstitution.Geometry ctx.target target written)

abbrev appended := ctx.thenDo target decls geometry

/-- Applying the later written substitution to an already moved guard
cuts out its exact pullback region, as a face and not merely at vertices. -/
theorem region_pull (expression : Dimension ctx.source.dimensionCount) :
    (MixedKanFull.movedGuard (appended target decls geometry) expression).interpret.face =
      (MixedKanFull.movedGuard ctx expression).interpret.face.pull geometry.map := by
  change (WrittenFace.ofScoped target (expression.subst (ctx.written.thenDo written).dimension)).interpret.face =
    (MixedKanFull.movedGuard ctx expression).interpret.face.pull geometry.map
  rw [show expression.subst (ctx.written.thenDo written).dimension =
    (expression.subst ctx.written.dimension).subst written.dimension from
      (Dimension.subst_compose expression ctx.written.dimension written.dimension).symm]
  exact congrArg DependentKan.Exterior.face (geometry.writtenFace (expression.subst ctx.written.dimension))

/-- The actual mixed substitution between the two face contexts retains
their written spellings and all ordinary and signed coordinates. -/
def rowGeometry (expression : Dimension ctx.source.dimensionCount) :
    LexicalSubstitution.Geometry
      (.face ctx.target (MixedKanFull.movedGuard ctx expression).interpret.face)
      (.face target (MixedKanFull.movedGuard (appended target decls geometry) expression).interpret.face) written :=
  geometry.underFaceOf _ _ (region_pull target decls geometry expression)

theorem rowGeometry_projects (expression : Dimension ctx.source.dimensionCount) :
    (rowGeometry target decls geometry expression).map.thenMap
        (forgetFace (MixedKanFull.movedGuard ctx expression).interpret.face) =
      (forgetFace (MixedKanFull.movedGuard (appended target decls geometry) expression).interpret.face).thenMap
        geometry.map :=
  geometry.underFaceOf_project (region_pull target decls geometry expression)

section RegionUniversal

variable (expression : Dimension ctx.source.dimensionCount)

private abbrev oldRegion : Face ctx.new :=
  (MixedKanFull.movedGuard ctx expression).interpret.face

private abbrev newRegion : Face final :=
  (MixedKanFull.movedGuard (appended target decls geometry) expression).interpret.face

private def liftRegion {P : Presheaf.{0}} (probe : Map P (oldRegion expression).context)
    (base : Map P final)
    (commutes : probe.thenMap (forgetFace (oldRegion expression)) = base.thenMap geometry.map) :
    Map P (newRegion target decls geometry expression).context :=
  MixedSubstitution.insertFace base _ fun atPoint => by
    rw [newRegion, region_pull target decls geometry expression]
    change (oldRegion expression).holds (geometry.map.apply (base.apply atPoint))
    have atSite := congrArg (fun map : Map P ctx.new => map.apply atPoint) commutes
    exact atSite ▸ (probe.apply atPoint).property

/-- Each moved signed region is the strict pullback of the preceding
region. The universal arrow and both triangles use actual presheaf maps. -/
theorem rowGeometry_pullback {P : Presheaf.{0}} (probe : Map P (oldRegion expression).context)
    (base : Map P final)
    (commutes : probe.thenMap (forgetFace (oldRegion expression)) = base.thenMap geometry.map) :
    ∃ lift : Map P (newRegion target decls geometry expression).context,
      lift.thenMap (forgetFace (newRegion target decls geometry expression)) = base ∧
      lift.thenMap (rowGeometry target decls geometry expression).map = probe ∧
      ∀ other : Map P (newRegion target decls geometry expression).context,
        other.thenMap (forgetFace (newRegion target decls geometry expression)) = base → other = lift := by
  let chosen := liftRegion target decls geometry expression probe base commutes
  refine ⟨chosen, Map.equal_of_apply_eq (fun _ => rfl), ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    exact congrArg (fun map : Map P ctx.new => map.apply point) commutes.symm
  · intro other projects
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    exact congrArg (fun map : Map P final => map.apply point) projects

end RegionUniversal

theorem covers_pull (covered : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point) :
    ∀ {d} (point : final.At d), ∃ i, (region (appended target decls geometry) guards i).holds point := by
  intro d point
  obtain ⟨i, active⟩ := covered (geometry.map.apply point)
  refine ⟨i, ?_⟩
  change (MixedKanFull.movedGuard (appended target decls geometry) (guards i)).interpret.face.holds point
  rw [region_pull]
  exact active

private abbrev onRegion (substitution : SubstitutionContext) (expression : Dimension substitution.source.dimensionCount) :=
  SystemCutRows.regionContext substitution (MixedKanFull.movedGuard substitution expression).interpret.face

private abbrev upperRoute (substitution : SubstitutionContext) (expression : Dimension substitution.source.dimensionCount) :=
  MixedKanFull.route (onRegion substitution expression) expression (SystemCutRows.movedFace_full expression)

private abbrev upperCode (substitution : SubstitutionContext) (expression : Dimension substitution.source.dimensionCount) :=
  MixedKanFull.routeCode (onRegion substitution expression) expression (SystemCutRows.movedFace_full expression)

/-- The appended face enters precisely the same original whole wall and
sets its composition coordinate to the same upper endpoint. The equality
is one of actual maps into the original face interval. -/
theorem upperRoute_commutes (expression : Dimension ctx.source.dimensionCount) :
    upperRoute (appended target decls geometry) expression =
      (rowGeometry target decls geometry expression).map.thenMap (upperRoute ctx expression) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Prod.ext (Subtype.ext rfl) rfl

/-- Moving a wall directly on the appended chain gives literally the
original checked wall cut by the composite route through its old region. -/
theorem upperProof_fused (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    upperProof (ctx := appended target decls geometry) head i =
      (pack (head.boundary.walls i).term.read.allowCuts).underSubstitution
        (.face target (region (appended target decls geometry) guards i))
        ((upperCode ctx (guards i)).precompose (rowGeometry target decls geometry (guards i)).map) :=
  NativeCutProof.underSubstitution_same_map _ _ (upperRoute_commutes target decls geometry (guards i)) _ _

theorem upperProof_staged (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (i : Fin width) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      ((upperProof head i).underSubstitution
        (.face target (region (appended target decls geometry) guards i))
        (rowGeometry target decls geometry (guards i)).code)
      (upperProof (ctx := appended target decls geometry) head i) := by
  rw [upperProof_fused target decls geometry head i]
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  exact (LiteralNativeUnitalCut.fuse (.face ctx.target (region ctx guards i))
    (pack (head.boundary.walls i).term.read.allowCuts)
    (upperCode ctx (guards i)) (rowGeometry target decls geometry (guards i)).code).preserves_unital

variable (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
  (covered : ∀ {d} (point : ctx.new.At d), ∃ i, (region ctx guards i).holds point)

abbrev laterChain : Chain (appended target decls geometry) := .append chain target decls geometry

abbrev oldAssembly : NativeCutProof ctx.target := assembled chain head covered

abbrev newAssembly : NativeCutProof target :=
  assembled (laterChain target decls geometry chain) head (covers_pull target decls geometry covered)

/-- The retagged face reading is stable under the actual face pullback.
The two presentations have different nested formations, so their
comparison uses the native unital cut equations. -/
theorem row_staged (i : Fin width) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      ((row chain head i).underSubstitution (.face target (region (appended target decls geometry) guards i))
        (rowGeometry target decls geometry (guards i)).code)
      (row (laterChain target decls geometry chain) head i) := by
  let first := forgetFace (region ctx guards i)
  let latest := forgetFace (region (appended target decls geometry) guards i)
  let faceChange := (rowGeometry target decls geometry (guards i)).map
  let before := (NestedKanFull.compiled chain head).inferredMember
  let after := (NestedKanFull.compiled (laterChain target decls geometry chain) head).inferredMember
  have afterReads : after = before.onPullback geometry.map := rfl
  have earlier : (row chain head i).inferredMember = before.onPullback first := row_reads chain head i
  have later : (row (laterChain target decls geometry chain) head i).inferredMember =
      (before.onPullback geometry.map).onPullback latest :=
    (row_reads (laterChain target decls geometry chain) head i).trans
      (congrArg (fun read => read.onPullback latest) afterReads)
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  change (((row chain head i).inferredMember).onPullback faceChange).unital =
    (row (laterChain target decls geometry chain) head i).inferredMember.unital
  rw [earlier, later]
  have commute : (before.onPullback (faceChange.thenMap first)).unital =
      (before.onPullback (latest.thenMap geometry.map)).unital :=
    congrArg (fun map => (before.onPullback map).unital) (rowGeometry_projects target decls geometry (guards i))
  exact (before.unital_pull_compose first faceChange).trans
    (commute.trans (before.unital_pull_compose geometry.map latest).symm)

theorem assembly_reads :
    (oldAssembly chain head covered).inferredMember.onPullback geometry.map =
      (newAssembly target decls geometry chain head covered).inferredMember := by
  have oldMoved : (oldAssembly chain head covered).inferredMember.onPullback geometry.map =
      (NestedKanFull.compiled (laterChain target decls geometry chain) head).inferredMember :=
    congrArg (fun read => read.onPullback geometry.map) (assembled_reads chain head covered)
  exact oldMoved.trans (assembled_reads (ctx := appended target decls geometry) (laterChain target decls geometry chain) head
    (covers_pull target decls geometry covered)).symm

private def supply (scope : Telescope final k) (read : InferredMember final) : NativeCutProof scope :=
  ⟨read.type, read.member, .supplied read.formation read.member⟩

/-- Once the literal later cut on the old assembly is pushed, the two
whole native proofs agree, including their chosen nested formation. -/
theorem assembly_specializes :
    (oldAssembly chain head covered).structuralSpecialization target geometry.map =
      newAssembly target decls geometry chain head covered := by
  change supply target ((oldAssembly chain head covered).inferredMember.onPullback geometry.map) =
    supply target (newAssembly target decls geometry chain head covered).inferredMember
  exact congrArg (supply target) (assembly_reads target decls geometry chain head covered)

theorem reaches_assembly :
    ReductionPath NativeCutProof.Step ((oldAssembly chain head covered).underSubstitution target geometry.code)
      (newAssembly target decls geometry chain head covered) :=
  assembly_specializes target decls geometry chain head covered ▸
    (oldAssembly chain head covered).structuralSpecialization_reaches target geometry.code

/-- If a later cut makes one retained wall full, selecting that wall
or rebuilding the joint assembly gives exactly the same whole inference. -/
theorem fullWall_reads (i : Fin width)
    (full : CutBoundary.FullWall (MixedKanFull.movedGuard (appended target decls geometry) (guards i))) :
    (newAssembly target decls geometry chain head covered).inferredMember =
      (NestedKanFull.wallReduct (laterChain target decls geometry chain) head i full).inferredMember := by
  let later := laterChain target decls geometry chain
  have assembledRead := assembled_reads (ctx := appended target decls geometry) later head
    (covers_pull target decls geometry covered)
  exact assembledRead.trans (NestedKanFull.wallReduct_reads later head i full)

theorem fullWall_conversion (i : Fin width)
    (full : CutBoundary.FullWall (MixedKanFull.movedGuard (appended target decls geometry) (guards i))) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (newAssembly target decls geometry chain head covered)
      (NestedKanFull.wallReduct (laterChain target decls geometry chain) head i full) :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital (fullWall_reads target decls geometry chain head covered i full))

/-- The literal extra source cut compiles and still has a rank-decreasing
covering step. The old reduction followed by the extra structural cut
joins at the very same assembled proof. -/
theorem appended_source_diamond :
    NativeTerms.compile host recognizer (NestedKanFull.written (laterChain target decls geometry chain) family cap guards walls) =
        some ((NestedKanFull.compiled chain head).underSubstitution target geometry.code) ∧
      Root ((NestedKanFull.compiled chain head).underSubstitution target geometry.code)
        (newAssembly target decls geometry chain head covered) ∧
      ReductionPath NativeCutProof.Step ((oldAssembly chain head covered).underSubstitution target geometry.code)
        (newAssembly target decls geometry chain head covered) ∧
      sizeOf (newAssembly target decls geometry chain head covered).proof.tree <
        sizeOf ((NestedKanFull.compiled chain head).underSubstitution target geometry.code).proof.tree := by
  let later := laterChain target decls geometry chain
  let now : ∀ {d} (point : final.At d), ∃ i, (region (appended target decls geometry) guards i).holds point :=
    covers_pull target decls geometry covered
  exact ⟨NestedKanFull.compiles later head, .compiled later head now,
    reaches_assembly target decls geometry chain head covered, assembled_decreases later head now⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKan.BaseChange
