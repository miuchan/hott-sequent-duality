import CubicalLexicalDirectFullReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.GlueReplayExample

open BoundSides (Dimension)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext)
open LexicalGlueSource (exterior forwardGoal forwardMap forwardFunction)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)

private abbrev context := intervalProduct terminal
private abbrev scope := Telescope.dimension (Telescope.empty terminal)

private def lowerGuard : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ false

private def reversal : LexicalSubstitution 0 scope.dimensionCount 0 scope.dimensionCount :=
  ⟨Fin.elim0, fun _ => lowerGuard⟩

private def geometry : LexicalSubstitution.Geometry scope scope reversal :=
  .ofMap (MixedSubstitution.pairDimension (forgetDimension terminal) (DependentPaths.scopedPosition scope lowerGuard))
    (fun index => by
      change Fin 1 at index
      have zero : index = 0 := Subsingleton.elim _ _
      subst index
      rfl)

private def ctx : SubstitutionContext :=
  ⟨scope, scope, reversal, geometry, .default scope, .default scope⟩

private def upperGuard : Dimension scope.dimensionCount := lowerGuard.subst reversal.dimension

private abbrev localContext (guard : Dimension scope.dimensionCount) :=
  (exterior scope guard).face.context

private abbrev localScope (guard : Dimension scope.dimensionCount) :=
  Telescope.face scope (exterior scope guard).face

private abbrev localDecls (guard : Dimension scope.dimensionCount) :=
  (VariableDeclarations.default scope).faceExtension (exterior scope guard).face

private def closedNat : ExpectedType terminal := ⟨fibrantNat, .given fibrantNat⟩

private abbrev natIn (context : Presheaf.{0}) := Lexical.ClosedTypeCatalogue.instantiate closedNat context

private abbrev base := natIn context

private abbrev part (guard : Dimension scope.dimensionCount) :=
  LexicalGlueSource.restrictedBase (exterior scope guard) base

private abbrev forwardType (guard : Dimension scope.dimensionCount) :=
  forwardGoal (exterior scope guard) base (part guard)

private def identityForward (guard : Dimension scope.dimensionCount) :=
  FamilyMap.identityFamily (part guard).type.family.projection

private def forwardReading (guard : Dimension scope.dimensionCount) {count : Nat}
    (site : Telescope (localContext guard) count) : SurfaceReading site :=
  .ofDecorated (.given (forwardType guard).expected.form (forwardFunction (identityForward guard)))

private def checkedForward (guard : Dimension scope.dimensionCount) :
    SurfaceAt (localScope guard) (forwardType guard).expected.form :=
  ⟨_, .convert (forwardType guard).expected.form (eqIso rfl) (forwardReading guard (localScope guard)).term, rfl⟩

private theorem checkedForward_exact (guard : Dimension scope.dimensionCount) :
    forwardMap (checkedForward guard).member = identityForward guard :=
  LexicalGlueSource.forwardMap_forwardFunction (identityForward guard)

private abbrev Certificate (guard : Dimension scope.dimensionCount) :=
  Data.FibreExtension (data := Data.fullFibreData (forwardMap (checkedForward guard).member)) (cof := Cofibrations.original)

private def firstCertificate : Certificate lowerGuard :=
  cast (congrArg (fun forward : FamilyMap (part lowerGuard).type.family.projection
    (part lowerGuard).type.family.projection (Map.identityMap (localContext lowerGuard)) =>
      Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original))
    (checkedForward_exact lowerGuard).symm)
    (FibrantIso.identity (part lowerGuard).type).asRelativeEquivalence.fibreExtension

private def terminalMap : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def baseCmp : Comparison base.type base.type ctx.geometry.map :=
  Comparison.factor terminalMap ctx.geometry.map (Comparison.canonical fibrantNat terminalMap)

private def partCmp : Comparison (part upperGuard).type (part lowerGuard).type
    (ctx.directGlueFace lowerGuard).geometry.map :=
  baseCmp.restrictSquare (forgetFace (exterior scope lowerGuard).face) (forgetFace (exterior scope upperGuard).face)
    (ctx.directGlueFace lowerGuard).geometry.map (ctx.directGlueFace_projects lowerGuard).symm

private theorem partSquare :
    (part upperGuard).type.family.projection.thenMap (ctx.directGlueFace lowerGuard).geometry.map =
      partCmp.map.value.thenMap (part lowerGuard).type.family.projection :=
  Map.equal_of_apply_eq fun value => (partCmp.map.over value).symm

private def forwardBody (guard : Dimension scope.dimensionCount) :=
  Section.recover (Comparison.canonical (part guard).type (part guard).type.family.projection)
    ⟨(identityForward guard).value, (identityForward guard).over⟩

private theorem forwardBody_projects (guard : Dimension scope.dimensionCount) {d : Nat}
    (point : (part guard).type.family.total.At d) :
    ((part guard).type.family.reindexFamilyMap (part guard).type.family.projection).value.apply
      ((forwardBody guard).member.apply point) = point :=
  Section.recover_value (Comparison.canonical (part guard).type (part guard).type.family.projection)
    ⟨(identityForward guard).value, (identityForward guard).over⟩ point

/-- The given forward sections compare at their actual dependent
function type. This uses the reflected face map and the generic part
member of the compared domain. -/
private theorem forwardsAgree : Section.Compares
    (glueForwardComparison ctx lowerGuard base base (part lowerGuard) (part upperGuard) baseCmp partCmp)
    (checkedForward lowerGuard).member (checkedForward upperGuard).member := by
  let firstProject := (part lowerGuard).type.family.projection
  let nextProject := (part upperGuard).type.family.projection
  let tail := partCmp.restrictSquare firstProject nextProject partCmp.map.value partSquare
  change Section.Compares (partCmp.pi tail) (lambda (forwardBody lowerGuard)) (lambda (forwardBody upperGuard))
  apply pi_substitute_lambda
  intro d point
  apply ((part lowerGuard).type.family.reindexLift firstProject).ext
  · exact ((tail.map.over ((forwardBody upperGuard).member.apply point)).trans
      (congrArg partCmp.map.value.apply ((forwardBody upperGuard).indexed point))).trans
      ((forwardBody lowerGuard).indexed (partCmp.map.value.apply point)).symm
  · exact (partCmp.restrictSquare_projects firstProject nextProject partCmp.map.value partSquare
      ((forwardBody upperGuard).member.apply point)).trans
      ((congrArg partCmp.map.value.apply (forwardBody_projects upperGuard point)).trans
        (forwardBody_projects lowerGuard (partCmp.map.value.apply point)).symm)

private def nextCertificate : Certificate upperGuard :=
  transportGlueLocalExtension ctx lowerGuard base base (part lowerGuard) (part upperGuard) baseCmp partCmp
    (checkedForward lowerGuard).member (checkedForward upperGuard).member forwardsAgree firstCertificate

private noncomputable def namedType (guard : Dimension scope.dimensionCount)
    {context : Presheaf.{0}} {count : Nat} (_site : Telescope context count) (label : Nat) :
    Option (ExpectedType context) := by
  classical
  exact if label = 0 then some (natIn context)
    else if same : context = localContext guard then
      if label = 1 then some (same.symm ▸ part guard) else none
    else none

private noncomputable def namedTerm (guard : Dimension scope.dimensionCount)
    {context : Presheaf.{0}} {count : Nat} (site : Telescope context count)
    (label : Nat) : Option (SurfaceReading site) := by
  classical
  by_cases same : context = localContext guard
  · subst context
    exact if label = 7 then some (forwardReading guard site) else none
  · exact none

private noncomputable def offer (guard : Dimension scope.dimensionCount) (certificate : Certificate guard)
    {context : Presheaf.{0}} {domain codomain : Small context}
    (forward : FamilyMap domain.family.projection codomain.family.projection (Map.identityMap context))
    (label : Nat) : Option (Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original)) := by
  classical
  by_cases sameContext : context = localContext guard
  · subst context
    by_cases sameDomain : domain = (part guard).type
    · subst domain
      by_cases sameCodomain : codomain = (part guard).type
      · subst codomain
        exact if selected : forward = forwardMap (checkedForward guard).member ∧ label = 0 then
          some (selected.1.symm ▸ certificate) else none
      · exact none
    · exact none
  · exact none

private theorem offers (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    offer guard certificate (forwardMap (checkedForward guard).member) 0 = some certificate := by
  classical
  simp [offer]

private noncomputable def host (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) : Host where
  lexical :=
    { conversions := registry
      typeName := namedType guard
      termName := namedTerm guard
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} forward label := offer guard certificate forward label

private def read (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    LexicalGlueSource.Reading scope guard :=
  ⟨⟨base, none⟩, ⟨part guard, none⟩, checkedForward guard, certificate⟩

private theorem forwardAt (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    Lexical.Checks (host guard certificate).lexical (localScope guard) (localDecls guard) (.name 7)
      (forwardType guard) (checkedForward guard) := by
  apply Lexical.Checks.convert
  · apply Lexical.Synthesizes.name
    change namedTerm guard (localScope guard) 7 = some (forwardReading guard (localScope guard))
    simp [namedTerm]
  · classical
    change (if same : (forwardType guard).expected.type = (forwardType guard).expected.type then
      some (eqIso same) else none) = some (eqIso rfl)
    rw [dite_eq_left rfl]

private theorem baseAt (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    Forms (host guard certificate) scope (.default scope) (.name (kind := .formation) 0) ⟨base, none⟩ :=
  .typeName rfl

private theorem partAt (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    Forms (host guard certificate) (localScope guard) (localDecls guard) (.name (kind := .formation) 1)
      ⟨part guard, none⟩ := by
  apply Forms.typeName
  change namedType guard (localScope guard) 1 = some (part guard)
  simp [namedType]

private def written : Expr .formation 0 scope.dimensionCount :=
  .glue lowerGuard (.name 0) (.name 1) (.name 7) 0

private noncomputable def moved : GluePremisesAcross (host upperGuard nextCertificate) ctx lowerGuard
    (read lowerGuard firstCertificate) ⟨base, none⟩ ⟨part upperGuard, none⟩ baseCmp partCmp (.name 7) 0 :=
  GluePremisesAcross.ofCanonical (forwardAt upperGuard nextCertificate) forwardsAgree (offers upperGuard nextCertificate)

private theorem originalForms :
    Forms (host lowerGuard firstCertificate) ctx.source ctx.sourceDecls written (read lowerGuard firstCertificate).asType :=
  .glue (baseAt lowerGuard firstCertificate) (partAt lowerGuard firstCertificate) (forwardAt lowerGuard firstCertificate)
    (offers lowerGuard firstCertificate)

private noncomputable def replayed :
    Rechecked (host upperGuard nextCertificate) ctx written (read lowerGuard firstCertificate).asType :=
  ⟨moved.reading.asType,
    .glue (baseAt upperGuard nextCertificate) (partAt upperGuard nextCertificate) moved.checked moved.offered,
    moved.comparison⟩

/-- Signed reversal changes the exposed endpoint of the actual
readings accepted by the direct checker on both sides. The replayed
formation uses the offered transported relative extension. -/
theorem signedProperFace :
    infer (host lowerGuard firstCertificate) ctx.source ctx.sourceDecls written = some (read lowerGuard firstCertificate).asType ∧
    infer (host upperGuard nextCertificate) ctx.target ctx.targetDecls (written.subst ctx.written) = some replayed.result ∧
    (read lowerGuard firstCertificate).formation.input.test.exposed (d := 0) ((), intervalEndpoint false) = true ∧
    (read lowerGuard firstCertificate).formation.input.test.exposed (d := 0) ((), intervalEndpoint true) = false ∧
    moved.reading.formation.input.test.exposed (d := 0) ((), intervalEndpoint false) = false ∧
    moved.reading.formation.input.test.exposed (d := 0) ((), intervalEndpoint true) = true ∧
    (host upperGuard nextCertificate).extension (ctx.directGlueFace lowerGuard).target
      (forwardMap moved.forward.member) 0 = some nextCertificate :=
  ⟨originalForms.accepts, replayed.accepts, rfl, rfl, rfl, rfl, moved.offered⟩

private def vertex (side : Bool) : context.At 0 :=
  ((), intervalEndpoint side)

private theorem reversedVertex : ctx.geometry.map.apply (vertex true) = vertex false := by
  refine Prod.ext ?_ ?_
  · rfl
  · change DependentPaths.coordinate (lowerGuard.subst (scope.dimensionSub (vertex true))) = intervalEndpoint false
    apply Quot.sound
    intro index valuation
    rfl

private def firstActive : (localContext lowerGuard).At 0 := ⟨vertex false, rfl⟩
private def nextActive : (localContext upperGuard).At 0 := ⟨vertex true, rfl⟩

private def baseSection : Section base.type :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def partSection (guard : Dimension scope.dimensionCount) : Section (part guard).type :=
  baseSection.pull (forgetFace (exterior scope guard).face)

private theorem fit (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    DependentGlue.Compatible (read guard certificate).formation.input baseSection (partSection guard) := by
  refine (DependentGlue.compatible_iff _ _ _).mpr ?_
  intro d site
  change (base.type.family.reindexFamilyMap (forgetFace (exterior scope guard).face)).value.apply
    ((forwardMap (checkedForward guard).member).value.apply ((partSection guard).member.apply site)) =
    baseSection.member.apply site.val
  rw [checkedForward_exact]
  exact Section.recover_value (Comparison.canonical base.type (forgetFace (exterior scope guard).face))
    (baseSection.along _) site

private def normalized (guard : Dimension scope.dimensionCount) (certificate : Certificate guard) :
    Section (read guard certificate).formation.type :=
  DependentGlue.introduce (read guard certificate).formation.input (read guard certificate).formation.extension
    baseSection (partSection guard) (fit guard certificate)

/-- The actual checked forward computation sends the chosen part
member into the base at each active vertex, with the same numeral. -/
theorem signedForwardReads :
    let first := read lowerGuard firstCertificate
    let next := moved.reading
    first.formation.input.forward.apply ((partSection lowerGuard).member.apply firstActive) =
        baseSection.member.apply (vertex false) ∧
      next.formation.input.forward.apply ((partSection upperGuard).member.apply nextActive) =
        baseSection.member.apply (vertex true) ∧
      baseCmp.map.value.apply (next.formation.input.forward.apply ((partSection upperGuard).member.apply nextActive)) =
        first.formation.input.forward.apply ((partSection lowerGuard).member.apply firstActive) := by
  let first := read lowerGuard firstCertificate
  let next := moved.reading
  have lower := (DependentGlue.compatible_iff first.formation.input baseSection (partSection lowerGuard)).mp
    (fit lowerGuard firstCertificate) firstActive
  have upper := (DependentGlue.compatible_iff next.formation.input baseSection (partSection upperGuard)).mp
    (fit upperGuard nextCertificate) nextActive
  refine ⟨lower, upper, ?_⟩
  exact (congrArg baseCmp.map.value.apply upper).trans ((show
    baseCmp.map.value.apply (baseSection.member.apply (vertex true)) =
      baseSection.member.apply (vertex false) by
    change (⟨ctx.geometry.map.apply (vertex true), (7 : Nat)⟩ : base.type.family.total.At 0) =
      ⟨vertex false, (7 : Nat)⟩
    exact Sigma.ext reversedVertex HEq.rfl).trans lower.symm)

private theorem compareBaseSection : Section.Compares baseCmp baseSection baseSection := fun _ => rfl

private theorem comparePartSection :
    Section.Compares partCmp (partSection lowerGuard) (partSection upperGuard) := by
  intro d site
  let firstFace := forgetFace (exterior scope lowerGuard).face
  let nextFace := forgetFace (exterior scope upperGuard).face
  let throughFace := (ctx.directGlueFace lowerGuard).geometry.map
  apply (base.type.family.reindexLift firstFace).ext
  · exact ((partCmp.map.over ((partSection upperGuard).member.apply site)).trans
      (congrArg throughFace.apply ((partSection upperGuard).indexed site))).trans
      ((partSection lowerGuard).indexed (throughFace.apply site)).symm
  · exact (baseCmp.restrictSquare_projects firstFace nextFace throughFace (ctx.directGlueFace_projects lowerGuard).symm
      ((partSection upperGuard).member.apply site)).trans
      ((congrArg baseCmp.map.value.apply (Section.recover_value (Comparison.canonical base.type nextFace)
        (baseSection.along nextFace) site)).trans ((compareBaseSection site.val).trans
          (Section.recover_value (Comparison.canonical base.type firstFace) (baseSection.along firstFace)
            (throughFace.apply site)).symm))

private theorem normalizedFields (guard : Dimension scope.dimensionCount) (certificate : Certificate guard)
    {d : Nat} (site : context.At d) :
    let input := (read guard certificate).formation.input
    let stored := input.normalizedGlueEncode.apply ((normalized guard certificate).member.apply site)
    stored.2.base = baseSection.member.apply site ∧
      ∀ {e : Nat} (probe : BoundSides.CubeSub d e) (active : input.face.holds (context.restrict site probe)),
        stored.2.pieces probe active = (partSection guard).member.apply ⟨context.restrict site probe, active⟩ := by
  let input := (read guard certificate).formation.input
  have readAfterWrite (value : input.glueData.Value site) :
      (input.normalizedGlueEncode.apply (input.normalizedGlueDecode.apply ⟨site, value⟩)).2 = value :=
    eq_of_heq ((Sigma.ext_iff.mp (input.normalizedGlueEncode_decode ⟨site, value⟩)).2)
  have readFields (value : input.glueData.Value site)
      (fields : value.base = baseSection.member.apply site ∧
        ∀ {e : Nat} (probe : BoundSides.CubeSub d e) (active : input.face.holds (context.restrict site probe)),
          value.pieces probe active = (partSection guard).member.apply ⟨context.restrict site probe, active⟩) :
      let stored := (input.normalizedGlueEncode.apply (input.normalizedGlueDecode.apply ⟨site, value⟩)).2
      stored.base = baseSection.member.apply site ∧
        ∀ {e : Nat} (probe : BoundSides.CubeSub d e) (active : input.face.holds (context.restrict site probe)),
          stored.pieces probe active = (partSection guard).member.apply ⟨context.restrict site probe, active⟩ := by
    dsimp only
    rw [readAfterWrite]
    exact fields
  exact readFields _ ⟨rfl, fun _ _ => rfl⟩

/-- The returned normalized comparison preserves the whole stored
value, including the face-local section at every restriction. Its
unglue readings at the two active vertices carry the original numeral. -/
theorem signedNormalizedReads :
    Section.Compares replayed.compares (normalized lowerGuard firstCertificate) (normalized upperGuard nextCertificate) ∧
      ((DependentGlue.unglue (read lowerGuard firstCertificate).formation.input
        (normalized lowerGuard firstCertificate)).member.apply (vertex false)).2 = (7 : Nat) ∧
      ((DependentGlue.unglue moved.reading.formation.input
        (normalized upperGuard nextCertificate)).member.apply (vertex true)).2 = (7 : Nat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d site
    let first := read lowerGuard firstCertificate
    let next := moved.reading
    let raw := glueRawComparison ctx lowerGuard first next baseCmp partCmp moved.forwardSquare
    let oldSite := ctx.geometry.map.apply site
    let oldValue := (normalized lowerGuard firstCertificate).member.apply oldSite
    let oldStored := first.formation.input.normalizedGlueEncode.apply oldValue
    let newValue := (normalized upperGuard nextCertificate).member.apply site
    let newStored := next.formation.input.normalizedGlueEncode.apply newValue
    have complete : raw.familyMap.value.apply newStored = oldStored := by
      refine Sigma.ext rfl (Data.Value.heq_components rfl ?_ ?_)
      · exact (congrArg baseCmp.map.value.apply (normalizedFields upperGuard nextCertificate site).1).trans
          ((compareBaseSection site).trans (normalizedFields lowerGuard firstCertificate oldSite).1.symm)
      · intro e probe before after
        let localSite : (localContext upperGuard).At e :=
          ⟨context.restrict site probe, (raw.sideActive probe).mpr after⟩
        let oldLocalSite : (localContext lowerGuard).At e := ⟨context.restrict oldSite probe, after⟩
        have sameSite : (ctx.directGlueFace lowerGuard).geometry.map.apply localSite = oldLocalSite :=
          Subtype.ext (ctx.geometry.map.natural site probe).symm
        exact (congrArg partCmp.map.value.apply ((normalizedFields upperGuard nextCertificate site).2 probe _)).trans
          ((comparePartSection localSite).trans ((congrArg (partSection lowerGuard).member.apply sameSite).trans
            ((normalizedFields lowerGuard firstCertificate oldSite).2 probe after).symm))
    exact (congrArg first.formation.input.normalizedGlueDecode.apply complete).trans
      (first.formation.input.normalizedPresentation.decode_encode oldValue)
  · exact congrArg Sigma.snd ((normalizedFields lowerGuard firstCertificate (vertex false)).1)
  · exact congrArg Sigma.snd ((normalizedFields upperGuard nextCertificate (vertex true)).1)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.GlueReplayExample
