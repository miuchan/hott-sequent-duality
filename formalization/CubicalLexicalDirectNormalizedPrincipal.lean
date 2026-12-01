import CubicalLexicalDirectMixedConversion
import CubicalLexicalDirectPrincipalSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open DependentPaths (endpointSite)
open CutBoundary (FullWall fullWallTarget)

/-- A normalized residual may need several legitimate steps. The
obligation is stated at independently specified roots, before
closing under actual dependent source positions. -/
def RootAnnotationSimulation (core : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls},
    core.moves first next → ContextSteps (mixedSourceRules core) first.normalizeAnnotations next.normalizeAnnotations

/-- Checking the root simulations suffices. Surrounding binders and
guards are literal and a changing Kan row remains in its own scope. -/
theorem coreAnnotationSimulation_iff_roots (core : RootRelation) :
    CoreAnnotationSimulation core ↔ RootAnnotationSimulation core := by
  constructor
  · intro lifts _ _ _ _ _ _ root
    exact lifts (.root root)
  · intro roots _ _ _ _ _ _ move
    induction move with
    | root atRoot => exact roots atRoot
    | ascribeBuilt type _ ih =>
      exact ih.lift (CutSource.ascribeBuilt (UniverseReduction.normalize type))
        (fun edge => .single (.ascribeBuilt _ edge))
    | ascribeBuiltCode code _ ih =>
      exact ih.lift (CutSource.ascribeBuiltCode (UniverseReduction.normalize code))
        (fun edge => .single (.ascribeBuiltCode _ edge))
    | cut ctx _ ih => exact ih.lift (CutSource.cut ctx) (fun edge => .single (.cut ctx edge))
    | lambda head _ ih => exact ih.lift (CutSource.lambda head) (fun edge => .single (.lambda head edge))
    | applyFn arg _ ih =>
      exact ih.lift (fun term => CutSource.apply term arg.normalizeAnnotations)
        (fun edge => .single (.applyFn _ edge))
    | applyArg fn _ ih =>
      exact ih.lift (CutSource.apply fn.normalizeAnnotations) (fun edge => .single (.applyArg _ edge))
    | pairLeft head tail right _ ih =>
      exact ih.lift (fun term => CutSource.pair head tail term right.normalizeAnnotations)
        (fun edge => .single (.pairLeft head tail _ edge))
    | pairRight head tail left _ ih =>
      exact ih.lift (CutSource.pair head tail left.normalizeAnnotations)
        (fun edge => .single (.pairRight head tail _ edge))
    | first _ ih => exact ih.lift CutSource.first (fun edge => .single (.first edge))
    | second _ ih => exact ih.lift CutSource.second (fun edge => .single (.second edge))
    | pathAbstract _ ih => exact ih.lift CutSource.pathAbstract (fun edge => .single (.pathAbstract edge))
    | pathLower family upper body _ ih =>
      exact ih.lift (fun term =>
        CutSource.pathAt (UniverseReduction.normalize family) term upper.normalizeAnnotations body.normalizeAnnotations)
        (fun edge => .single (.pathLower _ _ _ edge))
    | pathUpper family lower body _ ih =>
      exact ih.lift (fun term =>
        CutSource.pathAt (UniverseReduction.normalize family) lower.normalizeAnnotations term body.normalizeAnnotations)
        (fun edge => .single (.pathUpper _ _ _ edge))
    | pathBody family lower upper _ ih =>
      exact ih.lift (CutSource.pathAt (UniverseReduction.normalize family) lower.normalizeAnnotations upper.normalizeAnnotations)
        (fun edge => .single (.pathBody _ _ _ edge))
    | pathApply position _ ih =>
      exact ih.lift (fun term => CutSource.pathApply term position) (fun edge => .single (.pathApply position edge))
    | glueBase formed part _ ih =>
      exact ih.lift (fun term => CutSource.glue formed term part.normalizeAnnotations)
        (fun edge => .single (.glueBase formed _ edge))
    | gluePart formed base _ ih =>
      exact ih.lift (CutSource.glue formed base.normalizeAnnotations) (fun edge => .single (.gluePart formed _ edge))
    | unglue _ ih => exact ih.lift CutSource.unglue (fun edge => .single (.unglue edge))
    | composeCap family guards walls _ ih =>
      exact ih.lift (fun term =>
        CutSource.compose (UniverseReduction.normalize family) term guards (fun i => (walls i).normalizeAnnotations))
        (fun edge => .single (.composeCap _ guards _ edge))
    | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
      let initial := fun i => (before i).normalizeAnnotations
      let target := fun i => (after i).normalizeAnnotations
      have changed := ContextSteps.composeWall_path guards initial (UniverseReduction.normalize family)
        cap.normalizeAnnotations index ih
      have table := eq_replaceWall_of_others guards initial target index
        (fun row different => congrArg normalizeAnnotations (others row different))
      change ContextSteps (mixedSourceRules core)
        (CutSource.compose (UniverseReduction.normalize family) cap.normalizeAnnotations guards initial)
        (CutSource.compose (UniverseReduction.normalize family) cap.normalizeAnnotations guards target)
      rw [table]
      exact changed

section Ordinary

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- Recheck the actual normalized binder body and argument. Equality
is needed only for the converted section at the selected domain.
The original script and cut index then appear literally on both sides. -/
theorem normalizedLambdaRoot {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg : CutSource scope decls}
    (script : LexicalTerm count scope.dimensionCount) (original : Section domain)
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {selected : SurfaceAt scope head}
    (bodyAt : Derives host body.normalizeAnnotations bodyRead)
    (argAt : Derives host arg.normalizeAnnotations argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some selected)
    (sameMember : original = selected.member) :
    PrincipalRoot host (CutSource.apply (.lambda head body) arg).normalizeAnnotations
      (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body).normalizeAnnotations := by
  subst original
  exact .lambda bodyAt argAt chosen script

private def retainedCut (source : CutSource scope decls) : Option SubstitutionContext :=
  match source with
  | .cut ctx _ => some ctx
  | _ => none

private def retainedMap (ctx : SubstitutionContext) : Σ old : Presheaf.{0}, Σ current : Presheaf.{0}, Map current old :=
  ⟨ctx.old, ctx.new, ctx.geometry.map⟩

private theorem singleTerm_member_eq {domain : Small context} {head : Derivation context domain}
    {first next : LexicalTerm count scope.dimensionCount} {left right : Section domain}
    (same : SubstitutionContext.singleTerm decls head first left = SubstitutionContext.singleTerm decls head next right) :
    left = right := by
  apply section_eq_of_member
  have maps := congrArg retainedMap same
  simpa only [retainedMap, SubstitutionContext.singleTerm, LexicalSubstitution.Geometry.singleTerm,
    Sigma.mk.injEq, heq_eq_eq, true_and] using maps

private theorem lambdaWitness {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg target : CutSource scope decls}
    (move : PrincipalRoot host (CutSource.apply (.lambda head body) arg) target) :
    ∃ (bodyReading : SurfaceReading (.term scope domain)) (argReading : SurfaceReading scope)
      (selected : SurfaceAt scope head) (script : LexicalTerm count scope.dimensionCount),
      Derives host body bodyReading ∧ Derives host arg argReading ∧
        argReading.coerce host.lexical.conversions head = some selected ∧
        target = .cut (SubstitutionContext.singleTerm decls head script selected.member) body := by
  cases move with
  | lambda bodyAt argAt chosen script => exact ⟨_, _, _, script, bodyAt, argAt, chosen, rfl⟩

/-- A new principal root can give the specified normalized beta
residual exactly when the two operands recheck and the actual
chosen argument section agrees. The necessary direction reads this
section back from the literal substitution index of the cut. -/
theorem normalizedLambdaRoot_iff {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg : CutSource scope decls}
    (script : LexicalTerm count scope.dimensionCount) (original : Section domain) :
    PrincipalRoot host (CutSource.apply (.lambda head body) arg).normalizeAnnotations
      (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body).normalizeAnnotations ↔
    ∃ (bodyReading : SurfaceReading (.term scope domain)) (argReading : SurfaceReading scope)
      (selected : SurfaceAt scope head),
      Derives host body.normalizeAnnotations bodyReading ∧ Derives host arg.normalizeAnnotations argReading ∧
        argReading.coerce host.lexical.conversions head = some selected ∧ original = selected.member := by
  constructor
  · intro move
    have normalized : PrincipalRoot host (CutSource.apply (.lambda head body.normalizeAnnotations) arg.normalizeAnnotations)
        (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body.normalizeAnnotations) := move
    obtain ⟨bodyRead, argRead, selected, scriptAt, bodyAt, argAt, converted, target⟩ := lambdaWitness normalized
    have cutIndex := Option.some.inj (congrArg retainedCut target)
    exact ⟨bodyRead, argRead, selected, bodyAt, argAt, converted, singleTerm_member_eq cutIndex⟩
  · rintro ⟨_, _, _, bodyAt, argAt, converted, agrees⟩
    exact normalizedLambdaRoot script original bodyAt argAt converted agrees

/-- This check compares only the particular sections being substituted.
All formation, argument and conversion evidence is selected by the
ordinary checker in the normalized scopes. -/
def checkNormalizedLambda (host : Host) {domain : Small context} (head : Derivation context domain)
    (body : CutSource (.term scope domain) (decls.termExtension head)) (arg : CutSource scope decls)
    (script : LexicalTerm count scope.dimensionCount) (original : Section domain)
    (sameArgument : ∀ next : Section domain, Decidable (original = next)) :
    Option (ULift.{1} (PLift (PrincipalRoot host (CutSource.apply (.lambda head body) arg).normalizeAnnotations
      (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body).normalizeAnnotations))) := do
  let bodyRead : {read : SurfaceReading (.term scope domain) // eliminate host body.normalizeAnnotations = some read} ←
    (eliminate host body.normalizeAnnotations).attach
  let argRead : {read : SurfaceReading scope // eliminate host arg.normalizeAnnotations = some read} ←
    (eliminate host arg.normalizeAnnotations).attach
  let selected : {member : SurfaceAt scope head // argRead.val.coerce host.lexical.conversions head = some member} ←
    (argRead.val.coerce host.lexical.conversions head).attach
  match sameArgument selected.val.member with
  | isTrue agrees => some ⟨⟨normalizedLambdaRoot script original
      (eliminate_reflects host _ _ bodyRead.property) (eliminate_reflects host _ _ argRead.property)
      selected.property agrees⟩⟩
  | isFalse _ => none

theorem checkNormalizedLambda_exact (host : Host) {domain : Small context} (head : Derivation context domain)
    (body : CutSource (.term scope domain) (decls.termExtension head)) (arg : CutSource scope decls)
    (script : LexicalTerm count scope.dimensionCount) (original : Section domain)
    (sameArgument : ∀ next : Section domain, Decidable (original = next)) :
    (checkNormalizedLambda host head body arg script original sameArgument).isSome ↔
      PrincipalRoot host (CutSource.apply (.lambda head body) arg).normalizeAnnotations
        (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body).normalizeAnnotations := by
  constructor
  · intro yes
    obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp yes
    exact found.down.down
  · intro principal
    obtain ⟨bodyRead, argRead, selected, bodyAt, argAt, chosen, agrees⟩ :=
      (normalizedLambdaRoot_iff script original).mp principal
    unfold checkNormalizedLambda
    rw [Option.attach_eq_some _ ⟨bodyRead, bodyAt.accepts⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨argRead, argAt.accepts⟩]
    simp only [Option.bind_some]
    rw [Option.attach_eq_some _ ⟨selected, chosen⟩]
    simp only [Option.bind_some]
    cases result : sameArgument selected.member with
    | isTrue _ => rfl
    | isFalse different => exact (different agrees).elim

/-- To compare two selected sections it is enough to compare the
values at the generating cubes, in their actual total-space fibres. -/
def compareSelectedSections {domain : Small context} (generators : FiniteGenerators context)
    (tests : ∀ site ∈ generators.sites, DecidableEq (domain.family.total.At site.1))
    (first next : Section domain) : Bool :=
  generators.sites.attach.all fun site =>
    @decide _ (tests site.val site.property (first.member.apply site.val.2) (next.member.apply site.val.2))

theorem compareSelectedSections_exact {domain : Small context} (generators : FiniteGenerators context)
    (tests : ∀ site ∈ generators.sites, DecidableEq (domain.family.total.At site.1))
    (first next : Section domain) :
    compareSelectedSections generators tests first next = true ↔ first = next := by
  unfold compareSelectedSections
  rw [List.all_eq_true]
  constructor
  · intro checked
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d site
    obtain ⟨generator, listed, probe, exactSite⟩ := generators.covers site
    have agrees : first.member.apply generator.2 = next.member.apply generator.2 :=
      @of_decide_eq_true _ (tests generator listed _ _)
        (checked ⟨generator, listed⟩ (List.mem_attach _ _))
    rw [← exactSite, ← first.member.natural, ← next.member.natural, agrees]
  · rintro rfl data _
    exact @decide_eq_true _ (tests data.val data.property _ _) rfl

def decideSelectedSectionEq {domain : Small context} (generators : FiniteGenerators context)
    (tests : ∀ site ∈ generators.sites, DecidableEq (domain.family.total.At site.1))
    (first next : Section domain) : Decidable (first = next) :=
  if correct : compareSelectedSections generators tests first next = true then
    isTrue ((compareSelectedSections_exact generators tests first next).mp correct)
  else
    isFalse (fun agree => correct ((compareSelectedSections_exact generators tests first next).mpr agree))

theorem checkNormalizedLambda_finite_exact (host : Host) {domain : Small context}
    (head : Derivation context domain) (generators : FiniteGenerators context)
    (tests : ∀ site ∈ generators.sites, DecidableEq (domain.family.total.At site.1))
    (body : CutSource (.term scope domain) (decls.termExtension head)) (arg : CutSource scope decls)
    (script : LexicalTerm count scope.dimensionCount) (original : Section domain) :
    (checkNormalizedLambda host head body arg script original (decideSelectedSectionEq generators tests original)).isSome ↔
      PrincipalRoot host (CutSource.apply (.lambda head body) arg).normalizeAnnotations
        (CutSource.cut (SubstitutionContext.singleTerm decls head script original) body).normalizeAnnotations :=
  checkNormalizedLambda_exact host head body arg script original (decideSelectedSectionEq generators tests original)

theorem normalizedComputedPathRoot
    {body : CutSource scope.dimension decls.dimensionExtension} {read : SurfaceReading scope.dimension}
    (bodyAt : Derives host body.normalizeAnnotations read) (position : Dimension scope.dimensionCount) :
    PrincipalRoot host (CutSource.pathApply (.pathAbstract (decls := decls) body) position).normalizeAnnotations
      (CutSource.cut (SubstitutionContext.singleDimension decls position) body).normalizeAnnotations :=
  .path bodyAt position

section DeclaredPath

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}

/-- The actual checked normalized family, endpoints and line verify
the literal projected declared-Path beta residual. -/
theorem normalizedDeclaredPathRoot
    (checked : CheckedDeclaredPath host (UniverseReduction.normalize family)
      lower.normalizeAnnotations upper.normalizeAnnotations body.normalizeAnnotations)
    (position : Dimension scope.dimensionCount) :
    PrincipalRoot host (CutSource.pathApply (.pathAt family lower upper body) position).normalizeAnnotations
      (CutSource.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)).normalizeAnnotations :=
  .declaredPath checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position

/-- The geometry of the selected endpoint is unchanged. Its
normalized written type is checked at the actual pull of the
rechecked family before the endpoint rule fires. -/
theorem normalizedEndpointRoot
    (checked : CheckedDeclaredPath host (UniverseReduction.normalize family)
      lower.normalizeAnnotations upper.normalizeAnnotations body.normalizeAnnotations)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {written : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls (UniverseReduction.normalize written)
      ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩, none⟩) :
    PrincipalRoot host (CutSource.pathApply (.pathAt family lower upper body) position).normalizeAnnotations
      (CutSource.ascribeBuilt written (if side then upper else lower)).normalizeAnnotations := by
  cases side with
  | false => exact .endpoint checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position false atEnd endpointAt
  | true => exact .endpoint checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position true atEnd endpointAt

private def intervalValueKey (value : DependentPaths.Interval.At d) : Nat :=
  (SyntaxKey.dimensionTree (NeutralSpines.DimensionCode.fromInterval.apply value).val).number

private theorem intervalValueKey_inj {first next : DependentPaths.Interval.At d}
    (same : intervalValueKey first = intervalValueKey next) : first = next := by
  have codes : NeutralSpines.DimensionCode.fromInterval.apply first =
      NeutralSpines.DimensionCode.fromInterval.apply next :=
    Subtype.ext ((SyntaxKey.dimensionTree_eq _ _).mp (SyntaxKey.Tree.number_inj same))
  exact (DimensionCode.denote_reflect first).symm.trans
    ((congrArg (fun code => DimensionCode.toInterval.apply code) codes).trans (DimensionCode.denote_reflect next))

/-- Finite generators decide equality of actual interval maps,
including their restrictions at all generalized sites. The tests at
the generators use canonical finite dimension codes. -/
def compareIntervalMaps (generators : FiniteGenerators context) (first next : Map context DependentPaths.Interval) : Bool :=
  generators.sites.all fun site => decide (intervalValueKey (first.apply site.2) = intervalValueKey (next.apply site.2))

theorem compareIntervalMaps_exact (generators : FiniteGenerators context)
    (first next : Map context DependentPaths.Interval) :
    compareIntervalMaps generators first next = true ↔ first = next := by
  unfold compareIntervalMaps
  rw [List.all_eq_true]
  constructor
  · intro tests
    apply Map.equal_of_apply_eq
    intro d site
    obtain ⟨generator, listed, probe, atSite⟩ := generators.covers site
    have same := intervalValueKey_inj (of_decide_eq_true (tests generator listed))
    rw [← atSite, ← first.natural, ← next.natural, same]
  · rintro rfl generator listed
    exact decide_eq_true rfl

def finiteEndpointTest (generators : FiniteGenerators context) (position : Dimension scope.dimensionCount) (side : Bool) : Bool :=
  compareIntervalMaps generators (WrittenPosition.ofScoped scope position).interpret (DependentPaths.endpointPosition context side)

theorem finiteEndpointTest_exact (generators : FiniteGenerators context) (position : Dimension scope.dimensionCount) (side : Bool) :
    finiteEndpointTest generators position side = true ↔ Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side :=
  (compareIntervalMaps_exact _ _ _).trans (Geometry.atEndpoint_iff _ _).symm

structure RecheckedEndpoint (position : Dimension scope.dimensionCount) (side : Bool)
    (written : Expr .formation count scope.dimensionCount) : Type 1 where
  checked : CheckedDeclaredPath host (UniverseReduction.normalize family)
    lower.normalizeAnnotations upper.normalizeAnnotations body.normalizeAnnotations
  atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side
  typeAt : Forms host scope decls (UniverseReduction.normalize written)
    ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩, none⟩

/-- For the nominated endpoint, execute the geometric test, check
the normalized actual path operands and family, and recheck the
written endpoint annotation at the selected pulled formation. -/
def recheckNormalizedEndpoint (generators : FiniteGenerators context) (tests : KanRootTests host)
    (position : Dimension scope.dimensionCount) (side : Bool) (written : Expr .formation count scope.dimensionCount) :
    Option (RecheckedEndpoint (host := host) (family := family) (lower := lower) (upper := upper) (body := body)
      position side written) := do
  if accepted : finiteEndpointTest (scope := scope) generators position side = true then
    let path ← checkDeclaredPath host (UniverseReduction.normalize family)
      lower.normalizeAnnotations upper.normalizeAnnotations body.normalizeAnnotations
    let endpoint ← tests.checkAnnotation scope decls (UniverseReduction.normalize written)
      ⟨_, .pull path.ambient.expected.form (endpointSite context side)⟩
    match endpoint with
    | ⟨none, typed⟩ => some ⟨path, (finiteEndpointTest_exact generators position side).mp accepted, typed⟩
    | ⟨some _, _⟩ => none
  else none

theorem recheckNormalizedEndpoint_exact (generators : FiniteGenerators context) (tests : KanRootTests host)
    (position : Dimension scope.dimensionCount) (side : Bool) (written : Expr .formation count scope.dimensionCount) :
    (recheckNormalizedEndpoint (family := family) (lower := lower) (upper := upper) (body := body)
      generators tests position side written).isSome ↔
    Nonempty (RecheckedEndpoint (host := host) (family := family) (lower := lower) (upper := upper) (body := body)
      position side written) := by
  constructor
  · intro someAt
    obtain ⟨checked, _⟩ := Option.isSome_iff_exists.mp someAt
    exact ⟨checked⟩
  · rintro ⟨result⟩
    have visible := (finiteEndpointTest_exact generators position side).mpr result.atEnd
    unfold recheckNormalizedEndpoint
    rw [dite_eq_left visible, checkDeclaredPath_complete result.checked]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tests.checkAnnotation_complete ⟨none, result.typeAt⟩]
    rfl

theorem RecheckedEndpoint.principal
    {position : Dimension scope.dimensionCount} {side : Bool} {written : Expr .formation count scope.dimensionCount}
    (result : RecheckedEndpoint (host := host) (family := family) (lower := lower) (upper := upper) (body := body)
      position side written) :
    PrincipalRoot host (CutSource.pathApply (.pathAt family lower upper body) position).normalizeAnnotations
      (CutSource.ascribeBuilt written (if side then upper else lower)).normalizeAnnotations :=
  normalizedEndpointRoot result.checked position side result.atEnd result.typeAt

end DeclaredPath
end Ordinary

section Kan

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {arity : Nat} (family : Expr .formation count (scope.dimensionCount + 1))
variable (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
variable (walls : ∀ i, WallSource (decls := decls) guards i)

def KanAnnotations.normalize (choice : KanAnnotations scope) : KanAnnotations scope :=
  ⟨UniverseReduction.normalize choice.wall, UniverseReduction.normalize choice.upper⟩

abbrev NormalizedKanHead :=
  CheckedKanHead host (UniverseReduction.normalize family) cap.normalizeAnnotations guards
    (fun i => (walls i).normalizeAnnotations)

/-- Recheck one specified row after normalizing the family,
operands, and both written annotations. Fullness still comes from
the actual finite generators of the unchanged geometric context. -/
def recheckNormalizedKan (generators : FiniteGenerators context) (tests : KanRootTests host)
    (index : Fin arity) (choice : KanAnnotations scope) :
    Option ((checked : NormalizedKanHead (host := host) family cap guards walls) ×
      KanRootCertificate checked index choice.normalize) := do
  let head ← checkKanHead host (UniverseReduction.normalize family) cap.normalizeAnnotations guards
    (fun i => (walls i).normalizeAnnotations)
  let cert ← checkKanAlternative generators tests head index choice.normalize
  return ⟨head, cert⟩

theorem recheckNormalizedKan_exact (generators : FiniteGenerators context) (tests : KanRootTests host)
    (index : Fin arity) (choice : KanAnnotations scope) :
    (recheckNormalizedKan family cap guards walls generators tests index choice).isSome ↔
      ∃ head : NormalizedKanHead (host := host) family cap guards walls,
        Nonempty (KanRootCertificate head index choice.normalize) := by
  constructor
  · intro found
    obtain ⟨⟨head, verified⟩, _⟩ := Option.isSome_iff_exists.mp found
    exact ⟨head, ⟨verified⟩⟩
  · rintro ⟨head, ⟨cert⟩⟩
    unfold recheckNormalizedKan
    rw [checkKanHead_complete head]
    simp only [Option.bind_eq_bind, Option.bind_some, checkKanAlternative_complete generators tests cert, pure]
    rfl

/-- Either proof of fullness determines the same cut, since fullness
is a proposition. Thus the new accepted root returns literally the
projection of the old residual for this row and annotation pair. -/
theorem normalizedKanRoot (index : Fin arity) (choice : KanAnnotations scope)
    (wasFull : FullWall (guards index))
    (head : NormalizedKanHead (host := host) family cap guards walls)
    (cert : KanRootCertificate head index choice.normalize) :
    PrincipalRoot host (CutSource.compose family cap guards walls).normalizeAnnotations
      (fullWallTarget (guards index) wasFull (walls index) choice.wall choice.upper).normalizeAnnotations :=
  cert.principal

end Kan

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
