import CubicalLexicalDirectCuts
import CubicalLexicalDirectCutFrames

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

/-- A principal calculation compares the whole native reading of two
checked terms in the same written telescope. -/
structure PrincipalComputation (host : Host) {decls : VariableDeclarations scope}
    (source target : CutSource scope decls) where
  before : SurfaceReading scope
  after : SurfaceReading scope
  sourceAt : CutSource.Derives host source before
  targetAt : CutSource.Derives host target after
  reads : before.inferredMember = after.inferredMember

theorem PrincipalComputation.compiles {host : Host} {decls : VariableDeclarations scope}
    {source target : CutSource scope decls} (checked : PrincipalComputation host source target) :
    ∃ (first next : ParameterSurface scope),
      CutSource.compile host source = some first ∧ CutSource.compile host target = some next ∧
      first.CutFreeSyntax ∧ next.CutFreeSyntax ∧
      (∀ receiver, first.infer receiver = some checked.after.inferredMember ∧
        next.infer receiver = some checked.after.inferredMember) ∧
      first.ruleTree = checked.before.term.ruleTree ∧ next.ruleTree = checked.after.term.ruleTree := by
  obtain ⟨first, accepted, free, firstReads, firstTree⟩ := CutSource.compile_exact checked.sourceAt
  obtain ⟨next, acceptedNext, freeNext, nextReads, nextTree⟩ := CutSource.compile_exact checked.targetAt
  exact ⟨first, next, accepted, acceptedNext, free, freeNext,
    fun receiver => ⟨(firstReads receiver).trans (congrArg some checked.reads), nextReads receiver⟩, firstTree, nextTree⟩

section Glue

variable {host : Host} {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
variable {base : CutSource scope decls}
variable {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
variable {whole : SurfaceReading scope} {localPart : SurfaceReading (.face scope formed.input.face)}
variable (boundary : GluePremises host.lexical formed whole localPart)

def GluePremises.unglued : SurfaceReading scope :=
  .ofDecorated (.unglue formed (ExpectedType.introduceGlue formed boundary.whole boundary.localPart boundary.fits).term)

theorem GluePremises.unglue_selected :
    boundary.result.unglue = some boundary.unglued :=
  SurfaceReading.unglue_visible formed _ rfl

theorem GluePremises.unglue_reading :
    boundary.unglued.inferredMember = ⟨formed.input.base, boundary.whole.member, formed.base⟩ := by
  change InferredMember.mk formed.input.base (DependentGlue.unglue formed.input
    (DependentGlue.introduce formed.input formed.extension boundary.whole.member boundary.localPart.member boundary.fits))
    formed.base = _
  exact congrArg (fun member => InferredMember.mk formed.input.base member formed.base)
    (section_eq_of_member (DependentGlue.unglue_beta formed.input formed.extension
      boundary.whole.member boundary.localPart.member boundary.fits))

theorem GluePremises.unglue_tree :
    boundary.unglued.term.ruleTree = .node .unglue [.node .glue [boundary.whole.term.ruleTree, boundary.localPart.term.ruleTree]] :=
  rfl

/-- The reduct reuses exactly the checked base conversion of Glue
introduction. This accounts for registries whose chosen conversion
does more than an identity cast. -/
def unglueGlue {baseCode : Expr .formation count scope.dimensionCount} {metadata}
    (baseType : Forms host scope decls baseCode ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    (baseAt : CutSource.Derives host base whole) (partAt : CutSource.Derives host part localPart) :
    PrincipalComputation host (.unglue (.glue formed base part)) (.ascribeBuilt baseCode base) where
  before := boundary.unglued
  after := .ofDecorated boundary.whole.term
  sourceAt := .unglue (.glue baseAt partAt boundary) boundary.unglue_selected
  targetAt := .ascribeBuilt baseType baseAt boundary.baseChecked
  reads := boundary.unglue_reading.trans (SurfaceAt.literalReading boundary.whole).symm

/-- Reflect an actual successful check of the redex. Its checked
boundary and visible Glue selection are recovered from the run. -/
theorem unglueGlue_ofAccepted {baseCode : Expr .formation count scope.dimensionCount} {metadata}
    (baseType : Forms host scope decls baseCode ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
    {actual : SurfaceReading scope}
    (accepted : CutSource.eliminate host (.unglue (.glue formed base part)) = some actual) :
    ∃ checked : PrincipalComputation host (.unglue (.glue formed base part)) (.ascribeBuilt baseCode base),
      checked.before = actual := by
  have derivation := (CutSource.eliminate_iff host _ _).mp accepted
  cases derivation with
  | unglue introAt picked =>
    cases introAt with
    | glue baseAt partAt boundary =>
      exact ⟨unglueGlue boundary baseType baseAt partAt, Option.some.inj (boundary.unglue_selected.symm.trans picked)⟩

end Glue

/-- If the exact checked base already has the declared formation and
its actual conversion query returns identity, the bare source base
term is itself the reduct. -/
def unglueGlueIdentity {host : Host} {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
    {base : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    {whole : SurfaceAt scope formed.base} {localPart : SurfaceReading (.face scope formed.input.face)}
    (boundary : GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : CutSource.Derives host base (.ofDecorated whole.term))
    (partAt : CutSource.Derives host part localPart)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) :
    PrincipalComputation host (.unglue (.glue formed base part)) base := by
  let trivial : SurfaceAt scope formed.base :=
    ⟨_, .convert formed.base (FibrantIso.identity formed.input.base) whole.term, rfl⟩
  have got : (SurfaceReading.ofDecorated whole.term).coerce host.lexical.conversions formed.base = some trivial :=
    ((SurfaceReading.ofDecorated whole.term).coerce_exact host.lexical.conversions formed.base trivial).mpr
      ⟨_, identity, rfl⟩
  have exactBase := Option.some.inj (boundary.baseChecked.symm.trans got)
  have member : boundary.whole.member = whole.member :=
    (congrArg SurfaceAt.member exactBase).trans (section_eq_of_member (Map.equal_of_apply_eq (fun _ => rfl)))
  refine ⟨boundary.unglued, .ofDecorated whole.term,
    .unglue (.glue baseAt partAt boundary) boundary.unglue_selected, baseAt, ?_⟩
  exact (boundary.unglue_reading.trans (congrArg (fun member =>
    InferredMember.mk formed.input.base member formed.base) member)).trans (SurfaceAt.literalReading whole).symm

section FullWall

open DependentPaths (Ambient endpointSite genericSite generic_endpoint)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open BoundSides (CubeSub)

def FullWall (guard : WrittenFace scope) : Prop :=
  ∀ {d : Nat} (site : context.At d), guard.interpret.face.holds site

private def insertFullFace (guard : WrittenFace scope) (full : FullWall guard) :
    Geometry (.face scope guard.interpret.face) scope LexicalSubstitution.identity :=
  Geometry.ofMap (MixedSubstitution.insertFace (Map.identityMap context) guard.interpret.face full)
    (fun index => (Map.equal_of_apply_eq (fun _ => rfl)).trans (LexicalSubstitution.position_literal scope index).symm)

/-- The reduct specializes the actual selected whole wall at the
upper endpoint. The context map enters the face using its fullness
proof and specializes the fresh interval variable to one. -/
def upperWallCut (decls : VariableDeclarations scope) (guard : WrittenFace scope) (full : FullWall guard) :
    SubstitutionContext :=
  let geometry := (Geometry.singleDimension (.face scope guard.interpret.face) .top).thenDo (insertFullFace guard full)
  ⟨.dimension (.face scope guard.interpret.face), scope, _, geometry,
    (decls.faceExtension guard.interpret.face).dimensionExtension, decls⟩

theorem upperWallCut_projects (decls : VariableDeclarations scope) (guard : WrittenFace scope) (full : FullWall guard) :
    (upperWallCut decls guard full).geometry.map.thenMap guard.interpret.includeInterval = endpointSite context true :=
  Map.equal_of_apply_eq fun _ => rfl

private def upperWallProjection (decls : VariableDeclarations scope) (guard : WrittenFace scope) (full : FullWall guard)
    (ambient : Ambient context) :
    Comparison ((ambient.reindex guard.interpret.includeInterval).reindex (upperWallCut decls guard full).geometry.map)
      ambient (endpointSite context true) :=
  upperWallCut_projects decls guard full ▸ successiveProjection ambient guard.interpret.includeInterval
    (upperWallCut decls guard full).geometry.map

/-- The cut first retains two written pulls. Compare it over
identity to the native upper formation used by Kan composition. -/
def upperWallFrame (decls : VariableDeclarations scope) (guard : WrittenFace scope) (full : FullWall guard)
    (ambient : Ambient context) :
    Comparison ((ambient.reindex guard.interpret.includeInterval).reindex (upperWallCut decls guard full).geometry.map)
      (ambient.reindex (endpointSite context true)) (Map.identityMap context) :=
  (Comparison.canonical ambient (endpointSite context true)).compareAlong
    (upperWallProjection decls guard full ambient)

private theorem relabelTotal {old new : Presheaf.{0}} {type : Small old} {moved : Small new}
    {before after : Map new old} (maps : before = after) (comparison : Comparison moved type before) :
    (maps ▸ comparison : Comparison moved type after).map.value = comparison.map.value := by
  subst after
  rfl

private theorem upperWallFrame_projects (decls : VariableDeclarations scope) (guard : WrittenFace scope)
    (full : FullWall guard) (ambient : Ambient context) :
    (upperWallFrame decls guard full ambient).map.value.thenMap
        (ambient.family.reindexFamilyMap (endpointSite context true)).value =
      (successiveProjection ambient guard.interpret.includeInterval (upperWallCut decls guard full).geometry.map).map.value :=
  (Comparison.compareAlong_totalMap (change := Map.identityMap context)
    (Comparison.canonical ambient (endpointSite context true)) (upperWallProjection decls guard full ambient)).trans
    (relabelTotal (upperWallCut_projects decls guard full)
      (successiveProjection ambient guard.interpret.includeInterval (upperWallCut decls guard full).geometry.map))

variable {host : Host} {decls : VariableDeclarations scope} {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {cap : SurfaceReading scope} {operands : KanOperands scope}

/-- The actual checked whole-wall restriction, transported to the
upper formation, is the exact section computed by composition. The
Kan law is applied at the identity probe of each generalized site. -/
theorem KanPremises.upperWall_member (boundary : KanPremises host.lexical ambient cap operands)
    (index : Fin operands.arity) (full : FullWall (operands.guards index)) :
    convert (upperWallFrame decls (operands.guards index) full ambient.expected.type).identityIso
      ((boundary.walls index).member.pull (upperWallCut decls (operands.guards index) full).geometry.map) =
      DependentKan.compose boundary.fits := by
  let face := operands.faces index
  let line := (boundary.walls index).member
  let cut := (upperWallCut decls (operands.guards index) full).geometry.map
  let family := ambient.expected.type
  let compare := upperWallFrame decls (operands.guards index) full family
  let upper := convert compare.identityIso (line.pull cut)
  let project := (family.family.reindexFamilyMap (endpointSite context true)).value
  let intoLine := Comparison.canonical (family.reindex face.includeInterval) cut
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let active : face.face.context.At d := ⟨site, full site⟩
  have projects : project.apply (upper.member.apply site) = (DependentKan.sideMember face line).apply (cut.apply site) := by
    have control := congrArg
      (fun (map : Map ((family.reindex face.includeInterval).reindex cut).family.total family.family.total) =>
        map.apply ((line.pull cut).member.apply site))
      (upperWallFrame_projects decls (operands.guards index) full family)
    exact (congrArg project.apply (compare.identityIso_forward ((line.pull cut).member.apply site))).trans
      (control.trans (congrArg (family.family.reindexFamilyMap face.includeInterval).value.apply
        (Section.recover_value intoLine (line.along cut) site)))
  have endpoint : cut.apply site =
      (Russell.UATransport.intervalProduct face.face.context).restrict (genericSite face.face.context active)
        (CubeSub.close true) := (generic_endpoint face.face.context active true).symm
  have row := DependentKan.compose_on_row boundary.fits site (CubeSub.identity : CubeSub d d) index
    (full (context.restrict site CubeSub.identity))
  rw [family.family.total.identity] at row
  have same : (⟨context.restrict site CubeSub.identity, full (context.restrict site CubeSub.identity)⟩ :
      face.face.context.At d) = active :=
    Subtype.ext (context.identity site)
  rw [same] at row
  apply (family.family.reindexLift (endpointSite context true)).ext
  · exact (upper.indexed site).trans ((DependentKan.compose boundary.fits).indexed site).symm
  · exact projects.trans ((congrArg (DependentKan.sideMember face line).apply endpoint).trans
      (((DependentKan.sideMember face line).natural (genericSite face.face.context active) (CubeSub.close true)).symm.trans
        row.symm))

/-- The written reduct of a full-face composition checks the whole
selected wall at its box formation, cuts it at one, then reassociates
the two pulls by one explicit, canonically compared ascription. -/
def fullWallTarget (guard : WrittenFace scope) (full : FullWall guard)
    (wall : CutSource (.dimension (.face scope guard.interpret.face))
      (decls.faceExtension guard.interpret.face).dimensionExtension)
    (wallType : Expr .formation count (scope.dimensionCount + 1))
    (upperType : Expr .formation count scope.dimensionCount) : CutSource scope decls :=
  .ascribeBuilt upperType (.cut (upperWallCut decls guard full) (.ascribeBuilt wallType wall))

/-- Full-face Kan computation through the actual checked wall and
endpoint cut. The host needs to offer only the canonical pullback
conversion at the target ascription. -/
def kanFullFace {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {capCode : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : CutSource.Derives host capCode cap)
    (wallsAt : ∀ i, CutSource.Derives host (walls i) (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation count (scope.dimensionCount + 1)}
    {upperType : Expr .formation count scope.dimensionCount} {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host scope decls upperType
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
    PrincipalComputation host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType) := by
  let wallRead := SurfaceReading.ofDecorated (boundary.walls index).term
  let cut := upperWallCut decls (guards index) full
  let localRead := wallRead.pull scope cut.geometry.map
  let upperForm := Derivation.pull ambient.expected.form (endpointSite context true)
  let comparison := upperWallFrame decls (guards index) full ambient.expected.type
  let target : SurfaceAt scope upperForm := ⟨_, .convert upperForm comparison.identityIso localRead.term, rfl⟩
  have wallAt : CutSource.Derives host (.ascribeBuilt wallType (walls index)) wallRead :=
    .ascribeBuilt wallTypeAt (wallsAt index) (boundary.wallsChecked index)
  have onCut : CutSource.Derives host (.cut cut (.ascribeBuilt wallType (walls index))) localRead :=
    .cut wallAt
  have selected : localRead.coerce host.lexical.conversions upperForm = some target := by
    apply (localRead.coerce_exact host.lexical.conversions upperForm target).mpr
    refine ⟨comparison.identityIso, ?_, rfl⟩
    have cutForm : localRead.formation =
        .pull (.pull ambient.expected.form (guards index).interpret.includeInterval) cut.geometry.map :=
      (wallRead.term.pull_formation scope cut.geometry.map).trans
        (congrArg (fun form => Derivation.pull form cut.geometry.map) (boundary.walls index).formation)
    rw [cutForm]
    exact offered
  refine ⟨boundary.result, .ofDecorated target.term, .compose familyAt capAt wallsAt boundary,
    .ascribeBuilt upperTypeAt onCut selected, ?_⟩
  exact boundary.result_reading.trans
    ((congrArg (fun member => InferredMember.mk _ member upperForm)
      (boundary.upperWall_member (host := host) (decls := decls) index full).symm).trans
      (SurfaceAt.literalReading target).symm)

end FullWall

namespace PrincipalGlueExample

open BoundSides (Dimension)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)

private abbrev parameter := intervalProduct terminal
private abbrev site := Telescope.dimension (Telescope.empty terminal)
private abbrev declarations := VariableDeclarations.default site
private def negative : Dimension site.dimensionCount := .literal ⟨0, by decide⟩ false
private abbrev exterior := DependentKan.Exterior.scoped site negative

private def natAt (context : Presheaf.{0}) : ExpectedType context :=
  Lexical.ClosedTypeCatalogue.instantiate ⟨fibrantNat, .given fibrantNat⟩ context

private abbrev base := natAt parameter
private abbrev part := LexicalGlueSource.restrictedBase exterior base
private def data : LexicalGlueType parameter :=
  LexicalGlueType.ofScoped site negative base part (FibrantIso.identity part.type).asRelativeEquivalence

private abbrev formed := data.formation

private def number (context : Presheaf.{0}) : Section (natAt context).type :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def wall := (number parameter).pull (forgetFace exterior.face)
private def baseReading (scope : Telescope context count) : SurfaceReading scope :=
  .ofDecorated (.given (natAt context).form (number context))
private def partialReading (scope : Telescope exterior.face.context count) : SurfaceReading scope :=
  .ofDecorated (.given part.form wall)

private noncomputable def names {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (label : Nat) : Option (SurfaceReading scope) := by
  classical
  if label = 7 then exact some (baseReading scope)
  else
    by_cases same : context = exterior.face.context
    · subst context
      exact if label = 8 then some (partialReading scope) else none
    · exact none

private noncomputable def glueTest {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context) :
    DependentGlue.BoundaryCheck input := by
  classical
  exact ⟨fun base part => decide (DependentGlue.Compatible input base part), fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def host : Host where
  lexical :=
    { conversions := registry
      typeName _ _ := none
      termName := names
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary input := some (glueTest input)
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private abbrev partScope := Telescope.face site formed.input.face
private def baseTerm : CutSource site declarations := .name 7
private def partTerm : CutSource partScope (declarations.faceExtension formed.input.face) := .name 8

private def baseRead : SurfaceAt site formed.base := ⟨_, (baseReading site).term, rfl⟩

private theorem identityQuery {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) :
    registry.query form form = some (FibrantIso.identity type) := by
  classical
  change (if equal : type = type then some (eqIso equal) else none) = some (FibrantIso.identity type)
  rw [dite_eq_left rfl]
  rfl

private noncomputable def premises :
    GluePremises host.lexical formed (.ofDecorated baseRead.term) (partialReading partScope) := by
  let whole : SurfaceAt site formed.base := ⟨_, .convert formed.base (FibrantIso.identity base.type) baseRead.term, rfl⟩
  let checkedPartial : SurfaceAt partScope formed.part :=
    ⟨_, .convert formed.part (FibrantIso.identity part.type) (partialReading partScope).term, rfl⟩
  refine ⟨whole, checkedPartial, ?_, ?_, glueTest formed.input, rfl, ?_⟩
  · exact ((SurfaceReading.ofDecorated baseRead.term).coerce_exact registry formed.base whole).mpr
      ⟨_, identityQuery _, rfl⟩
  · exact ((partialReading partScope).coerce_exact registry formed.part checkedPartial).mpr ⟨_, identityQuery _, rfl⟩
  · apply (DependentGlue.compatible_iff formed.input _ _).mpr
    intro d onFace
    exact Section.recover_value (Comparison.canonical base.type (forgetFace exterior.face))
      ((number parameter).along _) onFace

private noncomputable def computation :
    PrincipalComputation host (.unglue (.glue formed baseTerm partTerm)) baseTerm :=
  unglueGlueIdentity premises
    (.name (by
      change names site 7 = _
      simp [names, baseRead, baseReading] <;> rfl))
    (.name (by
      have equal : formed.input.face.context = exterior.face.context := rfl
      change names partScope 8 = _
      simp [names, equal] <;> rfl)) (identityQuery formed.base)

/-- On a proper face, both the compound source and the bare numeral
reduct compile and re-infer the same exact base section. The trees
still record the distinction between the redex and its reduct. -/
theorem properFace_compiles :
    formed.input.test.exposed (d := 0) ((), intervalEndpoint false) = true ∧
    formed.input.test.exposed (d := 0) ((), intervalEndpoint true) = false ∧
    ∃ (first next : ParameterSurface site),
      CutSource.compile host (.unglue (.glue formed baseTerm partTerm)) = some first ∧
      CutSource.compile host baseTerm = some next ∧
      first.CutFreeSyntax ∧ next.CutFreeSyntax ∧
      first.infer registry = some ⟨base.type, number parameter, base.form⟩ ∧
      next.infer registry = some ⟨base.type, number parameter, base.form⟩ ∧
      first.ruleTree = .node .unglue [.node .glue [.node .leaf [], .node .leaf []]] ∧
      next.ruleTree = .node .leaf [] := by
  obtain ⟨first, next, compilesFirst, compilesNext, firstFree, nextFree, reads, firstTree, nextTree⟩ :=
    computation.compiles
  exact ⟨rfl, rfl, first, next, compilesFirst, compilesNext, firstFree, nextFree,
    (reads registry).1, (reads registry).2, firstTree, nextTree⟩

end PrincipalGlueExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary
