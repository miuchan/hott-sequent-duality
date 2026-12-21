import CubicalLexicalDirectFiniteDescent
import CubicalLexicalDirectPrincipalSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open DependentPaths (endpointPosition endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NeutralSpines (DimensionCode)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private def dimensionKey (code : DimensionCode d) : Nat :=
  (SyntaxKey.dimensionTree code.val).number

private theorem dimensionKey_inj {left next : DimensionCode d} (same : dimensionKey left = dimensionKey next) :
    left = next :=
  Subtype.ext ((SyntaxKey.dimensionTree_eq _ _).mp (SyntaxKey.Tree.number_inj same))

/-- The equality of two natural maps can be checked at the finitely
many generators, since each other generalized site is a restriction. -/
def endpointTest (generators : FiniteGenerators context) (written : WrittenPosition scope) (side : Bool) : Bool :=
  let endpoint := WrittenPosition.reflect scope (endpointPosition context side)
  generators.sites.all fun site => decide (dimensionKey (written.codes.apply site.2) =
    dimensionKey (endpoint.codes.apply site.2))

theorem endpointTest_exact (generators : FiniteGenerators context) (written : WrittenPosition scope) (side : Bool) :
    endpointTest generators written side = true ↔ Geometry.AtEndpoint written side := by
  let endpoint := WrittenPosition.reflect scope (endpointPosition context side)
  unfold endpointTest
  rw [List.all_eq_true]
  constructor
  · intro allChecked
    have agrees : written.codes = endpoint.codes := by
      apply Map.equal_of_apply_eq
      intro d site
      obtain ⟨generator, listed, probe, same⟩ := generators.covers site
      have exactAt := dimensionKey_inj (of_decide_eq_true (allChecked generator listed))
      rw [← same, ← written.codes.natural generator.2 probe, ← endpoint.codes.natural generator.2 probe, exactAt]
    cases written
    exact congrArg WrittenPosition.mk agrees
  · intro agrees site listed
    exact decide_eq_true (congrArg (fun position : WrittenPosition scope => dimensionKey (position.codes.apply site.2)) agrees)

/-- Use the same checked finite lists and native lookup policy as the
existing principal selector, while listing every admitted alternative. -/
abbrev NonLambdaProfile := PrincipalSelectionProfile

inductive NonLambdaRoot (profile : NonLambdaProfile host) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop
  | first {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {left right : CutSource scope decls}
      (pair : PairPremises host head tail left right) {code : Expr .formation count scope.dimensionCount}
      (listed : code ∈ profile.annotations scope) (typed : AnnotationAt host scope decls code ⟨domain, head⟩) :
      NonLambdaRoot profile (.first (.pair head tail left right)) (.ascribeBuilt code left)
  | second {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {left right : CutSource scope decls}
      (pair : PairPremises host head tail left right) {code : Expr .formation count scope.dimensionCount}
      (listed : code ∈ profile.annotations scope)
      (typed : AnnotationAt host scope decls code ⟨_, .pull tail pair.left.member.member⟩) :
      NonLambdaRoot profile (.second (.pair head tail left right)) (.ascribeBuilt code right)
  | path {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body : CutSource scope.dimension decls.dimensionExtension}
      {read : SurfaceReading scope.dimension} (accepted : Derives host body read)
      (position : Dimension scope.dimensionCount) :
      NonLambdaRoot profile (.pathApply (.pathAbstract body) position)
        (.cut (SubstitutionContext.singleDimension decls position) body)
  | declaredPath {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      (checked : CheckedDeclaredPath host family lower upper body)
      (position : Dimension scope.dimensionCount) :
      NonLambdaRoot profile (.pathApply (.pathAt family lower upper body) position)
        (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
  | endpoint {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      (checked : CheckedDeclaredPath host family lower upper body) (position : Dimension scope.dimensionCount)
      (side : Bool) (available : (profile.kan.generators scope).isSome = true)
      (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
      {code : Expr .formation count scope.dimensionCount} (listed : code ∈ profile.annotations scope)
      (typed : Forms host scope decls code
        ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩, none⟩) :
      NonLambdaRoot profile (.pathApply (.pathAt family lower upper body) position)
        (.ascribeBuilt code (if side then upper else lower))
  | unglue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
      {base : CutSource scope decls}
      {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
      (checked : CheckedGlueHead host formed base part)
      {code : Expr .formation count scope.dimensionCount} (listed : code ∈ profile.annotations scope)
      (typed : AnnotationAt host scope decls code ⟨formed.input.base, formed.base⟩) :
      NonLambdaRoot profile (.unglue (.glue formed base part)) (.ascribeBuilt code base)
  | unglueIdentity {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
      {base : CutSource scope decls}
      {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
      {whole : SurfaceAt scope formed.base} {localPart : SurfaceReading (.face scope formed.input.face)}
      (boundary : CutBoundary.GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
      (baseAt : Derives host base (.ofDecorated whole.term)) (partAt : Derives host part localPart)
      (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
        some (FibrantIso.identity formed.input.base)) :
      NonLambdaRoot profile (.unglue (.glue formed base part)) base
  | kan {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
      {walls : ∀ i, WallSource (decls := decls) guards i} {target : CutSource scope decls}
      (checked : profile.kan.moves (.compose family cap guards walls) target) :
      NonLambdaRoot profile (.compose family cap guards walls) target

theorem NonLambdaRoot.principal {profile : NonLambdaProfile host} {source target : CutSource scope decls}
    (move : NonLambdaRoot profile source target) : PrincipalRoot host source target := by
  cases move with
  | first checked _ typed => exact .first checked typed.accepts
  | second checked _ typed => exact .second checked typed.accepts
  | path accepted position => exact .path accepted position
  | declaredPath checked position =>
    exact .declaredPath checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position
  | endpoint checked position side _ atEnd _ typed =>
    exact .endpoint checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position side atEnd typed
  | unglue checked _ typed => exact .unglue checked.boundary typed.accepts checked.baseAt checked.partAt
  | unglueIdentity boundary baseAt partAt identity => exact .unglueIdentity boundary baseAt partAt identity
  | kan checked => exact checked.2.principal

def NonLambdaProfile.relation (profile : NonLambdaProfile host) : RootRelation := ⟨NonLambdaRoot profile⟩

theorem NonLambdaProfile.sound (profile : NonLambdaProfile host) : RootSound profile.relation host :=
  fun move => NonLambdaRoot.principal move |>.toEquality

theorem NonLambdaProfile.decreases (profile : NonLambdaProfile host) : RootDecreasing profile.relation :=
  fun move => principalRules_decrease host (NonLambdaRoot.principal move)

private def annotateAll (tests : KanRootTests host) (decls : VariableDeclarations scope)
    (codes : List (Expr .formation count scope.dimensionCount)) (goal : ExpectedType context) :
    List (ListedAnnotation host decls codes goal) :=
  codes.attach.filterMap fun chosen =>
    (tests.checkAnnotation scope decls chosen.val goal).map fun typed => ⟨chosen.val, chosen.property, typed⟩

private theorem annotateAll_contains (tests : KanRootTests host)
    {codes : List (Expr .formation count scope.dimensionCount)} {goal : ExpectedType context}
    {code : Expr .formation count scope.dimensionCount} (listed : code ∈ codes)
    (typed : AnnotationAt host scope decls code goal) :
    (⟨code, listed, typed⟩ : ListedAnnotation host decls codes goal) ∈ annotateAll tests decls codes goal := by
  apply List.mem_filterMap.mpr
  exact ⟨⟨code, listed⟩, List.mem_attach _ _, by rw [tests.checkAnnotation_complete typed]; rfl⟩

private def endpointAnnotation (tests : KanRootTests host) (decls : VariableDeclarations scope)
    (code : Expr .formation count scope.dimensionCount) (goal : ExpectedType context) :
    Option (PLift (Forms host scope decls code ⟨goal, none⟩)) :=
  match tests.checkAnnotation scope decls code goal with
  | none => none
  | some typed =>
    match exact : typed.metadata with
    | none => some ⟨exact ▸ typed.accepts⟩
    | some _ => none

private theorem endpointAnnotation_complete (tests : KanRootTests host)
    {code : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    (typed : Forms host scope decls code ⟨goal, none⟩) :
    endpointAnnotation tests decls code goal = some ⟨typed⟩ := by
  unfold endpointAnnotation
  rw [tests.checkAnnotation_complete (⟨none, typed⟩ : AnnotationAt host scope decls code goal)]

private def endpointRoots (profile : NonLambdaProfile host)
    {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper : CutSource scope decls}
    {body : CutSource scope.dimension decls.dimensionExtension}
    (checked : CheckedDeclaredPath host family lower upper body) (position : Dimension scope.dimensionCount)
    (generators : {found // profile.kan.generators scope = some found}) (side : Bool) :
    List {target : CutSource scope decls // NonLambdaRoot profile
      (.pathApply (.pathAt family lower upper body) position) target} :=
  if visible : endpointTest generators.val (WrittenPosition.ofScoped scope position) side = true then
    let atEnd := (endpointTest_exact generators.val _ side).mp visible
    let valid := Option.isSome_iff_exists.mpr ⟨generators.val, generators.property⟩
    (profile.annotations scope).attach.filterMap fun code =>
      (endpointAnnotation profile.kan.tests decls code.val
        ⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩).map fun typed =>
          ⟨.ascribeBuilt code.val (if side then upper else lower),
            .endpoint checked position side valid atEnd code.property typed.down⟩
  else []

private def bareGlueRoot (profile : NonLambdaProfile host)
    {formed : DependentGlue.Formation context} {base : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (checked : CheckedGlueHead host formed base part) :
    Option {target : CutSource scope decls // NonLambdaRoot profile (.unglue (.glue formed base part)) target} :=
  match checkExactReading profile.kan.tests checked.whole ⟨formed.input.base, formed.base⟩ with
  | none => none
  | some witness =>
    let whole := witness.val
    let form := whole.term.read.formation
    let identity := FibrantIso.identity formed.input.base
    @dite _ (host.lexical.conversions.query form formed.base = some identity)
      (profile.kan.tests.matchOffer form formed.base identity)
      (fun selected => some ⟨base, .unglueIdentity (witness.property ▸ checked.boundary)
        (witness.property ▸ checked.baseAt) checked.partAt selected⟩)
      (fun _ => none)

private theorem bareGlueRoot_complete (profile : NonLambdaProfile host)
    {formed : DependentGlue.Formation context} {base : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    {whole : SurfaceAt scope formed.base} {localPart : SurfaceReading (.face scope formed.input.face)}
    (boundary : CutBoundary.GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : Derives host base (.ofDecorated whole.term)) (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) :
    bareGlueRoot profile ⟨.ofDecorated whole.term, localPart, baseAt, partAt, boundary⟩ =
      some ⟨base, .unglueIdentity boundary baseAt partAt identity⟩ := by
  unfold bareGlueRoot
  rw [checkExactReading_complete (goal := ⟨formed.input.base, formed.base⟩) profile.kan.tests whole]
  exact @dite_eq_left _ (profile.kan.tests.matchOffer whole.term.read.formation
    formed.base (FibrantIso.identity formed.input.base)) identity _ _ _

private def kanRoots (profile : NonLambdaProfile host) {arity : Nat}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i) :
    List {target : CutSource scope decls // NonLambdaRoot profile (.compose family cap guards walls) target} :=
  match (profile.kan.generators scope).attach, checkKanHead host family cap guards walls with
  | some generators, some head =>
    let supported := Option.isSome_iff_exists.mpr ⟨generators.val, generators.property⟩
    (List.finRange arity).flatMap fun i =>
      (profile.kan.candidates scope family guards i).attach.filterMap fun choice =>
        (checkKanAlternative generators.val profile.kan.tests head i choice.val).map fun cert =>
          ⟨cert.target, .kan ⟨supported, head, i, choice.val, choice.property, cert, rfl⟩⟩
  | _, _ => []

/-- Enumerate each checked spelling and row, without stopping on the
first successful annotation, endpoint, identity, or full wall. -/
def NonLambdaProfile.roots (profile : NonLambdaProfile host) (source : CutSource scope decls) :
    List {target : CutSource scope decls // NonLambdaRoot profile source target} :=
  match source with
  | .first (.pair head tail left right) =>
    match checkPairPremises host head tail left right with
    | none => []
    | some checked =>
      (annotateAll profile.kan.tests decls (profile.annotations scope) ⟨_, head⟩).map fun annotation =>
        ⟨.ascribeBuilt annotation.code left, .first checked annotation.listed annotation.checked⟩
  | .second (.pair head tail left right) =>
    match checkPairPremises host head tail left right with
    | none => []
    | some checked =>
      (annotateAll profile.kan.tests decls (profile.annotations scope)
        ⟨_, .pull tail checked.left.member.member⟩).map fun annotation =>
          ⟨.ascribeBuilt annotation.code right, .second checked annotation.listed annotation.checked⟩
  | .pathApply (.pathAbstract body) position =>
    ((eliminate host body).attach.map fun checked =>
      ⟨.cut (SubstitutionContext.singleDimension decls position) body,
        .path (eliminate_reflects host body checked.val checked.property) position⟩).toList
  | .pathApply (.pathAt family lower upper body) position =>
    match checkDeclaredPath host family lower upper body with
    | none => []
    | some checked =>
      ⟨.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body),
        .declaredPath checked position⟩ ::
      match (profile.kan.generators scope).attach with
      | none => []
      | some generators => [false, true].flatMap (endpointRoots profile checked position generators)
  | .unglue (.glue formed base part) =>
    match checkGlueHead host formed base part with
    | none => []
    | some checked =>
      (bareGlueRoot profile checked).toList ++
      (annotateAll profile.kan.tests decls (profile.annotations scope) ⟨formed.input.base, formed.base⟩).map
        (fun annotation => ⟨.ascribeBuilt annotation.code base, .unglue checked annotation.listed annotation.checked⟩)
  | .compose family cap guards walls => kanRoots profile family cap guards walls
  | _ => []

private theorem endpointRoots_contains (profile : NonLambdaProfile host)
    {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper : CutSource scope decls}
    {body : CutSource scope.dimension decls.dimensionExtension}
    (checked : CheckedDeclaredPath host family lower upper body) (position : Dimension scope.dimensionCount)
    (generators : {found // profile.kan.generators scope = some found}) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {code : Expr .formation count scope.dimensionCount} (listed : code ∈ profile.annotations scope)
    (typed : Forms host scope decls code ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩, none⟩) :
    ∃ item ∈ endpointRoots profile checked position generators side,
      item.val = .ascribeBuilt code (if side then upper else lower) := by
  unfold endpointRoots
  rw [dite_eq_left ((endpointTest_exact generators.val _ side).mpr atEnd)]
  refine ⟨⟨_, .endpoint checked position side (Option.isSome_iff_exists.mpr ⟨generators.val, generators.property⟩)
    atEnd listed typed⟩, ?_, rfl⟩
  apply List.mem_filterMap.mpr
  exact ⟨⟨code, listed⟩, List.mem_attach _ _, by
    rw [endpointAnnotation_complete profile.kan.tests typed]; rfl⟩

private theorem kanRoots_contains (profile : NonLambdaProfile host) {arity : Nat}
    {family : Expr .formation count (scope.dimensionCount + 1)} {cap : CutSource scope decls}
    {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    {target : CutSource scope decls} (eligible : profile.kan.moves (.compose family cap guards walls) target) :
    ∃ found ∈ kanRoots profile family cap guards walls, found.val = target := by
  obtain ⟨available, head, i, choice, listed, cert, rfl⟩ := eligible
  obtain ⟨generators, found⟩ := Option.isSome_iff_exists.mp available
  unfold kanRoots
  rw [Option.attach_eq_some _ ⟨generators, found⟩, checkKanHead_complete head]
  refine ⟨⟨cert.target, .kan ⟨available, head, i, choice, listed, cert, rfl⟩⟩, ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ?_⟩
  exact ⟨⟨choice, listed⟩, List.mem_attach _ _, by
    rw [checkKanAlternative_complete generators profile.kan.tests cert]; rfl⟩

theorem NonLambdaProfile.roots_complete (profile : NonLambdaProfile host) {source target : CutSource scope decls}
    (admitted : NonLambdaRoot profile source target) :
    ∃ found ∈ profile.roots source, found.val = target := by
  cases admitted with
  | first checked listed typed =>
    simp only [NonLambdaProfile.roots, checkPairPremises_complete checked]
    refine ⟨⟨_, .first checked listed typed⟩, ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, annotateAll_contains profile.kan.tests listed typed, rfl⟩
  | second checked listed typed =>
    simp only [NonLambdaProfile.roots, checkPairPremises_complete checked]
    refine ⟨⟨_, .second checked listed typed⟩, ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, annotateAll_contains profile.kan.tests listed typed, rfl⟩
  | path accepted position =>
    simp only [NonLambdaProfile.roots, Option.attach_eq_some _ ⟨_, accepted.accepts⟩, Option.map_some]
    exact ⟨_, List.mem_cons_self, rfl⟩
  | declaredPath checked position =>
    simp only [NonLambdaProfile.roots, checkDeclaredPath_complete checked]
    exact ⟨_, List.mem_cons_self, rfl⟩
  | endpoint checked position side available atEnd listed typed =>
    obtain ⟨generators, found⟩ := Option.isSome_iff_exists.mp available
    simp only [NonLambdaProfile.roots, checkDeclaredPath_complete checked, Option.attach_eq_some _ ⟨generators, found⟩]
    obtain ⟨candidate, among, exactTerm⟩ :=
      endpointRoots_contains profile checked position ⟨generators, found⟩ side atEnd listed typed
    have sideIn : side ∈ [false, true] := by cases side <;> decide
    exact ⟨candidate, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨side, sideIn, among⟩), exactTerm⟩
  | unglue checked listed typed =>
    simp only [NonLambdaProfile.roots, checkGlueHead_complete checked]
    refine ⟨⟨_, .unglue checked listed typed⟩, List.mem_append_right _ ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, annotateAll_contains profile.kan.tests listed typed, rfl⟩
  | unglueIdentity boundary baseAt partAt identity =>
    have head := checkGlueHead_complete (CheckedGlueHead.mk _ _ baseAt partAt boundary)
    simp only [NonLambdaProfile.roots, head, bareGlueRoot_complete profile boundary baseAt partAt identity]
    exact ⟨_, List.mem_append_left _ List.mem_cons_self, rfl⟩
  | kan eligible => exact kanRoots_contains profile eligible

def NonLambdaProfile.enumerator (profile : NonLambdaProfile host) : FiniteRootEnumerator profile.relation where
  roots := profile.roots
  complete := profile.roots_complete

/-- All actual descendants of the finite catalogue relation, with
literal paths in the independent rule relation. -/
def NonLambdaProfile.descendants (profile : NonLambdaProfile host) (source : CutSource scope decls) :
    List {target // ContextSteps profile.relation source target} :=
  profile.enumerator.descendants reductionWeight (fun move => move.decreases profile.decreases) source

theorem NonLambdaProfile.descendants_exact (profile : NonLambdaProfile host) (source target : CutSource scope decls) :
    (∃ found ∈ profile.descendants source, found.val = target) ↔ ContextSteps profile.relation source target :=
  profile.enumerator.descendants_exact reductionWeight (fun move => move.decreases profile.decreases) source target

namespace FinitePrincipalRootExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso registry)

private abbrev axis := Telescope.dimension (Telescope.empty terminal)
private def axisName : Dimension axis.dimensionCount := .literal ⟨0, by decide⟩ true
private def axisGenerators := FiniteGenerators.terminal.interval
private def rightFace := DependentKan.Exterior.scoped axis axisName
private def emptyFace := DependentKan.Exterior.scoped axis .bottom
private abbrev rightAxis := Telescope.face axis rightFace.face
private abbrev emptyAxis := Telescope.face axis emptyFace.face

#guard !(endpointTest axisGenerators (WrittenPosition.ofScoped axis axisName) true)
#guard endpointTest (axisGenerators.face rightFace) (WrittenPosition.ofScoped rightAxis axisName) true
#guard !(endpointTest (axisGenerators.face rightFace) (WrittenPosition.ofScoped rightAxis axisName) false)
#guard endpointTest (axisGenerators.face emptyFace) (WrittenPosition.ofScoped emptyAxis axisName) true
#guard endpointTest (axisGenerators.face emptyFace) (WrittenPosition.ofScoped emptyAxis axisName) false

private abbrev root := Telescope.empty terminal
private def declarations := VariableDeclarations.default root

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (context : Presheaf.{0}) : Small context := fibrantNat.reindex (terminalMap context)
private abbrev head : Derivation terminal (natAt terminal) := .given _
private abbrev tail : Derivation (natAt terminal).family.total (natAt (natAt terminal).family.total) := .given _

private theorem natAlong {before after : Presheaf.{0}} (change : Map after before) :
    natAt after = (natAt before).reindex change := by
  symm
  change (fibrantNat.reindex (terminalMap before)).reindex change = fibrantNat.reindex (terminalMap after)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def numeral (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  let member : Section (natAt context) :=
    ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private noncomputable def fixtureHost : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ label :=
      if label = 1 ∨ label = 2 then some ⟨natAt context, .given (natAt context)⟩ else none
    termName scope label := some (numeral scope label)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private noncomputable def tests : KanRootTests fixtureHost where
  matchFormation _ _ := Classical.propDecidable _
  matchOffer _ _ _ := Classical.propDecidable _

private noncomputable def profile : NonLambdaProfile fixtureHost where
  kan := ⟨tests, fun _ => none, fun _ _ _ _ => []⟩
  annotations _ := [.name 1, .name 2]

private def chosenLeft : SurfaceAt root head :=
  ⟨_, .convert head (eqIso rfl) (numeral root 7).term, rfl⟩
private theorem chosenRightType : (natAt terminal) = (natAt (natAt terminal).family.total).reindex chosenLeft.member.member :=
  natAlong chosenLeft.member.member
private def chosenRight : SurfaceAt root (.pull tail chosenLeft.member.member) :=
  ⟨_, .convert (.pull tail chosenLeft.member.member) (eqIso chosenRightType) (numeral root 8).term, rfl⟩

private theorem selects (reading : SurfaceReading scope) {type : Small context}
    (form : Derivation context type) (same : reading.type = type) :
    registry.query reading.formation form = some (eqIso same) := by
  classical
  change (if exactType : reading.type = type then some (eqIso exactType) else none) = _
  rw [dite_eq_left same]

private def checked : PairPremises fixtureHost head tail (CutSource.name (decls := declarations) 7) (.name 8) where
  firstReading := numeral root 7
  secondReading := numeral root 8
  left := chosenLeft
  right := chosenRight
  firstAccepted := .name rfl
  secondAccepted := .name rfl
  leftSelected := ((numeral root 7).coerce_exact registry head chosenLeft).mpr
    ⟨eqIso rfl, selects (numeral root 7) head rfl, rfl⟩
  rightSelected := ((numeral root 8).coerce_exact registry _ chosenRight).mpr
    ⟨eqIso chosenRightType, selects (numeral root 8) _ chosenRightType, rfl⟩

private def firstType : AnnotationAt fixtureHost root declarations (.name 1) ⟨natAt terminal, head⟩ :=
  ⟨none, .typeName rfl⟩
private def secondType : AnnotationAt fixtureHost root declarations (.name 2) ⟨natAt terminal, head⟩ :=
  ⟨none, .typeName rfl⟩
private def written : CutSource root declarations := .first (.pair head tail (.name 7) (.name 8))
private def target (label : Nat) : CutSource root declarations := .ascribeBuilt (.name label) (.name 7)

private theorem twoAnnotations :
    (annotateAll tests declarations [.name 1, .name 2] ⟨natAt terminal, head⟩).map ListedAnnotation.code =
      [.name 1, .name 2] := by
  unfold annotateAll
  change ([⟨.name 1, _⟩, ⟨.name 2, _⟩].filterMap
      (fun chosen : {code : Expr .formation 0 root.dimensionCount // code ∈ [.name 1, .name 2]} =>
        (tests.checkAnnotation root declarations chosen.val ⟨natAt terminal, head⟩).map
          (fun typed => (⟨chosen.val, chosen.property, typed⟩ : ListedAnnotation fixtureHost declarations _ _)))).map
      ListedAnnotation.code = _
  simp only [List.filterMap_cons, tests.checkAnnotation_complete firstType, tests.checkAnnotation_complete secondType,
    Option.map_some, List.filterMap_nil, List.map_cons, List.map_nil]

/-- The independent source rule accepts two different written
annotations for a single principal projection. The actual
enumeration gives both literal targets in their written order. -/
theorem two_alternatives_enumerated :
    (profile.roots written).map Subtype.val = [target 1, target 2] ∧
      observe fixtureHost (target 1) = observe fixtureHost (target 2) := by
  constructor
  · simp only [written, NonLambdaProfile.roots, checkPairPremises_complete checked, List.map_map]
    change (annotateAll tests declarations [.name 1, .name 2] ⟨natAt terminal, head⟩).map
      (fun annotation => CutSource.ascribeBuilt annotation.code (.name 7)) = _
    have both := congrArg (List.map (fun code => CutSource.ascribeBuilt (decls := declarations) code (.name 7)))
      twoAnnotations
    simpa only [List.map_map, Function.comp_def, List.map_cons, List.map_nil, target] using both
  · have left : NonLambdaRoot profile written (target 1) := .first checked List.mem_cons_self firstType
    have right : NonLambdaRoot profile written (target 2) :=
      .first checked (List.mem_cons_of_mem _ List.mem_cons_self) secondType
    exact (profile.sound left).observe_eq.symm.trans (profile.sound right).observe_eq

end FinitePrincipalRootExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
