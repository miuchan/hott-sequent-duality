import CubicalSignatureNativeCheckedLoopArrows

namespace NatCubical.Glue.Sections.SignatureNativeDeclaredLoopRead

open BoundSides (CubeSub)

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Arrow Model)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember meaning meaning_endpoint evaluated evaluatedIdentity evaluatedProofLine evaluatedTotal evaluatedProjection
    members members_at proofLine_change proofLine_end proofLine_projects)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixMemberIdentitySections (Lines name read read_name)
open SignatureNativeCheckedLoopArrows (read_change read_projects read_injective)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant constant_endpoint applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope}
  {written point : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (atPoint : SelectedMember code motion point) {naming : Naming code.endpoint motion}
  {boundary : Boundary (meaning code motion atPoint atPoint) (meaningPaths code motion atPoint atPoint naming).1}

private abbrev data := evaluated code motion
private abbrev index := Morphism.id site.input
private abbrev ends := members code motion atPoint atPoint
private abbrev typed := members_at code motion atPoint atPoint
abbrev LinesAt (earlier : P.models.Obj) :=
  Lines (evaluatedProjection code motion) (index (site := site)) (ends code motion atPoint) earlier

/-- Assemble the literal native line from the two signed point reads
    and the projection to its original constant parameter. -/
def linesOf (earlier : P.models.Obj) (value : Map (site.input.space earlier) (paths ((evaluatedTotal code motion).space earlier)))
    (signed : ∀ side, value.thenMap (endpoint ((evaluatedTotal code motion).space earlier) side) = atPoint.value.map earlier)
    (projects : value.thenMap (applyPaths ((code.endpoint.family earlier).family.projection)) =
      constant (site.input.space earlier)) : LinesAt code motion atPoint earlier where
  value := value
  signed side := by cases side <;> exact signed _
  project := projects

private abbrev decoded := evaluatedIdentity code motion atPoint atPoint

private theorem codeExact : decoded code motion atPoint = (meaning code motion atPoint atPoint).endpoint :=
  (meaning_endpoint code motion atPoint atPoint).symm

private abbrev label (X : P.models.Obj) :=
  readSame (congrArg (fun entry : Endpoint site.input => entry.family X) (codeExact code motion atPoint))

private abbrev observe (X : P.models.Obj) :=
  (label code motion atPoint X).thenMap (evaluatedProofLine code motion atPoint atPoint X)

variable (X : Model boundary.rule)

private abbrev named := X.value.thenMap (label code motion atPoint X.old)

private theorem named_projects :
    (named code motion atPoint X).thenMap ((decoded code motion atPoint).family X.old).family.projection =
      Map.identityMap (site.input.space X.old) := by
  have projects := read_projects (congrArg (fun entry : Endpoint site.input => entry.family X.old)
    (codeExact code motion atPoint))
  exact (congrArg X.value.thenMap projects).trans X.over

/-- Read the whole loop of an actual installed identity field. -/
def whole : Map (site.input.space X.old) (paths ((evaluatedTotal code motion).space X.old)) :=
  X.value.thenMap (observe code motion atPoint X.old)

theorem whole_end (side : Bool) :
    (whole code motion atPoint X).thenMap (endpoint _ side) = atPoint.value.map X.old := by
  have namedEnd := proofLine_end (data code motion) (index (site := site)) (ends code motion atPoint) (typed code motion atPoint) X.old side
  have projected := congrArg (fun map => map.thenMap ((ends code motion atPoint side).map X.old)) (named_projects code motion atPoint X)
  cases side <;> exact (congrArg (named code motion atPoint X).thenMap namedEnd).trans projected

theorem whole_projects : (whole code motion atPoint X).thenMap (applyPaths ((code.endpoint.family X.old).family.projection)) =
    constant (site.input.space X.old) :=
  (congrArg (named code motion atPoint X).thenMap
    (proofLine_projects (data code motion) (index (site := site)) (ends code motion atPoint) (typed code motion atPoint) X.old)).trans
    (congrArg (fun map => map.thenMap (constant _)) (named_projects code motion atPoint X))

private theorem observe_change {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (((meaning code motion atPoint atPoint).endpoint.change f).value).thenMap (observe code motion atPoint Y) =
      (observe code motion atPoint X).thenMap (applyPaths (code.endpoint.change f).value) :=
  (congrArg (fun map => map.thenMap (evaluatedProofLine code motion atPoint atPoint Y))
    (read_change f (codeExact code motion atPoint))).trans
      (congrArg (label code motion atPoint X).thenMap
        (proofLine_change (data code motion) (index (site := site)) (ends code motion atPoint) (typed code motion atPoint) f))

/-- Strict arrows of the installed field preserve its complete loop. -/
theorem whole_natural {Y : Model boundary.rule} (f : Arrow X Y) :
    (whole code motion atPoint X).thenMap (applyPaths (code.endpoint.change f.old).value) =
      (site.input.change f.old).thenMap (whole code motion atPoint Y) :=
  (congrArg X.value.thenMap (observe_change code motion atPoint f.old)).symm.trans
    (congrArg (fun map => map.thenMap (observe code motion atPoint Y.old)) f.preserves)

private theorem observe_ext (Y : P.models.Obj) {d : Nat}
    {first next : ((meaning code motion atPoint atPoint).endpoint.family Y).family.total.At d}
    (base : ((meaning code motion atPoint atPoint).endpoint.family Y).family.projection.apply first =
      ((meaning code motion atPoint atPoint).endpoint.family Y).family.projection.apply next)
    (line : (observe code motion atPoint Y).apply first = (observe code motion atPoint Y).apply next) : first = next := by
  let same := congrArg (fun entry : Endpoint site.input => entry.family Y) (codeExact code motion atPoint)
  apply read_injective same
  apply SignatureNativePrefixMemberIdentitySections.proof_ext
    (data code motion) (index (site := site)) (ends code motion atPoint) (typed code motion atPoint) Y
  · let projects := read_projects same
    exact (congrArg (fun map => map.apply first) projects).trans
      (base.trans (congrArg (fun map => map.apply next) projects).symm)
  · exact line

/-- Preservation of the complete relative line is exactly the strict
    preservation equation of the installed identity field. -/
theorem preserves_iff {Y : Model boundary.rule} (f : P.models.Hom X.old Y.old) :
    (X.value.thenMap (((meaning code motion atPoint atPoint).endpoint.change f).value) =
      (site.input.change f).thenMap Y.value) ↔
    ((whole code motion atPoint X).thenMap (applyPaths (code.endpoint.change f).value) =
      (site.input.change f).thenMap (whole code motion atPoint Y)) := by
  constructor
  · intro preserves
    exact whole_natural code motion atPoint X (⟨f, preserves⟩ : Arrow X Y)
  · intro lines
    apply Map.equal_of_apply_eq
    intro d probe
    let move := (meaning code motion atPoint atPoint).endpoint.change f
    let before := X.value.apply probe
    let after := Y.value.apply ((site.input.change f).apply probe)
    apply observe_ext code motion atPoint Y.old
    · exact (move.over before).trans
        ((congrArg (site.input.change f).apply (congrArg (fun map => map.apply probe) X.over)).trans
          (congrArg (fun map => map.apply ((site.input.change f).apply probe)) Y.over).symm)
    · exact congrArg (fun map => map.apply probe) <|
        (congrArg X.value.thenMap (observe_change code motion atPoint f)).trans lines

/-- The map of decoded total spaces induced by an earlier model arrow. -/
def earlierMove {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    Map ((evaluatedTotal code motion).space X) ((evaluatedTotal code motion).space Y) :=
  (code.endpoint.change f).value

/-- Install an earlier model arrow whose decoded map preserves the whole line. -/
def arrowOfLines (Y : Model boundary.rule) (f : P.models.Hom X.old Y.old)
    (lines : (whole code motion atPoint X).thenMap (applyPaths (earlierMove code motion f)) =
      (site.input.change f).thenMap (whole code motion atPoint Y)) : Arrow X Y :=
  ⟨f, (preserves_iff code motion atPoint X (Y := Y) f).2 lines⟩

/-- At a fixed earlier model the old index and the whole loop determine
    the installed field. -/
theorem model_ext {Y : Model boundary.rule} (sameOld : X.old = Y.old)
    (sameLine : HEq (whole code motion atPoint X) (whole code motion atPoint Y)) : X = Y := by
  rcases X with ⟨first, p, pOver, pOn⟩
  rcases Y with ⟨next, q, qOver, qOn⟩
  cases sameOld
  have same : p = q := by
    apply Map.equal_of_apply_eq
    intro _ probe
    apply observe_ext code motion atPoint first
    · exact congrArg (fun map => map.apply probe) (pOver.trans qOver.symm)
    · exact congrArg (fun map => map.apply probe) (eq_of_heq sameLine)
  cases same
  rfl

section Unconstrained

private abbrev freeBoundary :=
  Boundary.unconstrained (meaning code motion atPoint atPoint) (meaningPaths code motion atPoint atPoint naming).1

variable (earlier : P.models.Obj)
  (line : Lines (evaluatedProjection code motion) (index (site := site)) (ends code motion atPoint) earlier)

private abbrev chosenProof := name (data code motion) (index (site := site)) (ends code motion atPoint)
  (typed code motion atPoint) earlier line

/-- Install a given complete loop in the original unconstrained
    identity declaration, keeping the exact earlier model. -/
def write : Model (freeBoundary code motion atPoint (naming := naming)).rule where
  old := earlier
  value := (chosenProof code motion atPoint earlier line).value.thenMap
    (readSame (congrArg (fun entry : Endpoint site.input => entry.family earlier) (codeExact code motion atPoint).symm))
  over := (congrArg (chosenProof code motion atPoint earlier line).value.thenMap
    (read_projects (congrArg (fun entry : Endpoint site.input => entry.family earlier)
      (codeExact code motion atPoint).symm))).trans
        (Map.equal_of_apply_eq (chosenProof code motion atPoint earlier line).over)
  onBoundary := Map.equal_of_apply_eq fun probe => (Extent.empty_elim probe.property).elim

private theorem retagInverse {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same.symm).thenMap (readSame same) = Map.identityMap _ := by
  cases same
  rfl

private theorem readWriteProof :
    named code motion atPoint (write (naming := naming) code motion atPoint earlier line) =
      (chosenProof code motion atPoint earlier line).value := by
  let same := congrArg (fun entry : Endpoint site.input => entry.family earlier) (codeExact code motion atPoint)
  exact congrArg (chosenProof code motion atPoint earlier line).value.thenMap (retagInverse same)

theorem write_whole : whole code motion atPoint (write (naming := naming) code motion atPoint earlier line) = line.value :=
  (congrArg (fun map => map.thenMap (evaluatedProofLine code motion atPoint atPoint earlier))
    (readWriteProof (naming := naming) code motion atPoint earlier line)).trans
    (congrArg (fun result => result.value)
      (read_name (data code motion) (index (site := site)) (ends code motion atPoint)
        (typed code motion atPoint) earlier line))

/-- The constant line at the selected point supplies a reflexive native
    loop on any earlier model of the unconstrained declaration. -/
def reflexiveLine : LinesAt code motion atPoint earlier where
  value := (atPoint.value.map earlier).thenMap (constant ((evaluatedTotal code motion).space earlier))
  signed side := by
    cases side <;> exact congrArg (atPoint.value.map earlier).thenMap (constant_endpoint _ _)
  project := by
    apply Map.equal_of_apply_eq
    intro d probe
    let over := (evaluatedProjection code motion).map earlier
    let point := (atPoint.value.map earlier).apply probe
    have same : over.apply point = probe :=
      congrArg (fun span : Morphism site.input site.input => (span.map earlier).apply probe) atPoint.sectionAt
    exact (over.natural point CubeSub.weaken).symm.trans (congrArg (fun base => (site.input.space earlier).restrict base CubeSub.weaken) same)


end Unconstrained

end
end NatCubical.Glue.Sections.SignatureNativeDeclaredLoopRead
