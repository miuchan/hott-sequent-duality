import CubicalLexicalFormationSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open BoundSides (Dimension)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open ScheduledRussellProducts (Small)

section Face

variable {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
variable {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target sigma)

/-- The whole face-local operand uses the actual restricted telescope.
Ordinary and signed replacement words are unchanged by restriction. -/
def glueFaceGeometry (formed : DependentGlue.Formation old) :
    Geometry (.face source formed.input.face) (.face target (formed.input.face.pull geometry.map)) sigma :=
  geometry.underFaceOf formed.input.face (formed.input.face.pull geometry.map) rfl

theorem glueFaceGeometry_map (formed : DependentGlue.Formation old) :
    (glueFaceGeometry geometry formed).map = formed.input.face.contextMap geometry.map :=
  eq_of_heq (geometry.underFaceOf_map (sourceFace := formed.input.face) rfl)

/-- If the original formation used a written face, its pulled face is
exactly the interpretation of the substituted written guard. -/
theorem glueFace_written (formed : DependentGlue.Formation old) (guard : Dimension source.dimensionCount)
    (declared : formed.input.face = (WrittenFace.ofScoped source guard).interpret.face) :
    (WrittenFace.ofScoped target (guard.subst sigma.dimension)).interpret.face =
      formed.input.face.pull geometry.map :=
  (congrArg DependentKan.Exterior.face (geometry.writtenFace guard)).trans
    (congrArg (fun face : Face old => face.pull geometry.map) declared.symm)

end Face

section Formation

variable {old new : Presheaf.{0}} {change : Map new old} (formed : DependentGlue.Formation old)
variable {nextBase : Small new} {nextPart : Small (formed.input.face.pull change).context}
variable (baseForm : Derivation new nextBase) (partForm : Derivation _ nextPart)
variable (baseComparison : Comparison nextBase formed.input.base change)
variable (partComparison : Comparison nextPart formed.input.part (formed.input.face.contextMap change))

/-- Use the actual target formation of each operand and transport the
chosen fibre extension through their exact displayed comparisons. -/
def comparedGlueFormation : DependentGlue.Formation new :=
  ⟨Comparison.glueInput formed.input change baseComparison partComparison, baseForm, partForm,
    Comparison.glueExtension formed.input change baseComparison partComparison formed.extension⟩

def comparedGlue : Comparison (comparedGlueFormation formed baseForm partForm baseComparison partComparison).type
    formed.type change :=
  Comparison.glue formed.input change baseComparison partComparison formed.extension

end Formation

/-- An expected formed Glue with its complete local equivalence data. -/
def glueTypeReading {context : Presheaf.{0}} (formed : DependentGlue.Formation context) : TypeReading context :=
  ⟨⟨formed.type, formed.tree⟩, none⟩

private theorem chooseGlue_direct {context : Presheaf.{0}} (formed : DependentGlue.Formation context) :
    chooseGlue (glueTypeReading formed).expected = some ⟨_, .direct, .formed formed⟩ := by
  cases formed
  rfl

section GlueRules

variable {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
variable {source : Telescope old n} {target : Telescope new m}
variable {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target sigma)
variable (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
variable (formed : DependentGlue.Formation old)
variable {nextBase : Small new} {nextPart : Small (formed.input.face.pull geometry.map).context}
variable (baseForm : Derivation new nextBase) (partForm : Derivation _ nextPart)
variable (baseComparison : Comparison nextBase formed.input.base geometry.map)
variable (partComparison : Comparison nextPart formed.input.part (formed.input.face.contextMap geometry.map))

/-- Checking Glue after substitution uses independently checked base
and whole face-local operands. Their actual projections transport
forward compatibility and determine the comparison of the result. -/
theorem recheckGlueIntroduction {baseCode partCode : LexicalTerm n source.dimensionCount}
    {firstBase : SurfaceAt source formed.base} {firstPart : SurfaceAt (.face source formed.input.face) formed.part}
    {movedBase : SurfaceAt target baseForm}
    {movedPart : SurfaceAt (.face target (formed.input.face.pull geometry.map)) partForm}
    (baseAt : Checks sourceHost source sourceDecls baseCode ⟨⟨_, formed.base⟩, none⟩ firstBase)
    (partAt : Checks sourceHost (.face source formed.input.face) (sourceDecls.faceExtension formed.input.face)
      partCode ⟨⟨_, formed.part⟩, none⟩ firstPart)
    (movedBaseAt : Checks targetHost target targetDecls (baseCode.subst sigma) ⟨⟨_, baseForm⟩, none⟩ movedBase)
    (movedPartAt : Checks targetHost (.face target (formed.input.face.pull geometry.map))
      (targetDecls.faceExtension (formed.input.face.pull geometry.map)) (partCode.subst sigma)
      ⟨⟨_, partForm⟩, none⟩ movedPart)
    (baseMatches : Section.Compares baseComparison firstBase.member movedBase.member)
    (partMatches : Section.Compares partComparison firstPart.member movedPart.member)
    (fits : DependentGlue.Compatible formed.input firstBase.member firstPart.member)
    {firstTest : DependentGlue.BoundaryCheck formed.input}
    (sourceOffers : sourceHost.glueBoundary formed.input = some firstTest)
    {movedTest : DependentGlue.BoundaryCheck
      (comparedGlueFormation formed baseForm partForm baseComparison partComparison).input}
    (targetOffers : targetHost.glueBoundary (comparedGlueFormation formed baseForm partForm baseComparison partComparison).input =
      some movedTest) :
    let nextForm := comparedGlueFormation formed baseForm partForm baseComparison partComparison
    ∃ (first : SurfaceAt source formed.tree) (next : SurfaceAt target nextForm.tree),
      checkWithDeclarations sourceHost source sourceDecls (.glue baseCode partCode) (glueTypeReading formed) = some first ∧
      checkWithDeclarations targetHost target targetDecls ((LexicalTerm.glue baseCode partCode).subst sigma)
        (glueTypeReading nextForm) = some next ∧
      Section.Compares (comparedGlue formed baseForm partForm baseComparison partComparison) first.member next.member ∧
      next.term.ruleTree = .node .glue [movedBase.term.ruleTree, movedPart.term.ruleTree] := by
  let nextForm := comparedGlueFormation formed baseForm partForm baseComparison partComparison
  have nextFits := DependentGlue.compatible_substitute baseComparison partComparison firstBase.member firstPart.member
    movedBase.member movedPart.member fits baseMatches partMatches
  let first := ExpectedType.introduceGlue formed firstBase firstPart fits
  let next := ExpectedType.introduceGlue nextForm movedBase movedPart nextFits
  have sourceRule : Checks sourceHost source sourceDecls (.glue baseCode partCode) (glueTypeReading formed) first :=
    Checks.glue (goal := glueTypeReading formed) (site := IntroductionSite.direct)
      (chooseGlue_direct formed) baseAt partAt sourceOffers fits
  have targetRule : Checks targetHost target targetDecls ((LexicalTerm.glue baseCode partCode).subst sigma)
      (glueTypeReading nextForm) next :=
    Checks.glue (goal := glueTypeReading nextForm) (site := IntroductionSite.direct)
      (chooseGlue_direct nextForm) movedBaseAt movedPartAt targetOffers nextFits
  exact ⟨first, next, (check_iff sourceHost _ _ _ _ _).mpr sourceRule, (check_iff targetHost _ _ _ _ _).mpr targetRule,
    DependentGlue.introduce_substitute baseComparison partComparison formed.extension firstBase.member firstPart.member
      movedBase.member movedPart.member fits baseMatches partMatches, rfl⟩

/-- Independently synthesized operands at the compared Glue formations
can be unglued before or after the written mixed substitution. The
outputs agree in the actual Cartesian base comparison. -/
theorem recheckUnglue {operand : LexicalTerm n source.dimensionCount}
    {first : SurfaceAt source formed.tree}
    {next : SurfaceAt target (comparedGlueFormation formed baseForm partForm baseComparison partComparison).tree}
    (firstAt : Synthesizes sourceHost source sourceDecls operand (SurfaceReading.ofDecorated first.term))
    (nextAt : Synthesizes targetHost target targetDecls (operand.subst sigma) (SurfaceReading.ofDecorated next.term))
    (compares : Section.Compares (comparedGlue formed baseForm partForm baseComparison partComparison)
      first.member next.member) :
    let nextForm := comparedGlueFormation formed baseForm partForm baseComparison partComparison
    ∃ (firstRead : SurfaceReading source) (nextRead : SurfaceReading target),
      synthesizeWithDeclarations sourceHost source sourceDecls (.unglue operand) = some firstRead ∧
      synthesizeWithDeclarations targetHost target targetDecls ((LexicalTerm.unglue operand).subst sigma) = some nextRead ∧
      firstRead.inferredMember = ⟨formed.input.base, DependentGlue.unglue formed.input first.member, formed.base⟩ ∧
      nextRead.inferredMember = ⟨nextBase, DependentGlue.unglue nextForm.input next.member, baseForm⟩ ∧
      Section.Compares baseComparison (DependentGlue.unglue formed.input first.member)
        (DependentGlue.unglue nextForm.input next.member) ∧
      nextRead.term.ruleTree = .node .unglue [next.term.ruleTree] := by
  let nextForm := comparedGlueFormation formed baseForm partForm baseComparison partComparison
  let firstRead := SurfaceReading.ofDecorated (.unglue formed first.term)
  let nextRead := SurfaceReading.ofDecorated (.unglue nextForm next.term)
  have firstSelected : Synthesizes sourceHost source sourceDecls (.unglue operand) firstRead :=
    .unglue firstAt (SurfaceReading.unglue_visible formed first.term first.formation)
  have nextSelected : Synthesizes targetHost target targetDecls ((LexicalTerm.unglue operand).subst sigma) nextRead :=
    .unglue nextAt (SurfaceReading.unglue_visible nextForm next.term next.formation)
  exact ⟨firstRead, nextRead, (synthesize_iff sourceHost _ _ _ _).mpr firstSelected,
    (synthesize_iff targetHost _ _ _ _).mpr nextSelected, rfl, rfl,
      DependentGlue.unglue_substitute baseComparison partComparison formed.extension first.member next.member compares, rfl⟩

end GlueRules

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
