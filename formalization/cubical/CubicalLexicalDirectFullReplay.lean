import CubicalLexicalDirectUniverseReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext)

/-- Actual checking and comparison of the two forward sections suffice
for the forward-map square. A fibre extension is still supplied at
the map selected by that target check. -/
def GluePremisesAcross.ofChecked {host : Host} {ctx : SubstitutionContext}
    {guard : Dimension ctx.source.dimensionCount} {first : LexicalGlueSource.Reading ctx.source guard}
    {nextBase : Lexical.TypeReading ctx.new} {nextPart : Lexical.TypeReading (ctx.directGlueFace guard).new}
    {baseCmp : Comparison nextBase.expected.type first.base.expected.type ctx.geometry.map}
    {partCmp : Comparison nextPart.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map}
    {written : ctx.SourceTerm} {label : Nat}
    {nextForward : SurfaceAt (ctx.directGlueFace guard).target
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
        nextBase.expected nextPart.expected).expected.form}
    {extension : Data.FibreExtension (data := Data.fullFibreData (LexicalGlueSource.forwardMap nextForward.member))
      (cof := Cofibrations.original)}
    (checked : Lexical.Checks host.lexical (ctx.directGlueFace guard).target (ctx.directGlueFace guard).targetDecls
      (written.subst ctx.written)
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
        nextBase.expected nextPart.expected) nextForward)
    (offered : host.extension (ctx.directGlueFace guard).target (LexicalGlueSource.forwardMap nextForward.member) label =
      some extension)
    (agrees : Section.Compares
      (glueForwardComparison ctx guard first.base.expected nextBase.expected first.part.expected nextPart.expected baseCmp partCmp)
      first.forward.member nextForward.member)
    (preserves : let next : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension) :=
        ⟨nextBase, nextPart, nextForward, extension⟩
      Data.GlueComparison.PreservesFibreExtension (glueRawComparison ctx guard first next baseCmp partCmp
        (GlueForwardSquare.ofChecked ctx guard first next baseCmp partCmp agrees))
        next.formation.extension first.formation.extension) :
    GluePremisesAcross host ctx guard first nextBase nextPart baseCmp partCmp written label :=
  ⟨nextForward, extension, checked, offered,
    GlueForwardSquare.ofChecked ctx guard first ⟨nextBase, nextPart, nextForward, extension⟩ baseCmp partCmp agrees, preserves⟩

/-- A target lookup offering the canonical face-local transported
certificate discharges extension preservation. The certificate only
depends on the two actual forward readings and their comparison. -/
def GluePremisesAcross.ofCanonical {host : Host} {ctx : SubstitutionContext}
    {guard : Dimension ctx.source.dimensionCount} {first : LexicalGlueSource.Reading ctx.source guard}
    {nextBase : Lexical.TypeReading ctx.new} {nextPart : Lexical.TypeReading (ctx.directGlueFace guard).new}
    {baseCmp : Comparison nextBase.expected.type first.base.expected.type ctx.geometry.map}
    {partCmp : Comparison nextPart.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map}
    {written : ctx.SourceTerm} {label : Nat}
    {nextForward : SurfaceAt (ctx.directGlueFace guard).target
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
        nextBase.expected nextPart.expected).expected.form}
    (checked : Lexical.Checks host.lexical (ctx.directGlueFace guard).target (ctx.directGlueFace guard).targetDecls
      (written.subst ctx.written)
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
        nextBase.expected nextPart.expected) nextForward)
    (agrees : Section.Compares
      (glueForwardComparison ctx guard first.base.expected nextBase.expected first.part.expected nextPart.expected baseCmp partCmp)
      first.forward.member nextForward.member)
    (offered : host.extension (ctx.directGlueFace guard).target (LexicalGlueSource.forwardMap nextForward.member) label =
      some (transportGlueLocalExtension ctx guard first.base.expected nextBase.expected first.part.expected
        nextPart.expected baseCmp partCmp first.forward.member nextForward.member agrees first.extension)) :
    GluePremisesAcross host ctx guard first nextBase nextPart baseCmp partCmp written label := by
  let extension := transportGlueLocalExtension ctx guard first.base.expected nextBase.expected first.part.expected
    nextPart.expected baseCmp partCmp first.forward.member nextForward.member agrees first.extension
  let target : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension) :=
    ⟨nextBase, nextPart, nextForward, extension⟩
  let square : GlueForwardSquare ctx guard first target baseCmp partCmp :=
    GlueForwardSquare.ofChecked ctx guard first target baseCmp partCmp agrees
  refine ⟨nextForward, extension, checked, offered, square, ?_⟩
  exact glueExtension_fromCanonical ctx guard first target baseCmp partCmp square agrees rfl

/-- The full type and code replay policy combines the ordinary local
queries with checking of the chosen forward terms and extensions. -/
structure FullReplayRules (sourceHost targetHost : Host) extends ReplayRules sourceHost targetHost where
  glue : GlueReplayRules sourceHost targetHost admissible

/-- All accepted written type and code forms recheck under the same
mixed recursion, including nested Glue, quotation and decoding. -/
theorem recheckFull {sourceHost targetHost : Host} (rules : FullReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {kind : Kind} {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (formed : Forms sourceHost ctx.source ctx.sourceDecls written first) :
    Nonempty (Rechecked targetHost ctx written first) :=
  recheckWithGlue rules.toReplayRules rules.glue ctx allowed formed

/-- Start with an actual checker success and obtain the exact checker
result of the substituted expression and its native comparison. -/
theorem recheckFull_inferred {sourceHost targetHost : Host} (rules : FullReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {kind : Kind} {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (accepted : infer sourceHost ctx.source ctx.sourceDecls written = some first) :
    ∃ moved : Rechecked targetHost ctx written first,
      infer targetHost ctx.target ctx.targetDecls (written.subst ctx.written) = some moved.result := by
  obtain ⟨moved⟩ := recheckFull rules ctx allowed
    ((infer_iff sourceHost ctx.source ctx.sourceDecls written first).mp accepted)
  exact ⟨moved, moved.accepts⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
