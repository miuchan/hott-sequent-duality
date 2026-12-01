import CubicalLexicalOrdinarySubstitutionRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SubstitutionContext

open BoundSides (Dimension)

def dimensionBinder (ctx : SubstitutionContext) : SubstitutionContext :=
  ⟨.dimension ctx.source, .dimension ctx.target, ctx.written.dimensionBinder, ctx.geometry.underDimension,
    ctx.sourceDecls.dimensionExtension, ctx.targetDecls.dimensionExtension⟩

def faceBinder (ctx : SubstitutionContext) (face : Face ctx.old) : SubstitutionContext :=
  let moved := face.pull ctx.geometry.map
  ⟨.face ctx.source face, .face ctx.target moved, ctx.written, ctx.geometry.underFaceOf face moved rfl,
    ctx.sourceDecls.faceExtension face, ctx.targetDecls.faceExtension moved⟩

def writtenFaceBinder (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount) : SubstitutionContext :=
  let sourceFace := (WrittenFace.ofScoped ctx.source guard).interpret.face
  let targetFace := (WrittenFace.ofScoped ctx.target (guard.subst ctx.written.dimension)).interpret.face
  ⟨.face ctx.source sourceFace, .face ctx.target targetFace, ctx.written, ctx.geometry.underWrittenFace guard,
    ctx.sourceDecls.faceExtension sourceFace, ctx.targetDecls.faceExtension targetFace⟩

theorem faceBinder_map (ctx : SubstitutionContext) (face : Face ctx.old) :
    (ctx.faceBinder face).geometry.map = face.contextMap ctx.geometry.map :=
  eq_of_heq (ctx.geometry.underFaceOf_map (sourceFace := face) rfl)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SubstitutionContext
