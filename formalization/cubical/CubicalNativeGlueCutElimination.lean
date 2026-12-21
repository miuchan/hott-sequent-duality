import CubicalNativeCutJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open FormationCompiler (Comparison)

variable {old new : Presheaf.{0}}

def pullGlueFormation (formed : DependentGlue.Formation old) (change : Map new old) :
    DependentGlue.Formation new :=
  let base := Comparison.canonical formed.input.base change
  let part := Comparison.canonical formed.input.part (formed.input.face.contextMap change)
  ⟨Comparison.glueInput formed.input change base part,
    .pull formed.base change, .pull formed.part (formed.input.face.contextMap change),
    Comparison.glueExtension formed.input change base part formed.extension⟩

/-- Move an arbitrary cut to the actual base and whole face-local
part. Glue introduction remains a rule with those two premises. -/
def pullGlue (formed : DependentGlue.Formation old)
    {oldBase : Section formed.input.base} {oldPart : Section formed.input.part}
    (fit : DependentGlue.Compatible formed.input oldBase oldPart)
    (scope : Telescope new count) (change : Map new old)
    (baseProof : NativeJudgement false scope (oldBase.pull change))
    (partProof : NativeJudgement false (.face scope (formed.input.face.pull change))
      (oldPart.pull (formed.input.face.contextMap change))) :
    NativeJudgement false scope ((DependentGlue.introduce formed.input formed.extension oldBase oldPart fit).pull change) :=
  let baseMap := Comparison.canonical formed.input.base change
  let partMap := Comparison.canonical formed.input.part (formed.input.face.contextMap change)
  let baseMatch : Section.Compares baseMap oldBase (oldBase.pull change) := Section.recover_compares baseMap oldBase
  let partMatch : Section.Compares partMap oldPart (oldPart.pull (formed.input.face.contextMap change)) :=
    Section.recover_compares partMap oldPart
  let rebuilt := pullGlueFormation formed change
  let compatible := DependentGlue.compatible_substitute baseMap partMap oldBase oldPart _ _ fit
    baseMatch partMatch
  finish (Comparison.glue formed.input change baseMap partMap formed.extension) formed.tree
    (.glue rebuilt baseProof partProof compatible)
    (DependentGlue.introduce_substitute baseMap partMap formed.extension oldBase oldPart _ _ fit baseMatch partMatch)

theorem pullGlue_formation (formed : DependentGlue.Formation old)
    {oldBase : Section formed.input.base} {oldPart : Section formed.input.part}
    (fit : DependentGlue.Compatible formed.input oldBase oldPart)
    (scope : Telescope new count) (change : Map new old)
    (baseProof : NativeJudgement false scope (oldBase.pull change))
    (partProof : NativeJudgement false (.face scope (formed.input.face.pull change))
      (oldPart.pull (formed.input.face.contextMap change))) :
    (pullGlue formed fit scope change baseProof partProof).formation = .pull formed.tree change := by
  simp only [pullGlue, finish, cast_formation, formation]

theorem pullGlue_tree (formed : DependentGlue.Formation old)
    {oldBase : Section formed.input.base} {oldPart : Section formed.input.part}
    (fit : DependentGlue.Compatible formed.input oldBase oldPart)
    (scope : Telescope new count) (change : Map new old)
    (baseProof : NativeJudgement false scope (oldBase.pull change))
    (partProof : NativeJudgement false (.face scope (formed.input.face.pull change))
      (oldPart.pull (formed.input.face.contextMap change))) :
    (pullGlue formed fit scope change baseProof partProof).tree =
      .node .glue [baseProof.tree, partProof.tree] := by
  simp only [pullGlue, finish, cast_tree, tree]
  rfl

def pullUnglue (formed : DependentGlue.Formation old) {member : Section formed.type}
    (scope : Telescope new count) (change : Map new old)
    (proof : NativeJudgement false scope (member.pull change)) :
    NativeJudgement false scope ((DependentGlue.unglue formed.input member).pull change) :=
  let baseMap := Comparison.canonical formed.input.base change
  let partMap := Comparison.canonical formed.input.part (formed.input.face.contextMap change)
  let glueMap := Comparison.glue formed.input change baseMap partMap formed.extension
  let rebuilt := pullGlueFormation formed change
  let operand := localizeProof glueMap member rebuilt.tree proof
  finish baseMap formed.base (.unglue rebuilt operand)
    (DependentGlue.unglue_substitute baseMap partMap formed.extension member _
      (CutFreeJudgement.localize_compares glueMap member))

theorem pullUnglue_formation (formed : DependentGlue.Formation old) {member : Section formed.type}
    (scope : Telescope new count) (change : Map new old)
    (proof : NativeJudgement false scope (member.pull change)) :
    (pullUnglue formed scope change proof).formation = .pull formed.base change := by
  simp only [pullUnglue, finish, cast_formation, formation]

theorem pullUnglue_tree (formed : DependentGlue.Formation old) {member : Section formed.type}
    (scope : Telescope new count) (change : Map new old)
    (proof : NativeJudgement false scope (member.pull change)) :
    (pullUnglue formed scope change proof).tree = .node .unglue [proof.tree] := by
  simp only [pullUnglue, finish, cast_tree, localizeProof, tree]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
