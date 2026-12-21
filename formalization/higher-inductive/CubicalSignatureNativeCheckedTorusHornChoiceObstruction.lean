import CubicalSignatureNativeTorusCheckedHornNames

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusHornChoiceObstruction

open BasedIdentity (PointedFamily)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop loop_end basedArgument filler)
open SignatureNativeTorusCheckedHornNames (fillerMap selected selected_reads)
open SignatureNativeTorusHornAttachment (Names)
open SignatureNativeRawTorusProduct (geometricSquare)

universe u

variable {A : Context.{u}} (family : PointedFamily.{u+1,u+1} A)

private theorem equal_computation {first next : RelativeMapHomotopy (Map.identityMap A) family.over}
    (same : first = next) (firstEnd : (first.atEnd true).value = family.point)
    (nextEnd : (next.atEnd true).value = family.point) (kan : Kan Cofibrations.original family.over)
    {d : Nat} (before after : family.Based d) (argument : before = after) :
    SignatureNativeTorusMotiveFiller.square family first firstEnd kan before =
      SignatureNativeTorusMotiveFiller.square family next nextEnd kan after := by
  cases same
  cases argument
  rfl

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

/-- The actual selected J fillers cannot distinguish two identical
    whole input loops. This holds for every choice of the named Kan data. -/
theorem equal_fillers (same : loop reader false = loop reader true) {d : Nat} (parameter : scope.total.At d) :
    (filler reader false parameter).value = (filler reader true parameter).value :=
  equal_computation (data reader) same (loop_end reader false true) (loop_end reader true true) (ambient reader)
    (basedArgument reader false parameter) (basedArgument reader true parameter)
    (PointedFamily.Based.equal rfl (congrArg (fun line => line.line parameter) same.symm))

theorem equal_horn_names (same : loop reader false = loop reader true) : fillerMap reader false = fillerMap reader true := by
  apply Map.equal_of_apply_eq
  intro d point
  change (SignatureNativeTorusSquareCubeChart.name (data reader).total (filler reader false point.2).value).apply
      (geometricSquare.forward.apply point.1, genericCube d) =
    (SignatureNativeTorusSquareCubeChart.name (data reader).total (filler reader true point.2).value).apply
      (geometricSquare.forward.apply point.1, genericCube d)
  exact congrArg (fun fill => (SignatureNativeTorusSquareCubeChart.name (data reader).total fill).apply
    (geometricSquare.forward.apply point.1, genericCube d)) (equal_fillers reader same point.2)

/-- An arbitrary recorded name with unequal whole horn fields cannot
    already be the selected name of a reader with repeated whole loops. -/
theorem unequal_horns_obstruct (same : loop reader false = loop reader true)
    (chosen : Names scope.total (data reader).total) (distinct : chosen.onFiller false ≠ chosen.onFiller true) :
    chosen.name ≠ selected reader := by
  intro presents
  have reads : chosen = SignatureNativeTorusCheckedHornNames.names reader :=
    (Names.read_name chosen).symm.trans ((congrArg Names.read presents).trans (selected_reads reader))
  exact distinct ((congrArg (fun names => names.onFiller false) reads).trans
    ((equal_horn_names reader same).trans (congrArg (fun names => names.onFiller true) reads.symm)))

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusHornChoiceObstruction
