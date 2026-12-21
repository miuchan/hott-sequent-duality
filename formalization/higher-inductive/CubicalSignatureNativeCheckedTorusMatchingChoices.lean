import CubicalSignatureNativeCheckedTorusMovingChoices
import CubicalSignatureNativeCheckedTorusRelativeMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMatchingChoices

open PrincipalMatching (SortCategory Diagram)
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusHornReplacement (Original Q)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativeCheckedTorusMovingMatching (Downstream Compatibility)
open SignatureNativeCheckedTorusRelativeMatching (joint target parameter joint_parameter line_reads)
open SignatureNativeCheckedTorusMovingChoices (selectedVertex selectedVertex_projects)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (displays : Diagram.{u+1,u+1,u+1} J)
  (source : shape.Node) (S : CheckedBoundary.{u}) (space : shape.Node → Context.{u})
  (projection : ∀ i, Map (displays.carrier (shape.sort i)) (space i))
  (change : ∀ {i}, shape.Edge source i → Map (Q S) (space i))
  (cone : Map S.E (matching shape displays source))
  (over : ∀ {i} (edge : shape.Edge source i),
    (cone.thenMap (SignatureNativeCheckedTorusMovingMatching.branch shape displays source edge)).thenMap (projection i) =
      S.projection.thenMap (change edge))
  (downstream : Downstream shape displays source (Product Globular.{u} (Q S)))
  (fixed : ∀ {i} (edge : shape.Edge source i),
    (downstream.line edge).map (projection i) = constantLine ((snd Globular.{u} (Q S)).thenMap (change edge)))
  (before : Original S) (fits : Compatibility shape displays source S before cone downstream)

private abbrev matchingMap := joint shape displays source S space projection change cone over
private abbrev prescribed := target shape displays source S space projection change cone over downstream fixed before fits

abbrev Choices := SignatureNativeCheckedTorusMovingChoices.Choices S before
  (matchingMap shape displays source S space projection change cone over)
  (prescribed shape displays source S space projection change cone over downstream fixed before fits)

abbrev contracted (kan : Kan Cofibrations.original (matchingMap shape displays source S space projection change cone over)) :=
  SignatureNativeCheckedTorusMovingChoices.contracted S before
    (matchingMap shape displays source S space projection change cone over)
    (prescribed shape displays source S space projection change cone over downstream fixed before fits) kan

variable (vertex : (Choices shape displays source S space projection change cone over downstream fixed before fits).At 0)

/-- Every vertex of the choice space gives a checked lift of all the
    prescribed matching data without changing the source arity. -/
def readSelected : Recorded S :=
  selectedVertex S before (matchingMap shape displays source S space projection change cone over)
    (prescribed shape displays source S space projection change cone over downstream fixed before fits)
    vertex (parameter shape displays source S space projection change)
    (joint_parameter shape displays source S space projection change cone over) (fun _ => rfl)

theorem selected_branch {i : shape.Node} (edge : shape.Edge source i) :
    (readSelected shape displays source S space projection change cone over downstream fixed before fits vertex).map.value.thenMap
      (cone.thenMap (SignatureNativeCheckedTorusMovingMatching.branch shape displays source edge)) =
    (downstream.line edge).endpoint true :=
  (congrArg (fun name => name.thenMap (SignatureNativeCheckedTorusRelativeMatching.branch shape displays source S
    space projection change edge))
    (selectedVertex_projects S before (matchingMap shape displays source S space projection change cone over)
      (prescribed shape displays source S space projection change cone over downstream fixed before fits)
      vertex (parameter shape displays source S space projection change)
      (joint_parameter shape displays source S space projection change cone over) (fun _ => rfl))).trans
    (congrArg (fun line => line.endpoint true) (line_reads shape displays source S space projection change downstream fixed edge))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMatchingChoices
