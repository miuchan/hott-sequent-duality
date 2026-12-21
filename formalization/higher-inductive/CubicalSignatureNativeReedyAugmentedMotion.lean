import CubicalSignatureNativeReedyAugmentedProfile
import CubicalSignatureNativeReedyAnchorMotion
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeReedyAugmentedMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc)
open SignatureNativeRelativeReedyReplacement (Prefix)
open SignatureNativeReedyAugmentedProfile (Case augment)

universe u

noncomputable section

private theorem hom_ext {S E B : Context.{u}} {source : Map S B} {over : Map E B}
    {first next : RelativeMapHomotopy source over} (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {rank : Nat} (prior : Prefix shape original arities base rank) (assoc : Assoc shape)
  (bound : ∀ i, shape.rank i < rank) (cut : Nat) {i : shape.Node}

private abbrev entry (j : shape.Node) := prior.entry j (bound j)

variable {S : Context.{u}} (name : Map S (entry prior bound i).total)
  (line : RelativeMapHomotopy (name.thenMap (entry prior bound i).over) (entry prior bound i).over)
  (kept : shape.rank i < cut → ∀ {d} (point : S.At d),
    line.line point = (entry prior bound i).total.restrict (name.apply point) CubeSub.weaken)
  (held : ∀ {j : shape.Node} (edge : shape.Edge i j), shape.rank j < cut → ∀ {d} (point : S.At d),
    (prior.move edge (bound i) (bound j)).apply (line.line point) =
      (entry prior bound j).total.restrict ((prior.move edge (bound i) (bound j)).apply (name.apply point)) CubeSub.weaken)

/-- A motion stationary on its old profile and every reached kept
    carrier is stationary over the exact augmented profile. -/
def promote (kind : Case prior assoc bound cut i) : RelativeMapHomotopy
    (name.thenMap (augment prior assoc bound cut i kind)) (augment prior assoc bound cut i kind) :=
  match kind with
  | .kept hit => ⟨line.line, kept hit, line.natural⟩
  | .absent _ => line
  | .anchored cone => SignatureNativeReedyAnchorMotion.constrain prior assoc (bound i) cut cone name line (Map.identityMap S)
      (name.thenMap (prior.move cone.anchor.2 (bound i) (bound cone.anchor.1))) rfl
      (held cone.anchor.2 cone.present)

/-- Promotion keeps the entire original raw line, including all probes. -/
theorem promote_line (kind : Case prior assoc bound cut i) {d : Nat} (point : S.At d) :
    (promote prior assoc bound cut name line (@kept) (@held) kind).line point = line.line point := by
  cases kind <;> rfl

/-- Promotion preserves both raw endpoint maps literally. -/
theorem promote_end (kind : Case prior assoc bound cut i) (side : Bool) :
    ((promote prior assoc bound cut name line (@kept) (@held) kind).atEnd side).value = (line.atEnd side).value :=
  Map.equal_of_apply_eq fun point => congrArg (fun cube => (entry prior bound i).total.restrict cube (CubeSub.close side))
    (promote_line prior assoc bound cut name line (@kept) (@held) kind point)

/-- At a kept vertex the whole homotopy is the literal constant line
    in its entire original carrier, over the identity projection. -/
theorem promote_kept (hit : shape.rank i < cut) :
    promote prior assoc bound cut name line (@kept) (@held) (.kept hit) =
      RelativeMapHomotopy.stationary ⟨name, fun _ => rfl⟩ :=
  hom_ext (funext fun _ => funext fun point => kept hit point)

/-- Changing the presentation of the same augmented case does not
    change its retained whole motion. -/
theorem promote_kind_heq {first next : Case prior assoc bound cut i} (same : first = next) :
    HEq (promote prior assoc bound cut name line (@kept) (@held) first)
      (promote prior assoc bound cut name line (@kept) (@held) next) := by
  cases same
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeReedyAugmentedMotion
