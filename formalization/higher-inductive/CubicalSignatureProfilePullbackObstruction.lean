import CubicalSignatureRelativeProfilePullbacks
import CubicalSignatureNativeJointMatchingObstruction

namespace NatCubical.Glue.Sections.SignatureProfilePullbackObstruction

open BoundSides (CubeSub)
open SignatureRelativeProfilePullbacks (literal matching)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

variable {T : Presheaf.{u}} {E : Presheaf.{u}} (collapse : Map E T)
  (thin : ∀ {d}, Subsingleton (T.At d))

private abbrev loop := Map.identityMap E
private abbrev restrictPair := literal loop loop collapse loop loop collapse collapse rfl rfl

private abbrev vertex (edge : E.At 1) (side : Bool) := E.restrict edge (CubeSub.close side)

private def request (edge : E.At 1) : Box (restrictPair collapse) 0 where
  parameter := ⟨(E.restrict (vertex edge false) CubeSub.weaken, edge), @Subsingleton.elim _ (thin (d := 1)) _ _⟩
  extent := Extent.empty 0
  cap := ⟨(vertex edge false, vertex edge false), rfl⟩
  side := ⟨fun _ active => (Extent.empty_elim active).elim,
    fun _ _ active _ => (Extent.empty_elim active).elim,
    fun _ active _ => (Extent.empty_elim active).elim⟩
  capAt := Subtype.ext (Prod.ext (restrict_weaken_close E (vertex edge false) false).symm rfl)
  sideAt _ active := (Extent.empty_elim active).elim
  lower _ active := (Extent.empty_elim active).elim

include thin in
/-- Even when each original total arrow and each joint projection is
    an identity, their literal pullback over the independent profile
    pullback can fail Kan. The requested upper vertices disagree. -/
theorem pullback_not_kan (edge : E.At 1) (distinct : vertex edge false ≠ vertex edge true) :
    ¬ Nonempty (Kan Cofibrations.original (restrictPair collapse)) := by
  rintro ⟨kan⟩
  let box := request collapse thin edge
  let allowed : Cofibrations.original.allows box.extent := Extent.empty_allowed 0
  let point := kan.compose box allowed
  have upper := kan.atUpper box allowed
  have first : point.val.1 = E.restrict (E.restrict (vertex edge false) CubeSub.weaken) (CubeSub.close true) :=
    congrArg (fun value => value.val.1) upper
  have next : point.val.2 = vertex edge true := congrArg (fun value => value.val.2) upper
  exact distinct (((first.trans (restrict_weaken_close E (vertex edge false) true)).symm.trans
    point.property.symm).trans next)

private def matchingRequest (edge : E.At 1) : Box (matching loop collapse loop collapse rfl) 0 where
  parameter := ⟨(E.restrict (vertex edge false) CubeSub.weaken, edge), @Subsingleton.elim _ (thin (d := 1)) _ _⟩
  extent := Extent.empty 0
  cap := vertex edge false
  side := ⟨fun _ active => (Extent.empty_elim active).elim,
    fun _ _ active _ => (Extent.empty_elim active).elim,
    fun _ active _ => (Extent.empty_elim active).elim⟩
  capAt := Subtype.ext (Prod.ext (restrict_weaken_close E (vertex edge false) false).symm rfl)
  sideAt _ active := (Extent.empty_elim active).elim
  lower _ active := (Extent.empty_elim active).elim

include thin in
/-- The missing hypothesis in the relative profile pullback theorem
    really fails for the same square. -/
theorem matching_not_kan (edge : E.At 1) (distinct : vertex edge false ≠ vertex edge true) :
    ¬ Nonempty (Kan Cofibrations.original (matching loop collapse loop collapse rfl)) := by
  rintro ⟨kan⟩
  let box := matchingRequest collapse thin edge
  let allowed : Cofibrations.original.allows box.extent := Extent.empty_allowed 0
  have upper := kan.atUpper box allowed
  have first := congrArg (fun value => value.val.1) upper
  have next := congrArg (fun value => value.val.2) upper
  exact distinct ((first.trans (restrict_weaken_close E (vertex edge false) true)).symm.trans next)

end NatCubical.Glue.Sections.SignatureProfilePullbackObstruction
