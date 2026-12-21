import CubicalSignatureNativePrefixEndpointMotionSubstitution
import CubicalSignatureNativePrefixEndpointPathNames

namespace NatCubical.Glue.Sections.SignatureNativeEndpointIdentitySubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixEndpointPathNames (Naming)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths)

universe u v w

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{v,w}}
variable {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}

private theorem endpoint_ext {first next : Endpoint S} (families : first.family = next.family)
    (reads : ∀ {X Y : C.Obj} (arrow : C.Hom X Y), HEq (first.change arrow) (next.change arrow)) : first = next := by
  cases first with
  | mk family moves _ _ =>
    cases next with
    | mk another later _ _ =>
      cases families
      have edges : @moves = @later := by
        funext X Y arrow
        exact eq_of_heq (reads arrow)
      cases edges
      rfl

private theorem family_heq {A D : Context.{u}} {over : Map A D}
    {A₁ A₂ : Fibrant.{u+1,u} A} {D₁ D₂ : Fibrant.{u+1,u} D}
    {left : FamilyMap A₁.family.projection D₁.family.projection over}
    {right : FamilyMap A₂.family.projection D₂.family.projection over}
    (source : A₁ = A₂) (target : D₁ = D₂)
    (reads : ∀ {d} (first : A₁.family.total.At d) (next : A₂.family.total.At d),
      HEq first next → HEq (left.value.apply first) (right.value.apply next)) : HEq left right := by
  cases source
  cases target
  exact heq_of_eq (FamilyMap.equal_of_value_eq fun point => eq_of_heq (reads point point HEq.rfl))

private theorem change_at_identity (entry : Endpoint S) {X Y : C.Obj} (arrow : C.Hom X Y) :
    HEq ((reindex entry (Morphism.id S)).change arrow) (entry.change arrow) := by
  apply family_heq ((entry.family X).reindex_identity) ((entry.family Y).reindex_identity)
  intro d first next same
  have point : first = next := eq_of_heq same
  have reads := congrArg (fun map => map.apply first) (change_reads entry (Morphism.id S) arrow)
  change ((reindex entry (Morphism.id S)).change arrow).value.apply first = (entry.change arrow).value.apply first at reads
  exact heq_of_eq (reads.trans (congrArg (entry.change arrow).value.apply point))

/-- The actual substituted endpoint at the identity arity recovers its
chosen families and all old-arrow maps literally, including composition. -/
theorem endpoint (entry : Endpoint S) : reindex entry (Morphism.id S) = entry :=
  endpoint_ext (funext fun X => (entry.family X).reindex_identity) (change_at_identity entry)

private theorem motions_heq {E F : Endpoint S} (same : E = F) {first : Motions E} {next : Motions F}
    (reads : ∀ {X Y : C.Obj} (arrow : C.Hom X Y), HEq (first.value arrow) (next.value arrow)) : HEq first next := by
  cases same
  cases first with
  | mk paths _ _ _ _ =>
    cases next with
    | mk later _ _ _ _ =>
      have values : @paths = @later := by
        funext X Y arrow
        exact eq_of_heq (reads arrow)
      cases values
      exact HEq.rfl

private theorem map_heq {A A' D D' : Context.{u}} {first : Map A D} {next : Map A' D'} (source : A = A') (target : D = D')
    (reads : ∀ {d} (before : A.At d) (after : A'.At d), HEq before after → HEq (first.apply before) (next.apply after)) :
    HEq first next := by
  cases source
  cases target
  exact heq_of_eq (Map.equal_of_apply_eq fun point => eq_of_heq (reads point point HEq.rfl))

/-- A redundant identity substitution does not change the whole evaluated
motion needed by the written member check. -/
theorem motion (entry : Endpoint S) (line : Motions entry) : HEq (reindexMotions entry (Morphism.id S) line) line := by
  apply motions_heq (endpoint entry)
  intro X Y arrow
  have reads := reindexMotions_reads entry (Morphism.id S) line arrow
  have atPoint {d : Nat} (point : ((entry.family (P arrow).apex).reindex (Map.identityMap _)).family.total.At d) :
      ((reindexMotions entry (Morphism.id S) line).value arrow).apply point = (line.value arrow).apply point :=
    congrArg (fun map => map.apply point) reads
  -- Maps have heterogeneously equal presheaf types before reading the two
  -- endpoint equalities. Their values have the same indexed cube types.
  have source := congrArg Displayed.total (entry.family (P arrow).apex).family.reindex_identity
  have target := congrArg (fun display => paths display.total) (entry.family Y).family.reindex_identity
  exact map_heq source target fun first next same => heq_of_eq ((atPoint first).trans
    (congrArg (line.value arrow).apply (eq_of_heq same)))

/-- Both exact path-name packets recover the same entire cube from a
fixed request. Their three readback equations force all output values. -/
theorem naming_unique {entry : Endpoint S} {line : Motions entry} (first next : Naming entry line) : first = next := by
  cases first with
  | mk read base cap full unique =>
    cases next with
    | mk selected nextBase nextCap nextFull _ =>
      have names : @read = @selected := by
        funext X Y arrow A request
        apply Map.equal_of_apply_eq
        intro d point
        exact unique arrow
          ((congrArg (fun map => map.apply point) (base arrow request)).trans
            (congrArg (fun map => map.apply point) (nextBase arrow request)).symm)
          ((congrArg (fun map => map.apply point) (cap arrow request)).trans
            (congrArg (fun map => map.apply point) (nextCap arrow request)).symm)
          ((congrArg (fun map => map.apply point) (full arrow request)).trans
            (congrArg (fun map => map.apply point) (nextFull arrow request)).symm)
      cases names
      rfl

end
end NatCubical.Glue.Sections.SignatureNativeEndpointIdentitySubstitution
