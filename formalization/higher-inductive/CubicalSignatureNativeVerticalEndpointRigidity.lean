import CubicalSignatureBrownMappingPaths
import CubicalRelativeTypes

namespace NatCubical.Glue.Sections.SignatureNativeVerticalEndpointRigidity

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)

universe u v

noncomputable section

/-- A path over a constant base path has literally equal endpoints.
This asks for strict equality of endpoints, with no assertion that
paths over nonconstant base cubes preserve their values. -/
def VerticalEndpointsEqual {X : Presheaf.{u}} {A : Presheaf.{v}} (over : Map X A) : Prop :=
  ∀ {d : Nat} (line : X.At (d+1)) (base : A.At d), over.apply line = A.restrict base CubeSub.weaken →
    X.restrict line (CubeSub.close false) = X.restrict line (CubeSub.close true)

section Contracted

variable {U V X A : Presheaf.{u}} {q : Map U V} {p : Map X A}
  (h : ContractedFibres q) (move : Map U X) (base : Map V A)
  (commutes : move.thenMap p = q.thenMap base) (rigid : VerticalEndpointsEqual p)

include commutes rigid in
/-- Maps into a display with strictly rigid vertical endpoints take
the same value on a marked fibre and its chosen centre. -/
theorem readsCentre {d : Nat} (x : U.At d) :
    move.apply x = move.apply (h.centre.apply (q.apply x)) := by
  let line := h.line x
  have vertical : p.apply (move.apply line) = A.restrict (base.apply (q.apply x)) CubeSub.weaken :=
    (congrArg (fun f => f.apply line) commutes).trans
      ((congrArg base.apply (h.overLine x)).trans (base.natural (q.apply x) CubeSub.weaken).symm)
  have close (side : Bool) :
      X.restrict (move.apply line) (CubeSub.close side) = move.apply (U.restrict line (CubeSub.close side)) :=
    move.natural line (CubeSub.close side)
  exact (congrArg move.apply (h.upper x)).symm.trans
    ((close true).symm.trans ((rigid (move.apply line) (base.apply (q.apply x)) vertical).symm.trans
      ((close false).trans (congrArg move.apply (h.lower x)))))

include h commutes rigid in
theorem readsSameFibre {d : Nat} (first next : U.At d) (same : q.apply first = q.apply next) :
    move.apply first = move.apply next :=
  (readsCentre h move base commutes rigid first).trans
    ((congrArg (fun b => move.apply (h.centre.apply b)) same).trans
      (readsCentre h move base commutes rigid next).symm)

end Contracted

section ChosenKan

variable {X A : Presheaf.{u}} (over : Map X A)
  (kan : Kan Cofibrations.original over) (rigid : VerticalEndpointsEqual over)

private abbrev lower := relativeLower over
private abbrev upper := endpoint X true
private abbrev baseUpper : Map ((endpoint A false).pullback over) A :=
  ((endpoint A false).pullbackForget over).thenMap (endpoint A true)

private theorem project_upper : (upper (X := X)).thenMap over = (lower over).thenMap (baseUpper over) :=
  Map.equal_of_apply_eq fun line => (over.natural line (CubeSub.close true)).symm

include kan rigid in
/-- Two complete lifts of the same base path with the same lower
endpoint have the same upper endpoint. The comparison uses actual
uniform relative lower evaluation, not a uniqueness choice of lift. -/
theorem upperOfLifts {d : Nat} (first next : X.At (d+1))
    (sameBase : over.apply first = over.apply next)
    (sameLower : X.restrict first (CubeSub.close false) = X.restrict next (CubeSub.close false)) :
    X.restrict first (CubeSub.close true) = X.restrict next (CubeSub.close true) :=
  readsSameFibre (relativeLowerUniform over kan).contractedFibres (upper (X := X)) (baseUpper over)
    (project_upper over) rigid first next (Subtype.ext (Prod.ext sameLower sameBase))

end ChosenKan

section Displayed

variable {A B : Presheaf.{u}} (F : Displayed.{u,v} A)

/-- A displayed local system has bijective restriction at each
generalized cube. Only surjectivity along degeneracies is needed
for vertical endpoint rigidity. -/
theorem ofWeakenSurjective
    (lift : ∀ {d : Nat} (base : A.At d),
      Function.Surjective (fun x : F.fibre base => F.restrict x CubeSub.weaken)) :
    VerticalEndpointsEqual F.projection := by
  intro d line base reads
  obtain ⟨site, value⟩ := line
  change site = A.restrict base CubeSub.weaken at reads
  subst site
  obtain ⟨old, same⟩ := lift base value
  have whole : F.total.restrict ⟨base, old⟩ CubeSub.weaken = ⟨A.restrict base CubeSub.weaken, value⟩ :=
    Sigma.ext rfl (heq_of_eq same)
  exact (congrArg (F.total.restrict · (CubeSub.close false)) whole).symm.trans
    ((restrict_weaken_close F.total ⟨base, old⟩ false).trans
      ((restrict_weaken_close F.total ⟨base, old⟩ true).symm.trans
        (congrArg (F.total.restrict · (CubeSub.close true)) whole)))

theorem reindex (change : Map B A) (rigid : VerticalEndpointsEqual F.projection) :
    VerticalEndpointsEqual (F.reindex change).projection := by
  intro d line base reads
  let compare := F.reindexFamilyMap change
  have named : F.projection.apply (compare.value.apply line) = A.restrict (change.apply base) CubeSub.weaken :=
    (compare.over line).trans ((congrArg change.apply reads).trans (change.natural base CubeSub.weaken).symm)
  apply (F.reindexLift change).ext
  · exact ((congrArg (B.restrict · (CubeSub.close false)) reads).trans (restrict_weaken_close B base false)).trans
      (((congrArg (B.restrict · (CubeSub.close true)) reads).trans (restrict_weaken_close B base true)).symm)
  · exact (compare.value.natural line (CubeSub.close false)).symm.trans
      ((rigid (compare.value.apply line) (change.apply base) named).trans (compare.value.natural line (CubeSub.close true)))

end Displayed

end
end NatCubical.Glue.Sections.SignatureNativeVerticalEndpointRigidity
