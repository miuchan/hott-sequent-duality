import CubicalSignatureNativePrefixTableUniformity
import CubicalSignatureNativePrefixPiEndpoints
import CubicalSignatureNativeUniverseCotensorMatching

namespace NatCubical.Glue.Sections.SignatureNativeCompactPiUniform

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseCotensors (matching matchingIso overSource overSource_reads)
open SignatureNativePrefixPiEndpoints (compactMap compactLift compact_probe argument argument_at argument_reads)
open SignatureNativePrefixTableUniformity (tableUniform)
open SignatureNativeArityMotionTables (mapTables)
open SmallDisplayedProducts (fibrant encodeMap decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open DependentProduct (Section)
open BoundSides (CubeSub)

universe u

noncomputable section

section Iso

variable {X Y Z : Context.{u}} {f : Map X Y} {g : Map X Z}

private def uniformAlongTarget (chart : Iso Y Z) (reads : f.thenMap chart.forward = g)
    (fill : UniformFillers (over := g) Cofibrations.original) : UniformFillers (over := f) Cofibrations.original :=
  UniformFillers.retract (larger := g) {
    intoDomain := Map.identityMap X
    backDomain := Map.identityMap X
    intoBase := chart.forward
    backBase := chart.backward
    intoSquare point := (congrArg (fun map => map.apply point) reads).symm
    backSquare point := ((congrArg chart.backward.apply (congrArg (fun map => map.apply point) reads).symm).trans
      (chart.backward_forward (f.apply point))).symm
    domainCancel _ := rfl
    baseCancel := chart.backward_forward } fill

end Iso

section OverSource

variable {A B : Context.{u}} {X : Fibrant.{u+1,u} A} {Y : Fibrant.{u+1,u} B} {base : Map A B}
  (move : FamilyMap X.family.projection Y.family.projection base)

private def overSourceUniform (fill : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := (overSource move).value) Cofibrations.original :=
  let chart := matchingIso (X := Y.reindex base) (Y.family.reindexFamilyMap base) (Y.family.reindexLift base)
  uniformAlongTarget (f := (overSource move).value) (g := matching move) chart (Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext (overSource_reads move point) ((overSource move).over point))) fill

end OverSource

section Tables

variable {A : Context.{u}} (first : Fibrant.{u+1,u} A)
  {X Y : Fibrant.{u+1,u} first.family.total}
  (move : FamilyMap X.family.projection Y.family.projection (Map.identityMap first.family.total))

private abbrev identityFamily := FamilyMap.identityFamily first.family.projection
private abbrev identityLift := FamilyMap.identityLift first.family.projection
private abbrev translate := compactMap (identityFamily first) move (identityLift first)

private theorem translated_reads :
    (translate first move).value.thenMap (encodeMap first.family Y.family) =
      (encodeMap first.family X.family).thenMap
      (mapTables first.family.projection move.value (Map.equal_of_apply_eq move.over)) := by
  apply Map.equal_of_apply_eq
  intro d value
  apply Sigma.ext
  · exact (translate first move).over value
  · apply Section.dependent_ext ((translate first move).over value)
    intro e sub arg before after
    exact compact_probe (identityFamily first) move (identityLift first) value sub arg before

private def overIdentityUniform (fill : UniformFillers (over := move.value) Cofibrations.original) :
    UniformFillers (over := (translate first move).value) Cofibrations.original := by
  let enc := encodeMap first.family X.family
  let dec := decodeMap first.family X.family
  let enc' := encodeMap first.family Y.family
  let dec' := decodeMap first.family Y.family
  refine UniformFillers.retract (larger := mapTables first.family.projection move.value (Map.equal_of_apply_eq move.over)) {
    intoDomain := enc
    backDomain := dec
    intoBase := enc'
    backBase := dec'
    intoSquare point := (congrArg (fun map => map.apply point) (translated_reads first move)).symm
    backSquare point := ?_
    domainCancel := decodeMap_encodeMap _ _
    baseCancel := decodeMap_encodeMap _ _ } (tableUniform first.family.projection move.value (Map.equal_of_apply_eq move.over) fill)
  have reads := congrArg (fun map => map.apply (dec.apply point)) (translated_reads first move)
  exact ((congrArg dec'.apply ((congrArg (mapTables first.family.projection move.value (Map.equal_of_apply_eq move.over)).apply
    (encodeMap_decodeMap first.family X.family point)).symm.trans reads.symm)).trans
    (decodeMap_encodeMap first.family Y.family _)).symm

end Tables

section Product

variable {A B : Context.{u}} {first : Fibrant.{u+1,u} A} {next : Fibrant.{u+1,u} B}
  {body : Fibrant.{u+1,u} first.family.total} {later : Fibrant.{u+1,u} next.family.total} {base : Map A B}
  (domain : FamilyMap first.family.projection next.family.projection base)
  (codomain : FamilyMap body.family.projection later.family.projection domain.value) (pull : domain.Lift)

private abbrev split := translate first (X := body) (Y := later.reindex domain.value) (overSource codomain)
private abbrev into := compactMap (body := later.reindex domain.value) (later := later) domain
  (later.family.reindexFamilyMap domain.value) pull
private abbrev intoLift := compactLift (body := later.reindex domain.value) (later := later) domain
  (later.family.reindexFamilyMap domain.value) pull (later.family.reindexLift domain.value)

private theorem factor_reads :
    (split domain codomain).value.thenMap (into (later := later) domain pull).value = (compactMap domain codomain pull).value := by
  apply Map.equal_of_apply_eq
  intro d sectionValue
  let mid := (split domain codomain).value.apply sectionValue
  let a := (into domain pull).value.apply mid
  let b := (compactMap domain codomain pull).value.apply sectionValue
  let encode := encodeMap next.family later.family
  have baseRead : a.1 = b.1 :=
    ((into domain pull).over mid).trans
      ((congrArg base.apply ((split domain codomain).over sectionValue)).trans ((compactMap domain codomain pull).over sectionValue).symm)
  have same : encode.apply a = encode.apply b := by
    apply Sigma.ext (show (encode.apply a).1 = (encode.apply b).1 from baseRead)
    apply Section.dependent_ext baseRead
    intro e sub slot before after
    have named₁ : next.family.projection.apply slot = B.restrict (base.apply mid.1) sub :=
      before.trans (congrArg (fun x => B.restrict x sub) ((into domain pull).over mid))
    have named₂ : next.family.projection.apply slot = B.restrict (base.apply sectionValue.1) sub :=
      after.trans (congrArg (fun x => B.restrict x sub) ((compactMap domain codomain pull).over sectionValue))
    have midBase : mid.1 = sectionValue.1 := (split domain codomain).over sectionValue
    have lifted : argument domain pull mid.1 sub slot named₁ = argument domain pull sectionValue.1 sub slot named₂ := by
      exact pull.ext ((argument_at domain pull mid.1 sub slot named₁).trans
        ((congrArg (fun x => A.restrict x sub) midBase).trans (argument_at domain pull sectionValue.1 sub slot named₂).symm))
        ((argument_reads domain pull mid.1 sub slot named₁).trans (argument_reads domain pull sectionValue.1 sub slot named₂).symm)
    have slotAt : first.family.projection.apply (argument domain pull mid.1 sub slot named₁) =
        A.restrict sectionValue.1 sub :=
      (argument_at domain pull mid.1 sub slot named₁).trans (congrArg (fun x => A.restrict x sub) midBase)
    exact (compact_probe (body := later.reindex domain.value) (later := later) domain
      (later.family.reindexFamilyMap domain.value) pull mid sub slot named₁).trans (by
      change (later.family.reindexFamilyMap domain.value).value.apply
        (((encodeMap first.family (later.reindex domain.value).family).apply mid).2.apply sub
          (argument domain pull mid.1 sub slot named₁) (argument_at domain pull mid.1 sub slot named₁)) = _
      have actual := compact_probe (body := body) (later := later.reindex domain.value) (identityFamily first)
        (overSource codomain) (identityLift first) sectionValue sub
        (argument domain pull mid.1 sub slot named₁) slotAt
      exact (congrArg (later.family.reindexFamilyMap domain.value).value.apply actual).trans
        ((overSource_reads codomain _).trans
          ((congrArg codomain.value.apply
            (((encodeMap first.family body.family).apply sectionValue).2.apply_arg_eq sub lifted _ _)).trans
            (compact_probe domain codomain pull sectionValue sub slot named₂).symm)))
  exact ((decodeMap_encodeMap next.family later.family a).symm.trans
    ((congrArg (decodeMap next.family later.family).apply same).trans (decodeMap_encodeMap _ _ b)))

/-- For the literal small dependent Π comparison, an original-relative
    uniform body map over a Cartesian argument square gives original-
    relative uniform fillers on the whole displayed product. -/
def uniform (bodyFills : UniformFillers (over := matching codomain) Cofibrations.original) :
    UniformFillers (over := matching (compactMap domain codomain pull)) Cofibrations.original := by
  let chart := matchingIso (into (later := later) domain pull) (intoLift (later := later) domain pull)
  have reads : (split domain codomain).value.thenMap chart.forward = matching (compactMap domain codomain pull) :=
    Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext ((congrArg (fun map => map.apply point) (factor_reads domain codomain pull)))
      ((split domain codomain).over point))
  exact uniformAlongTarget (f := matching (compactMap domain codomain pull)) (g := (split domain codomain).value) chart.symm
    (Map.equal_of_apply_eq fun point => by
      change chart.backward.apply ((matching (compactMap domain codomain pull)).apply point) = _
      rw [← reads]
      exact chart.backward_forward ((split domain codomain).value.apply point))
    (overIdentityUniform first (overSource codomain) (overSourceUniform codomain bodyFills))

end Product
end
end NatCubical.Glue.Sections.SignatureNativeCompactPiUniform
