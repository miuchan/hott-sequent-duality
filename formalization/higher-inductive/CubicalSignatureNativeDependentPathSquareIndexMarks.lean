import CubicalSignatureNativeDependentPathSquares
import CubicalSignatureNativeSourceMappingPaths
import CubicalSignatureNativeTargetMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeDependentPathSquareIndexMarks

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (index indexTrajectory leftIndex)
open SignatureNativeDependentPathSquares (mapIndex mapIndex_left mapIndex_trajectory)
open SignatureNativeUniverseMappingPaths (triples literal first trajectory pack unpack pack_unpack unpack_pack
  readTriples nameTriples model_family)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {X Y U V : Model B} {f : Arrow X Y} {g : Arrow U V}
  (source : Arrow X U) (target : Arrow Y V) (square : f.thenMap target = source.thenMap g)

private abbrev mid := f.index.thenFamily target.index
private abbrev moveTarget := SignatureNativeTargetMappingPaths.map (f := f.index) (p := mid (f := f) target) target.index rfl
private abbrev moveSource := SignatureNativeSourceMappingPaths.map source.index (congrArg Arrow.index square.symm)
private abbrev move := (moveTarget (f := f) target).thenFamily (moveSource source target square)

private theorem movedLeft : (move source target square).thenFamily (first g.index) = (first f.index).thenFamily source.index :=
  FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun move => move.value.apply ((moveTarget (f := f) target).value.apply point))
      (SignatureNativeSourceMappingPaths.map_first source.index (congrArg Arrow.index square.symm))

private theorem target_line {d : Nat} (point : (triples f.index).family.total.At d) :
    (trajectory (mid (f := f) target)).line ((moveTarget (f := f) target).value.apply point) =
      target.index.value.apply ((trajectory f.index).line point) :=
  congrArg (fun data : (literal (mid (f := f) target)).At d => data.val.2) (pack_unpack (mid (f := f) target) _)

private theorem source_line {d : Nat} (point : (triples (mid (f := f) target)).family.total.At d) :
    (trajectory g.index).line ((moveSource source target square).value.apply point) =
      (trajectory (mid (f := f) target)).line point :=
  congrArg (fun data : (literal g.index).At d => data.val.2) (pack_unpack g.index _)

private theorem movedLine {d : Nat} (point : (triples f.index).family.total.At d) :
    (trajectory g.index).line ((move source target square).value.apply point) =
      target.index.value.apply ((trajectory f.index).line point) :=
  (source_line source target square ((moveTarget (f := f) target).value.apply point)).trans (target_line target point)

private theorem triples_ext {d : Nat} {a b : (triples g.index).family.total.At d}
    (left : (first g.index).value.apply a = (first g.index).value.apply b)
    (whole : (trajectory g.index).line a = (trajectory g.index).line b) : a = b :=
  (unpack_pack g.index a).symm.trans ((congrArg (unpack g.index).apply (Subtype.ext (Prod.ext left whole))).trans (unpack_pack g.index b))

private theorem move_reads {d : Nat} (point : (index f).family.total.At d) :
    (move source target square).value.apply ((readTriples f.index).value.apply point) =
      (readTriples g.index).value.apply ((mapIndex source target square).value.apply point) := by
  apply triples_ext (g := g)
  · exact (congrArg (fun arrow => arrow.value.apply ((readTriples f.index).value.apply point)) (movedLeft source target square)).trans
      (congrArg (fun arrow => arrow.value.apply point) (mapIndex_left source target square)).symm
  · exact (movedLine source target square _).trans
      (congrArg (fun map => map.apply point) (mapIndex_trajectory source target square)).symm

private def retag {A D : SignatureNativeUniverseRoofs.Model B} (same : A = D) :
    SignatureNativeUniverseRoofs.Arrow A D := by
  cases same
  exact FamilyMap.identityFamily A.family.projection

private theorem retag_cancel {A D : SignatureNativeUniverseRoofs.Model B} (same : A = D)
    {d : Nat} (point : A.family.total.At d) : (retag same.symm).value.apply ((retag same).value.apply point) = point := by
  cases same
  rfl

/-- A uniform source map and a Kan target map give original uniform
    lifting of the actual native index path-square arrow. -/
def indexUniform (sourceUniform : UniformFillers (over := source.index.value) Cofibrations.original)
    (targetKan : Kan Cofibrations.original target.index.value) :
    UniformFillers (over := (mapIndex source target square).value) Cofibrations.original :=
  UniformFillers.retract (larger := (move source target square).value) {
    intoDomain := (readTriples f.index).value
    backDomain := (nameTriples f.index).value
    intoBase := (readTriples g.index).value
    backBase := (nameTriples g.index).value
    intoSquare := move_reads source target square
    backSquare := fun point =>
      (retag_cancel (model_family g.index) _).symm.trans
        (congrArg (nameTriples g.index).value.apply
          ((move_reads source target square ((nameTriples f.index).value.apply point)).symm.trans
            (congrArg (move source target square).value.apply (retag_cancel (model_family f.index).symm point))))
    domainCancel := retag_cancel (model_family f.index)
    baseCancel := retag_cancel (model_family g.index) }
    ((SignatureNativeTargetMappingPaths.mapUniform (f := f.index) (p := mid (f := f) target) target.index rfl targetKan).compose
      (SignatureNativeSourceMappingPaths.mapUniform source.index (congrArg Arrow.index square.symm) sourceUniform))

end
end NatCubical.Glue.Sections.SignatureNativeDependentPathSquareIndexMarks
