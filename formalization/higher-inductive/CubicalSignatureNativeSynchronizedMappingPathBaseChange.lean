import CubicalSignatureNativeMappingPathBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeSynchronizedMappingPathBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths (literal triples pack unpack unpack_pack first last graph)
open SignatureNativeMappingPathBaseChange (Square mapped packed raw first_reads last_reads graph_reads)
open SignatureNativeTargetMappingPaths (map map_packed_values)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {A B : Context.{u}} {X Y E : Model A} {X' Y' E' : Model B}
  {f : Arrow X Y} {p : Arrow X E} (q : Arrow Y E) (commutes : f.thenFamily q = p)
  {f' : Arrow X' Y'} {p' : Arrow X' E'} (q' : Arrow Y' E') (commutes' : f'.thenFamily q' = p')
  {base : Map A B} (upper : Square f f' base) (joint : Square p p' base)

private theorem sourceMap {d : Nat} (point : (triples f).family.total.At d) :
    ((pack f').apply ((mapped upper).value.apply point)).val.1 =
      upper.source.value.apply ((pack f).apply point).val.1 :=
  congrArg (fun v => v.val.1) (packed upper point)

private theorem targetMap {d : Nat} (point : (triples f).family.total.At d) :
    ((pack f').apply ((mapped upper).value.apply point)).val.2 =
      upper.target.value.apply ((pack f).apply point).val.2 :=
  congrArg (fun v => v.val.2) (packed upper point)

/-- Change of a complete synchronized trajectory commutes strictly
    with projecting that trajectory to the common endpoint diagram. -/
theorem change_projection
    (sameSource : upper.source.value = joint.source.value)
    (sameTarget : upper.target.value.thenMap q'.value = q.value.thenMap joint.target.value) :
    (mapped upper).value.thenMap (map q' commutes').value =
      (map q commutes).value.thenMap (mapped joint).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let before := (map q' commutes').value.apply ((mapped upper).value.apply point)
  let after := (mapped joint).value.apply ((map q commutes).value.apply point)
  have probes : ((pack p').apply before).val = ((pack p').apply after).val := by
    let x := (pack f).apply point
    refine (map_packed_values q' commutes' _).trans (Prod.ext ?_ ?_)
    · exact (sourceMap upper point).trans
        ((congrArg (fun m => m.apply x.val.1) sameSource).trans
          ((congrArg joint.source.value.apply (congrArg Prod.fst (map_packed_values q commutes point))).symm.trans
            (sourceMap joint ((map q commutes).value.apply point)).symm))
    · exact (congrArg q'.value.apply (targetMap upper point)).trans
        ((congrArg (fun m => m.apply x.val.2) sameTarget).trans
          ((congrArg joint.target.value.apply (congrArg Prod.snd (map_packed_values q commutes point))).symm.trans
            (targetMap joint ((map q commutes).value.apply point)).symm))
  exact (unpack_pack p' before).symm.trans
    ((congrArg (unpack p').apply (Subtype.ext probes)).trans (unpack_pack p' after))

end
end NatCubical.Glue.Sections.SignatureNativeSynchronizedMappingPathBaseChange
