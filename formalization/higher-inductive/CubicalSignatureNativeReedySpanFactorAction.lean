import CubicalSignatureNativeReedySpanMarkedFactor
import CubicalSignatureNativeSynchronizedMappingPathBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanFactorAction

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths (last graph)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (joint endpointPair)
open SignatureNativeReedySpanMarkedFactor
  (synchronization sourceTrack targetTrack markedFactor graph_source graph_target)
open SignatureNativeMappingPathBaseChange (Square mapped last_reads graph_reads)
open SignatureNativeSynchronizedMappingPathBaseChange (change_projection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {A B : Context.{u}} {ends : Bool → Model A} {ends' : Bool → Model B}
  {S T : ReedySpan ends} {S' T' : ReedySpan ends'}
  (f : (category ends).Hom S T) (f' : (category ends').Hom S' T')
  {base : Map A B}

structure Move (f : (category ends).Hom S T) (f' : (category ends').Hom S' T') (base : Map A B) where
  middle : Square f.value f'.value base
  endpoints : FamilyMap (endpointPair ends).family.projection (endpointPair ends').family.projection base
  source_reads : middle.source.value.thenMap (joint S'.span).value = (joint S.span).value.thenMap endpoints.value
  target_reads : middle.target.value.thenMap (joint T'.span).value = (joint T.span).value.thenMap endpoints.value

variable (move : Move f f' base)

private abbrev idX := FamilyMap.identityFamily S.span.apex.family.projection
private abbrev idX' := FamilyMap.identityFamily S'.span.apex.family.projection

private def firstSquare : Square (idX (S := S)) (idX' (S' := S')) base :=
  ⟨move.middle.source, move.middle.source, rfl⟩

private def commonSquare : Square (joint S.span) (joint S'.span) base :=
  ⟨move.middle.source, move.endpoints, move.source_reads⟩

private abbrev firstMap := (mapped (firstSquare f f' move)).value
private abbrev secondMap := (mapped move.middle).value

private theorem sourceSquare :
    (firstMap f f' move).thenMap (sourceTrack S').value =
      (sourceTrack S).value.thenMap (mapped (commonSquare f f' move)).value :=
  change_projection (joint S.span) (FamilyMap.equal_of_value_eq fun _ => rfl)
    (joint S'.span) (FamilyMap.equal_of_value_eq fun _ => rfl)
    (firstSquare f f' move) (commonSquare f f' move) rfl move.source_reads

private theorem targetSquare :
    (secondMap f f' move).thenMap (targetTrack f').value =
      (targetTrack f).value.thenMap (mapped (commonSquare f f' move)).value :=
  change_projection (joint T.span) (joint_commutes f) (joint T'.span) (joint_commutes f')
    move.middle (commonSquare f f' move) rfl move.target_reads

private abbrev source := (synchronization f).left.value.thenMap (firstMap f f' move)
private abbrev target := (synchronization f).right.value.thenMap (secondMap f f' move)

private theorem fits :
    (source f f' move).thenMap (sourceTrack S').value =
      (target f f' move).thenMap (targetTrack f').value :=
  (congrArg (synchronization f).left.value.thenMap (sourceSquare f f' move)).trans
    ((congrArg (fun m => m.thenMap (mapped (commonSquare f f' move)).value)
      (congrArg FamilyMap.value (synchronization f).square)).trans
      (congrArg (synchronization f).right.value.thenMap (targetSquare f f' move)).symm)

private def pair : Map (synchronization f).apex.family.total
    (SignatureNativeUniverseRoofs.literal (sourceTrack S') (targetTrack f')) where
  apply point := ⟨((source f f' move).apply point, (target f f' move).apply point),
    (congrArg (fun m => m.apply point) (fits f f' move)).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((source f f' move).natural point sub) ((target f f' move).natural point sub))

/-- The original synchronized mapped pair is reified into the
    complete fixed Reedy span mapping-path factor, over the new arity. -/
def action : FamilyMap (synchronization f).apex.family.projection (synchronization f').apex.family.projection base :=
  ⟨(pair f f' move).thenMap (SignatureNativeUniverseRoofs.unpack _ _),
    fun point => move.middle.source.over ((SignatureNativeUniverseMappingPaths.first (idX (S := S))).value.apply
      ((synchronization f).left.value.apply point))⟩

private theorem packed {d : Nat} (point : (synchronization f).apex.family.total.At d) :
    (SignatureNativeUniverseRoofs.pack (sourceTrack S') (targetTrack f')).apply ((action f f' move).value.apply point) =
      (pair f f' move).apply point :=
  SignatureNativeUniverseRoofs.pack_unpack _ _ _

theorem source_reads :
    (action f f' move).value.thenMap (synchronization f').left.value = source f f' move :=
  Map.equal_of_apply_eq fun point => congrArg (fun q => q.val.1) (packed f f' move point)

theorem target_reads :
    (action f f' move).value.thenMap (synchronization f').right.value = target f f' move :=
  Map.equal_of_apply_eq fun point => congrArg (fun q => q.val.2) (packed f f' move point)

theorem ext {K : Context.{u}} {a b : Map K (synchronization f).apex.family.total}
    (source : a.thenMap (synchronization f).left.value = b.thenMap (synchronization f).left.value)
    (target : a.thenMap (synchronization f).right.value = b.thenMap (synchronization f).right.value) :
    a = b := by
  apply Map.equal_of_apply_eq
  intro d point
  have reads :
      (SignatureNativeUniverseRoofs.pack (sourceTrack S) (targetTrack f)).apply (a.apply point) =
        (SignatureNativeUniverseRoofs.pack (sourceTrack S) (targetTrack f)).apply (b.apply point) :=
    Subtype.ext (Prod.ext (congrArg (fun m => m.apply point) source)
      (congrArg (fun m => m.apply point) target))
  exact (SignatureNativeUniverseRoofs.unpack_pack _ _ _).symm.trans
    ((congrArg (SignatureNativeUniverseRoofs.unpack _ _).apply reads).trans
      (SignatureNativeUniverseRoofs.unpack_pack _ _ _))

theorem action_id {base : Map A A} (move : Move f f base)
    (source : move.middle.source.value = Map.identityMap S.span.apex.family.total)
    (target : move.middle.target.value = Map.identityMap T.span.apex.family.total) :
    (action f f move).value = Map.identityMap (synchronization f).apex.family.total := by
  apply ext f
  · exact (source_reads f f move).trans (congrArg (synchronization f).left.value.thenMap
      (SignatureNativeMappingPathBaseChange.mapped_identity (firstSquare f f move) source source))
  · exact (target_reads f f move).trans (congrArg (synchronization f).right.value.thenMap
      (SignatureNativeMappingPathBaseChange.mapped_identity move.middle source target))

theorem action_comp {D : Context.{u}} {ends'' : Bool → Model D}
    {S'' T'' : ReedySpan ends''} (f'' : (category ends'').Hom S'' T'')
    {later : Map B D} {whole : Map A D} (next : Move f' f'' later) (both : Move f f'' whole)
    (readSource : both.middle.source.value = move.middle.source.value.thenMap next.middle.source.value)
    (readTarget : both.middle.target.value = move.middle.target.value.thenMap next.middle.target.value) :
    (action f f'' both).value = (action f f' move).value.thenMap (action f' f'' next).value := by
  apply ext f''
  · exact (source_reads f f'' both).trans
      ((congrArg (synchronization f).left.value.thenMap
        (SignatureNativeMappingPathBaseChange.mapped_trans (firstSquare f f' move)
          (firstSquare f' f'' next) (firstSquare f f'' both) readSource readSource)).trans
        ((congrArg (fun m => m.thenMap (firstMap f' f'' next)) (source_reads f f' move).symm).trans
          (congrArg (action f f' move).value.thenMap (source_reads f' f'' next)).symm))
  · exact (target_reads f f'' both).trans
      ((congrArg (synchronization f).right.value.thenMap
        (SignatureNativeMappingPathBaseChange.mapped_trans move.middle next.middle both.middle readSource readTarget)).trans
        ((congrArg (fun m => m.thenMap (secondMap f' f'' next)) (target_reads f f' move).symm).trans
          (congrArg (action f f' move).value.thenMap (target_reads f' f'' next)).symm))

variable (uniform : UniformFillers (over := (last f.value).value) Cofibrations.original)
  (uniform' : UniformFillers (over := (last f'.value).value) Cofibrations.original)

theorem back_reads :
    (action f f' move).value.thenMap (markedFactor f' uniform').left.value.value =
      (markedFactor f uniform).left.value.value.thenMap move.middle.source.value :=
  (congrArg (fun m => m.thenMap (last (idX' (S' := S'))).value) (source_reads f f' move)).trans
    (congrArg (synchronization f).left.value.thenMap (last_reads (firstSquare f f' move)))

theorem forward_reads :
    (action f f' move).value.thenMap (markedFactor f' uniform').right.value.value =
      (markedFactor f uniform).right.value.value.thenMap move.middle.target.value :=
  (congrArg (fun m => m.thenMap (last f'.value).value) (target_reads f f' move)).trans
    (congrArg (synchronization f).right.value.thenMap (last_reads move.middle))

theorem graph_natural :
    (markedFactor f uniform).graph.value.value.thenMap (action f f' move).value =
      move.middle.source.value.thenMap (markedFactor f' uniform').graph.value.value := by
  apply ext f'
  · exact (congrArg ((markedFactor f uniform).graph.value.value).thenMap (source_reads f f' move)).trans
      ((congrArg (fun m => m.thenMap (firstMap f f' move)) (graph_source f uniform)).trans
        ((graph_reads (firstSquare f f' move)).trans
          (congrArg move.middle.source.value.thenMap (graph_source f' uniform').symm)))
  · exact (congrArg ((markedFactor f uniform).graph.value.value).thenMap (target_reads f f' move)).trans
      ((congrArg (fun m => m.thenMap (secondMap f f' move)) (graph_target f uniform)).trans
        ((graph_reads move.middle).trans
          (congrArg move.middle.source.value.thenMap (graph_target f' uniform').symm)))

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanFactorAction
