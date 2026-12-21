import CubicalSignatureNativeTorusLoggedNameCover
import CubicalSignatureNativeTorusHornRequestTransport

namespace NatCubical.Glue.Sections.SignatureNativeTorusLoggedReadback

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn)
open SignatureNativeTorusCheckedHornNames (selected selected_reads wedgeMap fillerMap)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornRequestImage (request request_reads)
open SignatureNativeTorusHornRequestTransport (reads_of_wedge request_map)
open SignatureNativeTorusLoggedNameCover (carrier kan liftedName lifted_wedge lifted_horn wedgeGraph runBox)
open SignatureNativeTorusHornAttachment (Names FilledWedge)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable (S T : CheckedBoundary.{u})

private abbrev oldParameter := S.scope.total
private abbrev nextParameter := T.scope.total
private abbrev over := SignatureNativeLoggedKanCover.over
  (SignatureNativeTorusLoggedNameCover.Labels S) (SignatureNativeTorusHornRequestImage.slice S.reader)

/-- The chart of an actual recovered reader into the logged cover, with
    its literal parameter and decoding of the chosen operations. -/
structure Chart where
  base : Iso (oldParameter S) (nextParameter T)
  family : Iso (carrier S) T.E
  projects : ∀ {d} (p : (carrier S).At d), T.projection.apply (family.forward.apply p) =
    base.forward.apply ((over S).apply p)
  wedge : ((wedgeMap S.reader).thenMap ((wedgeGraph S).value.thenMap family.forward)) =
    (tensor (Map.identityMap Wedge.{u}) base.forward).thenMap (wedgeMap T.reader)

variable (chart : Chart S T)

def decode : FamilyMap T.projection (over S) chart.base.backward where
  value := chart.family.backward
  over point := ((chart.base.backward_forward ((over S).apply (chart.family.backward.apply point))).symm).trans
    (congrArg chart.base.backward.apply
      ((chart.projects (chart.family.backward.apply point)).symm.trans
        (congrArg T.projection.apply (chart.family.forward_backward point))))

private def graphRead : FamilyMap S.projection T.projection chart.base.forward where
  value := (wedgeGraph S).value.thenMap chart.family.forward
  over point := chart.projects ((wedgeGraph S).value.apply point)

private theorem graph_cancel : ((graphRead S T chart).thenFamily (decode S T chart)).value = (wedgeGraph S).value :=
  Map.equal_of_apply_eq fun p => chart.family.backward_forward ((wedgeGraph S).value.apply p)

variable (exactKan : (decode S T chart).Preserves (ambient T.reader) (kan S))

private theorem read_box {d : Nat} (order : Bool) (tick : SignatureNativeRawTorusProduct.ClockSquare.{u}.At d)
    (parameter : (oldParameter S).At d) :
    (decode S T chart).mapBox ((request T.reader order).apply (tick, chart.base.forward.apply parameter)).val =
      (wedgeGraph S).mapBox ((request S.reader order).apply (tick, parameter)).val := by
  let old := ((request S.reader order).apply (tick, parameter)).val
  let f := graphRead S T chart
  let g := decode S T chart
  have original := reads_of_wedge S.reader T.reader f chart.wedge
  have named := request_map S.reader T.reader f original order tick parameter
  rw [← named, FamilyMap.mapBox_then]
  have values := graph_cancel S T chart
  apply Box.ext_components
  · exact chart.base.backward_forward old.parameter
  · rfl
  · exact congrArg (fun m => m.apply old.cap) values
  · intro e sub active next
    exact congrArg (fun m => m.apply (old.side.value sub active)) values

include exactKan in
/-- The chosen horn of the recovered reader is exactly the logarithmic
    composition of the original graph-lifted request. -/
theorem horn_read {d : Nat} (order : Bool) (tick : SignatureNativeRawTorusProduct.ClockSquare.{u}.At d)
    (parameter : (oldParameter S).At d) :
    chart.family.backward.apply ((fillerMap T.reader order).apply (tick, chart.base.forward.apply parameter)) =
      (runBox S).apply ((request S.reader order).apply (tick, parameter)) := by
  let named := (request T.reader order).apply (tick, chart.base.forward.apply parameter)
  have chosen := congrArg (fun m => m.apply (tick, chart.base.forward.apply parameter)) (request_reads T.reader order)
  exact (congrArg chart.family.backward.apply chosen).symm.trans
    ((exactKan named.val named.property).trans ((kan S).compose_equal (read_box S T chart order tick parameter) _ _))

variable (body : Recorded S)

/-- Transport the complete logged name to the actual recovered
    lexical family, with its retained fifth cell. -/
def name : FamilyMap (snd Globular.{u} (nextParameter T)) T.projection (Map.identityMap _) where
  value := ((tensor (Map.identityMap Globular.{u}) chart.base.backward).thenMap (liftedName S body).value).thenMap
    chart.family.forward
  over p := (chart.projects ((liftedName S body).value.apply (p.1, chart.base.backward.apply p.2))).trans
    ((congrArg chart.base.forward.apply ((liftedName S body).over (p.1, chart.base.backward.apply p.2))).trans
      (chart.base.forward_backward p.2))

private abbrev parameterSeed := tensor (Map.identityMap FilledWedge.{u}) chart.base.forward
private abbrev newSeed := (tensor seedIn (Map.identityMap (nextParameter T))).thenMap (name S T chart body).value

private theorem new_seed_read :
    (parameterSeed S T chart).thenMap (newSeed S T chart body) =
      ((tensor seedIn (Map.identityMap (oldParameter S))).thenMap (liftedName S body).value).thenMap chart.family.forward := by
  apply Map.equal_of_apply_eq
  intro d p
  exact congrArg (fun q => chart.family.forward.apply ((liftedName S body).value.apply (seedIn.apply p.1, q)))
    (chart.base.backward_forward p.2)

include exactKan in
/-- The cover's complete logged name gives an actual selected record
    after rechecking, rather than an unverified choice of seed. -/
def recorded : Recorded T where
  map := name S T chart body
  selected_seed := by
    have same : (parameterSeed S T chart).thenMap (newSeed S T chart body) =
        (parameterSeed S T chart).thenMap (selected T.reader) := by
      rw [new_seed_read]
      apply Names.map_ext
      · exact (congrArg (fun m => m.thenMap chart.family.forward) (lifted_wedge S body)).trans
          (chart.wedge.trans ((congrArg (fun n => (tensor (Map.identityMap Wedge.{u}) chart.base.forward).thenMap n.onWedge)
            (selected_reads T.reader)).symm))
      · intro order
        refine (congrArg (fun m => m.thenMap chart.family.forward) (lifted_horn S body order)).trans ?_
        refine Eq.trans ?_ ((congrArg (fun n => (tensor (Map.identityMap _) chart.base.forward).thenMap (n.onFiller order))
          (selected_reads T.reader)).symm)
        apply Map.equal_of_apply_eq
        rintro d ⟨tick, p⟩
        exact (congrArg chart.family.forward.apply (horn_read S T chart exactKan order tick p)).symm.trans
          (chart.family.forward_backward ((fillerMap T.reader order).apply (tick, chart.base.forward.apply p)))
    apply Map.equal_of_apply_eq
    intro d p
    have reads := congrArg (fun m => m.apply (p.1, chart.base.backward.apply p.2)) same
    exact (congrArg (fun x => (newSeed S T chart body).apply (p.1, x)) (chart.base.forward_backward p.2)).symm.trans
      (reads.trans (congrArg (fun x => (selected T.reader).apply (p.1, x)) (chart.base.forward_backward p.2)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusLoggedReadback
