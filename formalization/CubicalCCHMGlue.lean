import CubicalPresheafFilling
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Kan

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {context : Presheaf.{w}}
variable {sourceOver : Map source context} {targetOver : Map target context} {cof : Cofibrations}

/-- Transport uniform relative composition to an isomorphic presentation
    over the same context. Only the decoded round-trip is needed. -/
def transfer (kan : Kan cof sourceOver) (encode : Map target source) (decode : Map source target)
    (encodeOver : ∀ {d} (value : target.At d), sourceOver.apply (encode.apply value) = targetOver.apply value)
    (decodeOver : ∀ {d} (value : source.At d), targetOver.apply (decode.apply value) = sourceOver.apply value)
    (roundTrip : ∀ {d} (value : target.At d), decode.apply (encode.apply value) = value) : Kan cof targetOver where
  compose box allowed := decode.apply (kan.compose (box.map encode encodeOver) allowed)
  atUpper box allowed := (decodeOver _).trans (kan.atUpper (box.map encode encodeOver) allowed)
  natural box allowed sub :=
    (decode.natural (kan.compose (box.map encode encodeOver) allowed) sub).trans
      (congrArg decode.apply ((kan.natural (box.map encode encodeOver) allowed sub).trans
        (kan.compose_equal (box.map_pull encode encodeOver sub) _ (cof.pull allowed sub))))
  full box allowed active := by
    refine (congrArg decode.apply (kan.full (box.map encode encodeOver) allowed active)).trans ?_
    change decode.apply (source.restrict (encode.apply (box.side.value CubeSub.identity active)) (CubeSub.close true)) =
      target.restrict (box.side.value CubeSub.identity active) (CubeSub.close true)
    rw [← decode.natural, roundTrip]

end Kan

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable {cof : Cofibrations} (baseKan : Kan cof data.baseOver) {partKan : Kan cof data.partFaceOver}

def derivePreservation (filling : Filling partKan)
    (allowEndpoint : ∀ d, cof.allows (Extent.newest d true)) : UniformPreservation baseKan partKan where
  path box allowed := wholePreservation baseKan filling allowEndpoint box allowed
  pathAt box allowed sub active := wholePreservation_at baseKan filling allowEndpoint box allowed sub active
  lower box allowed sub active := wholePreservation_lower baseKan filling allowEndpoint box allowed sub active
  upper box allowed sub active := wholePreservation_upper baseKan filling allowEndpoint box allowed sub active
  overlap box allowed sub active outer := wholePreservation_overlap baseKan filling allowEndpoint box allowed sub active outer
  path_pull := by
    intro d e f box allowed sub next before after
    exact wholePreservation_pull baseKan filling allowEndpoint box allowed sub next before after

end Data

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
variable (test : face.Test)
variable (presented : ∀ {d} (parameter : context.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)
variable (equivalence : FibreExtension (data := data) (cof := Cofibrations.original))

def cchmEndpointExtension : UniformExtension baseKan :=
  let preserve := derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  preserve.extendGlue test (original_fibre_admissibility presented) equivalence

/-- CCHM composition on the Glue presheaf, from the original component
    compositions and the natural fibre extension (CCHM Definition 16). -/
def cchmGlueKan : Kan Cofibrations.original data.contextMap :=
  (cchmEndpointExtension baseKan partKan test presented equivalence).glueKan test

def decodedContextMap (data : Data.{u,v} context face) (test : face.Test) : Map (data.decoded test) context where
  apply value := value.1
  natural _ _ := rfl

/-- The same operation on decoded Glue, where full faces use the actual
    partial type and proper faces retain the complete partial section. -/
def cchmDecodedGlueKan : Kan Cofibrations.original (data.decodedContextMap test) :=
  (cchmGlueKan baseKan partKan test presented equivalence).transfer
    (data.encode test) (data.decode test) (fun _ => rfl) (fun _ => rfl) (data.decodeAt_restoreAt test)

theorem cchmGlueKan_on_whole (box : Box data.contextMap d)
    (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    let output := (cchmGlueKan baseKan partKan test presented equivalence).compose box allowed
    (((data.glued.restrict output sub).2).openAt (whole_to_upper box sub active)).val =
      (wholeComposite box allowed partKan).value sub active := by
  let preserve := derivePreservation baseKan partKan.cchmFilling (fun _ => ⟨.literal 0 true, rfl⟩)
  let complete := preserve.extendGlue test (original_fibre_admissibility presented) equivalence
  exact (complete.choose box allowed).result_on_whole test (complete.upperAllowed box allowed) partKan
    sub active (preserve.extendGlue_whole box allowed test (original_fibre_admissibility presented) equivalence sub active)

end Data

end NatCubical.Glue.Sections
