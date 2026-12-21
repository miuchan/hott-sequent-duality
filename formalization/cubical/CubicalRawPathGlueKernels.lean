import CubicalRawKanKernel

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)

variable {base context : Presheaf.{0}} {type : Small context}

/-- A Path box is composed in its ambient family. The extra direction
is retained and the endpoint faces are installed by compositionBox. -/
def path (type : Small context) (data : PathLine base type.family.projection) :
    KanKernel (data.fibrant type.kan) where
  run box allowed := ⟨box.upper, data.composeMember box type.kan allowed⟩
  exact _ _ := rfl

/-- Applying the constructed path at an arbitrary signed coordinate
computes the ambient composition of the specialized enlarged box. -/
theorem path_at (type : Small context) (data : PathLine base type.family.projection)
    (box : Box data.displayed.projection d) (allowed : Cofibrations.original.allows box.extent)
    (position : Dimension d) :
    ((path type data).run box allowed).2.evaluate position =
      type.kan.compose ((data.compositionBox box).pull (FibreAxes.specialize position))
        (Cofibrations.original.pull (data.compositionBox_allowed box allowed) (FibreAxes.specialize position)) :=
  type.kan.natural (data.compositionBox box) (data.compositionBox_allowed box allowed) (FibreAxes.specialize position)

theorem path_end (type : Small context) (data : PathLine base type.family.projection)
    (box : Box data.displayed.projection d) (allowed : Cofibrations.original.allows box.extent)
    (side : Bool) :
    ((path type data).run box allowed).2.evaluate (if side then .top else .bottom) =
      (data.endpoint side).apply box.upper :=
  (data.composeMember box type.kan allowed).evaluate_endpoint side

/-- Encode the complete Glue wall sections, compute the chosen
endpoint extension and corrected base, then decode the whole result. -/
def glue (input : DisplayedGlueInput.{0} context)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    KanKernel (input.normalizedGlueCode extension) where
  run box allowed :=
    let encoded := box.map input.normalizedGlueEncode (fun _ => rfl)
    let operation := Data.cchmEndpointExtension (data := input.glueData)
      input.base.kan input.part.kan input.test input.presented extension
    input.normalizedGlueDecode.apply (operation.result input.test encoded allowed)
  exact _ _ := rfl

theorem glue_encode (input : DisplayedGlueInput.{0} context)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (box : Box (input.normalizedGlueCode extension).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    input.normalizedGlueEncode.apply ((glue input extension).run box allowed) =
      (Data.cchmEndpointExtension (data := input.glueData)
        input.base.kan input.part.kan input.test input.presented extension).result
        input.test (box.map input.normalizedGlueEncode (fun _ => rfl)) allowed :=
  input.normalizedGlueEncode_decode _

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel
