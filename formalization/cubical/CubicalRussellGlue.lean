import CubicalRussellUniverse

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {context : Presheaf.{w}} {face : Face context} (data : Data.{w,u} context face)
variable (test : face.Test)

private theorem fields_heq {index : Type w} {fibre : index → Type u} {left right : Sigma fibre}
    (same : left = right) : HEq left.2 right.2 := by
  cases same
  rfl

/-- Displayed Glue retains the exact readback fibre, with the previously
    verified presheaf restriction. -/
def displayedGlue : Displayed.{w,u} context where
  fibre parameter := data.ReadType parameter (test.exposed parameter)
  restrict {d e parameter} value sub := ((data.decoded test).restrict ⟨parameter, value⟩ sub).2
  identity {d parameter} value := fields_heq ((data.decoded test).identity ⟨parameter, value⟩)
  compose {d e f parameter} value first next :=
    fields_heq ((data.decoded test).compose ⟨parameter, value⟩ first next)
  congruent := by
    intro d e parameter value first next same
    exact fields_heq ((data.decoded test).congruent ⟨parameter, value⟩ same)

variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
variable (presented : ∀ {d} (parameter : context.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)
variable (equivalence : FibreExtension (data := data) (cof := Cofibrations.original))

/-- The actual Glue computation is a chosen composition on a small
    displayed type, so it can be classified in the Russell presheaf. -/
def fibrantGlue : Fibrant.{w,u} context where
  family := data.displayedGlue test
  kan := cchmDecodedGlueKan baseKan partKan test presented equivalence

def glueCodes : Map context russellUniverse.{u} :=
  (data.fibrantGlue test baseKan partKan presented equivalence).classify

theorem decode_glueCodes :
    Russell.decodeMap (data.glueCodes test baseKan partKan presented equivalence) = data.displayedGlue test :=
  Russell.decode_classify (data.fibrantGlue test baseKan partKan presented equivalence)

theorem glueCodes_generic {d : Nat} {face : Face (representable d)} (data : Data.{0,u} (representable d) face)
    (test : face.Test) (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
    (presented : ∀ {e} (parameter : (representable d).At e),
      ∃ guard : Dimension e, Extent.atParameter face parameter = Extent.formula guard)
    (equivalence : FibreExtension (data := data) (cof := Cofibrations.original)) :
    (data.glueCodes test baseKan partKan presented equivalence).apply (genericCube d) =
      data.fibrantGlue test baseKan partKan presented equivalence :=
  Fibrant.classify_generic (data.fibrantGlue test baseKan partKan presented equivalence)

end Data

end NatCubical.Glue.Sections
