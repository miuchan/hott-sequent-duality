import CubicalHomotopyFibre
import CubicalRussellUaTransport
import CubicalFibreExtensionComparison

namespace NatCubical.Glue.Sections.Russell.UATransport

variable (A B : RussellCode.{u} d)
variable (map : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))
variable (equiv : Data.FibreExtension (data := Data.fullFibreData map) (cof := Cofibrations.original))

def relativeHomotopy : RelativeMapHomotopy A.family.projection B.family.projection where
  line := homotopy A B map equiv
  lineAt := homotopy_at A B map equiv
  natural := homotopy_natural A B map equiv

/-- Move the supplied chosen extension along the actual Glue transport
    comparison, so both selections now belong to exactly the same fibres. -/
def transportedFibreExtension :
    Data.FibreExtension (data := Data.fullFibreData (transported A B map equiv))
      (cof := Cofibrations.original) :=
  (relativeHomotopy A B map equiv).transfer
    (fun value => homotopy_end A B map equiv value false)
    (fun value => homotopy_end A B map equiv value true)
    B.kan equiv

variable {e : Nat} {base : B.family.total.At e} {extent : Extent e}
variable (allowed : Cofibrations.original.allows extent)
variable (boundary : Data.FibreBoundary
  (data := Data.fullFibreData (transported A B map equiv)) base extent)

/-- Compare the transported extension with the extension obtained directly
    from Kan transport along the Glue line, relative to the whole given face. -/
def compareTransportedExtension :=
  (transportedFibreExtension A B map equiv).compareSelections
    (pathToEquivalence A B (actualPath A B map equiv)).fibreExtension True.intro allowed boundary

end NatCubical.Glue.Sections.Russell.UATransport
