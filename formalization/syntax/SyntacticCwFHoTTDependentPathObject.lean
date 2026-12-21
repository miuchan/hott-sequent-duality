import SyntacticCwFHoTTComprehension
import SyntacticCwFHoTTDependentIdentity
import SyntacticCwFPathLocalization

namespace SyntacticCwF.HoTTComprehension.DependentPath

open HoTTJudgments.DependentIdentity (endpoint endpoint_formed pathContext pathContext_formed
  leftEndpoint leftEndpoint_typed rightEndpoint rightEndpoint_typed diagonal diagonal_typed diagonal_endpoints
  pathContext_reindex)

def endpointContext (Γ : TelescopeContext) : TelescopeContext :=
  ⟨Γ.size + 2, endpoint Γ.written, endpoint_formed Γ.formed⟩

/-- For the actual formed two-field telescope, all three maps of the
    relative path construction are typed arrows of comprehension. -/
def pathObject (Γ : TelescopeContext) : ContextPath contexts (endpointContext Γ) where
  total := ⟨Γ.size + 6, pathContext Γ.written, pathContext_formed Γ.formed⟩
  source := ⟨leftEndpoint Γ.size, leftEndpoint_typed Γ.formed⟩
  target := ⟨rightEndpoint Γ.size, rightEndpoint_typed Γ.formed⟩
  refl := ⟨diagonal Γ.size, diagonal_typed Γ.formed⟩
  refl_source := Subtype.ext (diagonal_endpoints Γ.size).1
  refl_target := Subtype.ext (diagonal_endpoints Γ.size).2

/-- The dependent path context itself lifts every substitution of its
    old prefix through the six original binders. -/
def reindex {Γ Δ : TelescopeContext} (f : Hom Δ Γ) :
    Hom (pathObject Δ).total (pathObject Γ).total :=
  ⟨f.val.under 6, pathContext_reindex Γ.formed Δ.formed f.property⟩

end SyntacticCwF.HoTTComprehension.DependentPath
