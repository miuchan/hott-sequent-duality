import SyntacticCwFHoTTTwoFieldPaths
import SyntacticCwFHoTTComprehension
import SyntacticCwFPathLocalization

namespace SyntacticCwF.HoTTComprehension.TwoFieldPathObjects

open HoTTJudgments.TwoFieldPaths (pathContext pathContext_formed endpoints_typed
  diagonal diagonal_typed diagonal_endpoints pathContext_reindex)

variable {Γ Δ : TelescopeContext}

/-- The two-field identity telescope of arbitrary actual dependent types
    supplies a relative path object of the written context category. -/
def relative (A : TypeAt Γ) (B : TypeAt (extend A)) : ContextPath contexts (extend B) where
  total := ⟨Γ.size + 6, pathContext Γ.written A.val B.val, pathContext_formed Γ.formed A.property B.property⟩
  source := ⟨HoTTJudgments.DependentIdentity.leftEndpoint Γ.size, (endpoints_typed Γ.formed A.property B.property).1⟩
  target := ⟨HoTTJudgments.DependentIdentity.rightEndpoint Γ.size, (endpoints_typed Γ.formed A.property B.property).2⟩
  refl := ⟨diagonal A.val B.val, diagonal_typed Γ.formed A.property B.property⟩
  refl_source := Subtype.ext (diagonal_endpoints A.val B.val).1
  refl_target := Subtype.ext (diagonal_endpoints A.val B.val).2

def liftSubstitution (A : TypeAt Γ) (f : Hom Δ Γ) : Hom (extend (pullType A f)) (extend A) :=
  ⟨f.val.lift, f.property.lift Δ.formed A.property⟩

/-- Simultaneous change of the earlier prefix lifts through the generic
    relative path object at its literally reindexed family. -/
def reindex (A : TypeAt Γ) (B : TypeAt (extend A)) (f : Hom Δ Γ) :
    Hom (relative (pullType A f) (pullType B (liftSubstitution A f))).total (relative A B).total :=
  ⟨f.val.under 6, pathContext_reindex Γ.formed Δ.formed A.property B.property f.property⟩

end SyntacticCwF.HoTTComprehension.TwoFieldPathObjects
