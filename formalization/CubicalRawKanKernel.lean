import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

universe u

/-- A type-directed composition algorithm on actual dependent boxes.
The checked equation identifies its output with the chosen operation
of the original formation, including its dependent index. -/
structure KanKernel {context : Presheaf.{0}} (type : Fibrant.{0,u} context) where
  run : ∀ {d} (box : Box type.family.projection d),
    Cofibrations.original.allows box.extent → type.family.total.At d
  exact : ∀ {d} (box : Box type.family.projection d) (allowed : Cofibrations.original.allows box.extent),
    run box allowed = type.kan.compose box allowed

namespace KanKernel

variable {context localContext : Presheaf.{0}} {type : Fibrant.{0,u} context}

theorem atUpper (kernel : KanKernel type) (box : Box type.family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    type.family.projection.apply (kernel.run box allowed) = box.upper :=
  (congrArg type.family.projection.apply (kernel.exact box allowed)).trans (type.kan.atUpper box allowed)

/-- Reindex the implemented algorithm itself: move the entire box
to the old family, compute there, and lift the result at its new index. -/
def pull (kernel : KanKernel type) (change : Map localContext context) : KanKernel (type.reindex change) where
  run box allowed :=
    let old := (type.family.reindexFamilyMap change).mapBox box
    (type.family.reindexLift change).lift box.upper (kernel.run old allowed)
      ((kernel.atUpper old allowed).trans ((type.family.reindexFamilyMap change).mapBox_upper box).symm)
  exact box allowed := by
    apply (type.family.reindexLift change).ext
    · exact ((type.family.reindexLift change).lift_parameter _ _ _).trans
        ((type.reindex change).kan.atUpper box allowed).symm
    · exact ((type.family.reindexLift change).lift_value _ _ _).trans
        ((kernel.exact _ allowed).trans (type.reindex_preserves change box allowed).symm)

end KanKernel

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
