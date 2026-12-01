import CubicalRawKanKernel
import CubicalRussellUniverseKan

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel

open BoundSides (CubeSub Dimension)

universe u

private def universeCodes :
    Map (Russell.fibrantUniverse.{u}).family.total russellUniverse.{u} :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

def computeRussellCode (box : Box Russell.universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent)
    (test : ∀ {e} (probe : CubeSub d e), Decidable (box.extent.holds probe)) : RussellCode.{u} d :=
  (Russell.compositionInputWithTest box allowed test).strictComposeCode

theorem computeRussellCode_exact (box : Box Russell.universeProjection.{u} d)
    (allowed : Cofibrations.original.allows box.extent)
    (test : ∀ {e} (probe : CubeSub d e), Decidable (box.extent.holds probe)) :
    computeRussellCode box allowed test = Russell.universeKan.compose box allowed :=
  congrArg Russell.CompositionInput.strictComposeCode (Russell.compositionInputWithTest_eq box allowed test)

/-- The next-size universe composes the actual input codes. A reflected
extent test runs the chart calculation before the output code is read. -/
noncomputable def russell (test : ∀ {d} (box : Box (Russell.fibrantUniverse.{u}).family.projection d),
    ∀ {e} (probe : CubeSub d e), Decidable (box.extent.holds probe)) :
    KanKernel Russell.fibrantUniverse.{u} where
  run box allowed :=
    let named : Box Russell.universeProjection.{u} _ := box.map universeCodes (fun _ => Unit.ext _ _)
    ⟨(), computeRussellCode named allowed (test box)⟩
  exact box allowed := by
    let named : Box Russell.universeProjection.{u} _ := box.map universeCodes (fun _ => Unit.ext _ _)
    exact congrArg (fun code : RussellCode.{u} _ =>
      (⟨(), code⟩ : (Russell.fibrantUniverse.{u}).family.total.At _))
      (computeRussellCode_exact named allowed (test box))

theorem universe_at_full (test : ∀ {d} (box : Box (Russell.fibrantUniverse.{u}).family.projection d),
    ∀ {e} (probe : CubeSub d e), Decidable (box.extent.holds probe))
    (box : Box (Russell.fibrantUniverse.{u}).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) (active : box.extent.holds CubeSub.identity) :
    (russell test).run box allowed = (box.side.endpoint true).value CubeSub.identity active :=
  ((russell test).exact box allowed).trans (Russell.fibrantUniverse.kan.full box allowed active)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel
