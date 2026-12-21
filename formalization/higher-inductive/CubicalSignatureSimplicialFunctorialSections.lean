import CubicalSignatureSimplicialFunctorialDerivedPullback

namespace NatCubical.Glue.Sections.SignatureSimplicialFunctorialSections

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanHomotopyCategory (complete unit)
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads strictCompletion)
open SignatureSimplicialFunctorialDerivedPullback
  (Cospan Change resolved resolvedMap factorUnit factorMap_unit factored atBase completedLeg intoResolved)
open SignatureSimplicialDependentSections (right)
open SignatureSimplicialHornCompletion (factorizes)

universe u

noncomputable section

variable (X : Cospan.{u}) {K : Simplicial.{u}} (include_ : Simplicial.Map K X.parameter)
  (value : Simplicial.Map K X.source) (over : value.thenMap X.projection = include_.thenMap X.argument)

include over in
private theorem witness :
    (completeStrict value).thenMap (completedLeg X) = (completeStrict include_).thenMap (atBase X) :=
  (strictCompletion.map_comp value X.projection).symm.trans
    ((congrArg completeStrict over).trans (strictCompletion.map_comp include_ X.argument))

/-- Resolve a constructor value on the whole argument or on its
    original guard. Both coordinates in the resolved pullback are
    given by strict completion of the original maps. -/
def name : Simplicial.Map (complete K).val (resolved X) where
  apply x := ⟨((factorUnit X).apply ((completeStrict value).apply x), (completeStrict include_).apply x),
    (congrArg (fun m => m.apply ((completeStrict value).apply x)) (factorizes (completedLeg X))).trans
      (congrArg (fun m => m.apply x) (witness X include_ value over))⟩
  natural a x := Subtype.ext (Prod.ext (((completeStrict value).thenMap (factorUnit X)).natural a x)
    ((completeStrict include_).natural a x))

theorem name_projection : (name X include_ value over).thenMap (right (factored X) (atBase X)) =
    completeStrict include_ :=
  rfl

theorem name_unit :
    (unit K).thenMap (name X include_ value over) =
      (⟨fun x => ⟨(value.apply x, include_.apply x), congrArg (fun m => m.apply x) over⟩,
        fun a x => Subtype.ext (Prod.ext (value.natural a x) (include_.natural a x))⟩ :
        Simplicial.Map K (SignatureSimplicialFunctorialDerivedPullback.strict X)).thenMap (intoResolved X) :=
  Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    (congrArg (fun m : Simplicial.Map K (complete X.source).val => (factorUnit X).apply (m.apply x)) (completeStrict_reads value))
    (congrArg (fun m => m.apply x) (completeStrict_reads include_)))

variable {Y : Cospan.{u}} {M : Simplicial.{u}} (change : Change X Y)
  (atGuard : Simplicial.Map K M)
  (includeNext : Simplicial.Map M Y.parameter)
  (valueNext : Simplicial.Map M Y.source)
  (overNext : valueNext.thenMap Y.projection = includeNext.thenMap Y.argument)
  (readsParameter : include_.thenMap change.parameter = atGuard.thenMap includeNext)
  (readsValue : value.thenMap change.source = atGuard.thenMap valueNext)

include readsParameter readsValue in
/-- Constructor and guard reads commute strictly with every
    compatible transition of the original presentation. -/
theorem name_natural :
    (name X include_ value over).thenMap (resolvedMap change) =
      (completeStrict atGuard).thenMap (name Y includeNext valueNext overNext) := by
  have lift := factorMap_unit change
  have values := (strictCompletion.map_comp value change.source).symm.trans
    ((congrArg completeStrict readsValue).trans (strictCompletion.map_comp atGuard valueNext))
  have params := (strictCompletion.map_comp include_ change.parameter).symm.trans
    ((congrArg completeStrict readsParameter).trans (strictCompletion.map_comp atGuard includeNext))
  exact Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    ((congrArg (fun m => m.apply ((completeStrict value).apply x)) lift).trans
      (congrArg (fun m => (factorUnit Y).apply (m.apply x)) values))
    (congrArg (fun m => m.apply x) params))

def sectionOver (value : Simplicial.Map X.parameter X.source) (over : value.thenMap X.projection = X.argument) :
    Simplicial.Map (complete X.parameter).val (resolved X) :=
  name X (Simplicial.Map.identity X.parameter) value over

theorem sectionOver_splits (value : Simplicial.Map X.parameter X.source) (over : value.thenMap X.projection = X.argument) :
    (sectionOver X value over).thenMap (right (factored X) (atBase X)) = Simplicial.Map.identity _ :=
  strictCompletion.map_id X.parameter

/-- The original face equation is strict on the resolved display. -/
theorem sectionOver_boundary (all : Simplicial.Map X.parameter X.source)
    (fits : all.thenMap X.projection = X.argument) (face : include_.thenMap all = value) :
    (completeStrict include_).thenMap (sectionOver X all fits) = name X include_ value over := by
  have named := (strictCompletion.map_comp include_ all).symm.trans (congrArg completeStrict face)
  exact Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    (congrArg (fun m : Simplicial.Map (complete K).val (complete X.source).val => (factorUnit X).apply (m.apply x)) named)
    (congrArg (fun m => m.apply ((completeStrict include_).apply x)) (strictCompletion.map_id X.parameter)))

end
end NatCubical.Glue.Sections.SignatureSimplicialFunctorialSections
