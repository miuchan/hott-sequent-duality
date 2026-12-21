import CubicalParameterExpectedCubical

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedCubicalExample

open BoundSides (CubeSub)
open DependentPaths (Ambient Endpoints computedEndpoints endpointSite)
open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open ExpectedType (checkPathBoundary checkGlueBoundary)

private abbrev scope := Telescope.empty terminal
private abbrev ambient : Ambient terminal := fibrantNat.reindex (forgetDimension terminal)

private def form : Derivation _ ambient := .pull (.given fibrantNat) (forgetDimension terminal)

private def line (n : Nat) : Section ambient :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def readBody (n : Nat) : SurfaceAt (.dimension scope) form :=
  ⟨line n, .given form (line n), rfl⟩

private def expectedEnds (lower upper : Nat) : Endpoints ambient
  | false => computedEndpoints (line lower) false
  | true => computedEndpoints (line upper) true

private def endpointLabel {side : Bool} (endpoint : Section (ambient.reindex (endpointSite terminal side))) : Nat :=
  (endpoint.member.apply (d := 0) ()).2

private theorem agree_at_endpoint {side : Bool} (first next : Section (ambient.reindex (endpointSite terminal side))) :
    endpointLabel first = endpointLabel next ↔ first.member = next.member := by
  constructor
  · intro same
    apply Map.equal_of_apply_eq
    intro d site
    let toOrigin : CubeSub d 0 := fun _ => .bottom
    let value := fun point : (ambient.reindex (endpointSite terminal side)).family.total.At 0 => point.2
    have firstNatural := congrArg value (first.member.natural site toOrigin)
    have nextNatural := congrArg value (next.member.natural site toOrigin)
    have origin : terminal.restrict site toOrigin = () := Unit.ext _ _
    rw [origin] at firstNatural nextNatural
    apply Sigma.ext (Unit.ext _ _)
    exact heq_of_eq (firstNatural.trans (same.trans nextNatural.symm))
  · intro same
    exact congrArg (fun member : Map terminal (ambient.reindex (endpointSite terminal side)).family.total =>
      (member.apply (d := 0) ()).2) same

private def pathBoundary : DependentPaths.BoundaryCheck ambient where
  test body ends :=
    (endpointLabel (computedEndpoints body false) == endpointLabel (ends false)) &&
    (endpointLabel (computedEndpoints body true) == endpointLabel (ends true))
  exact body ends := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, agree_at_endpoint, agree_at_endpoint]
    constructor
    · rintro ⟨lower, upper⟩ side
      cases side
      · exact lower
      · exact upper
    · intro fit
      exact ⟨fit false, fit true⟩

theorem path_checks_both_declared_endpoints :
    (checkPathBoundary form (expectedEnds 7 7) (readBody 7) pathBoundary).isSome = true ∧
    checkPathBoundary form (expectedEnds 7 8) (readBody 7) pathBoundary = none := ⟨rfl, rfl⟩

#guard (checkPathBoundary form (expectedEnds 7 7) (readBody 7) pathBoundary).isSome
#guard !(checkPathBoundary form (expectedEnds 7 8) (readBody 7) pathBoundary).isSome

private def glueForm : DependentGlue.Formation terminal := DependentGlue.FullIdentity.formation fibrantNat (.given fibrantNat)

private def numeral (n : Nat) : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def base (n : Nat) : SurfaceAt scope glueForm.base :=
  ⟨numeral n, .given glueForm.base (numeral n), rfl⟩

private def onFace (n : Nat) : SurfaceAt (.face scope glueForm.input.face) glueForm.part :=
  let chosen := DependentGlue.FullIdentity.part fibrantNat (numeral n)
  ⟨chosen, .given glueForm.part chosen, rfl⟩

private def baseLabel (member : Section glueForm.input.base) : Nat :=
  (member.member.apply (d := 0) ()).2

private def faceLabel (part : Section glueForm.input.part) : Nat :=
  (glueForm.input.forward.apply (part.member.apply (d := 0) ⟨(), True.intro⟩)).2

private def glueBoundary : DependentGlue.BoundaryCheck glueForm.input where
  test whole part := faceLabel part == baseLabel whole
  exact whole part := by
    rw [beq_iff_eq, DependentGlue.compatible_iff]
    constructor
    · intro same d site
      let toOrigin : CubeSub d 0 := fun _ => .bottom
      let forwarded := part.member.thenMap glueForm.input.forward
      have faceNatural := congrArg (fun point : fibrantNat.family.total.At 0 => point.2)
        (forwarded.natural site toOrigin)
      have baseNatural := congrArg (fun point : fibrantNat.family.total.At 0 => point.2)
        (whole.member.natural site.val toOrigin)
      have atOrigin : glueForm.input.face.context.restrict site toOrigin = ⟨(), True.intro⟩ :=
        Subtype.ext (Unit.ext _ _)
      rw [atOrigin] at faceNatural
      exact Sigma.ext (Unit.ext _ _) (heq_of_eq (faceNatural.trans (same.trans baseNatural.symm)))
    · intro compatible
      exact congrArg (fun point : fibrantNat.family.total.At 0 => point.2) (compatible (d := 0) ⟨(), True.intro⟩)

theorem glue_checks_forward_compatibility :
    (checkGlueBoundary glueForm (base 7) (onFace 7) glueBoundary).isSome = true ∧
    checkGlueBoundary glueForm (base 7) (onFace 8) glueBoundary = none := ⟨rfl, rfl⟩

#guard (checkGlueBoundary glueForm (base 7) (onFace 7) glueBoundary).isSome
#guard !(checkGlueBoundary glueForm (base 7) (onFace 8) glueBoundary).isSome

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedCubicalExample
