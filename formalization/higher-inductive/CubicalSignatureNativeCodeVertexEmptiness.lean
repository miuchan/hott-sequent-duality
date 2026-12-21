import CubicalSignatureNativeNamedCodeLineRoofCompilation

namespace NatCubical.Glue.Sections.SignatureNativeCodeVertexEmptiness

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawSignature Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint retainUniverse_endpoint shiftVariable_endpoint)
open SignatureNativePrefixExternalEndpointArguments (opened lower upper readOpened)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds)
open SignatureNativeRawTapeCompiler (Head RepresentedLine Resolver readHead)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeReachedRoofCompilation (ReachedPlan)
open SmallDisplayedProducts (encodeMap)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}

/-- A cubical presheaf without vertices is empty: any named cube has a
    lower vertex. No Kan operation or preservation law is needed here. -/
theorem noCube_of_noVertex {A : Presheaf.{u}} (noVertex : A.At 0 → False) {d : Nat} (point : A.At d) : False :=
  noVertex (A.restrict point (fun _ => .bottom))

section Family

variable {A D : Context.{u}} {family : Fibrant.{u+1,u} D}

private theorem reindex_noVertex (change : Map A D) (empty : family.family.total.At 0 → False)
    (point : (family.reindex change).family.total.At 0) : False :=
  empty ((family.family.reindexFamilyMap change).value.apply point)

end Family

section Product

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {token : Nat}
  {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}

/-- A product with an empty body can be empty on the actual arity even
    when the external domain has no named point over higher base cubes.
    Evaluating an alleged product vertex takes only one local argument. -/
theorem product_noVertex (selected : host.external.type scope.base token = some domain)
    (body : Meaning host (opened site domain) source) (X : P.models.Obj)
    (pointed : ∀ parameter : (site.input.space X).At 0,
      Nonempty (domain.family.fibre ((site.parameter.map X).apply parameter)))
    (empty : (body.endpoint.family X).family.total.At 0 → False)
    (value : ((product selected body).endpoint.family X).family.total.At 0) : False := by
  rw [product_endpoint] at value
  let argument := ((lower site domain).family X).family
  let result := ((upper site domain body.endpoint).family X).family
  let function := (encodeMap argument result).apply value
  obtain ⟨witness⟩ := pointed function.1
  let point : argument.total.At 0 := ⟨function.1, witness⟩
  let answer := function.2.apply (CubeSub.identity : CubeSub 0 0) point ((site.input.space X).identity function.1).symm
  exact empty (((body.endpoint.family X).family.reindexFamilyMap (readOpened site domain X)).value.apply answer)

end Product

/-- Derive emptiness through the original checked code tree. Only an
    opaque leaf asks for its own emptiness; fresh and retained universes
    use their actual model fields. Positive cuts and shifts reindex their
    certified bodies. External products ask for local argument vertices. -/
def Certificate {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : P.models.Obj → Prop := by
  induction tree with
  | known meaning => exact fun X => (meaning.endpoint.family X).family.total.At 0 → False
  | fresh _ => exact fun X => X.family.family.total.At 0 → False
  | retainUniverse _ cert => exact fun X => cert X.old
  | shift _ _ _ _ cert => exact cert
  | positive _ _ cert => exact cert
  | decodedPositive _ _ cert => exact cert
  | @externalProduct P scope site token domain source selected tree cert =>
    exact fun X => (∀ parameter : (site.input.space X).At 0,
      Nonempty (domain.family.fibre ((site.parameter.map X).apply parameter))) ∧ cert X

theorem noVertex {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : ∀ X : P.models.Obj, Certificate tree X →
    (tree.evaluate.endpoint.family X).family.total.At 0 → False := by
  induction tree with
  | known _ => exact fun _ empty => empty
  | fresh site =>
    intro X empty point
    change ((SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint.family X).family.total.At 0 at point
    rw [freshUniverse_endpoint] at point
    exact empty point
  | retainUniverse tree ih =>
    intro X empty point
    change ((SignatureNativePrefixCodeMeaningSubstitution.retainUniverse tree.evaluate).endpoint.family X).family.total.At 0 at point
    rw [retainUniverse_endpoint] at point
    exact ih X.old empty point
  | shift sub weakens fits tree ih =>
    intro X empty point
    change ((SignatureNativePrefixCodeMeaningSubstitution.shiftVariable sub _ tree.evaluate weakens fits).endpoint.family X).family.total.At 0 at point
    rw [shiftVariable_endpoint] at point
    exact reindex_noVertex (sub.arity.map X) (ih X empty) point
  | positive step tree ih =>
    intro X empty point
    change ((step.interpret tree.evaluate).endpoint.family X).family.total.At 0 at point
    rw [step.family] at point
    exact reindex_noVertex (step.substitution.arity.map X) (ih X empty) point
  | decodedPositive step tree ih =>
    intro X empty point
    change ((step.interpret tree.evaluate).endpoint.family X).family.total.At 0 at point
    rw [step.family] at point
    exact reindex_noVertex (step.substitution.arity.map X) (ih X empty) point
  | externalProduct selected tree ih =>
    intro X ⟨pointed, empty⟩
    exact product_noVertex selected tree.evaluate X pointed (ih X empty)

theorem noCube {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) (X : P.models.Obj) (certified : Certificate tree X)
    {d : Nat} (point : (tree.evaluate.endpoint.family X).family.total.At d) : False :=
  noCube_of_noVertex (noVertex tree X certified) point

section Reached

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}

/-- Discharge the reached emptiness test on the exact represented head
    returned by the original compiler. -/
def represented (head : RepresentedLine host site first last) (prior : Model P)
    (low : Certificate head.lower prior.object) (high : Certificate head.upper prior.object) :
    Model (Head.codeLine head).next :=
  SignatureNativePrefixCodeLineEmptyRoofInitiality.representedStep head prior (by
    intro side d value
    cases side
    · exact noCube head.lower prior.object low value
    · exact noCube head.upper prior.object high value)

/-- The named classifier path uses the same original syntax-derived
    endpoint tests, with the actual named signed Kan operations. -/
def named (head : Checked host site first last) (prior : Model P)
    (low : Certificate head.lower.tree prior.object) (high : Certificate head.upper.tree prior.object) : Model head.next :=
  SignatureNativeNamedCodeLineRoofCompilation.emptyStep head prior (by
    intro side d value
    cases side
    · exact noCube head.lower.tree prior.object low value
    · exact noCube head.upper.tree prior.object high value)

end Reached
end
end NatCubical.Glue.Sections.SignatureNativeCodeVertexEmptiness
