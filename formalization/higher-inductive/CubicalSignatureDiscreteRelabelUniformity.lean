import CubicalSignatureNativeSetTransportProfiles
import CubicalPresheafPiSectionComparison

namespace NatCubical.Glue.Sections.SignatureDiscreteRelabelUniformity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeSetTransportProfiles (discrete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open DependentProduct (ArgumentSection matchingArgument)

universe u
noncomputable section

variable {I J : Context.{u}} (index : Map I J) {L M : Type u} (relabel : L → M)

abbrev Source := (discrete I L).family.total
abbrev Target := (discrete J M).family.total

/-- The raw dependent map changes the original index by the supplied
    map and acts on the discrete label by the supplied relabelling. -/
def move : FamilyMap (discrete I L).family.projection (discrete J M).family.projection index where
  value := ⟨fun point => ⟨index.apply point.1, relabel point.2⟩,
    fun point sub => Sigma.ext (index.natural point.1 sub) HEq.rfl⟩
  over _ := rfl

abbrev Bijective := Function.Injective relabel ∧ Function.Surjective relabel

abbrev Requests := (discrete J M).family.projection.pullback index
abbrev matching := matchingArgument (move index relabel)

/-- Name an actual request with the required index and label. -/
def request {d : Nat} (point : I.At d) (label : M) : (Requests index (M := M)).At d :=
  ⟨(point, ⟨index.apply point, label⟩), rfl⟩

theorem matching_request {d : Nat} (point : I.At d) (label : L) :
    (matching index relabel).apply ⟨point, label⟩ = request index point (relabel label) := rfl

/-- A natural selected matching section already provides a
    preimage of every target label at each existing index vertex. -/
theorem surjectiveOfSection (vertex : I.At 0) (sectionChoice : ArgumentSection (move index relabel)) :
    Function.Surjective relabel := by
  intro label
  let asked := request index vertex label
  refine ⟨(sectionChoice.choose.apply asked).2, ?_⟩
  exact congrArg (fun point : (Target (J := J) (M := M)).At 0 => point.2) (sectionChoice.argument asked)

variable (uniform : UniformFillers (over := matching index relabel) Cofibrations.original)

include uniform in
theorem surjectiveOfUniform (vertex : I.At 0) : Function.Surjective relabel :=
  surjectiveOfSection index relabel vertex
    ⟨uniform.contractedFibres.centre, Map.equal_of_apply_eq uniform.contractedFibres.sectionAt⟩

/-- A vertical contraction of a matching fibre cannot change its
    actual discrete label. -/
theorem label_eq_centre {d : Nat} (member : (Source (I := I) (L := L)).At d) :
    member.2 = (uniform.contractedFibres.centre.apply ((matching index relabel).apply member)).2 := by
  let contraction := uniform.contractedFibres
  have upper : (contraction.line member).2 = member.2 :=
    congrArg (fun point : (Source (I := I) (L := L)).At d => point.2) (contraction.upper member)
  have lower : (contraction.line member).2 = (contraction.centre.apply ((matching index relabel).apply member)).2 :=
    congrArg (fun point : (Source (I := I) (L := L)).At d => point.2) (contraction.lower member)
  exact upper.symm.trans lower

include uniform in
/-- Original uniform filling forces the actual matching map to be
    injective in every degree. -/
theorem matching_injective {d : Nat} {first last : (Source (I := I) (L := L)).At d}
    (same : (matching index relabel).apply first = (matching index relabel).apply last) : first = last := by
  apply Sigma.ext (congrArg (fun point => point.val.1) same)
  exact heq_of_eq ((label_eq_centre index relabel uniform first).trans
    ((congrArg (fun point => (uniform.contractedFibres.centre.apply point).2) same).trans
      (label_eq_centre index relabel uniform last).symm))

include uniform in
theorem injectiveOfUniform (vertex : I.At 0) : Function.Injective relabel := by
  intro first last same
  have reads : (matching index relabel).apply ⟨vertex, first⟩ = (matching index relabel).apply ⟨vertex, last⟩ :=
    congrArg (request index vertex) same
  exact congrArg (fun point : (Source (I := I) (L := L)).At 0 => point.2)
    (matching_injective index relabel uniform reads)

include uniform in
theorem bijectiveOfUniform (vertex : I.At 0) : Bijective relabel :=
  ⟨injectiveOfUniform index relabel uniform vertex, surjectiveOfUniform index relabel uniform vertex⟩

section Inverse

variable (bijective : Bijective relabel)

private def preimage (value : M) : L := Classical.choose (bijective.2 value)
private theorem preimage_reads (value : M) : relabel (preimage relabel bijective value) = value :=
  Classical.choose_spec (bijective.2 value)

private def unmatch : Map (Requests index (M := M)) (Source (I := I) (L := L)) where
  apply point := ⟨point.val.1, preimage relabel bijective point.val.2.2⟩
  natural _ _ := rfl

/-- Invert the literal dependent matching map at every degree. The
    inverse keeps the requested source index and the unique original
    label reading to the requested target label. -/
def matchingIso : Iso (Source (I := I) (L := L)) (Requests index (M := M)) where
  forward := matching index relabel
  backward := unmatch index relabel bijective
  backward_forward point := Sigma.ext rfl (heq_of_eq (bijective.1 (preimage_reads relabel bijective (relabel point.2))))
  forward_backward point := Subtype.ext (Prod.ext rfl
    (Sigma.ext point.property.symm (heq_of_eq (preimage_reads relabel bijective point.val.2.2))))

theorem backward_parameter {d : Nat} (point : (Requests index (M := M)).At d) :
    ((matchingIso index relabel bijective).backward.apply point).1 = point.val.1 := rfl

theorem backward_label {d : Nat} (point : (Requests index (M := M)).At d) :
    relabel ((matchingIso index relabel bijective).backward.apply point).2 = point.val.2.2 :=
  preimage_reads relabel bijective point.val.2.2

/-- Read the actual chosen Cartesian lifts on the original family
    map from the strict inverse of its matching map. -/
def matchingLift : (move index relabel).Lift where
  lift point value fits := (matchingIso index relabel bijective).backward.apply ⟨(point, value), fits⟩
  lift_parameter _ _ _ := rfl
  lift_value point value fits := congrArg (fun request => request.val.2)
    ((matchingIso index relabel bijective).forward_backward ⟨(point, value), fits⟩)
  ext base values := Function.LeftInverse.injective (matchingIso index relabel bijective).backward_forward
    (Subtype.ext (Prod.ext base values))

end Inverse

private def uniformOfIso {A B : Context.{u}} (iso : Iso A B) (cof : Cofibrations) :
    UniformFillers (over := iso.forward) cof :=
  UniformFillers.retract (larger := Map.identityMap B) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap B
    backBase := Map.identityMap B
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity B cof)

/-- A bijective relabelling gives actual natural lifts for every
    specified class of cubical extents. -/
def uniformOfBijective (bijective : Bijective relabel) (cof : Cofibrations) :
    UniformFillers (over := matching index relabel) cof :=
  uniformOfIso (matchingIso index relabel bijective) cof

private theorem noPoints (empty : ¬ Nonempty (I.At 0)) {d : Nat} (point : I.At d) : False :=
  empty ⟨I.restrict point (fun _ => .bottom)⟩

/-- Without any source index vertex, there is no matching request
    in any degree. The actual matching map is its own empty problem. -/
def emptyIso (empty : ¬ Nonempty (I.At 0)) : Iso (Source (I := I) (L := L)) (Requests index (M := M)) where
  forward := matching index relabel
  backward := ⟨fun point => (noPoints empty point.val.1).elim, fun point _ => (noPoints empty point.val.1).elim⟩
  backward_forward point := (noPoints empty point.1).elim
  forward_backward point := (noPoints empty point.val.1).elim

def uniformOfEmpty (empty : ¬ Nonempty (I.At 0)) (cof : Cofibrations) :
    UniformFillers (over := matching index relabel) cof :=
  uniformOfIso (emptyIso index relabel empty) cof

theorem uniform_iff_at_vertex (vertex : I.At 0) :
    Nonempty (UniformFillers (over := matching index relabel) Cofibrations.original) ↔ Bijective relabel :=
  ⟨fun ⟨uniform⟩ => bijectiveOfUniform index relabel uniform vertex,
    fun bijective => ⟨uniformOfBijective index relabel bijective Cofibrations.original⟩⟩

/-- The only case where original uniformity imposes no condition on
    the relabelling is a source index without vertices. -/
theorem uniform_iff :
    Nonempty (UniformFillers (over := matching index relabel) Cofibrations.original) ↔
      (Nonempty (I.At 0) → Bijective relabel) := by
  constructor
  · rintro ⟨uniform⟩ ⟨vertex⟩
    exact bijectiveOfUniform index relabel uniform vertex
  · intro condition
    by_cases inhabited : Nonempty (I.At 0)
    · exact ⟨uniformOfBijective index relabel (condition inhabited) Cofibrations.original⟩
    · exact ⟨uniformOfEmpty index relabel inhabited Cofibrations.original⟩

end
end NatCubical.Glue.Sections.SignatureDiscreteRelabelUniformity
