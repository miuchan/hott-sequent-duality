import CubicalSignatureOutputDeclarationAppend
import CubicalSignatureComputationPositionCompose
import CubicalSignatureLocatedBasedMethod

namespace NatCubical.Glue.Sections.SignatureCheckedComputationSources

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations (Address Child Occurrence Position)
open SignatureGeneratedDeclarationProgram (DeclarationAddress TypeAddress)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay located_of_checked)
open SignatureOutputInferredSites (Request)

universe m u

section Written

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry
set_option hygiene false in
local notation "TypeSource" => SignatureLargeFormations.Raw Raw

/-- A mark is generated locally at a written computation or inherited
    from one original child. Infinitary children use the actual resolved
    operation and its typed operand slot. -/
inductive Mark : Raw → Type m where
  | root (source : Occurrence registry) : Mark source.raw
  | child {outer inner : Raw} (edge : Child outer inner) (mark : Mark inner) : Mark outer

namespace Mark

def address : ∀ {term : Raw}, Mark term → Address term
  | _, .root source => ⟨source, .here⟩
  | _, .child edge mark =>
    let found := address mark
    ⟨found.1, (Position.descend .here edge).compose found.2⟩

/-- Add a checked relative mark below its original root path. -/
def under {root : Raw} : ∀ {node : Raw}, Position root node → Mark node → Mark root
  | _, .here, mark => mark
  | _, .descend prior edge, mark => under prior (.child edge mark)

private theorem under_compose {root middle node : Raw} (first : Position root middle)
    (next : Position middle node) (mark : Mark node) :
    under (first.compose next) mark = under first (under next mark) := by
  induction next with
  | here => rfl
  | descend prior edge ih => exact ih (.child edge mark)

theorem address_under {root node : Raw} (position : Position root node) (mark : Mark node) :
    (under position mark).address = ⟨mark.address.1, position.compose mark.address.2⟩ := by
  induction position with
  | here =>
    simp only [under, Position.here_compose]
  | descend prior edge ih =>
    rw [under, ih]
    simp only [address, ← Position.compose_assoc]
    rfl

def ofAddress {root : Raw} (place : Address root) : Mark root :=
  under place.2 (.root place.1)

theorem address_ofAddress {root : Raw} (place : Address root) : (ofAddress place).address = place := by
  rw [ofAddress, address_under]
  rfl

theorem ofAddress_address {term : Raw} (mark : Mark term) : ofAddress mark.address = mark := by
  induction mark with
  | root => rfl
  | child edge mark ih =>
    simp only [ofAddress, address]
    rw [under_compose]
    exact congrArg (Mark.child edge) ih

end Mark

/-- The declaration type determines the positions at which compilation
    can find computations, including below its type-level binders. -/
def TypeMarks : TypeSource → Type m
  | .typeUniverse => PEmpty
  | .decode term => Mark term
  | .codeIdentity first next => Mark first ⊕ Mark next
  | .inductiveProduct domain body => Mark domain ⊕ TypeMarks body
  | .externalProduct _ body => TypeMarks body

abbrev InType (type : TypeSource) := (term : Raw) × TypeAddress type term × Address term

def typeAddress : ∀ type : TypeSource, TypeMarks type → InType type
  | .typeUniverse, mark => PEmpty.elim mark
  | .decode term, mark => ⟨term, .decode, mark.address⟩
  | .codeIdentity first _, .inl mark => ⟨first, .identityFirst, mark.address⟩
  | .codeIdentity _ next, .inr mark => ⟨next, .identityNext, mark.address⟩
  | .inductiveProduct domain _, .inl mark => ⟨domain, .positiveDomain, mark.address⟩
  | .inductiveProduct _ body, .inr mark =>
    let found := typeAddress body mark
    ⟨found.1, .positiveBody found.2.1, found.2.2⟩
  | .externalProduct _ body, mark =>
    let found := typeAddress body mark
    ⟨found.1, .externalBody found.2.1, found.2.2⟩

def typeMark : ∀ {type : TypeSource} {term : Raw}, TypeAddress type term → Address term → TypeMarks type
  | _, _, .decode, position => Mark.ofAddress position
  | _, _, .identityFirst, position => .inl (Mark.ofAddress position)
  | _, _, .identityNext, position => .inr (Mark.ofAddress position)
  | _, _, .positiveDomain, position => .inl (Mark.ofAddress position)
  | _, _, .positiveBody body, position => .inr (typeMark body position)
  | _, _, .externalBody (body := type) body, position => typeMark (type := type) body position

theorem typeAddress_typeMark {type : TypeSource} {term : Raw}
    (root : TypeAddress type term) (position : Address term) :
    typeAddress type (typeMark root position) = ⟨term, root, position⟩ := by
  induction root with
  | decode | identityFirst | identityNext | positiveDomain =>
    simp only [typeMark, typeAddress, Mark.address_ofAddress]
  | positiveBody body ih =>
    simp only [typeMark, typeAddress]
    rw [ih position]
  | externalBody body ih =>
    simp only [typeMark, typeAddress]
    rw [ih position]

private theorem typeMark_typeAddress (type : TypeSource) (mark : TypeMarks type) :
    let read := typeAddress type mark
    typeMark read.2.1 read.2.2 = mark := by
  induction type with
  | typeUniverse => exact PEmpty.elim mark
  | decode term => exact Mark.ofAddress_address mark
  | codeIdentity first next =>
    cases mark with
    | inl mark => exact congrArg Sum.inl (Mark.ofAddress_address mark)
    | inr mark => exact congrArg Sum.inr (Mark.ofAddress_address mark)
  | inductiveProduct domain body ih =>
    cases mark with
    | inl mark => exact congrArg Sum.inl (Mark.ofAddress_address mark)
    | inr mark => exact congrArg Sum.inr (ih mark)
  | externalProduct domain body ih => exact ih mark

/-- The index family is generated by the written telescope itself. -/
def Marks : List TypeSource → Type m
  | [] => PEmpty
  | type :: rest => TypeMarks type ⊕ Marks rest

abbrev InDeclarations (written : List TypeSource) := (term : Raw) × DeclarationAddress written term × Address term

def declarationAddress : ∀ written : List TypeSource, Marks written → InDeclarations written
  | [], mark => PEmpty.elim mark
  | first :: _, .inl mark =>
    let found := typeAddress first mark
    ⟨found.1, .first found.2.1, found.2.2⟩
  | _ :: rest, .inr mark =>
    let found := declarationAddress rest mark
    ⟨found.1, .later found.2.1, found.2.2⟩

def declarationMark : ∀ {written : List TypeSource} {term : Raw}, DeclarationAddress written term → Address term → Marks written
  | _, _, .first first, position => .inl (typeMark first position)
  | _, _, .later later, position => .inr (declarationMark later position)

theorem declarationAddress_declarationMark {written : List TypeSource} {term : Raw}
    (root : DeclarationAddress written term) (position : Address term) :
    declarationAddress written (declarationMark root position) = ⟨term, root, position⟩ := by
  induction root with
  | first first =>
    simp only [declarationMark, declarationAddress]
    rw [typeAddress_typeMark first position]
  | later later ih =>
    simp only [declarationMark, declarationAddress]
    rw [ih position]

theorem declarationMark_declarationAddress (written : List TypeSource) (mark : Marks written) :
    let read := declarationAddress written mark
    declarationMark read.2.1 read.2.2 = mark := by
  induction written with
  | nil => exact PEmpty.elim mark
  | cons first rest ih =>
    cases mark with
    | inl left => exact congrArg Sum.inl (typeMark_typeAddress first left)
    | inr right => exact congrArg Sum.inr (ih right)

end Written

section Compiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}

def locations (mark : Marks written) : Location current (registry := registry) written :=
  let place := declarationAddress written mark
  ⟨place.1, place.2.1, place.2.2.1, place.2.2.2⟩

def markOfLocation (place : Location current (registry := registry) written) : Marks written :=
  declarationMark place.declaration ⟨place.source, place.position⟩

/-- Every previously hand-selected location is one of the generated
    sites at that exact declaration and original term path. -/
theorem locations_complete (place : Location current (registry := registry) written) :
    locations current (markOfLocation current place) = place := by
  rcases place with ⟨term, root, source, position⟩
  unfold locations markOfLocation
  rw [declarationAddress_declarationMark root ⟨source, position⟩]

theorem markOfLocation_locations (mark : Marks written) :
    markOfLocation current (locations current mark) = mark := by
  unfold markOfLocation locations
  have read := declarationMark_declarationAddress written mark
  exact read

theorem locations_injective : Function.Injective (locations (registry := registry) (written := written) current) :=
  fun _ _ same => (markOfLocation_locations current _).symm.trans
    ((congrArg (markOfLocation current) same).trans (markOfLocation_locations current _))

/-- A source policy may restrict generated sites using their original
    positions, for example to beta occurrences or a checked family. -/
abbrev Selected (keep : Location current (registry := registry) written → Prop) :=
  {mark : Marks written // keep (locations current mark)}

def selectedLocations (keep : Location current (registry := registry) written → Prop)
    (site : Selected current keep) : Location current (registry := registry) written :=
  locations current site.val

theorem selectedLocations_complete (keep : Location current (registry := registry) written → Prop)
    (place : Location current (registry := registry) written) (selected : keep place) :
    ∃ site : Selected current keep, selectedLocations current keep site = place :=
  ⟨⟨markOfLocation current place, (locations_complete current place).symm ▸ selected⟩,
    locations_complete current place⟩

theorem selectedLocations_injective (keep : Location current (registry := registry) written → Prop) :
    Function.Injective (selectedLocations current keep) :=
  fun _ _ same => Subtype.ext (locations_injective current same)

abbrev BetaMarks := Selected current (fun place : Location current (registry := registry) written => place.source.IsBeta)

/-- A method descendant is among the generated sites at precisely the
    original relative path used by the public located reader. -/
theorem methodDescendant_unique (parent : Marks written) (child : Occurrence registry)
    {point motive method : SignatureCompleteTerms.Raw registry}
    (beta : (locations current parent).source = .jBeta point motive method)
    (relative : Position method child.raw) :
    let place := SignatureLocatedBasedMethod.descendantLocation current (locations current parent) child beta relative
    ∃ site : Marks written, place = locations current site ∧
      ∀ other, place = locations current other → other = site := by
  intro place
  refine ⟨markOfLocation current place, (locations_complete current place).symm, ?_⟩
  intro other found
  exact locations_injective current (found.symm.trans (locations_complete current place).symm)

variable (initial : State.{u} Value)

set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

set_option hygiene false in
local notation "Generated" => locations (registry := registry) (written := written) current

set_option hygiene false in
local notation "LocatedAt" site:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial Generated site

variable {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}

/-- Every generated computation is read by the actual output-aware
    compiler once its written declaration telescope has checked. -/
noncomputable def locateGenerated
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope)
    (site : Marks written) : LocatedAt site :=
  Classical.choice (located_of_checked current initial Generated site accepted)

theorem locateGenerated_replay
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope)
    (site : Marks written) :
    locateAt current initial Generated site = some (locateGenerated current initial accepted site) :=
  locateAt_replay current initial Generated _

theorem locateSelected_replay (keep : Location current (registry := registry) written → Prop)
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope)
    (site : Selected current keep) :
    locateAt current initial (selectedLocations current keep) site = some (locateGenerated current initial accepted site.val) :=
  locateAt_replay current initial (selectedLocations current keep) _

theorem locateGenerated_of_derives
    (checked : SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule Host)
      initial.context initial.locals written telescope) (site : Marks written) :
    ∃ found : LocatedAt site, locateAt current initial Generated site = some found :=
  ⟨_, locateGenerated_replay current initial ((SignatureCompleteSignature.elaborate_iff Host).mpr checked) site⟩

private theorem inferAll_from_locations_iff {Index : Type m}
    (family : Index → Location current (registry := registry) written)
    (found : ∀ site, Located (environment := environment) (external := external)
      (full := full) (supplier := supplier) (output := output) current initial family site)
    (requests : ∀ site (located : Located (environment := environment) (external := external)
        (full := full) (supplier := supplier) (output := output) current initial family site),
      Request sorts current.carrier VarLabel located.val.1 located.val.2) :
    (SignatureOutputDeclarationAppend.Exact.inferAll current initial family requests).isSome ↔
      ∀ site, Nonempty ((requests site (found site)).Checked) := by
  constructor
  · intro accepted site
    let profiles := (SignatureOutputDeclarationAppend.Exact.inferAll current initial family requests).get accepted
    let result := profiles site
    have located := SignatureOutputDeclarationAppend.Exact.Located.unique current initial family result.1 (found site)
    exact ⟨located ▸ result.2⟩
  · intro each
    let profiles : SignatureOutputDeclarationAppend.Exact.Profiles current initial family requests :=
      fun site => ⟨found site, Classical.choice (each site)⟩
    exact Option.isSome_of_eq_some (SignatureOutputDeclarationAppend.Exact.inferAll_of_profiles
      current initial family requests profiles)

/-- On a checked telescope the whole generated family succeeds exactly
    when the request at each actual native occurrence has checked
    parameter and result-sort evidence. The family may be infinitary. -/
theorem inferAll_generated_iff
    (requests : ∀ site (located : LocatedAt site), Request sorts current.carrier VarLabel located.val.1 located.val.2)
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    (SignatureOutputDeclarationAppend.Exact.inferAll current initial Generated requests).isSome ↔
      ∀ site, Nonempty ((requests site (locateGenerated current initial accepted site)).Checked) :=
  inferAll_from_locations_iff current initial Generated (locateGenerated current initial accepted) requests

theorem inferAll_selected_iff (keep : Location current (registry := registry) written → Prop)
    (requests : ∀ site (located : Located (environment := environment) (external := external)
      (full := full) (supplier := supplier) (output := output) current initial (selectedLocations current keep) site),
      Request sorts current.carrier VarLabel located.val.1 located.val.2)
    (accepted : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope) :
    (SignatureOutputDeclarationAppend.Exact.inferAll current initial (selectedLocations current keep) requests).isSome ↔
      ∀ site : Selected current keep,
        Nonempty ((requests site (locateGenerated current initial accepted site.val)).Checked) :=
  inferAll_from_locations_iff current initial (selectedLocations current keep)
    (fun selected => locateGenerated current initial accepted selected.val) requests

end Compiler

end NatCubical.Glue.Sections.SignatureCheckedComputationSources
