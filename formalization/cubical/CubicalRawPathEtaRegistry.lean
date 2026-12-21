import CubicalRawPathEta
import CubicalLexicalConversionRequirements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (Ambient Endpoints endpointSite)

private theorem raw_coerce_extends {base next : Conversions} (keeps : base.Extends next)
    {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {input : Typed scope} {form : Derivation context type} {output : TypedAt scope type}
    (offered : input.coerceTo base form = some output) : input.coerceTo next form = some output := by
  obtain ⟨iso, selected, same⟩ := (input.coerceTo_exact base form output).mp offered
  exact (input.coerceTo_exact next form output).mpr
    ⟨iso, keeps ⟨context, input.type, type, input.checked.derivation.formation, form⟩ selected, same⟩

private theorem raw_decode_ascription_extends {base next : Conversions} (keeps : base.Extends next)
    {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    {input output : Typed scope} {code : TypedAt scope carrier} {meaning : Map carrier.family.total russellUniverse.{0}}
    (offered : input.ascribeDecoded base code meaning = some output) :
    input.ascribeDecoded next code meaning = some output := by
  obtain ⟨checked, selected, same⟩ := Option.map_eq_some_iff.mp offered
  exact Option.map_eq_some_iff.mpr ⟨checked, raw_coerce_extends keeps selected, same⟩

/-- Adding conversion offers while keeping every successful old answer preserves the
entire checked raw derivation. No registry query is used to decide native head priority. -/
theorem Elaborates.extendConversionRegistry {base next : Conversions} {context : Presheaf.{0}}
    {scope : Telescope context count} {term : Raw scope} {result : Typed scope}
    (accepted : Elaborates base term result) (keeps : base.Extends next) : Elaborates next term result := by
  induction accepted with
  | given form member => exact .given form member
  | «variable» scope address => exact .variable scope address
  | lambda head _ body => exact .lambda head body
  | apply head tail _ _ fnFits argFits fn arg =>
    exact .apply head tail fn arg (raw_coerce_extends keeps fnFits) (raw_coerce_extends keeps argFits)
  | pair head tail _ _ firstFits secondFits first second =>
    exact .pair head tail first second (raw_coerce_extends keeps firstFits) (raw_coerce_extends keeps secondFits)
  | first head tail _ fit pair => exact .first head tail pair (raw_coerce_extends keeps fit)
  | second head tail _ fit pair => exact .second head tail pair (raw_coerce_extends keeps fit)
  | substitute target written _ old => exact .substitute target written old
  | ascribe form _ fit term => exact .ascribe form term (raw_coerce_extends keeps fit)
  | pathAbstract _ body => exact .pathAbstract body
  | pathAbstractAt written _ _ _ lowerFits upperFits bodyFits boundary lower upper body =>
    exact .pathAbstractAt written lower upper body (raw_coerce_extends keeps lowerFits)
      (raw_coerce_extends keeps upperFits) (raw_coerce_extends keeps bodyFits) boundary
  | pathApply position _ selected path => exact .pathApply position path selected
  | glue formed agreement _ _ baseFits partFits boundary baseRead partRead =>
    exact .glue formed agreement baseRead partRead (raw_coerce_extends keeps baseFits) (raw_coerce_extends keeps partFits) boundary
  | unglue _ selected term => exact .unglue term selected
  | ascribeRussell formed meaning _ _ codeFits selected code value =>
    exact .ascribeRussell formed meaning code value (raw_coerce_extends keeps codeFits)
      (raw_decode_ascription_extends keeps selected)
  | compose written _ _ capFits sidesFit boundary cap walls =>
    exact .compose written cap walls (raw_coerce_extends keeps capFits) (fun i => raw_coerce_extends keeps (sidesFit i)) boundary

theorem Raw.infer_extendConversionRegistry {base next : Conversions} {context : Presheaf.{0}}
    {scope : Telescope context count} (term : Raw scope) {result : Typed scope}
    (accepted : term.infer base = some result) (keeps : base.Extends next) : term.infer next = some result :=
  (Raw.infer_iff _ _ _).mpr ((Raw.infer_sound accepted).extendConversionRegistry keeps)

namespace Raw.PathEta

variable {context : Presheaf.{0}} {ambient : Ambient context} {scope : Telescope context count}

inductive QuerySlot where
  | endpoint (side : Bool)
  | body

private def identityRequest {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) :
    ConversionRequirement := ⟨⟨context, type, type, form, form⟩, FibrantIso.identity type⟩

def requests (form : Derivation _ ambient) (ends : Endpoints ambient) : QuerySlot → ConversionRequirement
  | .endpoint side => identityRequest (.pull form (endpointSite context side))
  | .body => ⟨⟨_, _, ambient, bodyFormation form ends, form⟩, bodyIso form ends⟩

private theorem identity_coherent {site : Presheaf.{0}} {first next : Small site}
    {source : Derivation site first} {target : Derivation site next}
    (same : (identityRequest source).key = (identityRequest target).key) :
    (same ▸ (identityRequest source).answer : (identityRequest target).key.Answer) = (identityRequest target).answer := by
  have typeEq : first = next := eq_of_heq ((ConversionKey.mk.injEq ..).mp same).2.1
  subst next
  have formEq : source = target := eq_of_heq ((ConversionKey.mk.injEq ..).mp same).2.2.2.1
  subst target
  rfl

private theorem endpoint_key_ne_body (form : Derivation _ ambient) (ends : Endpoints ambient) (side : Bool) :
    (requests form ends (.endpoint side)).key ≠ (requests form ends .body).key := by
  intro equal
  have size := congrArg (fun key : ConversionKey => key.target.size) equal
  change form.size + 1 = form.size at size
  omega

/-- The two endpoint keys may coincide and then carry the same identity. The body
key differs by target formation size, independently of any equality of the contexts. -/
theorem requests_coherent (form : Derivation _ ambient) (ends : Endpoints ambient) :
    ConversionRequirement.Coherent (requests form ends) := by
  intro first next equal
  cases first with
  | endpoint side =>
    cases next with
    | endpoint other => exact identity_coherent equal
    | body => exact (endpoint_key_ne_body form ends side equal).elim
  | body =>
    cases next with
    | endpoint side => exact (endpoint_key_ne_body form ends side equal.symm).elim
    | body => rfl

theorem queries_iff_satisfied (registry : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) :
    Queries registry form ends ↔ ConversionRequirement.Satisfied (requests form ends) registry := by
  constructor
  · intro queries slot
    cases slot with
    | endpoint side => exact queries.endpoint side
    | body => exact queries.body
  · intro checked
    exact ⟨fun side => checked (.endpoint side), checked .body⟩

/-- Use the existing conversion registry builder with the three checked exact keys. -/
noncomputable def install (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) : Conversions :=
  ConversionRequirement.install (requests form ends) base

theorem install_queries (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) :
    Queries (install base form ends) form ends :=
  (queries_iff_satisfied _ form ends).mpr (ConversionRequirement.install_satisfies _ base (requests_coherent form ends))

theorem install_retains (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) :
    ConversionRequirement.Retains (requests form ends) base (install base form ends) :=
  ConversionRequirement.install_retains _ base

/-- Exact compatibility is needed only at a key where the old registry already succeeded. -/
def OldOffersAgree (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) : Prop :=
  ∀ slot (answer : (requests form ends slot).key.Answer), base.readKey (requests form ends slot).key = some answer →
    answer = (requests form ends slot).answer

theorem install_extends (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient)
    (agree : OldOffersAgree base form ends) : base.Extends (install base form ends) := by
  intro key answer accepted
  classical
  by_cases mentioned : ∃ slot, (requests form ends slot).key = key
  · obtain ⟨slot, rfl⟩ := mentioned
    have chosen := (queries_iff_satisfied _ form ends).mp (install_queries base form ends) slot
    exact chosen.trans (congrArg some (agree slot answer accepted).symm)
  · exact (install_retains base form ends key fun slot equal => mentioned ⟨slot, equal⟩).trans accepted

/-- A conservative registry admitting the literal Path η queries exists exactly when
any answer already found at these keys is the corresponding canonical offer. -/
theorem admits_conservatively_iff (base : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) :
    (∃ next, base.Extends next ∧ Queries next form ends ∧ ConversionRequirement.Retains (requests form ends) base next) ↔
      OldOffersAgree base form ends := by
  constructor
  · rintro ⟨next, preserves, queries, _⟩ slot answer prior
    exact Option.some.inj ((preserves (requests form ends slot).key prior).symm.trans
      ((queries_iff_satisfied next form ends).mp queries slot))
  · intro agree
    exact ⟨install base form ends, install_extends base form ends agree, install_queries base form ends,
      install_retains base form ends⟩

/-- A term checked with the old registry and its actual η expansion both check in the
installed registry at precisely the original observation. -/
theorem install_recheck {base : Conversions} (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient)
    (agree : OldOffersAgree base form ends) {term : Raw scope} {input : Typed scope}
    (accepted : Elaborates base term input) (path : Section (DependentPaths.pathType ends))
    (observed : input.inferredMember = ⟨DependentPaths.pathType ends, path, DependentPaths.formPath form ends⟩) :
    ∃ result, Elaborates (install base form ends) term input ∧
      Elaborates (install base form ends) (expansion form boundary term) result ∧ result.inferredMember = input.inferredMember := by
  have retained := accepted.extendConversionRegistry (install_extends base form ends agree)
  obtain ⟨result, expanded, same⟩ := recheck form boundary (install_queries base form ends) retained path observed
  exact ⟨result, retained, expanded, same⟩

/-- Use the operational raw checker on both source terms after the conservative installation. -/
theorem install_infer {base : Conversions} (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient)
    (agree : OldOffersAgree base form ends) {term : Raw scope} {input : Typed scope}
    (accepted : term.infer base = some input) (path : Section (DependentPaths.pathType ends))
    (observed : input.inferredMember = ⟨DependentPaths.pathType ends, path, DependentPaths.formPath form ends⟩) :
    ∃ result, term.infer (install base form ends) = some input ∧
      (expansion form boundary term).infer (install base form ends) = some result ∧ result.inferredMember = input.inferredMember := by
  obtain ⟨result, retained, expanded, same⟩ := install_recheck form boundary agree (Raw.infer_sound accepted) path observed
  exact ⟨result, (Raw.infer_iff _ _ _).mpr retained, (Raw.infer_iff _ _ _).mpr expanded, same⟩

end Raw.PathEta

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
