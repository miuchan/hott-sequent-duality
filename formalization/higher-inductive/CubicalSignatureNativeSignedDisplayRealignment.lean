import CubicalSignatureNativeCodeLinePullbacks
import CubicalSignatureNativeClockEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeSignedDisplayRealignment

open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeClockEndpoints (readSign readSign_end endPosition_restrict)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v

noncomputable section

private theorem cast_related {T U : Type u} (types : T = U) (value : T) :
    HEq (cast types value) value := by
  cases types
  rfl

private theorem fields_related {T : Type u} {U : T → Type v} {first next : Sigma U} (same : first = next) :
    HEq first.2 next.2 := by
  cases same
  rfl

variable {A : Context.{u}}
  (whole : Displayed.{u+1,u} (Cylinder A)) (prescribed : Bool → Displayed.{u+1,u} A)

abbrev endDisplay (side : Bool) := whole.reindex (endpointMap A side)

/-- A strict comparison of signed endpoint total spaces over the same base. -/
structure EndpointIso (side : Bool) where
  iso : Iso (endDisplay whole side).total (prescribed side).total
  over : iso.forward.thenMap (prescribed side).projection = (endDisplay whole side).projection

namespace EndpointIso

variable {whole prescribed} {side : Bool} (comparison : EndpointIso whole prescribed side)

private theorem forward_index {d : Nat} (point : (endDisplay whole side).total.At d) :
    (comparison.iso.forward.apply point).1 = point.1 :=
  congrArg (fun map => map.apply point) comparison.over

private theorem backward_index {d : Nat} (point : (prescribed side).total.At d) :
    (comparison.iso.backward.apply point).1 = point.1 :=
  (comparison.forward_index (comparison.iso.backward.apply point)).symm.trans
    (congrArg Sigma.fst (comparison.iso.forward_backward point))

private def forward {d : Nat} (point : A.At d) (value : (endDisplay whole side).fibre point) :
    (prescribed side).fibre point :=
  cast (congrArg (prescribed side).fibre (comparison.forward_index ⟨point, value⟩))
    (comparison.iso.forward.apply ⟨point, value⟩).2

private def backward {d : Nat} (point : A.At d) (value : (prescribed side).fibre point) :
    (endDisplay whole side).fibre point :=
  cast (congrArg (endDisplay whole side).fibre (comparison.backward_index ⟨point, value⟩))
    (comparison.iso.backward.apply ⟨point, value⟩).2

private theorem forward_pack {d : Nat} (point : A.At d) (value : (endDisplay whole side).fibre point) :
    (⟨point, comparison.forward point value⟩ : (prescribed side).total.At d) =
      comparison.iso.forward.apply ⟨point, value⟩ :=
  Sigma.ext (comparison.forward_index ⟨point, value⟩).symm (cast_related _ _)

private theorem backward_pack {d : Nat} (point : A.At d) (value : (prescribed side).fibre point) :
    (⟨point, comparison.backward point value⟩ : (endDisplay whole side).total.At d) =
      comparison.iso.backward.apply ⟨point, value⟩ :=
  Sigma.ext (comparison.backward_index ⟨point, value⟩).symm (cast_related _ _)

private theorem backward_forward {d : Nat} (point : A.At d) (value : (endDisplay whole side).fibre point) :
    comparison.backward point (comparison.forward point value) = value := by
  have equal : (⟨point, comparison.backward point (comparison.forward point value)⟩ :
      (endDisplay whole side).total.At d) = ⟨point, value⟩ :=
    (comparison.backward_pack point _).trans
      ((congrArg comparison.iso.backward.apply (comparison.forward_pack point value)).trans
        (comparison.iso.backward_forward ⟨point, value⟩))
  have reading := fields_related (T := A.At d) (U := fun p => (endDisplay whole side).fibre p) equal
  exact eq_of_heq reading

private theorem forward_backward {d : Nat} (point : A.At d) (value : (prescribed side).fibre point) :
    comparison.forward point (comparison.backward point value) = value := by
  have equal : (⟨point, comparison.forward point (comparison.backward point value)⟩ :
      (prescribed side).total.At d) = ⟨point, value⟩ :=
    (comparison.forward_pack point _).trans
      ((congrArg comparison.iso.forward.apply (comparison.backward_pack point value)).trans
        (comparison.iso.forward_backward ⟨point, value⟩))
  have reading := fields_related (T := A.At d) (U := fun p => (prescribed side).fibre p) equal
  exact eq_of_heq reading

private theorem forward_natural {d e : Nat} (point : A.At d) (value : (endDisplay whole side).fibre point)
    (sub : CubeSub d e) :
    comparison.forward (A.restrict point sub) ((endDisplay whole side).restrict value sub) =
      (prescribed side).restrict (comparison.forward point value) sub := by
  have equal : (⟨A.restrict point sub, comparison.forward (A.restrict point sub)
      ((endDisplay whole side).restrict value sub)⟩ : (prescribed side).total.At e) =
      ⟨A.restrict point sub, (prescribed side).restrict (comparison.forward point value) sub⟩ :=
    (comparison.forward_pack (A.restrict point sub) _).trans
      ((comparison.iso.forward.natural ⟨point, value⟩ sub).symm.trans
        (congrArg (fun cube => (prescribed side).total.restrict cube sub) (comparison.forward_pack point value)).symm)
  have reading := fields_related (T := A.At e) (U := fun p => (prescribed side).fibre p) equal
  exact eq_of_heq reading

end EndpointIso

private structure Chart (old : Type u) where
  fibre : Type u
  forward : old → fibre
  backward : fibre → old
  backward_forward : ∀ value, backward (forward value) = value
  forward_backward : ∀ value, forward (backward value) = value

private def Chart.identity (old : Type u) : Chart old :=
  ⟨old, id, id, fun _ => rfl, fun _ => rfl⟩

private def signedChart (comparison : ∀ side, EndpointIso whole prescribed side)
    (side : Bool) {d : Nat} (point : A.At d) :
    Chart (whole.fibre ((endpointMap A side).apply point)) :=
  ⟨(prescribed side).fibre point, (comparison side).forward point, (comparison side).backward point,
    (comparison side).backward_forward point, (comparison side).forward_backward point⟩

private def isSigned {d : Nat} (clock : (representable 1).At d) : Prop :=
  ∃ side, clock = endPosition side

private theorem signed_name {d : Nat} (point : (Cylinder A).At d) (active : isSigned point.2) :
    point = (endpointMap A (readSign point.2)).apply point.1 := by
  obtain ⟨side, same⟩ := active
  refine Prod.ext ?_ ?_
  · rfl
  · change point.2 = endPosition (readSign point.2)
    rw [same, readSign_end]

private def chart (comparison : ∀ side, EndpointIso whole prescribed side) {d : Nat}
    (point : (Cylinder A).At d) : Chart (whole.fibre point) := by
  classical
  exact if active : isSigned point.2 then
    cast (congrArg (fun cube => Chart (whole.fibre cube)) (signed_name point active).symm)
      (signedChart whole prescribed comparison (readSign point.2) point.1)
  else Chart.identity (whole.fibre point)

private theorem chart_signed (comparison : ∀ side, EndpointIso whole prescribed side) (side : Bool)
    {d : Nat} (point : A.At d) :
    chart whole prescribed comparison ((endpointMap A side).apply point) =
      signedChart whole prescribed comparison side point := by
  have active : isSigned (((endpointMap A side).apply point).2) := ⟨side, rfl⟩
  unfold chart
  rw [dite_eq_left active]
  cases side <;> rfl

variable (comparison : ∀ side, EndpointIso whole prescribed side)

private theorem forward_heq {d : Nat} {first next : (Cylinder A).At d} (base : first = next)
    {left : whole.fibre first} {right : whole.fibre next} (values : HEq left right) :
    HEq ((chart whole prescribed comparison first).forward left)
      ((chart whole prescribed comparison next).forward right) := by
  cases base
  cases values
  rfl

/-- Replace the literally signed fibres and conjugate all restrictions by the
    resulting fibre isomorphisms. A restriction may enter a signed face. -/
def display : Displayed.{u+1,u} (Cylinder A) where
  fibre point := (chart whole prescribed comparison point).fibre
  restrict {_ _ point} value sub := (chart whole prescribed comparison ((Cylinder A).restrict point sub)).forward
    (whole.restrict ((chart whole prescribed comparison point).backward value) sub)
  identity {_ point} value :=
    (forward_heq whole prescribed comparison ((Cylinder A).identity point)
      (whole.identity ((chart whole prescribed comparison point).backward value))).trans
      (heq_of_eq ((chart whole prescribed comparison point).forward_backward value))
  compose {_ _ _ point} value first next := by
    rw [(chart whole prescribed comparison ((Cylinder A).restrict point first)).backward_forward]
    exact forward_heq whole prescribed comparison ((Cylinder A).compose point first next)
      (whole.compose ((chart whole prescribed comparison point).backward value) first next)
  congruent {_ _ point} value _ _ same :=
    forward_heq whole prescribed comparison ((Cylinder A).congruent point same)
      (whole.congruent ((chart whole prescribed comparison point).backward value) same)

/-- The relabelled whole family is isomorphic over the unchanged cylinder. -/
def wholeIso : Iso whole.total (display whole prescribed comparison).total where
  forward := ⟨fun point => ⟨point.1, (chart whole prescribed comparison point.1).forward point.2⟩, fun point sub => by
    refine Sigma.ext ?_ ?_
    · rfl
    · change HEq ((chart whole prescribed comparison _).forward
        (whole.restrict ((chart whole prescribed comparison point.1).backward
          ((chart whole prescribed comparison point.1).forward point.2)) sub))
        ((chart whole prescribed comparison _).forward (whole.restrict point.2 sub))
      rw [(chart whole prescribed comparison point.1).backward_forward]⟩
  backward := ⟨fun point => ⟨point.1, (chart whole prescribed comparison point.1).backward point.2⟩, fun point sub => by
    refine Sigma.ext ?_ ?_
    · rfl
    · let localChart := chart whole prescribed comparison ((Cylinder A).restrict point.1 sub)
      let value := whole.restrict ((chart whole prescribed comparison point.1).backward point.2) sub
      change HEq value (localChart.backward (localChart.forward value))
      exact heq_of_eq (localChart.backward_forward value).symm⟩
  backward_forward point := Sigma.ext rfl (heq_of_eq ((chart whole prescribed comparison point.1).backward_forward point.2))
  forward_backward point := Sigma.ext rfl (heq_of_eq ((chart whole prescribed comparison point.1).forward_backward point.2))

theorem wholeIso_over :
    (wholeIso whole prescribed comparison).forward.thenMap (display whole prescribed comparison).projection = whole.projection :=
  rfl

private theorem chart_heq {d : Nat} {first next : (Cylinder A).At d} (same : first = next) :
    HEq (chart whole prescribed comparison first) (chart whole prescribed comparison next) := by
  cases same
  rfl

private theorem Chart.forward_related {T U : Type u} {first : Chart T} {next : Chart U}
    (types : T = U) (charts : HEq first next) {x : T} {y : U} (values : HEq x y) :
    HEq (first.forward x) (next.forward y) := by
  cases types
  have equal := eq_of_heq charts
  cases equal
  cases values
  rfl

private theorem Chart.backward_related {T U : Type u} {first : Chart T} {next : Chart U}
    (types : T = U) (charts : HEq first next) {x : first.fibre} {y : next.fibre} (values : HEq x y) :
    HEq (first.backward x) (next.backward y) := by
  cases types
  have equal := eq_of_heq charts
  cases equal
  cases values
  rfl

/-- At a signed face the relabelled displayed family is exactly the prescribed
    displayed family, including its restrictions. -/
theorem display_atEnd (side : Bool) :
    (display whole prescribed comparison).reindex (endpointMap A side) = prescribed side := by
  apply Displayed.ext_fields
  · intro d point
    exact congrArg Chart.fibre (chart_signed whole prescribed comparison side point)
  · intro d e point x y agrees sub
    let face := endpointMap A side
    have fromChart := chart_signed whole prescribed comparison side point
    have toChart :=
      (chart_heq whole prescribed comparison (face.natural point sub)).trans
        (heq_of_eq (chart_signed whole prescribed comparison side (A.restrict point sub)))
    have before : HEq ((chart whole prescribed comparison (face.apply point)).backward x)
        ((comparison side).backward point y) :=
      Chart.backward_related rfl (heq_of_eq fromChart) agrees
    have moved : HEq
        (whole.restrict ((chart whole prescribed comparison (face.apply point)).backward x) sub)
        ((endDisplay whole side).restrict ((comparison side).backward point y) sub) :=
      (whole.restrict_heq rfl before sub).trans
        (whole.reindex_restrict_heq face ((comparison side).backward point y) sub).symm
    have transported := Chart.forward_related (congrArg whole.fibre (face.natural point sub)) toChart moved
    have natural :=
      (comparison side).forward_natural point ((comparison side).backward point y) sub
    have endValue := congrArg (fun value => (prescribed side).restrict value sub)
      ((comparison side).forward_backward point y)
    exact ((display whole prescribed comparison).reindex_restrict_heq face x sub).trans
      (transported.trans (heq_of_eq (natural.trans endValue)))

/-- Transport a chosen Kan structure through the whole isomorphism.  Its
    endpoint operations are the transported ones. -/
def fibrant (source : Fibrant.{u+1,u} (Cylinder A))
    (prescribed : Bool → Displayed.{u+1,u} A)
    (comparison : ∀ side, EndpointIso source.family prescribed side) :
    Fibrant.{u+1,u} (Cylinder A) where
  family := display source.family prescribed comparison
  kan := (wholeIso source.family prescribed comparison).symm.readKan _ source.kan

theorem fibrant_display_atEnd (source : Fibrant.{u+1,u} (Cylinder A))
    (prescribed : Bool → Displayed.{u+1,u} A)
    (comparison : ∀ side, EndpointIso source.family prescribed side) (side : Bool) :
    ((fibrant source prescribed comparison).reindex (endpointMap A side)).family = prescribed side :=
  display_atEnd source.family prescribed comparison side

namespace EndpointIso

/-- The backwards endpoint isomorphism as a map over the literal endpoint base. -/
def backwardFamily {side : Bool} (entry : EndpointIso whole prescribed side) :
    FamilyMap (prescribed side).projection (endDisplay whole side).projection (Map.identityMap A) :=
  ⟨entry.iso.backward, entry.backward_index⟩

end EndpointIso

/-- The whole relabelling sends the original chosen composition to its transport. -/
def wholeForward :
    FamilyMap whole.projection (display whole prescribed comparison).projection (Map.identityMap (Cylinder A)) :=
  ⟨(wholeIso whole prescribed comparison).forward, fun _ => rfl⟩

theorem wholeForward_preserves (source : Fibrant.{u+1,u} (Cylinder A))
    (prescribed : Bool → Displayed.{u+1,u} A) (comparison : ∀ side, EndpointIso source.family prescribed side) :
    (wholeForward source.family prescribed comparison).Preserves source.kan (fibrant source prescribed comparison).kan :=
  fun box allowed => (wholeIso source.family prescribed comparison).symm.read_preserves
    (display source.family prescribed comparison).projection source.kan box allowed

/-- The named prescribed endpoint inclusion reads the old signed fibre through the
    given endpoint isomorphism and includes it in the relabelled cylinder. -/
def prescribedInclude (side : Bool) :
    FamilyMap (prescribed side).projection (display whole prescribed comparison).projection (endpointMap A side) :=
  (((comparison side).backwardFamily).thenFamily (whole.reindexFamilyMap (endpointMap A side))).thenFamily
    (wholeForward whole prescribed comparison)

private theorem prescribedInclude_pack (side : Bool) {d : Nat} (point : (prescribed side).total.At d) :
    (prescribedInclude whole prescribed comparison side).value.apply point =
      ⟨(endpointMap A side).apply point.1, (chart whole prescribed comparison ((endpointMap A side).apply point.1)).forward
        ((comparison side).backward point.1 point.2)⟩ := by
  exact congrArg (fun cube : (endDisplay whole side).total.At d =>
    (wholeIso whole prescribed comparison).forward.apply
      ((whole.reindexFamilyMap (endpointMap A side)).value.apply cube))
    ((comparison side).backward_pack point.1 point.2).symm

/-- The whole-to-endpoint square retains the literal signed parameter and the
    actual prescribed member, even after the displayed fibre has been relabelled. -/
theorem prescribedInclude_reads (side : Bool) {d : Nat} (point : (prescribed side).total.At d) :
    ((prescribedInclude whole prescribed comparison side).value.apply point).1 = (endpointMap A side).apply point.1 ∧
    HEq ((prescribedInclude whole prescribed comparison side).value.apply point).2 point.2 := by
  have read := prescribedInclude_pack whole prescribed comparison side point
  refine ⟨congrArg Sigma.fst read, ?_⟩
  have member := fields_related
    (T := (Cylinder A).At d) (U := fun p => (display whole prescribed comparison).fibre p) read
  have aligned := Chart.forward_related rfl (heq_of_eq (chart_signed whole prescribed comparison side point.1))
    (HEq.rfl : HEq ((comparison side).backward point.1 point.2) ((comparison side).backward point.1 point.2))
  exact member.trans (aligned.trans (heq_of_eq ((comparison side).forward_backward point.1 point.2)))

private theorem endpoint_inclusion_eq {overlay : Displayed.{u+1,u} (Cylinder A)}
    {ending : Displayed.{u+1,u} A} (side : Bool)
    (same : overlay.reindex (endpointMap A side) = ending)
    (named : FamilyMap ending.projection overlay.projection (endpointMap A side))
    (reads : ∀ {d} (point : ending.total.At d),
      (named.value.apply point).1 = (endpointMap A side).apply point.1 ∧
      HEq (named.value.apply point).2 point.2) :
    named = cast (congrArg (fun family : Displayed.{u+1,u} A =>
      FamilyMap family.projection overlay.projection (endpointMap A side)) same)
      (overlay.reindexFamilyMap (endpointMap A side)) := by
  cases same
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact Sigma.ext (reads point).1 (reads point).2

/-- The original signed inclusion and the supplied isomorphism commute
    strictly with the relabelling, using the actual endpoint display equality. -/
theorem prescribedInclude_exact (side : Bool) :
    prescribedInclude whole prescribed comparison side =
      cast (congrArg (fun family : Displayed.{u+1,u} A =>
        FamilyMap family.projection (display whole prescribed comparison).projection (endpointMap A side))
        (display_atEnd whole prescribed comparison side))
        ((display whole prescribed comparison).reindexFamilyMap (endpointMap A side)) :=
  endpoint_inclusion_eq side (display_atEnd whole prescribed comparison side)
    (prescribedInclude whole prescribed comparison side) (prescribedInclude_reads whole prescribed comparison side)

/-- If the selected endpoint isomorphism also compares the Kan operations,
    the chosen fibrant realignment has strictly the prescribed endpoint. -/
theorem fibrant_atEnd (source : Fibrant.{u+1,u} (Cylinder A))
    (prescribed : Bool → Fibrant.{u+1,u} A)
    (comparison : ∀ side, EndpointIso source.family (fun tag => (prescribed tag).family) side)
    (side : Bool)
    (preserves : (comparison side).backwardFamily.Preserves (prescribed side).kan
      (source.reindex (endpointMap A side)).kan) :
    (fibrant source (fun tag => (prescribed tag).family) comparison).reindex (endpointMap A side) = prescribed side := by
  let aligned := fibrant source (fun tag => (prescribed tag).family) comparison
  let face := endpointMap A side
  let read := aligned.family.reindexFamilyMap face
  let name := prescribedInclude source.family (fun tag => (prescribed tag).family) comparison side
  refine aligned.equal_over (fibrant_display_atEnd source _ comparison side) read name ?_
    (aligned.family.reindexLift face) (aligned.reindex_preserves face) ?_
  · intro d point x y agrees
    have contents := prescribedInclude_reads source.family (fun tag => (prescribed tag).family) comparison side ⟨point, y⟩
    exact Sigma.ext contents.1.symm (agrees.trans contents.2.symm)
  · exact FamilyMap.Preserves.thenFamily
      (FamilyMap.Preserves.thenFamily preserves (source.reindex_preserves face))
      (wholeForward_preserves source _ comparison)

end
end NatCubical.Glue.Sections.SignatureNativeSignedDisplayRealignment
